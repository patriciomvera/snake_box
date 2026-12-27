import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s21005 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16643981396) (lf 548869) (lf 548869)) (node (lf 3959840787) (lf 127552744914956) (lf 3959840787) (lf 3959840787)) (lf 136904298930391) (lf 2072701)) (node (node (lf 13624369291) (lf 1080966172667183162) (lf 13624369291) (lf 13624369291)) (node (lf 13624713411) (lf 990906277566218266) (lf 13624713411) (lf 13624713411)) (lf 1013431976714698912) (lf 3244337)) (node (node (lf 14429659287) (lf 8855473106447699329120) (lf 14429659287) (lf 14429659287)) (node (lf 13758980291) (lf 118759872987196) (lf 13758980291) (lf 13758980291)) (lf 9150634525732254580904) (lf 3375473)) (node (node (lf 8486285992611741450374) (lf 1022431475360464928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 123709085573325) (lf 13577312605488510992464) (lf 1117018059967332359))) (node (node (node (lf 7158066364012550996100) (lf 126459138850916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 171531867463704) (lf 114358739402766) (lf 171531867463704) (lf 171531867463704)) (lf 14832722075) (lf 14093884496544902398014)) (node (node (lf 783705509597364358) (lf 8412643151291691417676) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1026930679425286276) (lf 104464342564896) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 128108474179749) (lf 3227975)) (node (node (lf 14563877015) (lf 1022395190134030348) (lf 14563877015) (lf 14563877015)) (node (lf 121510062301381) (lf 118761215164496) (lf 121510062301381) (lf 121510062301381)) (lf 1941675) (lf 3219847)) (node (node (lf 15637749925) (lf 124809335324742) (lf 15637749925) (lf 15637749925)) (lf 8855446076609906933904) (lf 958547) (lf 16912449580))) (node (node (node (lf 1630343) (lf 1008908577555300396) (lf 1630343) (lf 1630343)) (node (lf 1548349) (lf 990882087907393556) (lf 1548349) (lf 1548349)) (lf 69825364418639) (lf 3260681)) (node (node (lf 9731956877) (lf 8486529207877977800782) (lf 9731956877) (lf 9731956877)) (node (lf 8486430125394151096454) (lf 14765293604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1044962122311188646) (lf 3424597)) (node (node (lf 2214764557) (lf 1022431474152505358) (lf 2214764557) (lf 2214764557)) (lf 52232104501263) (lf 8389501005) (lf 11678048302)) (node (node (lf 26941055082509) (lf 15571116136) (lf 26941055082509) (lf 26941055082509)) (lf 52232775721031) (lf 8121131109) (lf 117660227125306))) (node (node (node (lf 1384601) (lf 7896044228741662457902) (lf 1384601) (lf 1384601)) (node (lf 12819325103) (lf 87970996813846) (lf 12819325103) (lf 12819325103)) (lf 53332689952801) (lf 3326231)) (node (node (lf 10403094675) (lf 1080990361923141716) (lf 10403094675) (lf 10403094675)) (node (lf 14564270279) (lf 14765391920) (lf 14564270279) (lf 14564270279)) (lf 108807456308923179341512744) (lf 3375461)) (node (node (lf 11476983971) (lf 1044959918186889238) (lf 11476983971) (lf 11476983971)) (lf 53331750412365) (lf 7449927727) (lf 17046683653)) (node (node (lf 105015105872015) (lf 6493992581253686394892) (lf 105015105872015) (lf 105015105872015)) (lf 999917878962176150) (lf 7986798679) (lf 138552156323916)))) (node (node (node (node (lf 548875) (lf 125358687682646) (lf 548875) (lf 548875)) (node (lf 12617810068) (lf 6493974567954688507918) (lf 12617810068) (lf 12617810068)) (lf 136904298930377) (lf 1711436586065690684)) (node (node (lf 5167751181) (lf 8412679170193105797178) (lf 5167751181) (lf 5167751181)) (node (lf 8338874188302428700867) (lf 14765211674) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 843875) (lf 3227961)) (node (node (lf 1677910037) (lf 9150621013826612281444) (lf 1677910037) (lf 1677910037)) (node (lf 1695947) (lf 127555966140476) (lf 1695947) (lf 1695947)) (lf 893027) (lf 3482023)) (node (node (lf 3825541159) (lf 1044959918857977888) (lf 3825541159) (lf 3825541159)) (lf 132506252353743) (lf 132507191877809) (lf 1144040758250029158))) (node (node (node (lf 565253) (lf 139653278580836) (lf 565253) (lf 565253)) (node (lf 34638710399027) (lf 127552879132686) (lf 34638710399027) (lf 34638710399027)) (lf 122060556353690) (lf 17114710206)) (node (node (lf 927837190347636870) (lf 9298086866831360507980) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 47834058006599) (lf 7674737335355692335136) (lf 47834058006599) (lf 47834058006599)) (lf 9003074083391570215076) (lf 3375437)) (node (node (lf 972865490711134356) (lf 1022407284762116108) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 121509793800333) (lf 999920078051590232) (lf 121509793800333) (lf 121509793800333)) (lf 1859787) (lf 3441021)) (node (node (lf 3959791659) (lf 1022435876628267088) (lf 3959791659) (lf 3959791659)) (lf 1761491) (lf 974899) (lf 11677630510))) (node (node (node (lf 204817) (lf 963883575726948396) (lf 204817) (lf 204817)) (node (lf 8389107757) (lf 103364025614356) (lf 8389107757) (lf 8389107757)) (lf 15101321423) (lf 3162383)) (node (node (lf 10805715085) (lf 9298194954321929224270) (lf 10805715085) (lf 10805715085)) (node (lf 4899528773) (lf 103365233573926) (lf 4899528773) (lf 4899528773)) (lf 66527500755045) (lf 3473751)) (node (node (lf 1279055281669750796) (lf 124804502323220) (lf 1279055281669750796) (lf 1279055281669750796)) (lf 122609573945543) (lf 16980517101) (lf 14362001415)) (node (node (lf 1433647) (lf 6051198665889813790732) (lf 1433647) (lf 1433647)) (lf 103367511432038939215151174) (lf 7852564565) (lf 131953878499386))) (node (node (node (lf 1006739467) (lf 9371909855430677545006) (lf 1006739467) (lf 1006739467)) (node (lf 12819341473) (lf 114359276273686) (lf 12819341473) (lf 12819341473)) (lf 1585320401054597152) (lf 3277089)) (node (node (lf 14161240211) (lf 1144046255204073556) (lf 14161240211) (lf 14161240211)) (node (lf 15638012101) (lf 13153894456) (lf 15638012101) (lf 15638012101)) (lf 136905372803303) (lf 3506533)) (node (node (lf 10773348921001831055364) (lf 1022420479841370138) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 62127843434513) (lf 16175194343) (lf 136347495596039)) (node (node (lf 62125695688749) (lf 7969840193544191967244) (lf 62125695688749) (lf 62125695688749)) (lf 53332287348821) (lf 13872496543863466164280) (lf 123159127523406)))) (node (node (node (node (lf 1138823) (lf 138552827412566) (lf 1138823) (lf 1138823)) (node (lf 134153036398740) (lf 91268994875406) (lf 134153036398740) (lf 134153036398740)) (lf 1117015867454570648) (lf 139104597410012)) (node (node (lf 112159850864772) (lf 8855446063959214129210) (lf 112159850864772) (lf 112159850864772)) (node (lf 55531042054213) (lf 7674638256163890004000) (lf 55531042054213) (lf 55531042054213)) (lf 1859747) (lf 3359035)) (node (node (lf 2214797333) (lf 9298276031209849946212) (lf 2214797333) (lf 2214797333)) (node (lf 44535388872717) (lf 118760409858116) (lf 44535388872717) (lf 44535388872717)) (lf 909387) (lf 3252619)) (node (node (lf 7046766629) (lf 15235072038) (lf 7046766629) (lf 7046766629)) (lf 132506252353741) (lf 1085498367919587536) (lf 13825065004))) (node (node (node (lf 1613957) (lf 139653412798566) (lf 1613957) (lf 1613957)) (node (lf 94905178115550791936065562) (lf 7969687075554907602964) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15101305037) (lf 3195139)) (node (node (lf 3288473615) (lf 9371981929517390020684) (lf 3288473615) (lf 3288473615)) (node (lf 98531217821732469624815622) (lf 114359947362336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 108203214782563847118798886) (lf 3359055)) (node (node (lf 12550627467) (lf 882782501033508876) (lf 12550627467) (lf 12550627467)) (node (lf 8707800064226900869260) (lf 15571058792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941613) (lf 3383707)) (node (node (lf 11745452171) (lf 124809335472216) (lf 11745452171) (lf 11745452171)) (lf 46734814781461) (lf 679987) (lf 126455514972206))) (node (node (node (lf 79791760605869320014184452) (lf 1135030259721961516) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1564735) (lf 990906277163565076) (lf 1564735) (lf 1564735)) (lf 14967038159) (lf 3178773)) (node (node (lf 14027071633) (lf 9372026966613175435342) (lf 14027071633) (lf 14027071633)) (node (lf 5436416069) (lf 1044931877552980016) (lf 5436416069) (lf 5436416069)) (lf 66527500755017) (lf 3277151)) (node (node (lf 1297089471455625232) (lf 124809334915092) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 131406606491847) (lf 16980484301) (lf 15435874311)) (node (node (lf 91277957943850287122169894) (lf 82472767504396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 119311441748119) (lf 16980549861) (lf 113263388508236))) (node (node (node (lf 9597722763) (lf 9371981913024715604014) (lf 9597722763) (lf 9597722763)) (node (lf 12752224432) (lf 7969714100451206758426) (lf 12752224432) (lf 12752224432)) (lf 123710025179345) (lf 3309861)) (node (node (lf 5704458261) (lf 8486529212276024311894) (lf 5704458261) (lf 5704458261)) (node (lf 1663051) (lf 999917870841004088) (lf 1663051) (lf 1663051)) (lf 132506789388489) (lf 3457383)) (node (node (lf 1368103) (lf 124809334964250) (lf 1368103) (lf 1368103)) (lf 62127843418129) (lf 17114718439) (lf 1080981567373705302)) (node (node (lf 11216124826914795094032) (lf 7969876222341210996748) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 66526963769431) (lf 136905574121688) (lf 136353267253326)))) (node (node (node (node (lf 1597579) (lf 131956428636256) (lf 1597579) (lf 1597579)) (node (lf 1360022) (lf 990895281644470286) (lf 1360022) (lf 1360022)) (lf 14967087315) (lf 69826975096895)) (node (node (lf 9961448974183116652550) (lf 9150611983537613340730) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 125907840311491) (lf 999887084515164192) (lf 125907840311491) (lf 125907840311491)) (lf 107598678076773038304280612) (lf 3195205)) (node (node (lf 5972959257) (lf 9298276032309361573990) (lf 5972959257) (lf 5972959257)) (node (lf 12249124496039062568972) (lf 8560262136579375169606) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 109412288176133264657432618) (lf 3449251)) (node (node (lf 11342766245) (lf 15235252284) (lf 11342766245) (lf 11342766245)) (lf 8855446076609906966728) (lf 1085498367650955440) (lf 15301640236))) (node (node (node (lf 581639) (lf 138555109113976) (lf 581639) (lf 581639)) (node (lf 105015911211163) (lf 7969714097152671875092) (lf 105015911211163) (lf 105015911211163)) (lf 1826911) (lf 3383707)) (node (node (lf 5435957261) (lf 8486466157483194499150) (lf 5435957261) (lf 5435957261)) (node (lf 127007486173379) (lf 122056528871456) (lf 127007486173379) (lf 127007486173379)) (lf 128108608413863) (lf 3260753)) (node (node (lf 4093911067) (lf 124809334849548) (lf 4093911067) (lf 4093911067)) (lf 52232238784583) (lf 7584194605) (lf 3506559)) (node (node (lf 26941055131685) (lf 124809469722718) (lf 26941055131685) (lf 26941055131685)) (lf 12544308436063486623764) (lf 1859795) (lf 139649654702126))) (node (node (node (lf 1646727) (lf 1144040757645852716) (lf 1646727) (lf 1646727)) (node (lf 17114325179) (lf 122055723565076) (lf 17114325179) (lf 17114325179)) (lf 1144037465621446862) (lf 3211543)) (node (node (lf 1543675923) (lf 1144037459110920276) (lf 1543675923) (lf 1543675923)) (node (lf 7047094345) (lf 108863462883376) (lf 7047094345) (lf 7047094345)) (lf 66527500738633) (lf 3440993)) (node (node (lf 2617548835) (lf 1022425977131155478) (lf 2617548835) (lf 2617548835)) (lf 8781650092566125297806) (lf 7584211023) (lf 16643981319)) (node (node (lf 97318524477583) (lf 7674566187574735667212) (lf 97318524477583) (lf 97318524477583)) (lf 122609976631447) (lf 8121147495) (lf 125358016593996))) (node (node (node (lf 10403045515) (lf 8265069188806141919290) (lf 10403045515) (lf 10403045515)) (node (lf 1597507) (lf 96767358402586) (lf 1597507) (lf 1597507)) (lf 123709890896033) (lf 3391789)) (node (node (lf 1237015) (lf 9372026971011221946454) (lf 1237015) (lf 1237015)) (node (lf 5302214723) (lf 107764756545596) (lf 5302214723) (lf 5302214723)) (lf 136905372803241) (lf 3391851)) (node (node (lf 11745419427) (lf 1022408385615937568) (lf 11745419427) (lf 11745419427)) (lf 101553901283135817486237712) (lf 17114718383) (lf 1035953267681312868)) (node (node (lf 16174686377) (lf 118756651761676) (lf 16174686377) (lf 16174686377)) (lf 66526426865689) (lf 16712007896) (lf 15033172052))))) (node (node (node (node (node (lf 155655) (lf 16912449620) (lf 155655) (lf 155655)) (node (lf 12684927125) (lf 81373390077966) (lf 12684927125) (lf 12684927125)) (lf 123709622509721) (lf 1711436586065756268)) (node (node (lf 7453250302387237781643) (lf 1116994970223018042) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 14161584323) (lf 114359544709146) (lf 14161584323) (lf 14161584323)) (lf 1013431976446263456) (lf 3309873)) (node (node (lf 14429642899) (lf 9150621011627589025888) (lf 14429642899) (lf 14429642899)) (node (lf 1679563) (lf 999920076172542012) (lf 1679563) (lf 1679563)) (lf 9150666052579047833768) (lf 3408241)) (node (node (lf 1384489) (lf 1022435873407041568) (lf 1384489) (lf 1384489)) (lf 132505178595533) (lf 13577312605488510992432) (lf 1080990363466727526))) (node (node (node (lf 106501) (lf 131956697071716) (lf 106501) (lf 106501)) (node (lf 1405189058262794264) (lf 118756785979406) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 14967005339) (lf 14093884496544365527102)) (node (node (lf 927820697673220230) (lf 8486430127586663841868) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1026932878448541828) (lf 7674728328156437577760) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9003074085041039229124) (lf 3260743)) (node (node (lf 10805780629) (lf 1022398488668962828) (lf 10805780629) (lf 10805780629)) (node (lf 114912724033677) (lf 14765654096) (lf 114912724033677) (lf 114912724033677)) (lf 1958115) (lf 3375485)) (node (node (lf 15637815465) (lf 1022439174492110918) (lf 15637815465) (lf 15637815465)) (lf 8855446076609772716176) (lf 958515) (lf 17046683692))) (node (node (node (lf 139271) (lf 1144016568389681196) (lf 139271) (lf 139271)) (node (lf 4094124077) (lf 96766955749396) (lf 4094124077) (lf 4094124077)) (lf 1576312652513853518) (lf 3293449)) (node (node (lf 10805715087) (lf 8855464089352839921742) (lf 10805715087) (lf 10805715087)) (node (lf 8486466154191170060422) (lf 792724797640802342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071983720075411622) (lf 3490133)) (node (node (lf 4093911061) (lf 15234875406) (lf 4093911061) (lf 4093911061)) (lf 100949364644900102929465414) (lf 8389500973) (lf 12483354682)) (node (node (lf 90673421238059478307651620) (lf 5903597691702104670220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 52232775720983) (lf 8121131093) (lf 123157785346106))) (node (node (node (lf 1646745) (lf 9371873826633658515502) (lf 1646745) (lf 1646745)) (node (lf 17114325179) (lf 96767089967126) (lf 17114325179) (lf 17114325179)) (lf 53332287299617) (lf 3490077)) (node (node (lf 14161191059) (lf 1117019159478976596) (lf 14161191059) (lf 14161191059)) (node (lf 15638012103) (lf 122057602613296) (lf 15638012103) (lf 15638012103)) (lf 108807751488355205353373736) (lf 3391845)) (node (node (lf 1017906985415508131) (lf 15234940950) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 62127843434573) (lf 8523735119) (lf 17046741118)) (node (node (lf 8781505959783715651750) (lf 96766418878476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 972895731106496662) (lf 2039929) (lf 139651667968076)))) (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (node (lf 16376103076) (lf 7674566188674247294990) (lf 16376103076) (lf 16376103076)) (lf 136904298930329) (lf 14020088513050675347516)) (node (node (lf 79174300680324) (lf 9150548933142830039098) (lf 79174300680324) (lf 79174300680324)) (node (lf 1613893) (lf 122056126218266) (lf 1613893) (lf 1613893)) (lf 1876195) (lf 3277113)) (node (node (lf 2214797335) (lf 9298194966416557129828) (lf 2214797335) (lf 2214797335)) (node (lf 13893197963) (lf 118760007204926) (lf 13893197963) (lf 13893197963)) (lf 893003) (lf 3359091)) (node (node (lf 7046766631) (lf 15235022880) (lf 7046766631) (lf 7046766631)) (lf 123709085573265) (lf 132507057856721) (lf 11677319212))) (node (node (node (lf 1155205) (lf 131956831289446) (lf 1155205) (lf 1155205)) (node (lf 34638576115755) (lf 5903633724897170210836) (lf 34638576115755) (lf 34638576115755)) (lf 122060556288154) (lf 17114579134)) (node (node (lf 1187857) (lf 1117004865827668044) (lf 1187857) (lf 1187857)) (node (lf 56630687948871) (lf 7969885240535582031904) (lf 56630687948871) (lf 56630687948871)) (lf 1892455) (lf 3440973)) (node (node (lf 1269787) (lf 1022408384273760268) (lf 1269787) (lf 1269787)) (node (lf 130306960629901) (lf 14765719640) (lf 130306960629901) (lf 130306960629901)) (lf 1859755) (lf 3473789)) (node (node (lf 3959808043) (lf 124809335406672) (lf 3959808043) (lf 3959808043)) (lf 1728707) (lf 1007667) (lf 117659421818926))) (node (node (node (lf 335889) (lf 117653516222508) (lf 335889) (lf 335889)) (node (lf 1548475) (lf 104463537258516) (lf 1548475) (lf 1548475)) (lf 17114603743) (lf 3244303)) (node (node (lf 11879456909) (lf 9371981930616901648462) (lf 11879456909) (lf 11879456909)) (node (lf 5436416071) (lf 107763280150566) (lf 5436416071) (lf 5436416071)) (lf 57731273498665) (lf 3178841)) (node (node (lf 1318945) (lf 1022420479438716948) (lf 1318945) (lf 1318945)) (lf 114912858267791) (lf 16175177933) (lf 14362402902)) (node (node (lf 26941189349391) (lf 7969660049559096819724) (lf 26941189349391) (lf 26941189349391)) (lf 103367511432038939215151126) (lf 16980582645) (lf 136351925076026))) (node (node (node (lf 5033271307) (lf 8486529190285791756334) (lf 5033271307) (lf 5033271307)) (node (lf 12819243169) (lf 118757322850326) (lf 12819243169) (lf 12819243169)) (lf 123710025212121) (lf 3178789)) (node (node (lf 945840594210685075) (lf 1144050653250650196) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 14564335817) (lf 972891874627551288) (lf 14564335817) (lf 14564335817)) (lf 132506789404873) (lf 3359079)) (node (node (lf 15369281699) (lf 1022425977399590938) (lf 15369281699) (lf 15369281699)) (lf 53331750395977) (lf 17114734831) (lf 1008923973335646294)) (node (node (lf 62125695688745) (lf 990895281510252556) (lf 62125695688745) (lf 62125695688745)) (lf 66526426882133) (lf 13872496543863466033208) (lf 125358150811726)))) (node (node (node (node (lf 1204359) (lf 139652339056726) (lf 1204359) (lf 1204359)) (node (lf 12819161239) (lf 7674638246268285353998) (lf 12819161239) (lf 12819161239)) (lf 1117012018962432152) (lf 139104597409980)) (node (node (lf 1171471) (lf 9298167921729048674362) (lf 1171471) (lf 1171471)) (node (lf 55531042086981) (lf 96767761055776) (lf 55531042086981) (lf 55531042086981)) (lf 1876069) (lf 3391803)) (node (node (lf 3825410069) (lf 9372063007504822370404) (lf 3825410069) (lf 3825410069)) (node (lf 12249124497688531386436) (lf 14765555780) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 909355) (lf 3375481)) (node (node (lf 3825606697) (lf 15235153968) (lf 3825606697) (lf 3825606697)) (lf 132505178579089) (lf 1085498367919587504) (lf 688172))) (node (node (node (lf 122887) (lf 136355548954736) (lf 122887) (lf 122887)) (node (lf 94905178124557991190806554) (lf 990876590349172756) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16980386013) (lf 3227907)) (node (node (lf 5435957263) (lf 9372026965513663807564) (lf 5435957263) (lf 5435957263)) (node (lf 98531217821735768226848774) (lf 118757993938976) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 108203214782563297027211302) (lf 3457359)) (node (node (lf 102264984453258) (lf 1022425976460066828) (lf 102264984453258) (lf 102264984453258)) (node (lf 8707854109071898132620) (lf 127558247841886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584194661) (lf 3408255)) (node (node (lf 12550758563) (lf 1022439175700070488) (lf 12550758563) (lf 12550758563)) (lf 48933972254741) (lf 111830139851395718072385586) (lf 131953073193006))) (node (node (node (lf 1187975) (lf 1080989262411497516) (lf 1187975) (lf 1187975)) (node (lf 69823216705583) (lf 114359142055956) (lf 69823216705583) (lf 69823216705583)) (lf 17114587351) (lf 3195157)) (node (node (lf 14027202705) (lf 9372081009808703979598) (lf 14027202705) (lf 14027202705)) (node (lf 5973286981) (lf 11811618864) (lf 5973286981) (lf 5973286981)) (lf 66527500754985) (lf 3318163)) (node (node (lf 15100813465) (lf 1022439171136667668) (lf 15100813465) (lf 15100813465)) (lf 8781650092566125297862) (lf 1957999) (lf 16107044869)) (node (node (lf 91277957880799342247591950) (lf 7969687071156861091852) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 122610110881991) (lf 2072821) (lf 13690896460))) (node (node (node (lf 10403029131) (lf 7896125300132025040954) (lf 10403029131) (lf 10403029131)) (node (lf 12752224416) (lf 990879889286758426) (lf 12752224416) (lf 12752224416)) (lf 123710025179297) (lf 3211559)) (node (node (lf 10182981044251920580612) (lf 9150621006130030886998) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5302231115) (lf 14496235576) (lf 5302231115) (lf 5302231115)) (lf 132506789388457) (lf 3309929)) (node (node (lf 10846892702916925472774) (lf 1022439171539320858) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 62128917192777) (lf 16040911055) (lf 1117010364258517078)) (node (node (lf 11879702697) (lf 8560172032700990390284) (lf 11879702697) (lf 11879702697)) (lf 66526426882073) (lf 16712106216) (lf 138552290541646)))) (node (node (node (node (lf 1335443) (lf 136354475212896) (lf 1335443) (lf 1335443)) (node (lf 12752044182) (lf 103363622961166) (lf 12752044182) (lf 12752044182)) (lf 14967087307) (lf 69826438225983)) (node (node (lf 9961593089371192508422) (lf 9371972912422530613306) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 125907840344261) (lf 10737877024) (lf 125907840344261) (lf 125907840344261)) (lf 107598678076771388835266596) (lf 3227973)) (node (node (lf 5973155865) (lf 9372063008604333998182) (lf 5973155865) (lf 5973155865)) (node (lf 12249124497688531337228) (lf 118760544075846) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1958125) (lf 3473785)) (node (node (lf 11879653543) (lf 15235317828) (lf 11879653543) (lf 11879653543)) (lf 8265082710607389065360) (lf 1085497268139327664) (lf 15435874348))) (node (node (node (lf 1171591) (lf 139654620758136) (lf 1171591) (lf 1171591)) (node (lf 104466222637226) (lf 990879888884105236) (lf 104466222637226) (lf 104466222637226)) (lf 53332690001999) (lf 3178761)) (node (node (lf 3288604689) (lf 9150548944137946316878) (lf 3288604689) (lf 3288604689)) (node (lf 127008023044291) (lf 127554087092256) (lf 127008023044291) (lf 127008023044291)) (lf 131407143297191) (lf 3342673)) (node (node (lf 1812111373) (lf 1022439170599796748) (lf 1812111373) (lf 1812111373)) (lf 44535523106831) (lf 8389501029) (lf 1105964)) (node (node (lf 33538124898341) (lf 1859804) (lf 33538124898341) (lf 33538124898341)) (lf 12544308434414017740820) (lf 16376414418) (lf 112162668904506))) (node (node (node (lf 1253521) (lf 1144052852273938476) (lf 1253521) (lf 1253521)) (node (lf 1564847) (lf 127553281785876) (lf 1564847) (lf 1564847)) (lf 1843297) (lf 3227927)) (node (node (lf 1812111379) (lf 1035953265466703956) (lf 1812111379) (lf 1812111379)) (node (lf 7047159881) (lf 114361021104176) (lf 7047159881) (lf 7047159881)) (lf 66527500738601) (lf 3473761)) (node (node (lf 3422855203) (lf 1022435872735952918) (lf 3422855203) (lf 3422855203)) (lf 8781650092566125265038) (lf 7584210991) (lf 16912449541)) (node (node (lf 105015240155279) (lf 7969714092754625363980) (lf 105015240155279) (lf 105015240155279)) (lf 118211661586583) (lf 8121147479) (lf 126457528238156))) (node (node (node (lf 11476787339) (lf 8412643141396086767674) (lf 11476787339) (lf 11476787339)) (node (lf 4765294659) (lf 10335223834) (lf 4765294659) (lf 4765294659)) (lf 123709622460577) (lf 3457325)) (node (node (lf 1252013892092182534) (lf 9372081014206750490710) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 5302214667) (lf 108864268189756) (lf 5302214667) (lf 5302214667)) (lf 9150666052579048063176) (lf 3457387)) (node (node (lf 127005338427555) (lf 124805307629600) (lf 127005338427555) (lf 127005338427555)) (lf 101553901350691461298454544) (lf 16040714415) (lf 1080989262411497477)) (node (node (lf 16174686353) (lf 1044956069225103372) (lf 16174686353) (lf 16174686353)) (lf 103971162662587912732344344) (lf 1024123) (lf 15301640276))))) (node (node (node (node (node (lf 155659) (lf 17046683732) (lf 155659) (lf 155659)) (node (lf 16443220133) (lf 82472901722126) (lf 16443220133) (lf 16443220133)) (lf 136903762043081) (lf 14020088513050675347516)) (node (node (lf 1155085) (lf 1144016568389894202) (lf 1155085) (lf 1155085)) (node (lf 13624729795) (lf 118757591285786) (lf 13624729795) (lf 13624729795)) (lf 1013430876934635680) (lf 3178809)) (node (node (lf 963853893275631750) (lf 9371981940512506298464) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13758980235) (lf 14765490236) (lf 13758980235) (lf 13758980235)) (lf 9150666052578913616040) (lf 3441009)) (node (node (lf 2751782949) (lf 124809335013408) (lf 2751782949) (lf 2751782949)) (lf 123709085573321) (lf 13577312605488510795824) (lf 1144040758115811430))) (node (node (node (lf 172037) (lf 136354743648356) (lf 172037) (lf 172037)) (node (lf 1405189058262794264) (lf 14765113358) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 14966939803) (lf 115457101795695841518534718)) (node (node (lf 7600842263877932630150) (lf 8855365009061525962828) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1026932878649892996) (lf 7969876233336327274528) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9003074085041039229092) (lf 3342663)) (node (node (lf 14563877013) (lf 1022401787203895308) (lf 14563877013) (lf 14563877013)) (node (lf 121510062301325) (lf 122059750096976) (lf 121510062301325) (lf 121510062301325)) (lf 1958091) (lf 3391869)) (node (node (lf 1400875) (lf 1044959921408114758) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 974947) (lf 112161863598126))) (node (node (node (lf 204807) (lf 1026932871938015276) (lf 204807) (lf 204807)) (node (lf 68723570860077) (lf 9932570644) (lf 68723570860077) (lf 68723570860077)) (lf 1576329145255452750) (lf 3326217)) (node (node (lf 11879456911) (lf 9150611994532729618510) (lf 11879456911) (lf 11879456911)) (node (lf 8486466157489772093574) (lf 8560081975002093977638) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1908841) (lf 3359063)) (node (node (lf 4093911053) (lf 1022401787740766228) (lf 4093911053) (lf 4093911053)) (lf 100949364644900102929465358) (lf 7315497005) (lf 13825531982)) (node (node (lf 90673421238059478307651596) (lf 7674485122781442850828) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 48934106488855) (lf 8389566565) (lf 125356808634426))) (node (node (node (lf 1646761) (lf 963865983540953134) (lf 1646761) (lf 1646761)) (node (lf 17114325167) (lf 103364159832086) (lf 17114325167) (lf 17114325167)) (lf 1585320401457315920) (lf 3178785)) (node (node (lf 10403111059) (lf 1144040757645852756) (lf 10403111059) (lf 10403111059)) (node (lf 14027399365) (lf 127555160834096) (lf 14027399365) (lf 14027399365)) (lf 132506789404901) (lf 3424613)) (node (node (lf 1351717) (lf 1022405086678351898) (lf 1351717) (lf 1351717)) (lf 62127843434569) (lf 8523735087) (lf 17046683655)) (node (node (lf 8781505959783715651726) (lf 882782497342423052) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 999917328870719638) (lf 66527500640313) (lf 13825114190)))) (node (node (node (node (lf 548899) (lf 131955757547606) (lf 548899) (lf 548899)) (node (lf 16376103060) (lf 87970459942926) (lf 16376103060) (lf 16376103060)) (lf 1117015867454570696) (lf 1711436585663037500)) (node (node (lf 918813498284261508) (lf 8412724206189379584058) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 55530505150531) (lf 127553684439066) (lf 55530505150531) (lf 55530505150531)) (lf 1892579) (lf 3309881)) (node (node (lf 3825410071) (lf 9371981942711529554020) (lf 3825410071) (lf 3825410071)) (node (lf 1663171) (lf 108864805060676) (lf 1663171) (lf 1663171)) (lf 892971) (lf 3391859)) (node (node (lf 3288670245) (lf 1022413883442593828) (lf 3288670245) (lf 3288670245)) (lf 132505178595473) (lf 132507057660081) (lf 12482723884))) (node (node (node (lf 1220741) (lf 136354877866086) (lf 1220741) (lf 1220741)) (node (lf 94905178124558541550665770) (lf 675621311724306452) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 120960373571738) (lf 140203706269886)) (node (node (lf 1140973581) (lf 9150593979034708475980) (lf 1140973581) (lf 1140973581)) (node (lf 98530627489893313900199942) (lf 7969930276531855818784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 57731273252903) (lf 3457357)) (node (node (lf 3959644171) (lf 124803965452300) (lf 3959644171) (lf 3959644171)) (node (lf 8707854109071898132676) (lf 122060286967896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1663147) (lf 3506557)) (node (node (lf 11745452195) (lf 1022439175163199568) (lf 11745452195) (lf 11745452195)) (lf 1728659) (lf 811091) (lf 123156980039726))) (node (node (node (lf 598033) (lf 1080981565829988396) (lf 598033) (lf 598033)) (node (lf 16980091067) (lf 107762072190996) (lf 16980091067) (lf 16980091067)) (lf 123710025162959) (lf 3260687)) (node (node (lf 14026940557) (lf 9150666037728258162766) (lf 14026940557) (lf 14026940557)) (node (lf 5973286983) (lf 114360350015526) (lf 5973286983) (lf 5973286983)) (lf 66528037642343) (lf 3227993)) (node (node (lf 6509830169) (lf 1022431474555158548) (lf 6509830169) (lf 6509830169)) (lf 131406606508239) (lf 16980484325) (lf 15435874309)) (node (node (lf 34637904994343) (lf 990873291277369356) (lf 34637904994343) (lf 34637904994343)) (lf 103367511405016791359471638) (lf 16712114405) (lf 138550948364346))) (node (node (node (lf 1812062219) (lf 8855464071760653877294) (lf 1812062219) (lf 1812062219)) (node (lf 12685025441) (lf 14765178902) (lf 12685025441) (lf 12685025441)) (lf 123710025212113) (lf 3195173)) (node (node (lf 1220629) (lf 8412724221582542372950) (lf 1220629) (lf 1220629)) (node (lf 15638077641) (lf 999913472794427448) (lf 15638077641) (lf 15638077641)) (lf 132506789404841) (lf 3408231)) (node (node (lf 15369314469) (lf 1022431474957811738) (lf 15369314469) (lf 15369314469)) (lf 62127843418185) (lf 16175194319) (lf 1026938371845161046)) (node (node (lf 62125695688721) (lf 103363488743436) (lf 62125695688721) (lf 62125695688721)) (lf 48934106603545) (lf 13872496542763149099064) (lf 126457662455886)))) (node (node (node (node (lf 1204363) (lf 125359358771296) (lf 1204363) (lf 1204363)) (node (lf 1556646) (lf 96766553096206) (lf 1556646) (lf 1556646)) (lf 9150593986187843141784) (lf 139104597278908)) (node (node (lf 25839664226315) (lf 8486529196882861523002) (lf 25839664226315) (lf 25839664226315)) (node (lf 97926090784102505085681668) (lf 936836688792453152) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 57731139018789) (lf 3440955)) (node (node (lf 5972893717) (lf 9298240003512342544486) (lf 5972893717) (lf 5972893717)) (node (lf 12248998395249496195084) (lf 127556503011396) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 811051) (lf 3408249)) (node (node (lf 7046832169) (lf 1859640) (lf 7046832169) (lf 7046832169)) (lf 132506252353737) (lf 8892402629997261095088) (lf 14362001452))) (node (node (node (lf 188423) (lf 138554572243056) (lf 188423) (lf 188423)) (node (lf 105016045559963) (lf 84672327663636) (lf 105016045559963) (lf 105016045559963)) (lf 139103322218701) (lf 3416479)) (node (node (lf 2214731789) (lf 8265105228598277226574) (lf 2214731789) (lf 2214731789)) (node (lf 118211393167559) (lf 1044956070567280672) (lf 118211393167559) (lf 118211393167559)) (lf 131407277777095) (lf 3178833)) (node (node (lf 2214813717) (lf 1022431474018287628) (lf 2214813717) (lf 2214813717)) (lf 8707854109071898083468) (lf 8389533805) (lf 3441023)) (node (node (lf 12550758539) (lf 1044959922616074328) (lf 12550758539) (lf 12550758539)) (lf 12544308436063486623812) (lf 2007267) (lf 136351119769646))) (node (node (node (lf 1253511) (lf 1080990361923141676) (lf 1253511) (lf 1253511)) (node (lf 1564859) (lf 118757188632596) (lf 1564859) (lf 1564859)) (lf 17114587343) (lf 3326229)) (node (node (lf 7674638256168252850316) (lf 1035945568885194836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7047028805) (lf 103365904662576) (lf 7047028805) (lf 7047028805)) (lf 66528037642341) (lf 3375457)) (node (node (lf 15100813457) (lf 1044959918052671508) (lf 15100813457) (lf 15100813457)) (lf 8191291231262545068174) (lf 7584211047) (lf 16107044871)) (node (node (lf 97318524510351) (lf 990876589812301836) (lf 97318524510351) (lf 97318524510351)) (lf 122610110881943) (lf 2007269) (lf 117661435084876))) (node (node (node (lf 11476770955) (lf 8855355991966666555450) (lf 11476770955) (lf 11476770955)) (node (lf 12752126112) (lf 87971265249306) (lf 12752126112) (lf 12752126112)) (lf 123709890961617) (lf 3227943)) (node (node (lf 10268876947) (lf 9371981935014948159574) (lf 10268876947) (lf 10268876947)) (node (lf 5167996995) (lf 1802296) (lf 5167996995) (lf 5167996995)) (lf 136904835899561) (lf 3342697)) (node (node (lf 11342766243) (lf 1044959918455324698) (lf 11342766243) (lf 11342766243)) (lf 62128917192721) (lf 16040911023) (lf 1117010364392734806)) (node (node (lf 11879702673) (lf 107761535320076) (lf 11879702673) (lf 11879702673)) (lf 66526963769429) (lf 16712106200) (lf 139651802185806)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (node (lf 12752044182) (lf 107761669537806) (lf 12752044182) (lf 12752044182)) (lf 14967087259) (lf 14093884496544902529118)) (node (node (lf 9961593105863934074886) (lf 9372026955618059157562) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 918844288368394372) (lf 990895282852429856) (lf 918844288368394372) (lf 918844288368394372)) (lf 130307766132901) (lf 3342661)) (node (node (lf 10268893333) (lf 9372081023002843512934) (lf 10268893333) (lf 10268893333)) (node (lf 114912724082885) (lf 14765572166) (lf 114912724082885) (lf 114912724082885)) (lf 1941731) (lf 3506553)) (node (node (lf 15637749927) (lf 1022431477910601798) (lf 15637749927) (lf 15637749927)) (lf 8855378520966094717072) (lf 974965) (lf 16107044908))) (node (node (node (lf 1237127) (lf 139654889193596) (lf 1237127) (lf 1237127)) (node (lf 104466222637210) (lf 87970862596116) (lf 104466222637210) (lf 104466222637210)) (lf 69825498701911) (lf 3211529)) (node (node (lf 5436088337) (lf 9298122896727891165262) (lf 5436088337) (lf 5436088337)) (node (lf 127008023109831) (lf 96768029491236) (lf 127008023109831) (lf 127008023109831)) (lf 1071984270166999238) (lf 3375445)) (node (node (lf 4093861909) (lf 1044959917515800588) (lf 4093861909) (lf 4093861909)) (lf 52232238784527) (lf 7315693645) (lf 11677319173)) (node (node (lf 24741897609229) (lf 1044959923018727518) (lf 24741897609229) (lf 24741897609229)) (lf 12544308436063486509076) (lf 2007157) (lf 113262180548666))) (node (node (node (lf 1384593) (lf 7600896323561772761134) (lf 1384593) (lf 1384593)) (node (lf 2089151) (lf 84672461881366) (lf 2089151) (lf 2089151)) (lf 53332690018385) (lf 3277079)) (node (node (lf 1812127763) (lf 1080989262411497556) (lf 1812127763) (lf 1812127763)) (node (lf 13490512069) (lf 8191327243009885143088) (lf 13490512069) (lf 13490512069)) (lf 66528037642313) (lf 3490145)) (node (node (lf 11208532131) (lf 124809334931478) (lf 11208532131) (lf 11208532131)) (lf 8781650092016033906830) (lf 8523735143) (lf 16912449543)) (node (node (lf 131403519221903) (lf 990879888347234316) (lf 131403519221903) (lf 131403519221903)) (lf 122609976533143) (lf 8523800679) (lf 131955086458956))) (node (node (node (lf 13624270987) (lf 9371873833230728282170) (lf 13624270987) (lf 13624270987)) (node (lf 5033730115) (lf 990895282449776666) (lf 5033730115) (lf 5033730115)) (lf 1013431976714764496) (lf 3359023)) (node (node (lf 10256777027746147745798) (lf 8486529217773582450784) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12175202411205714526218) (lf 114361826410556) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 9150666052579048063144) (lf 3506539)) (node (node (lf 15503515811) (lf 1022420480244023328) (lf 15503515811) (lf 15503515811)) (lf 101553901350691461164236816) (lf 1974385) (lf 1080989262411497479)) (node (node (lf 1080961229026295952) (lf 14765096972) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 103972048137830297584074776) (lf 1040507) (lf 15435874388))))) (node (node (node (node (node (lf 286731) (lf 123159664394326) (lf 286731) (lf 286731)) (node (lf 16443023509) (lf 84671925010446) (lf 16443023509) (lf 16443023509)) (lf 136903762043033) (lf 1711436586065756220)) (node (node (lf 1140957195) (lf 8265105217603160948794) (lf 1140957195) (lf 1140957195)) (node (lf 14161600707) (lf 1044956070164627482) (lf 14161600707) (lf 14161600707)) (lf 827491) (lf 3211577)) (node (node (lf 1253401) (lf 8855473108646722584676) (lf 1253401) (lf 1253401)) (node (lf 13893198019) (lf 122058407919676) (lf 13893198019) (lf 13893198019)) (lf 909421) (lf 3457393)) (node (node (lf 3288670247) (lf 1022439171941974048) (lf 3288670247) (lf 3288670247)) (lf 132505178595529) (lf 132507192074449) (lf 1144040757645852679))) (node (node (node (lf 303109) (lf 138553766936676) (lf 303109) (lf 303109)) (node (lf 1405189058262794264) (lf 122055320911886) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 122060556353738) (lf 17114710238)) (node (node (lf 927837190414786694) (lf 9150512914241415659596) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1630279) (lf 107762877497376) (lf 1630279) (lf 1630279)) (lf 9003056068993060733092) (lf 3244363)) (node (node (lf 14563942553) (lf 1022405085738827788) (lf 14563942553) (lf 14563942553)) (node (lf 130306155323533) (lf 127557308317776) (lf 130306155323533) (lf 130306155323533)) (lf 1958059) (lf 3416479)) (node (node (lf 3154485291) (lf 15235334214) (lf 3154485291) (lf 3154485291)) (lf 5839167571) (lf 974931) (lf 113261375242286))) (node (node (node (lf 335879) (lf 1080976068271767596) (lf 335879) (lf 335879)) (node (lf 8389107771) (lf 990895282047123476) (lf 8389107771) (lf 8389107771)) (lf 15101321431) (lf 3490059)) (node (node (lf 14026940559) (lf 9150621001731984375886) (lf 14026940559) (lf 14026940559)) (node (lf 1646665) (lf 1044926379994841126) (lf 1646665) (lf 1646665)) (lf 62129454243941) (lf 3424599)) (node (node (lf 4093812749) (lf 1022405086275698708) (lf 4093812749) (lf 4093812749)) (lf 114912858300559) (lf 16175177957) (lf 14362001413)) (node (node (lf 90673421238057828838834188) (lf 5903624713299868942348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 52232641372183) (lf 8389566549) (lf 126456320278586))) (node (node (node (lf 7379454317793767374980) (lf 9150548926545760272430) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819341489) (lf 108861718052886) (lf 12819341489) (lf 12819341489)) (lf 1585320401457315872) (lf 3244321)) (node (node (lf 14161207443) (lf 1117024657037197396) (lf 14161207443) (lf 14161207443)) (node (lf 14564270277) (lf 12616958008) (lf 14564270277) (lf 14564270277)) (lf 136904835916005) (lf 3457381)) (node (node (lf 10773096719422698307588) (lf 124804904976410) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 62128917192783) (lf 7449731119) (lf 1144027563506122759)) (node (node (lf 1450033) (lf 9395699724) (lf 1450033) (lf 1450033)) (lf 1777753) (lf 13872496543863466164312) (lf 117661569302606)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136353804124246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16375906452) (lf 90169483231246) (lf 16375906452) (lf 16375906452)) (lf 1008925627905540248) (lf 139104664395965)) (node (node (lf 112159649513604) (lf 8486511182484352008250) (lf 112159649513604) (lf 112159649513604)) (node (lf 55531042021443) (lf 91270202834976) (lf 55531042021443) (lf 55531042021443)) (lf 1859779) (lf 3326265)) (node (node (lf 5972893719) (lf 9298240002412830916708) (lf 5972893719) (lf 5972893719)) (node (lf 1679437) (lf 114362363281476) (lf 1679437) (lf 1679437)) (lf 909411) (lf 3424627)) (node (node (lf 3825541157) (lf 15235055652) (lf 3825541157) (lf 3825541157)) (lf 132505178579145) (lf 132506789224625) (lf 13690830892))) (node (node (node (lf 1351813) (lf 138553901154406) (lf 1351813) (lf 1351813)) (node (lf 94905178124558541550600218) (lf 82473304375316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 122059885199514) (lf 3162371)) (node (node (lf 2214731791) (lf 9298194953222417596492) (lf 2214731791) (lf 2214731791)) (node (lf 98531217785703672605851654) (lf 990906277968871456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 108203214782563847118798918) (lf 3490125)) (node (node (lf 12550627475) (lf 1022420478901846028) (lf 12550627475) (lf 12550627475)) (node (lf 8117504253868195217548) (lf 14899970142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1071986468854513834) (lf 3359103)) (node (node (lf 12550791339) (lf 15235416144) (lf 12550791339) (lf 12550791339)) (lf 48933972369477) (lf 811059) (lf 125356003328046))) (node (node (node (lf 598057) (lf 1144031961552699436) (lf 598057) (lf 598057)) (node (lf 2072765) (lf 108861583835156) (lf 2072765) (lf 2072765)) (lf 140202833862863) (lf 3326223)) (node (node (lf 11879587985) (lf 9298239990318203011150) (lf 11879587985) (lf 11879587985)) (node (lf 7047028807) (lf 14765309990) (lf 7047028807) (lf 7047028807)) (lf 62129454243913) (lf 3162463)) (node (node (lf 6509830161) (lf 1022435872601735188) (lf 6509830161) (lf 6509830161)) (lf 122609573945487) (lf 15906676941) (lf 15436128358)) (node (node (lf 26941189316623) (lf 81373255860236) (lf 26941189316623) (lf 26941189316623)) (lf 122610110882003) (lf 2040053) (lf 139650460008506))) (node (node (node (lf 80396297311661228071944203) (lf 8855473078959908634670) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 104466222547104) (lf 127553416003606) (lf 104466222547104) (lf 104466222547104)) (lf 123710025212065) (lf 3260709)) (node (node (lf 5704425491) (lf 8486511197877514797142) (lf 5704425491) (lf 5704425491)) (node (lf 15638143177) (lf 13959299128) (lf 15638143177) (lf 15638143177)) (lf 136905372803301) (lf 3424615)) (node (node (lf 1026913085091496068) (lf 1022435873004388378) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 62128917192781) (lf 16175194287) (lf 1035945571099918422)) (node (node (lf 91882494582086001678942224) (lf 104463000387596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 53332287348809) (lf 136905641238745) (lf 131955220676686)))) (node (node (node (node (lf 1335435) (lf 126458870415456) (lf 1335435) (lf 1335435)) (node (lf 1556630) (lf 9529917454) (lf 1556630) (lf 1556630)) (lf 1117015867454455960) (lf 2089087)) (node (node (lf 43433863553039) (lf 8855464078357723643962) (lf 43433863553039) (lf 43433863553039)) (node (lf 97926681079912863791333380) (lf 972865486348288032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 107598678076773038304280644) (lf 3350935)) (node (node (lf 3825475609) (lf 9372026979807314968678) (lf 3825475609) (lf 3825475609)) (node (lf 12249124497688531386380) (lf 114362497499206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 614443) (lf 3424633)) (node (node (lf 7046897705) (lf 124809335242812) (lf 7046897705) (lf 7046897705)) (lf 132506252353681) (lf 1085498367919390896) (lf 15033172012))) (node (node (node (lf 319495) (lf 139654083887216) (lf 319495) (lf 319495)) (node (lf 103916399583387) (lf 720657307998093332) (lf 103916399583387) (lf 103916399583387)) (lf 138553499295948) (lf 3514795)) (node (node (lf 3288473613) (lf 8412679181188222074958) (lf 3288473613) (lf 3288473613)) (node (lf 118211393151171) (lf 14765260832) (lf 118211393151171) (lf 118211393151171)) (lf 131407277777063) (lf 3244369)) (node (node (lf 2214813709) (lf 1022435872064864268) (lf 2214813709) (lf 2214813709)) (lf 1695823) (lf 7584194637) (lf 3473791)) (node (node (lf 837765199679471754) (lf 15235481688) (lf 837765199679471754) (lf 837765199679471754)) (lf 12544182333624451366932) (lf 2007251) (lf 138550143057966))) (node (node (node (lf 1384583) (lf 1117019159478976556) (lf 1384583) (lf 1384583)) (node (lf 12819325103) (lf 14765162516) (lf 12819325103) (lf 12819325103)) (lf 140202699579599) (lf 3162391)) (node (node (lf 1204243) (lf 1144031961552699476) (lf 1204243) (lf 1204243)) (node (lf 5973352521) (lf 107763951239216) (lf 5973352521) (lf 5973352521)) (lf 62129454227529) (lf 3408225)) (node (node (lf 123156108083344) (lf 15234924564) (lf 123156108083344) (lf 123156108083344)) (lf 8781587041621250719886) (lf 8523751535) (lf 16643981317)) (node (node (lf 105015240155303) (lf 84671790792716) (lf 105015240155303) (lf 105015240155303)) (lf 119311441649815) (lf 8523817079) (lf 123158993305676))) (node (node (node (lf 13624254603) (lf 9150503897146556252218) (lf 13624254603) (lf 13624254603)) (node (lf 12617908384) (lf 91269800181786) (lf 12617908384) (lf 12617908384)) (lf 123709890961569) (lf 3260711)) (node (node (lf 83572884127876) (lf 9150666042126304673878) (lf 83572884127876) (lf 83572884127876)) (node (lf 5167996939) (lf 14898937912) (lf 5167996939) (lf 5167996939)) (lf 136905372803273) (lf 3359083)) (node (node (lf 15503532199) (lf 15234973722) (lf 15503532199) (lf 15503532199)) (lf 101553310987325458780586000) (lf 17114718415) (lf 1144031961552699399)) (node (node (lf 16174686383) (lf 114358605185036) (lf 16174686383) (lf 16174686383)) (lf 66526426865737) (lf 136905574121688) (lf 14362001492)))) (node (node (node (node (lf 1597603) (lf 139653010145376) (lf 1597603) (lf 1597603)) (node (lf 171527639466008) (lf 108861181181966) (lf 171527639466008) (lf 171527639466008)) (lf 14832787611) (lf 14093884496544902529086)) (node (node (lf 113811198697611) (lf 9372080998813587701818) (lf 113811198697611) (lf 113811198697611)) (node (lf 8412634141899923931268) (lf 103364830920736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 134705812644037) (lf 3162439)) (node (node (lf 10805780631) (lf 9298276037806919712880) (lf 10805780631) (lf 10805780631)) (node (lf 114912724082829) (lf 122059079008326) (lf 114912724082829) (lf 114912724082829)) (lf 1941707) (lf 3187075)) (node (node (lf 11879653541) (lf 1022435875957178438) (lf 11879653541) (lf 11879653541)) (lf 8855446076609906966672) (lf 958563) (lf 16643981356))) (node (node (node (lf 1368199) (lf 95663149137964) (lf 1368199) (lf 1368199)) (node (lf 104466155389082) (lf 7231862348601457147924) (lf 104466155389082) (lf 104466155389082)) (lf 69825498701903) (lf 3227913)) (node (node (lf 5436219409) (lf 9150593980134220103758) (lf 5436219409) (lf 5436219409)) (node (lf 7896134315035445444742) (lf 103365099356196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1071984270166999206) (lf 3391829)) (node (node (lf 4093861901) (lf 15234859020) (lf 4093861901) (lf 4093861901)) (lf 52232104534087) (lf 7315693613) (lf 11677319175)) (node (node (lf 33538393350181) (lf 15235530846) (lf 33538393350181) (lf 33538393350181)) (lf 1761367) (lf 8389599349) (lf 12482936890))) (node (node (node (lf 1646737) (lf 837765193840148526) (lf 1646737) (lf 1646737)) (node (lf 17114325167) (lf 720658407509721110) (lf 17114325167) (lf 17114325167)) (lf 53332690018337) (lf 3293463)) (node (node (lf 10134659219) (lf 1117018059967332436) (lf 10134659219) (lf 10134659219)) (node (lf 14027399367) (lf 118759067680816) (lf 14027399367) (lf 14027399367)) (lf 66528037642281) (lf 3514795)) (node (node (lf 11476967587) (lf 1022439171270885398) (lf 11476967587) (lf 11476967587)) (lf 1712209) (lf 7449927759) (lf 16912539772)) (node (node (lf 96218744414351) (lf 87970325725196) (lf 96218744414351) (lf 96218744414351)) (lf 999917878962176198) (lf 8523800663) (lf 136353133035596))) (node (node (node (lf 11476885643) (lf 963872580610719802) (lf 11476885643) (lf 11476885643)) (node (lf 13356277955) (lf 103364428267546) (lf 13356277955) (lf 13356277955)) (lf 1013431976714764448) (lf 3457327)) (node (node (lf 10268893331) (lf 8855464099248444571744) (lf 10268893331) (lf 10268893331)) (node (lf 13893214411) (lf 990910677894496316) (lf 13893214411) (lf 13893214411)) (lf 8855486620552901755048) (lf 3285391)) (node (node (lf 15503581351) (lf 1022425977802244128) (lf 15503581351) (lf 15503581351)) (lf 114912858317001) (lf 62129454063665) (lf 1080989263955099748)) (node (node (lf 3959840803) (lf 122055186694156) (lf 3959840803) (lf 3959840803)) (lf 123709622509769) (lf 1007675) (lf 16107044948))))))
set_option maxRecDepth 524288 in
private def p21005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6437246978d2e1a72353c6970de91a9634b86ba8d331a5c35246838da61bca338c6d30d05191e36986708c631c8431846458e421a62317c71f0c5d190e38f86ce8b671c2c2d945198dfa146217ec6a705f901be323806e80a31914028463d8c86014231dc63d00a118ce31d8050801f18cc00746318c62003a5ccc55509122e62116c5ff045908ce2ff8232846317fc11846258bfa189224cc4870931126e243849a984300ec6104289891e0a225e1c03b17852fe62468bf898270e0c6094c118a9630425e9c04117a530be0658b5c973b122c5ce4b7780822dda5c8c56317212dbe0cc8b6e985b01cc5ae4181807e0602161c04105850b0602082c0857f010415f42c580820b120b7c02f02dd023e015808e82c712440b140f7805a03da052c03b014902a601d80a8898712342614105807a0412053c03b014d028601d80a0814700ec051408d80560232048c02b0121129624584a4894f122c25344c1891a130225fc48d097d12f624684bc853f00c414f429d80620a72151c03105450a8601882a0854b00c415244a9891612a21a3c03b068d1bde01f86f68c5f18bc0074bf3817e0b2c5f9407d814201ec03e852e98572b9456f85e515a530a6161848f050f0a1c2dd4c258b7603ac6124c27953e2bf42318b00984b14ac29480831729308e2ae84b0868f031c1a38c208be316d42f84c2180fa028a60fc7f30882204258ac5610bba1892565cacb1629307653c813713c529ee522813514f5306e1f085b70be90a2617082e705112fb62048bec983304d40a089d4982f04842fa4c15880e0f8a609c56d05fe0d62608c56d0706165a348c5fb0d212f1e2348725978e1c925adc5fb16b5303e2e2853b0c0b17ec3024c09891a302233dc7090cf5303609d89648c0f17ec3034c0b947a04ec4ef4c0989d22fe2603c9df027629d25d3c56d0712165a5bec5690b252d6e302872f96fa1cba359c7090d651a465ad8690961b17ec5d3860495972b2c2568b0c980b07dc601c25b04e930062e78bff805a00bc1074bfd870616425fdc56b0c512fe62b484be8dcf1c24373409b8066026a5fbc66902a12fd62ae84ae8c7f1c4431f805097e70dec5eecbdd00a12fc62e2853b090e083c1068165048212643028bef8dca1c6439441d783ae0602365c6cb0caf1c7c32b4bed8816019a386c7270e1a16ca329c7210ca52fae06c80fc8d031a243404be9872e019a5f3c03d007e0872387c7190e1e16ca366c7110d99192638f8648970b17841e48b85095d2f9609380cf00cd2f8e01e803f04312f86128827497bb2f7431f4bdf8d9a2f7638886b697b7031c0334bd983f607e40334bd7835209141174bd5821a046c1e54bd387520a1c15f4bd18ae218a2363c7190d8d2f3e06980668de31c24378472f8e5e1a4430fc5fd0c3e16a41164bcd96a21c8a5e5c58303ce078a5e4cb950a5d2f1e39386d68d631cc43584b8789122e1a5e2c5dd0aba18725e1c0c501452f0629485b908592efe0d78b92977b0aac2574bbb8a92184a5dcc38306ad2ede17f832c976b0ba403346418c820142344c7110d111a36369868c976712e42804bb18aae18725d7c56f0b2d1bee37d8518975b15ac313430b86120c2a304c5fb0c112eae1d580208c6b18d439246238bfa188a36ec05f00c6055a31bc6370db92e7e1f483ca8823150c5cf861c881b10340318410975310e4131862c861715b4297430786160c1c01046038bfa180c5d3cb89174b17f42ee855d0c3d12ce24484b2974712342b982bd09852e862a0860d8b8e18325cfcb890c112e760ce819909491bde2468491030118e631c86f70a31182e30585190e461cc437b4b9b860a0c040104b99898e12c25cbc6ef0e692e56247849100412e4e12a823e9723177c220861c971f1cac356c7090d592e362c18b8b8e4a1c9c381467d966e1c020e8c53903a2160c33e87310e012a862ab8a4b8bfa187a4f7caa1149605044f74b8996fa1cba377c7190ddd07460d381e903a11be637c8518970f0aac2594b858de21c243644b7b8c4a2dec0e8450d8a1a145c2c281cb06892e0e1d383c8970314d45bfc5fb0c0518762fe861c96fb1cc4391467f8e1219fa5bdc67f0e121cda320c6ff0c812de62dd80e7042d2dde13f82c096eb0ea42144b7381c616ea045c56f0122022c2a58077036214ba1e7c3cf0b752aa616682d7155112ee24684bb0a5d2dc60ae816f0baa08325b7c15d02dd0a16020828505fe0afa5b6c161036d2dae2b982ff0a5d2da60c9821e96cf04cc11c84250a5d2d96181852e96c70b7c1a483a096c30104171806696bf2aec2bf8ab096bb00ac045466d8e4219b234fc71f0d3d2d6e31c87230c151a562bc825f0c5114562a685d10c251426284860b0e4618e4348870b045a14542d945098a1214342d9822d0e1e1c6434a4b4388922d0a5accb3b0a2e0c625abc05b081d1abe35785190c6e1bf25aac3a707d20f225a9c57b06b92d46398869082eb05d410a439f969211921ccc39900be0e7a5a7c2f3062d2cd659a842e9677151459d4b4d87d21192251c48b09452d2e181842c96932cdc36a4b4784aa08ea5a2c3a908a22d0e184842696830ea42288b3f861210ba59ec7330d271c9c3494b3b8112071a59cc6490e3e1ad237cc7270df12cde398872e966b0eac1d6802089fb12342ba817f098513ee27d806509f9) (ReplayFast.packedGroup 6 0x358629681b3036a2cd26afc2ff070631d268fcd1f0e2535765f58d1a994b09346524d5b98c618722cdcbd90b33166c28d85989ab3152c1c885908dfb122437e4d57823e04126aac5db07e2354e5bf8c490bcd18b6229862c98a7156424484cd18a515de2bb862c9aa31b7c3914d4f8e561b3c2c04d4d87520f7a6a5c2bd07bd352626a85e696d712345b54d4784ba2f426a2c4e90be5350e0c082149a830c241a94d3f888e2f5a693cd270bcd313e2f38c4f095d34f636087049a7713942b485909a7317941da4c6f98de0a7413f83de9a6f112c3134d3584ba18a2699c2ab0e0d34c62ab853706de16022a8c551194134be26281e70b0534762ab85d709aa34745254bb787022eda691cd230e6d34b622383de907f14d43048b7f0492171c41f4d2b8dc61c0a66eccdd0e6934a626a84969a4f1b8c38a4d25848e1822691c6cf0b05348607c82169a3f2cdc30e4b499692187268ec67d0b01346e2e38b7e9a333464090810507a2345a600c4f91802019a68cc0e71a2f17bc2dd4d1585860afc1428cbe9a27039c2dd4d1180e203045ae4d0f8266095c0504d0d87660cd606c80f2865f0cd428f832e9a17048c07b4d09804602e4319458b8036005c09945878b16161c2974d078a8e1402682c4750b2d340e34c866086b70ecc13d829486ab0d541ad46718ae218b20f7c63d0ce207ba680c463165933fe3d3843b0f5533f619283a299f703341d0400b81f6002c0b942c585c60b1267cc51b0a4a0cca67bc6970ca92cce2bf8b3299eb019402e83a099e7131c14b4cf181ee105c677c5cf16e52e3629a8b8c99db15d40bf84be99d70c7c193852e99d30f1407e4bb5976a1ada673c0e101ed0f761a483dd057d3396039808c8d071a0c3254ce380e20304051461f966e2d4430f4ce1967a08b25c6cb8d16fd337e1838cbe976b196c07e403180622ed266ec6c10bd1336e2838a4a8b6716cc3894cd997de125a66bc5a904592a4605880af15213356036809a941302f40598a088d07196c07d44e3816618f434184e299a717745d28b970dd51c7e16e871e99a30a841984ccf8d821cd2666c5430c11332e093840f00be055a664cb890c11331e1d383b8998b03240484cc38ae605f42614cc18ca6196265fc5730a5d32f60608090997705fc10a4cb98b7e181a11ec255047932de1248cb58b8e3102659c53d093508760bf821c996315043044caf81ca0412656c05b01ed1c262b28708995715cc15e84bc995309541258272994f171c3034ca58ba6184a651c0cf02ad32862e9824f0c25327e1238c0e993b17542dd4c9b83ce052c13748478a82211a64cc53b0a86214a24dc2930935325e5bf8b890c411afe35f8732992b0e0417f8c758ae631d2649c54f192317542514c8980e20082437c56510dd095e12b8c88991f0fac1e54c8d87d60ed2645c5cf0be9211e2a188468e4f159c3934c89835e31c2643c5b30e452e7e1d38b9e990b01740308156979304c409782391791320e02d83a298af0e9c62b4c818ca618ea63fc1a9045d31f61d383b486f32f741bc4c7b8a7617145bf4c7980ea2d725ebc30317ad31de1c08431090131d615e835298e71b542334c71849608ea637c283053931b62b886268d431a8435b46d58dae1b5431a8b3718d72dfc283861c98d3131415384bc98cf1314632c3e70bcd318e5c4860498c31b0c3964c5f84fe0afa5f5cbeb0e59184621a861098bb15c417082ef0979316e26184bd033a141215ac3a9056a0ffc1ef4c598b8e30ca62bc3eb0791315603e835698a71bf4628c5e7189f1b7c3894c4d85de2c6a386c70d0e6530ee2a68c3a989701e40504bbd8b962ef417785f4989318d438a460b85e6182a623c5c1099217a2054c0790151311655d8ab30bca2a6a621c4c916e314f45b847218e422cca620c5430c0930fe2e7820c987b03f432b86329877174425146118aa2184261cc079014507d61c082ff06a507ce0fa81f300cd30de12f85790c5930d61da86c30dd130ce2a08b7e984706ac6114c3187d62cb2611c2470c0a2f341174bf587e22cb25f9c0d102ad2fc61e9841497d718dc2324bd78862109a227c577089e189a305c5fb0356091c3054bbd8b9617ca5c2c1a309fd2dee2e183f50bcd2dc61498496962b0fc42f34af78aee189a398c0c5014d1c9e0d386d286ab14941aa472195ee1794596471f84fe0b0a38cc4c90bcd1c5e1f585e68e2300e45f9470b8bf62fc2286c5670a191c262fe8b7a882317ec20845098bf6142203ec03b00f91c1e2448b8483a307a40e8408b8056022a37fc02f16e11bf62f08bbc8df7122461146f58bfa2c52379c03517d51bae2448bf483af00fc0eb46e58bfe2f5a117c5ff045d125e2438496895f12242574169804e05a20b3c02702cd0a5e0148296852b00a414a40fd806a03f207dc03501f503ce01280f2813300cc04c409d806602720b9c03702e50abe01c82ae856300e415842ad80720ab2159c039056518862fe86208963122425846798e4e19e235fc7270d7d1b8e39386e28b671cc42d946df8e621baa362c7310d8919de37f86768cdf1bfc337464d8dfe193235cc6ff0d711a8e37f86a2801f1c44007469b8e221a6a33ac7110ce9196e388865a8d431c44350406f8dbe01ba361c6df0d85198e36f86628da71c2437d46cf8e121c1a360c7190e2d1aee38c86c08d3b)) (q (ReplayFast.packedGroup 6 0x2a72388c3390e2139262668582923f0e041ac490f923e243c26489149233135448c4e478d9e1612722c0cb0121390e28d8e418a4a0cb2140c281054538fe2ad85829c7b368c6174e3b8bb60fac2f54e3980820aec0104e37819a30b262ac5270a5614b462a4e3582420412719c4cd121902060408073066512a62548503094538c6209812104352e765ce81809c5f060410d4c538b86314a11fcd61047d304e2a5856d05fe304c1a98d11008e0cc2697c073011d05e62ba81e31a5e12fa0b1c1ad02f2058a716c1e70b3138ae29d85c5093138a61d5830d084d389e2b6844906b1337626a8cdd0d11348e2ab85330d1213546914bcb8aea33b40bf84c5179534fe27e8ced05c60afa66fc3a91a7d318e6318a4a97d30e545f448db89aa236a600c4f7180106d62468cde836706d40d94d8d80723632712c05b19cd382e16b8e0a98fb171c63e4dd98bae37620e8c55b03a11bfe0cc86fe80db02cc0364d9d85aa367264ec48b193933a60878ce89bbb0c346ee435b859a0d6a686c10f1a1931de2248c76988f176462342b588920ad2711c2e7082536b608e8dac9b4b0b9c6d24d298a6634a237ec55f0df934ee2a38d3a9933067c0b74a9181662a42504c0bf1411211e29a88468df714d464c46f38bba1bea375c1090de5075e2ee86ea8183066c0eb40a181820282710c12319cd010e0198042808f0b7402340a58182029262fc2e717652dde16e8c5e96df0b745bb402f805e2dba70fcdb9097938762778e1b8b9a17ca70cc3250b2d385e17784169c2b0b5c05f86329c27033404840a180e2338c2bd80a09c2330e42bd8c4a9c1f32440b7409d867a0272706c51f06b1382e22e833d06ed38260658c2c9c0f03146254e0596720dda701c0cd064a3392700c281053937fe040807f0a5d37360668dcc9bfb15b417f8dfb8a9614ba6fccb35025e00826fbc54b05fe304c03ec1d5018a01f26fac2f306252e2e5c585849be70b7c1604d69815e35a2341ccd501ba1a0a6f8c4890aaa18e26f7c25b042d37b61258c3e9bc3047c6f08105075a109a6f5c25d0c5537a612e8bfa9bcf095410b4de5891e122c03182a09bc7030c61c4de1823e3644657842c9bbf0ea422984269bbb006400e83ab026610b26edc0c91859314e2f083eb18a537662df8d5a9baf15a425e4dd5855613243834daf85a209ec19c8dae850b0d5438f8db9050a15cc1ac44a58a8e12926e9cdb701f5374607485ba9b3f00a4168864080db01b46cf4dcf85661a640284dcd864602326e5c4771b93049c20b4dc78c82197407d4dc585d20a826e1c2e3058537060648329011936fe17784129b7b03240464dbb81922d726dcc27f05ba0a726dbc68d0cbd36d628f835c80d301a4056809a9b67344c0824db185c20afa6d7c3c7055936b606f81049b5703846c74cef99de03da5b9cb7301ed36a6165833906ed369e02d805f082d3696194829c9b4701d403b852e9b430f540ee4d9f8676026a6cec27b095a0aba0eec121195d07560ea81dd0a5d366e23781569b3304841ea81049b2f00dc6cac63d1b271a3410f4d9187b2039c0824d8f824a03da5abc05f16ad3636351864100020ab2507c0bb141d24be4978145027224924b0c3c512c1362e37186ec937b26d422f89bc9b1301e45ca4d8792de118c4b64941815e25026c2c69f055d236e26688da9b07042406c80fa92d3030403880a0925f25a409b892e9b03005407b4d7f824a105a6bec2e7054135ee1068d79842e35de08e80df01ed252e4a58143027225124a5c94b026a25a26bac0b5017a24d26b9c329054528a6514892f0282252a514c143145135c600880530119029603880a49453051449149b385c228a24d4c9a91306261c22e8980935326cc4d4845f135926ce2318461136535be4a78463129935b632e80fc9a3b260409a896c91c714cc68e48df91be131c471490181fa1b2c1fd44b9878212e247fc8ff11fa135448048ff8992133447f4d6b8b72123424783e307c20d241604cfd938226dc2f289949853266c1d989b69767122c24782a09453123424783d30585287619082e5053d1e060168780942f122c246805900ae13fa49cc93902822542508c0cd19f9283e31f8d6892bf11043f442f5934626cc1e2895e851b14f414682f506311e06070807317291da6245848d0d43018c03084fe8d13155c2eb8a4a850f0b8c1434043806a010c50244b985ae117419c82ad0d420dda109c63d0d1a2da2103c51b0a420792021c039143e010c50b85cf0baa0f74511821305c60b7451482071439084e2ea85cf006e284401c8a1f008e28741438a29040f17941098769141e0ecc1038a0287bb04841eb83db85c2104a143c19d1765084e2f284950f01011e13f82a0808700dc5088039143e010c09083d705c2104c01e85f3097230a2021c0371422084c021404586120d62021c043141a047c01c8a1f12862de40228104808700e450f8943008601161ed85ba8087288c1ee8037142200e450f8043008a011c14384b91452285c2f282250d1235a63338150850f00dc5088039143e250c143821316f20412143c063050e0b0a1eec039143e250c231845f1442289c16f828707b912a625481a1094534a62e08d2896930fd42eb8b4908cd359e0618c4a9acb16342c4852e97571e9c21f87ac836714b40d98bab084d358e18184310855) (q (ReplayFast.packedGroup 6 0x15b41ab4ef386ce1612778c36f0a6e1612777c5570b0139362b18e4c9ddb1b542324c9d8e2a1c4c31a8b371939240608789009dd3121c29e8ee89dd70c24224842e9dd317fc2b281ab0da535262e08d489dcf158c21f8b489c83152c1c882ef05ce39046ac44998b8214f424c4edf87223b7a5a7c0890a8a2d3a640cc8101e53b9626686fc9dc70af41f24bfd8ada152c5fe4ee18ac611043124edf8a961b9276ec13f13bd38562c185811c2a179a76dc3910b313b662ab85630fdd3b5e3d38cab0f613b561538342992b113464a4b9b8f7a32ac3e342998a9e2e6c14c80209da713340eb429985320cb26dec5c31b7907160d381e903893b4621b8426841303b41044ecf971231ea348c691045909362e1829304993b3671c84c29cab170c72a4ecb80b607f2643c487190e31ea764cc3317122e42763c3a9085e3b1c5ba4179835a05e2763c303086d34a62288d5e994b114c33842f783560bda126c4d51a4e34a211dc24d047614846524ec58bfe06a4726c2f31c99310e2e18c42895f13342574ec18bae2ec26bdc5d3049e35ea743c12302ad304e1c18c12992335dc2d9c25d042d124e2e183a70b65098e64884931d0e098a752cb3d0d113a6624684fb13813a1e2e9824f041a082c741cd771c5b00bc10c4ddf84ba3aaa6dec3a71d3136760398dbc996b1b0435d85c3077a3a1c2f34c91902a098c5d7c24f0a292c2e12a888691230224149853f0dce1ab433d8b7106360714262835f1c5922362b483c88a93152465046e583ee2eba339cde9103d18c609a8a54879737fc099433f89aa121c2eb85fd0b861cdc39a86e70d823a0c38742fd8206008217bc56705e618e214bc2450dca32d2131c81d052e095414b825104c6170c40f825b0f5a1f0c2b281ab048e1cbc761400f801e0bf214bc887052d0abe2a185651bb10a5e19f8ddf052e18c41f583a70bae170c39587290e461bc435d86c70d822cdc1da83b91c761c5c5c8828b05aa044c2628197043e1a1434f86571b060f3413d8d9d055e39e473388911922223214bc673067e377c2e18ec307d60e9c2eb85fb0b861cac39487230de21aec36386c1166e38ec38b8b91032e39d41da83b905aa044c10f86850d0e1a7c32b86451b060f2c1e6861b007209ec6ce82af1cce122472c8297045608040ff85410c5e0bdc36948ed8a8e128a339c5e3067e0fac4768b0a8c6332dc420433f91da201a17cc55d0912094c378822b040207fc36982fb05f20cfc3188bcd03ae19cc0c5817299b71ca435d83b8993b336c5bf4b0b881a2c2a476c8871bbe0ea43e185d7193a085440a817118f61cac39186f1166e399c40b8cbb11d9399e26486f298cf32ac6338d4a9bbf098c40f4cd18912399a5e6c55d096523b63d6887984a63ad2131c87904c6221e12586ff842e08546bb86fe90f3097440e8ebd0b862f344768887074e176c5fd88791d8a19c4752872891db170c6f482470c0e085c6bb8bd1042a05c439486c10e561bc475e869502da23b447f871691fb135447e416d8baa05b410742138326084a5e6cebd0752114c5e6862d193a19c45fd82170a36149410a81031bbe3b0421b801d0266005c039818100ca33d46684ec596fe3b0c29a88909d87091c30343c98bb60fac1d386c70d820f2463487169d671bec5bf4bcd88a630da24dc53d093523be0478d2f00ee10b2372cbcd0dc921e643c889091db22d44778eb311d93b061d48453085d3afe21b8b449d7b11542bb449b8526170c34e86bb09362dc40b285e5041203b41de4e1f8ad2387a0b6c16d02d6060270fc4e51c3e128a335c20103fe18bc33581669d77295c59583b316253ae6544813514ad3ade2b683830b293ad62b28a4a92bf257c4034c638aae14d46314eb38bb2157c26484b09d63155c6ec4eaf96022be41d98a489d5b0b9c20b4c538202385a447cdff1ba121e6443887918a6223a755c4530c552bde22a8af69d532adc52b814113f93a9e11b852e9d4b10e436383eb1d4734841e54ea187060bfc1984e9f85ca0a9242ac1711cf1214e42984c910a9397670b82ef1cb93a762b884bc8b67176c2d98716986b0b9c15246af8d5e37d238dc3f50b86398c26a8c350dce169c38d85e6986b170c1498c351cc539561d38e54991f0e9c6474e9b88620c0c1994d3996e20a4c69c4e9987d61c5c74bce8707693a566d1808e9923151c6484e938a5216ea748c573097939662e385fb074e3962747c4c50bf105ee184842a82f305ec0bc4e8d8b6e17da745c2d90c7d3a261498df49d0f131414584a29d0b044c1dc460b8a82159c3054e838bce0ebc6944e81826a0ee273fc03f0082130a73ec1730cee1972724c5551c9139ee0ae81809cf3155426685d9096139de2a784a29ceb009401483ba9ce713342ec85e883a305c40e84e5989123962738c309089210aa737c3631be937466e881329cdb173c1054e6b8a7e125a37fc6ff041139a61d485ba9ccf157c31c47178b861c5a71dc5c31c7539961d38c8c9cc70a4c6944e6182fe086272fc57b06a51c5e2ed87169cbb01842824e5b86c61602695c55909aa14cc14983631a5234ac2c04e598bc21c3a72bc171042939561f583b89ca70b9c14e491f85fe247a00ec019003a04ca647c5db191d2d962a58b64838b02242a281c49ca30bcc18c4e4f948e27ac0a08a9c9c9b15143694e4b828e) (ReplayFast.packedGroup 6 0x16dc788881b001a14ec4008c7b0e561b3c77e84c7105a15c41b385590b0a097c3da81e90f3d097e12f8c370c5a10e440786b186ce346c3928b4c837706ec357c5d30b9e20e20ddc5cf03762002354cb8f1cdd06ee3478577001a17542e781bb18f61cac35686e708b614ec57b83990fbe0a4c1b78b711bea2c3c26284c7008e3a7446341bb8d1e003429d85770b9e06ec4568af7052622fc737855906c60bcc35586a90d3a1ac45b884c5098e240c6368e9d08723b520ddc577089e1a3c00685cf0b7a112c69b8c6d0aa61a9c3ef853b0bf6121c14983631cde1abc35586ad0d3a1cac2e48b710c0a131c0dd88568d4f173c3f8468f8b9e20ca343cc7b001904c6098817d1bf115de2e7883a89c3131c77d44b38e5631ea006c5cf0baa003441242d98e561bc42ec8e57096100362ea87fb001a15da045c19707ea119416c8560801b022c2b284b304c60fd447385d7001a12ac2de868718e6187436a87350e661194360863516f617ac68d819705b2045c29a84e1043e1a9c34746878116239c2598263001a175421c843f087a1ebc38a863518b2346c29a86868f5f12cc131808b087a10fc21c85d7001a17543f5877b101112ce2bb84b30e462cdc04585d70baa1594525825316161f123bdc5bd0b6e319a2bbc5d50aee1eba259c8e718b217542598cb7108912ce2ea88e7001a022c2db8bd719be11244508b0b0b7a21ec444877b0ad212ca450cec311cd225e1308cba8ef72e4422083c90e6915de006825984b632ea045c08b001a31b404585770ef60964473800d011617543e284390ae2114c40483c90e523b0a44ac5351a351df6181842e8ef7022c636800c8d0f20243f587d91abe208a12cc00d011615c45d483f511ce003404585710baa16f412c8bfb1d661ca43968687079218dc23283671d7a18b445b43dd843a0f7427e472f8aca06ac12982470e5e3b0a37dc3890b311b5e01c8037179912ce5bf8535112d05a60128029077900360068255110e0036259800d11ce175436b890d112a175c2b2825302d2292a36bc6d70baa1f1236bc5d50dae12cc41446d7801a239c1298169174912ce6f584b30aef112c131456188ce119408b80bd1b2912ce45086d707ea239c00685d511e217642b086fb04ba08546f481711d861cac39686f10c6e12cc234846708720ce42bb88c28df700342ea86d7114223c42b085d903560fd447385bd04ba08546f481710efa1dec37d8d1b0e561ca433f86f10d8212cc25885eb059e134c08b821f0d16190405780bb03a523c66f4890691430fd447385d50b7a21b441046d787ea239c2ea85bd104221b43e286878baa09645fd88228cdb312462c42658ad634da045c5d510510036045825b001908162188b4a82d31ccc31a8ec2801b1b5c045800d04c605a412b88e70bf617542de821502e235443e288231dbe1f642a08c5905e61e6439181a919a105a62ea87eb001a098c224808b001a098c12b830911ce17542de85b7085e085410b817101ca3544099882300f2389a006c00d011717543d7400d84ca175436b88290b7a239c1fa886d0baa208c2de88e707ea096c10a81711182131412b855d0bb217542b781f7001a31cc77388a108723164395872d0de218dc2598469054e0d7c2ca851f06a61faa006c1f70b7a239c1fa88c109a613442ae85d90b6a052c1378241040a329c39587290e461bc43608b37096617ac5e28117087e10f410f86850d0e1a2c34f866d1b1a0ab405580b501760034045816913c122862b783f5118213142ae85d918e63b9c21c87c5048e329c395872d0de218dc2598469054e0d7c2ca851f0a960d4c45048c18bb23144379486b8ade07dc2ca46d78baa2082132c3f511ce17542de86d710d630dc21c82651bd2085c48380f90a6a2dfc394872d0d8e18dc647846511e20d9c22b88c090db176429a84cd1aa51b5e47385d50b7a09746f4821502e2354443685d51bd216f4473825d042a05c46a8877b0efa17641fa8c3708723a8c36b871508ce11945bd85eb022e02f426884d31b293a8e2de86351d65354629a8e791aa22dfa473c5d30baa209a470c6c71d45237e3db81e90f41218e2ac855b10c5084e05f821291bb237447384c911c1236e46d88de92231334263891089df13bc2cc41bd837a0c62793cec106de0e7a639c5c707ea175c6394f2586a63c8e17082c29e43112c6f54f1f889a36b278ec43d1e37177c5d84f198c6a31ea33ac5d70c39002e32d867500153c5e56f8a4307662b5a78acaa715660ecc51e40db822a036c640484f99be213a789cbef18f53b862a58f129d33122c74c4ec38b8e3b0a725c1411c95389e1c48e269c1702cc705409d81660272659c5df1dc117262e48cb2979b17745e64ea18a963a825b8c5c916e1365e0138d9684e307dc138430187220ccc1978cf9060237146ac4f138722165a788c44b17ad3bfe0318efe9e1f02244fc4f0d891a15a4785ce3d0b2918562e9824f0c293c2601c803507993be677c8c7a9e0f135477e4f05906a09344134df5852637d2781c05b07353be62648ef89e03111c1d48309168a352c23a8c748d5f0bcc3574df586c237d269ec53309aa352469e8efc9dff016c1ce4efd8ab20d9c2c04efb8aaa160277ccc4916f517462a685d107ea170c35d86c11d2d30ee14584c518753bde41784cd10693a5e74b8b7a9deb)))) (q (q (ReplayFast.packedGroup 6 0x2c2c3e6428d87d60e9c6ea42879d9e2f12138c5691ab108b63de82570f4d022e098808b045a2c2c3e3422d8102003429d85d70b7a08b41288c9684670adc1a9422d978a06fc39a42298ac61e9a045c25916160204006853b0262022c34382630bae16f463d8c970e521c8c128873f166e18742b1856510c23c0442e42138b6e34b20dfc6ef0102003472b8e6682630204045868704c6175c00685d3037e04c43db825b04b2085441781710992157425886ed0dde1b8c39a8c431d821f8476f8834826306fc098808101161a1c13185d7001a14ec6078dd90e561ca4391855d0aae158c3738b370c4209443608081001a17542e785bd042a085c39f8d7704261cf412c882b0fda07dc37d42138a7613141438e2b0bd2179c24b818f07ee0fe414783b3043e1a1434f82ad149d06fe00680810262175c12985650c4a1ccc31a8c0f03561a4c11685b1045e04ac39a86bb0e6e1b9c045868704c6174c2de85b70eb61d7410287e11cc60a4c5b888350776136c14641bb8612389a098c5d3001a020434382470426175c2de875b0eba06ec09888348377091c2e98081001a1a1c0458263042609042eb85bd03761edc2b281ab0c4a1cdc39a87330d7608a42d881bf0fc2152c1c884310606337c1968811051632320dfc0810bae159431287370dce1a1c00685d3188617245b887a1105e06fc26285690cde12fa114c693035602042eb85fd001a121c2e985bd0b6e1c3c1d38233102204ac66f8447085e1f841788ee884270904128825304521edc19f8271106904c60988d2319ba238c1fb83f904251cfe04083eb074e238219fc33f1d811a1e34387928d532c2c3df4687810219ac006853b0bae16f41248d5b0aca0204335800d0a762c2c2eb85bd0d0e217c1248d5b0aba09643e34687810219ac006853b0bae16f41228c0f1ab61c8c2ae8b370c42094410a87a902fe1ff2335c5d3100504c62eb8ec1199e3522045c0810bae174c098866b0c3a1a1c28387cd01161efa335c00d0ba61cd439987390c6a18dc35487090cd51a1e09880810bae174c5e2861d0a0e159434386af0117022c68d473d9dae1eaa357c7cd04ae1eda354cc7b10051a1e3fe88970f5104c604085d702621cd439987390c6a18dc0068c9f0cd71b04040800d0ba616f4401875b0eba0fd45bd85eb09b2158626d8560826302042eb85d3178a18742b28131105e09643db41318102175c30e85071a4a022e04085d70c3a15942de87290e5a1b0431b813104b21cf43d4873f011504c639686370e521b045e285d70ffa1d343a8808b87ea2dec04585ea81030034357868718f61c8c59b8b510f5e091c33580810d0e173c22d81310baa174c21c843f087a1fc440786a9168919ae5e288450cd5215e5c486228e1314ec68d46f587d2331a343c5cf0d0d1a9e65b88570e5502062e780810d0f1c2441d45778b9e17542a585b51bfa0e0c17f85770ada08543438047050e3c2c7504687842a05841ab807b110e06da2bbc56d03ee096c2ca8215050e077c1ab44b384a6188a040c5cf0d0e12cc40d813101021a9c76f83910a9617542da856d1bfa30440fd8c55008e38f475040818aee32cc09883910a9617542e785b70b6a3b7c1818bd719be10c4102832d0872219c04086f511e62c2c2b488a716c915de12881310a9610c41c885b7040a0c0c199832d0baa15dc45d8e090b3122ee00e8dc4914f149c0db8591003e37122bbc54b08620e44102808106060ccc6388c2f0a4e3b82259c577001a1abc45384b2915b10bc237842c914f22b445d8131001a1abc29d86ad05261b9c2e488a70b7a215a45dc5cf0f3d06f635682f3037a3932453c517037922460658ce490af092444846878e6618d434386ae8ee70af47718c751986040c183466b8c4618842898cd6851b1b9c2e486ad112204b409d828d0cd51c266f481308d53304c21b468f874e0fa41da466f82e21c220e6c66f0d1506ee12d86fe8263173c40085cf0d521fc442b84390b6e04c45eb85cf103606ec3478557001a1abc42b843902620c0c63d872b0d9e1bc429d85cf0b7a10f440787c5105a131c2ee860317322e342c081d7039a0d7c1538e5f0f6904c635488570376173c2e9813108b610f43b988f71d7e23323b9c1310b9e174c22d88570d5210e43b988a707320dbc21b8b228ee7174c2db87729117131c41641318d52215c21c85cf0ba616dc09888bf0ee70c2476841318d52173c09887f0857307b41b88584826300343578c7b0e561b9c0988f010d1e173c41684c716e222b2098c5cf10661aa43578857087206ec00685cf0b6e22b462c872b0dce2dc426284c7118622ec47983090ae612fc25e842f057204c4676886682631dcc3ba872f0262222a461c6af18b21c8c59b81bb0aae173c2ef8a4b1186094c39248c38b9e00343578c590e561b9c5b884c7098a20b467687b48d5306ec42b843f0d5e10e42e788330b6e00342e786a9115a2f5c40d48ad8b9e1f7a450cd2f008e21ee04489f490af1abc0068c7b03761a3c2ab8723166e188c5e287af108b173c129882d04b21ed2354c53305261aa462c47c58ae60c242ea85cf0b6e114415e8c751a960bac62d47af8b9e1c9658587ca8dab15cc2ea85cf0b6e11346a582bd07fe316a2bbc5cf1001097e2ab8622837706ec2bb85cf15ee1fc20ddc6af037615dc2e788330b9e) (ReplayFast.packedGroup 6 0x20da037c06f0116020400684d5106d01fe2ed8c5680df17540238303098a152c09684c517f20c0c2a584bb02c203bc045835f072201bc40281a50606003429d808b010216dc13183bb1a361cb431b8465087210bc03f87630b6e0c0c217812b001a14ec68d872316a20aec020808b1bf238e407287cf048e0254117406f87220d7c181800d01de14ec04580810b6e01bc2178439029e098c1dd8d5c829f236446b83f117d631ea037c4c517f20c0c2a584bb07060e3c15f839106be03bc045801d035e2014006853b0116020413183bb1a361cb431b846519fe01bc409412d9e1a0cc2077c5d3011620f204ac251042d021e179800d05260c3c29d808118f634ac3a8872b0e521b9c35686bb16e2310c18c8e89098a0254006808116e20a4c18785d50b7a16dc04380ef1622179457440ef87ce11dc1de8141154d025604585d50b6e011c14082a3054a0a2410988f91bae23d2043c3371626011c14082a5163a10b402f833b18722892037c06f0102022c0068b0b074e176c1f58c7b0e561ca437386bb0d8e1b0472a87171c76352408980ef098a227437685690d0a12f432b82a701f60f32037c081001a0a5c38b84db09b238ec0d5853b0bf60e9c2ed83eb011616f463d8c87048e1cac394872d040207fc37386bb0d8e198c1da8e551cea3c2414781130dda1a1434586430c5e19040968095010e308c037814904a20bec0a7844511c10a5e0068f190e29095e0458d470fc506fe21c8c6c837b13542ad81e9171904c626481d681170034178853b01160a5c09884ab04ae17f404084870baa174c2db8b0b04b2110c129849b0f760a4c62c872b0dce17245b884c50f1a06f45cd81bf0f81126e12b808b087202042ea85b717ae098c21f843d0f7a1f0460987c488870bc4045813104ae10e4040800d0baa174c2db84430f4a2f5c1318bab087a304c3e287aa888714ec25585fd090e0a4c62c872b0dce17245b884c50f1606f439e8ed7037d0bc614b81310ba62c2c12c82d98f9a094c3db429785b204c412b808b087202042eb800d0b7a0a5c178853b0aee110c1dd8d1b193a1cac39487230ef617ac37386bb166e1f4469c849b149616c4120824b0a261a443de44438a760efc2eb845b1e02110c3e886d10526316437186b90e561c8c37386ad166e2dc452584d90a220c6418980b906f515de00682f10102175c2b1869e85e30a5c16c81310102175c2fe800d090e174c3f0853d0aee158c1798a4b0e6e0bc436986af03521e822bbc08b0872173c2e985b70fe63c046558ee318a6352a14bc2d90262095c04584390102174c2db8bd704c610fc14b87f31a521f1214bc08b087216dc2e982d917ae3b1c095808104ae098c21f81310bae00342de853b1a363274391877b166e2d4452585130aca0a5c11642d984ae022c21c80810bae00342ea85d30b7a16dc16c88110aee1f545eb8263077610fc3f38c9d1a92304c40645778ba60b6440881310956095c04085d7001a316439587230dce2cdc5b88a4b098a158c2b282590e790b660988257011610e404085d7001a17542e985bd0b6e0fac21e844104c62f5c0df87e10fa231ec64e87230e2e352459b84c50fba292c1c485650b3207dc3d241bf887210f41318bd707d6175c14987271e0a307c2b4838906123bac1a988a10f4104c612b808b010200342e985b702620b6421c85d70aee13245d287370e6a1b9c3608c430e2e2dec0df87d48aef10e42bb882e85b304c412b80810ba6094416c881107d61cfa16cc5b7001a0204045843904ae04c430d8251042a05c416c857790160fac21e872704c62f5c3ed42d984ae022c21c8081001a16f42db84c90dde0b641dd83eb18b22f5c3ea41bf97ae098a098c257011610e404085d70b6e06fc09885770c4a1fb42b1843f1496098c3998bd70c6a31643ed4625811610e40408625001915de370813184ae022c21c8081001a174c2db82510aee20bc39f8215077605c45eb8e671b1604c22bbc08b0c3609440df8081001a1a1c045861b04ae10e4040800d090e16dc3f68b0b087e1f1c1318bd70fb631643958ec50f3506fe12b80810bae00342e98b45037e098c1dd86df04a21cfc63d8ef90e521b046a4882b0aee10da39fc081001a174c2de882f0e7e085236fc081168204ac0458439001a174c36f80810bae00342de853b18f6180c3918b3716a22c2c52587c70a260a5e123822e837f2d040958257001a16f40df874f0a76180c58587c7052e1e6a3a7c1bf0dc3022c21c8081001a174c36fc82f0c4b132431241bf811610e42db8bd704ae020400685d304a206fc4178131042a1b840b886df1ccd06fe1288be701160ad421c85b717ae095c040800d18f61cac39486e7037e1d3c3ed82170dc62dc4080882b098a0e242cd46258bae16f42db86248ea30fac393474d898a09c239fc1710ddd1c9e1498c5918c231f237dc4c9189d1bbe26488c08ddb14fc10f46e39cc61aa65f78c588d3f3b3c525425784ae1ea404085d70aca1a7c52582530d511a7e3358ecf0019095e2e9880304ae096c12c8081001a1ff43df84c90aba0b6464f468789920b6463d466f89aa396a312ccd3174a0a9c39a83df0d823192310c1c7016e070a29fc4db031e38aa25fcd930cbd0eee1fa8262867f14fc39342f1890e14f417987270f4104c63f08c43105d022e04581310ba6)) (q (ReplayFast.packedGroup 6 0xc57b85d30fe506f600185b702c23c44040806f04c600342e98af704110586040806f013e0fac00681bd04ae1c9c0b0824c84af06f4040806f013e0fac2ed8003001a174c2de8af704ad0936451814f049a098a12bc8c9115213246938c42849b0204037809f07d6176c001800d0ba616f41328257049a1c9c147425780060994040806f013e0fac2e985bd114622a443688a4837b351c001415b801a0204037809f07d6095c2de828904c61c9c0ad80030b6e3c440de4289887605a212bc0031bd216f4006808100de027c1f5815b066e000c2e985b70512098c1488d2b1e22095a148c3eb051e112c6364289801a0204037809f07d6176c2e98d3d1069095e2e98257115d05a61d385db07d614ec384872b0e521cb437386bb0d8e1b0431b828902d23c2438b85611c750a3e48a815b119d027e001825d00060204037809f04c60a36225862a813f027c040806f07ea000c00685d3051a0a3c408862d0ad615c441a882f0bb234f2147c5d3001a0204001806f013e0a3429d8709029e1cac3678de91e0e2034652882a851b3af41048ca50fcd0a2614884d9092d08263f9814f0fd906f612b87da830b37a441a406f800637a403787fe82c7132437e406f80de058c3358081001a135429d80030b7a35540de81850fed06f6335808100de003426a853b18f61cac3678efd0fc9061622b8c3680df01bc3fc41638b7a0034040866b0f5206f43c9416180063af404fc25d000501be0018de900061a543d48003089e1f94001800d0cd614ec58580810b6e1ffc3df806f1e221f4a037c48700de1c0404f415b8bb60aac2af86fa8007000c0b040ef8bb62c5204fc5590cdd022e17182c0810f121c19f406f8bfe0bda001c08b0ba620f40068c7b01de022c41b8081000616a42d38289030a003429d806f0b7a1cac3738497052238ac01387290d821c5c35d80ef011617542e780870aa61564146816304c60eec10485ed02b6090429f828f1062027c15e8cab09860674282837f05de2c8458d83751b9d0a3e2ac8513001a14ec04585bd10c6232c44b8cbb10fa094434841638ab2022c04f87f5192a20c204fc08b1025021e040872b0d9e01bc006853b010e3bf41318289030a1ca436087170116337c47a884f0116020400685bd037a058a043c0810006169c144806f0e521b0438b86bb0e561b3c37380ef011600342de828d010e1e1c3bb876702b61b541dd40878a76160c2c080bf1c56063424b8291004e021c31f86b706ee0fd404f85ec851b0fe474285ec82b7022c2ea85cf00721e1c3bb8767057a32ac2b98c4d18b5027e29d85830b0202fc715818d056e125a001c289030a003429d806f0b7a1cac3738497051e0a44715802701021ca436087170d9e1c8c04385fb0116121c2f385e916f60eec1fc83af0a7e321c0ad828d013e2e342c080bf00060a941bb82970d6e1ddc31f40038a76160429f8003056f367c34586ec852f0ddc14b86b7192a1e1c31f42a58bce0fe42fd87650b0202fc0138e150c7a18bc32382fb02ce06e431c429786ee1d9c5ee428d81de0a3204fc0ef0e561b9c006806f0b7a0a2404087290d82179c1dd83e7030a38ac0b28717051a156c077808b013e23d40b1c25910d1027e2ad85590aa6022c3fa808b0b6e1b5417f844d07021e243c2887106a60d641f08163056e027c17e428d811620da144c0ef01160a242aa8836851316f400680810e521b04037872b0dce14ec2ec84970bce0fe414886cf01de022c1448581106d0a2604085d900de1cac37884b10e521b042de800d0dce311c29f8e2b0116365c05f8b8d106d0616006853b00de16f439586e7092e0a4471587290d821b3c378808701de022c04088b304ae22c42ec85551732311c2f385830b0206141fc80bf1b2d053e2ec8ef881df03bc0a7806f0116003463d872b0dce2dc43f1415f82be06da0a7c08b0ba620f4040828d05160a041dd8263001a053c296854b00de022c2de85b70a76082468d87290e461cb43608b510c6e2dec2d48289048214b40d2835f08ca10e4217812b046e08c43e7428d80de00342de80ef0a76336468d4289865a01d4198414f829e16d46fe806f010200342de8b650aa615a414480ef04130eec131853b1a361cac39486e70d761b047158b7b02ca169c10483b8851301bc0458081001a174c2de85b719be2f5c140843905160a2429d8f13092d0a26469891d051a23ea140c54b0501053e2e9808b107a09042a5806f001a16f429d8c0f0e561b9c24b828b029e0a061c88213860610c4196414f801a01bc1208c0f0e521b042da808b0102098c5bd85d916ca15a441840758a4e152c03a8c2f1c31021e3548b7080df020400684d50116053c077806f1166132448b88e90a76131462c87510e5623e43568cab11a237d40438262829f01bc00680ef0a760204264808b0ba6053c45888e5042624141dd8d1b0e4e1cac47a86ad1bea3afc465421381de003404084c9011601bc0a788b111ca13142de821311960e242cc885903ee1a9c0d38870842703bc00680810992022c037814f1162021c472414f829e0584077806f04ae0034262808b0102021c3a887f51956204a0b0c08b1009053e03785d50ad2131425e804717f200342e98437162612540178ac0825b368c5ae406f8102003404584c91062022c040800d09aa131403784bd0ad2) (q (ReplayFast.packedGroup 6 0x266c30d8141026e252432389668c37186c01985b50bee266c4dd863d0cde253c5d9806319ce04dc4b7466f9336179440d848b091e10c4151463d828200ca30dc033133626ec2e7861b028235ba30dc033133626ec2e78bb300c6339c09b8d8687270e4c289461192e204d44a8460592e204e44cb45d3807a1842284c2d706ee2f7c1fd44c7817a25020f0c48d092206040f0821686f326d44b089a48127037448040338066262c4cd866f13360de40498c5f0a4614a42dc848b08de011c1ef8353134e26bc4db89bf0672131a049c9431a22024a27cc5091381113630d881a86f31a1c4cd43238b5e1dba14fc48b091a163c5c240938a52147419986048067266c14f8033130a122c2478d72806700cc04985230a52122c24785b5124e008c0568c5f130a260c2e7863d155226041ab897f054637144bd85f706760c3c4c4811b0bca0de214fc5d31336122c247829f09f2317c2e7863d089a3714191869f133204fc49f469f8b6a09b42fa868b99fa20cc335c9c10a1226ba31ec48b008d11364cd84f90b9e25b4049896b067611345d944c787821174263444d92d614a44cd85cf0a460d5c62f896f0b72017c031844d1b360f7c4b983c1098d113622d81568647148c28e8590853f024c4cd85230a5212340648323053e2dbc38f8359089a37940ab429f8ba618f44cd848b091e26ec23783290dba0a7a31ec99b064619ac245848f0d16317c6b989710d3e0c3c31e469f8d4e26744cf869f1672382a353c9ab00da193c3528e0b13611a7e0598cd48d17122c2478d73137119ae19189af091a0cdc5b7833b0c0a0ca44d046438a46122c28e848d09f615842cb46058916123c15143238916123c17283228ba7024c4cd85230a521234335868b0ba601cc6e6835916de18142e980810b7212344cd85230a52024c0398dcd06b22dbc1f28643091a266c5b78c5f05e91a464dc89a1078e2572321c5230a52024c1ac87e68ba7266c2e984f989f22eca2e9c0931336148c294848d0b9e0d645b785d30c0b190c4d6833b1345174e4cd8c5f091a2dbc2dc83df0be20bd42e784c7135e26fc22e89b6898f266c2e78c5f116a174c26342f58c0a0bd2263c8bd098e092442446058c0a0f041e189588c0b267c1e3895a8be3047c65744c78a46122c28e848d116e22e445e853b0b8a181439586e7092e131426384c90b2217c4419468b8cd6024c4cd85230a5216e424689870d160d644c08b6f067a25fc62f898313520f7c1e084831169020601e80e501011a2e2e789848d0f0b945d9467781a219d609381568cd7266c335898a8cdf1b745d9466b9766017c0318d9b1375132e064815686f3122c24688c7118a131c26583788c8f03845d9806301ed190e19e8341133918f6247899b09160a8a31cc5b9007a01041f1462f80763222316c189044518961758d7e8c37122c24688fe8c23037c5ca42259b022d720b9c10d02e6089433b868a864b0c9470945ff81922d7400a8d0a805b00ec0164291891a123c14845ed87f60eec1fe41e5990a148c29586f70bda096c0f245ed82ae047c6f740818922123c0158080839b066c0ec86f682b7122c248815a82cf088c0e681668aef0434341451980e230ba0b9c18902e51406291851d0aee140428c85928a0307dc12d850104e9175626484c7106513de245848d0b6a13dc2f9402d805a1244247807901c200822e9c48b091e16d430882a28b7b16f44bf45cf8916123c50e45bd92f212b44c445af9382264425689a68b5b27044cd8495131d16962d2885b048e210a2d2c2430492227a296c52d0b3f050409b89448ac3068c126453f9852255a296cc0d128d14065f18217042a047c291848b0a3a12342cb859305da03440ce8c010a01144613385770429082e10585610a2216d41078d7904ce14b429f4577891a12440fc81f70301082e2b085b5041514b66bb852c8ac31444291848b0a3a1244282815b0b250c8e191829e8a7f148c28e859281831234248821701820862288c5b5106e14fc26285f30a2114fe29f852d091612442da815b1aee083a29fc5b50be63a62296c2170432096c28c41c1931e264c0e0893e8a33067437b45138916123402f805d09fd022e246848f01151446246851109aa131c48d45118916123471989128a1315fc4c941db83b6076410a45058916124464c44f98a52122c28e848f05ca0ccc15144f78bea0bbc5c244db81ca36220f2c0c303c9136617784fe8987369c25ec2eb074112ee176824c89630bac5ed44ab956e2cac2318b228937146c7064457927e255c0a0898a889f0eec2f544458a8216fc2668d4f1865110e27b84f900cd0fe628d8db4875f28841a08b16871f16fc436437f964a2c7c19d8a2686eb15b4020803b05fe2ee219fc5d90e310c6e2b18674862b00f402083e485fb000c73442fb901a10f440c42f796161f22178cdad187d0aee40684410fdd0ade1218c7e854b09140d48253052f1594104429185be0b0a04fc5e1013d0a3e749842e851316b42cf85a50b5e142212bc31b0a160c52126c48d09161402104cb5b0412168c6704209949616745ad41bf84ba35ea0dec5350c0905a62a182450c090586243853d05e614620adc1a102dd027e2af8b86810301cc010406f80062ffa006c20b0007056c040806f013e000c00685bd0b6e05847888263037a08240df81688413) (ReplayFast.packedGroup 6 0x218c43748d991b2206a474c1130222042452f48e7932616ea036ca1500da2b62056c8e711d202b2478c36f06ce1f42474c0b90166270a056c9d9015a282a473c0b5017a02bc4e248bd9b221b8a2bbc8bd0aed239652e8a69140a01b453348e3822e042c51648e19522282450948d9899a23f246bc19f041d05b610c802f09ce05b2469c0b114150b7602082dd0b9d0b3e01c82ce81af037406b48d185c20f5c0908414919f0f143b748cd8cae360a465c51d0a520cc206fc0df1a15232646488cb032a061c56348cb91922b0c0c58ad0919306240cb81931589231e0cb8e8a85670f146748d03056512fe08484bf1b05231621e8f26839f02243cf4005839e00121e3c137026a273a1a0c341078d22864508a8a91872c8c4fe8311162522fe1bf833d0672287a45eca030676293a45dc18f03262af22bbca45140628d42bb8a2e91731b7c4f1455f8abe34ca45bc2e507450c4e29b86cf0d5a0c4c61d8580916b000c24685ba841306a410442a58a860a92459c5271a6d22c608683348127037416b80930776002a1abc5290a460d5a1cec0d30b1e0bb41ce44a1894200ba457cd131aad22a6093840e89db170c27648a780c23b2a0dbc01b002a06da452c25d04e91afe78e86bf0de9035669780d4914704d452c48a19506118453a489f88c62a0a44eca3d146a04dc4e74895849e21b2443c03f033a173a43eca59026a2ae2438caf91d3e2bf2437cd01164921b62e586130a3a08341f18c8a90d3017c03281fc90cf29e4541857f1519218e230845f1641218642f87f5103e10ec409485f92be10fc21e87e68dd30194030840e835f0a4c37486c3035d217612987a890b715b402248599aee0854017820e845f06ac129822e889f170c22746158866185242bce470e6d213e0318c82909329a418889d08d97068410742a18aba1042141c4c502e21bca0bec4e511d902662ae855710dd013614182a08017043c1fe86cb076d001e1d4845102f900160c3800b0c9602640028007009921162738e1a808f011c050411b823636523b9c0ed041913b61fa8e9682d705ac5ce44b1833239ea0bbc17709da2fe20beccab174606740be82bd0ae639fc3b983df1dc6040c090830709620d72376c54104921bb459d45458a8a19ec356808916b1210e0f48e3e811f023c048801519591796011802913e627942f289f0804f008c0138029004a29044e48329147d1f1629a8cc91e391eee03981328dfb1bf45cb8b908e0f157415584410e0d08ee12a823a8f5f008c0148e5081af043407d8db716d101be03780d68ba701bc2e944b180de12c226dc06f09b508fe037823e8ee701bc3b9459b80de166a3d2c06f1d990a6603782988f3701bc5f441b380de06ca3c6c06f1ac106d603781b483e701bc0f9478b80de2f223c4c06f18491e1e0378bec8f0b01bc5f2477d80de2f62183c06f060d1dee0378b348eef01bc5b0402180de00823b3c857037915c62bc857103011d8e03782eb179d03ee08680fa8e03049c3804173831205ca3a7c11f02ad1d2e08f8d9a8e8b170c73245ab8b7e354207cc2c901f108460018210841b000c10642f98b560be239fcdff16cd0c062a583008e7b15b46fb470b80061c2a393c5fd1c991c7e2a38e1e878f042406c83c7055a35b20fac51b0a3e0d5a050c38103ea0d540508cf88e3322545c48f1c8e2b2ff41c182ff0ada123c24680331b860a2c1ab8d111d411c260928cf0841f000c107456f8ade0eec40d83e9101d15be3fc87f707e220021a3c4ed16f9028e1a380a701460e841cd807b0ade37ea380c6dd08291bee2f289f8855b1934351809b00120ab237bcd63197916860128023138d0f8e09283e2838714e40d381e903850ef6524814113d90ede08780fc835f0ef42d083b6834706bc0f1406780de019c0d185f28ddf1b2c37544eb89d61642376c67b0e561822371c0030b751b862b683890892350236fc13b14f11b562e586128da7091c14bc253052d1ac62ef86b08da3177c21e8d5a852f06ac14b4209848a0822358c43d0c391abe39b86cf1ddd1aa600185f28b07155c2c146a78aae14d46ad469f806a30f2348c43f0ac6356a343ca3913b604ec538466f8a6a1822336c46b0c4d18f629a863c8c8f022414989f48c7b10ec358462f85562e0a103c2070dc9180e16083e48b9f01bc03345198cda1c5a263c3bb10d912b629a8602892b2e2465344438e9611043a243e380062dca0e6c77d086d00ae0158491091e18ba040c5b901020f8a06bc5230a3a110c2c9408185be35aa024c5cf0a0a012405a85cf015e24840e6892b125200cc6ba829f127a12540408933095a122c24688208093173c0248519098d01260578049128502061a58646809318f4701803b010200ac0388b9501ae19bc024895c8cdf173c0388bc28c7b01c42e7863d1785191e246848f1be518f61a7861b8b6a16e414745f7870232f214fc2ed053d03e613d82ac809b39f407d404981f201240268033066e0d3c1a58691134203f413d865d0d460ab22e7c0bb13250a8e0c1819503220a8a167c2cf0c8100ce4cd8c5f1336122c2478dc500650a8e245849102de2632019c99b1376122c247861b006635cc49e4033933626ec30d85b50bee00cc2e7848b091e0a8c1948937126a24b42f284630862206a30dc61b0066266c0a0813712aa191c4ba461b8066))))) (q (q (q (ReplayFast.packedGroup 6 0xae1338216804f14d45c5866e800b093c2d48005004e19ac175802b0afa284427c848b091a16d412083e7138224fc03b85f30b3d01de0a0895680571aa46bf40278afa00143b482ef0a26285c2e780271b561b2a013c57d0b52001462f85b50a3a123445f8895086e15f40028c5f05de1da42898a170b9e009c11288cb168233d2013c5a9000a317c2be8a170b6a147424688bf112a144c17787690b9e19d403b8ec70b7203ac0ca88cb00560d5c013419585de285c508834f0f1101de2be85a9000a317c2da851d091a065445f400580ee001409387671c2d023645c8a42800b001404689590b5208d42bf8436846b001403b808d1c2e09d411a857d05de018428181211cba16a42a7841d07520c0c00383e5098612d4198849f111d009e02188d310420efc0c181a1033a009c436893506ca18cc4848577141e0f4c25e40058c1e02346d38091049e023430785a91b4e15f403b82ef1c2e0184281832b142235fc0908d1111a6041c76383d3025a242c25b80048c1f01dc04682ef1afe22722bfc60f1cd115de47186490cae239407e86eb01ba28d225ec461114622821d1c14113cd001648289090aee04d452e8a07000a29da0cac3d507a222540e6408d8ece01de2d480770afa0bac3548da70746130c6e58d7f14220c846558c9309aa253c55d40778d52065403b86451b4e024203bcda70c76339404683a900ee10ba0cac57f1aee245c43384bd120e044401286a902423ab446883d5061e0efc20b82c709b6241c49684611a222b6c5938b0f162e234c0ca803890cf15fc3548d771b4e19d4489457f8afe12f43548da7128a241c61689328aff15fc322c5a912461aa46d38675083a219a2bfc57f0c8a16a4194830f0d520efc25e84db125a241c085803508c2344456d8b27161e234c0ca82d5005200e43208b170cba0b843758d7f122d1916354863b9246369c33a88671b56244a158cef71071014637582ad0cb900e601c863b00a2191434c827b19e60ac2488c9111485253e500814114b5219e483813710cd16a64dd85a8927b0f4c4d345a98b5224f44a782ef1b91253e4a785a912aa25666d38c2c92ab24f42d48e17024a24524a7c5a9127a385c0928ea8897b032433a434f869e12f249ec9190b5215f45a284c290870ea45a547678bde39a22d4c93d0752345c48c44db9036098e13187f88997155c3b341df8a72210a03dc07b03bd0cd6084833486af0d5c49b43738246132a0ccc19906e500ee01d84da85f316a417c40db804a036a4a6c12519dd131e2e184c682cf063c0b344458aaa111249ec9bb168a24f24a4c23504e924f61f1857d127a101467d8ea8928b049411249418c12171c66d493d85d603441d044bd818e12f249bc5290a460d6249aca93141a02c4482493390ce04d448b492d964a2ccc57141df83be2db233ecb5d00ba05ba2c1caa10cfa160a28dc48f091a14a42918f2483c7146c29081e291fb24b447e8a3b027228ca47ec92d028623f2496ca47153a04d453e42ff8a6a3ac20fac2ff03ea0cb2495ce0911e524a612382430f4124960638c4a92432adc4fe8137151122fe17784a909f50ebe4848a9286ff22fc1d7837e923b02cc05f8a1487330e646f540b9816e02e456d43bd877a2a7a489c913120d246e0a28143139d244e4918141122d24460a089e2920b2a4c5068a61000a2a3a1ccc3991b4216ca47ccab1114b27dc0a08a5287330e64452847108d623e448183e291f32294235891a91c304d40a18a7e914b1ba434a8b570afa07f466588a48f1316d42dc8788913b22744708c0691ef04ec09e89ec91c3227409a814113ad15fe5378a630afe29a2469c8e111a521b656d8acd15de29a451080b1120911562b8809087330e6447b845508d6213c722827688ab0e64206845510da10da22acbc107c611542be8b57122623dc3eb891091ef11cc665484f91f223dc54e40678196019a1ccc399123a0494427840d082611cc2358c5d05de0b9c72280030406129c26a8ab5150e04dc4fd484f923a04942be8399109e24842358dbf1231248e4f18a010afe27da490c3990819105602c80550829247648e839908d6103248bc917148524761cc840d123711cc48a484f85d611c44278414922f296c2bf8a5287330e6448b812508d6103c5de8436922f245c1cc491996462b842bf8b30922f26ec1f14399873211ac23989171c8a23ea48bc39908e6229248aceb9156d0e6657b839892270bac1d143998732225421b439992261f5c2be83991221244e45482ef04d217cc31485b70a4a10b2488ca8114a204d4557490d9a3a2532485cab114a604d454148fb91f62ada484ca43026a29e2483cb5f1525241608680049207317c47f48f991f227ac09b8a7c91f304e447c48ff8a3a14a419648fd827a29ca3ebc8f10fae0d8c3f4457180be016c209437382ba15c21b2c36506e61fa247dcc19146604dc4e6459f91d2236429a8bc70c1114b629689270b3e248c09a892491f305144ea48f793ba04fc53948f5925e26121abc9b306ad23ce47a88f3147523d6727814502862732479ce4b13b92086471882091d3244448c890a904323a4515810d146d1f5e47887d689ab135441284cd1041222e1708bf089af135c26e84cf1211135626a888a91c302ec47048d391a62382471c11111c5234e05f88d290df00fc0cd85ce90c7) (ReplayFast.packedGroup 6 0x10dc06640db84b60aba066c08f124101de03b80db08a2033472280cb025a247c2bc88d703f9114648a80db00ee092c3dd80e50b65036e03b8075049e090421c80cd1c12391448a832501b6242c17f82fd1225036e48a832b0615033603b8d11049e0334192841d11a610dc19483af11b2064c03b8d1100860bf420680db09b5033648a8c2d1c6e369c4784075800624b463c805b16e624b463c805b117a16cc4968d110a4e033463c85211d2a11443408da7065238f4469824f048210e403a83af11b2010c0c982ff01b7242c2798631147a3c5444780db15651a0648a8451925a149c2908da30496000c6e8421f8a4e1484228415f82be083a0f8c19303e21a0410f492d925a24ce00184190b7524b6490824b0a4e14846ff813301c23aa2185c2fd0615248e019828b1a5e38dc47f4913881a244a48fc56b0a96033471e85969087210c22c42ff85fe206a09bc93f131604dc4bb42af906620d441b879d055e1eca185c30b08b1246e514892712fa051c4a348cb92722612451c0d116c50bfe40c881d05fe207a279c4f31509190e32188cb114628f248bc41d033d01de03b889c922718c4487c56f1565238e08f88e2920f16646838596911715bc44544b7896e2fca482c40d01a5217642e87be9163194c45848f3891a0c2465f48f18956136a3ebc7d7103123a6002839891cb033c743485191c221420e7c1cf0fbd238e082801b1a850d361a680cc8dab00940148a4c8b97172c36a806f0be923864708edd14e9238609c814513ad08d646c8e09046a2a6a46cca7b1535234670188be9197238409e8a74917f0ef445cc91b13be051c51e48a582822952451c1391469224e52b8a89027a2c1234fc10d0d3d1a1e44986868c63118c3188a84914315b424d8596865f0cbc7218d11123d227e19e8cd49127224c4e581371461224e0a0813513a5223e4478aad05a62a8a447c2d705a22a92317c92f12f9024e231809287fb0b5c1fe412d819604b22f0c5e10c5d222e5958b2d14aa27e420e887d82762a12436c1e9004d219e02f8b5c885b339421685710905218e209848290b316fc5c0430389120c0a428ca9f13da04dc53f484193fa2c140a38a56907f370c1aa482191d2243a3c4c5bf0bcd1de62e385bf1105058614981610d861d123b4c2ab00fd1d9e2eb8eb48a4b094c29243478b9e1df41a3468598c21d12144c24705111886399863519710f360b2862084f712fc10f83cd0d0a09ec6c2475f8e6618d441f474398c239523a0c859042d1cee0cc820e8b53094c2d4470d8166381466a46af960229941e18b068783177c607853b0e561ca46ad86f10d8213241e0813083af14d42df8557037a356c39587290de21b040eb422f84a63a9411741d7899a075c1e0c3c10bcd182e6bb820e85130a243054683824a222a1e3c3c71815184630889848c8b252c4be464394922a7c09a8a7e8c773074549460d848e14d430645258a4a32ca307c98712a6050449d437586ea35c22f4c87d151516a675a8525967a08ba0cfc19f1609147e28f85250b21167e0cb84be8b2b0244096c32b025915fe5368af515c2035c544416b956605ac542457780660a2c46544f191060fc443f404991e201220d9c1b309e113ce44f8a748367218c0d944f190c62aca26bc4f309e2173a213c2e51c010b2616a82c91631108e29085270b2906ce55c845d156105ae09b89f8825f15b40fb81fb18960112069c9bb01a6139c26b816b047a04bc0d9416b89ae034c26d84230aee0c24213816b1d19108e06984d708462c0a2bbc85f103d135e06984d709cf225426d44d781a60bc411e84d71a22213a26bc423153a2bfc08c8a7d143202bc0a886650c92335419b84588847108c12482471081108e428824311250bc621186e282d705ac00640cd819a384c63c8cea80a30f14028416b987e35dc00186ff05e2086412d849d09ce05aa1facb05156e05144fe43878b8e0fd20cfcab70286295a069c4ab04e6096c1c3827701a607f40cf800c84bf1abc12f442d819a33921c6c361106d06ce0d98b46870f2c2c2558387093e0e0c22c4387893e11641c68309070e10b46ee829d0b6e003426b820d11da3a0a1c6c49f071a11621fac5d707ea3bb21c6c38d19ca15b447980e104ee16341e544f98a5e368c0af44d78b1e09da261c5d71a3e17a2178c2f1097b38b473644b780c63c0a24fcab71656117c597445181c20f2a202c68314450f4e28f85250b2d0e8e2268e98874329644ff814115710e4e291851d0c861642051c0c701450d962b6835c869f0494756415b85de0bac2cc406f912a092c0ad82fd0b6a17cc28085230a52147420384050746082c1b2859717c6086403783d507260d3a0adc2fd0a5216e40ad8bc1084e36ac1ea848b1c5a083a0adc43705fa10142da840707a611442f98bb30a26056c1d0820f044a232a1e9c2fd0b6a3b1c6d5820f02b617ca1d1c45317590d963be81f70e861d7c39d82a50e810d863e482530f650d3e1d48ed0860717f42ee870d178906462a58eb680931f741b087ee807316bc3bc4005800a0bf4282848b091a15f413684f71d32135c18180330052122c246857d077e263c4ca898b1d3226bc0c88117009223641b78461007224f44df43038afa13dc17584170242030211ac3a31489065661081d481d722942308a59028227fa03bc41d1d51)) (q (ReplayFast.packedGroup 6 0x250c01d89628117020c01680490116321425d40cf805a0324192867501ed03064df898b08be26da041c2a10105029e0168436810700b40328083064a115a041c5230a3a165c033c049074626fc4d78461131501960338065019e1d2c060406580ca107406d406780ce020c091802d17e6029c0338083005a012408e86dd1afd047628e85230b26012434540a780ce020c0168049091a122c27d81230a4614745f985968107019413b4067841a0196016804900e900b60328067010600b41ca877d023a0302016c065010611b423a84310059020e0338065053e020c2918d5908f2391422b40678092019405380670a3a148c2c98395049a018423680818a5216e4673842e80cf11e413b8049091a122c27d83250406019a016c5230a5216e46bb8081085e0a440168ce706ba3bfa053c0650092148c28e8083072a164c365824c810711d4041406580ca029c2da85b908d60a3a053c0a700ca11dc22b40a780ca11ac02485b9091a123c05381251aee3444112893700be180c2b840a78916124405380730cfa083a053c06508d6186a041c04900660a2c29f80831d31022e024852309161474246859709f5020e024848b091a236c053406580ca020c28e85b5027a184a041c12d00ca120c17f84351c8a03da032c1db1aee07040ed808308de00cc14585290b7214742468491091e22b401d85f1126e3534160808b00ca383c10841db810603dc13582168383020c09ec26d01ed036e4c58999027225da053c0490916123446e40838906107406d813d01ee120c06085290a56174c04180c503b63c7c053413d85fe120a096cd77018203de024852309161474246859709f61a2a06dc431090610e40248523091614742468e450b2e112c27d820b0cd6122c246882b106a0a1c411403980660a2c245848d0b5a00e2037c40100dd019e019828b09160702024c12d047a01240938bf3047a0124093812d1946148c28e8597009208f4096848b091a16d464284d90be5012611e80db01ee019c07b80db009208f41928dab04dd03de11e80db024a0124175812d00de103a06dc04901b6246c09e8e03132e26140a1895081b7036c17688ca81b7036c07b860f0a5a148c313820b091a123c11e812d00de3c8c29485b503ba217c1ae85f30d96078207bc2ff01b70c9402440679b5603da024c5b50be608f409682ef0092019c092840f047a04b42dc851d0b9601bc06d81cd04dd019e11e85230092189c105812d00ce246c307806f0a36217a033c23d0a460124313820b05de04b42dc85b5065601bc18a8407027a019c03981f48657146c185c85f137d0126024823d025a00cc14585290a3a0c2c198832b0b9601bc21b80db11e90cae11e8049024a0bbc096840e861708f409282ef025a148c245851d091a16d4009840f00ce01bc2cb800d03421362024c04911960bfe20e852c809308f44d9812d0b720bfc1ea806f182a04f4024841d1205012611e82ef025a148c28e85b51ae232f403383570b2e144c672804912190bfe11e812d00660a2c291848b0a3a123437484d90b2e0bfc47f8d2f0c210bfe2918e450e2a116420e862904ce04f2137c605130904b62dc85b5025a09bc147823c83c3078410c426f937604b4137823d08ee183c291866d0416100423a851b0a3a110c17f859105760a8433542ff8812102c17f877d09ed0bfe291848b0a3a123468286cb09fd0a3e6d5828e85db248c308426f825a16e45eb8d2f025a186a11ec5b50be907d6291851d0b2e144c5ae413d8c8a252c4b2813d128d04b62da89bb08d617d207bc92f0c5e249c09f896481b716d46d585f481a703943dd40cb9bd2032a009c01300aa03da065c0d3019601d411e40cb81b601d40018bbb025a10dc13780cb18f207d2137c2fd025a036c03a8003177610dc2a5841b08b209bc2b6825b09f20032096c0db05fe04b4069c0db000639a41858425083a344403a800308b20dd471b82ed01a50c2e20e8075033d0bfe03a845906ea241206dc07501b62142178c3bb09e10bb61e786831dea116206dc41d07ea01d603a8491091a122c29180db05e21d3c08f86dd190a2fcc06480cf120e05bc17642f181b609a410b42ed8916123427d8033051609b40e0c5ad03821e6202bc05900ae0932150c98b12ae04d40a089771c1224fa06dc07501b60a84282860a854301d42918d3505da093c03a824108720a844dd8325026f107409b42a18916123427d820b0cd63a64419882b1042214c2eb82a081b7085c176824f00ea090421c825d0916123474c84d501b50bb603a82ed0a2209d2176c0750a3a148c13385930b2e12ec36582ed00c20bc46bb841701010bc603a85010a3a148c13385930b2e12ec3658dad0431035e4fc887d14a901d603a826901ae0abe37183d9042d035e03a826901ae2f44642869511c616ca0fec8bb1b29035e157807504da1c040fe8dad0ade2a145358af301ae2b7a0fec075049e09b415782f108b2321436e820f086e30440fe80c9065236ec1958c79002e2dac2818e0e83fb1c040fe42f188b20c246f0857e855f01d471087011bb607f621c888a825b0ea45a588ee819b343467b835a809301243eb407799820cd203ac93300ee03341788075049e09046bb85b3108637f4096892083eb152c185412d9a2210e4421834d05fe12ac1a7868303e903361788077049e) (q (ReplayFast.packedGroup 6 0xeb40ae816f093a12c403d81b4818307cc60140958002102c04a84e9018210242cd40c188ea17e2053c0030646085a04cc3a70e0d025600084750812102c2cd8315180a0a8c107808589620862010c30704660082040c3a5010501862ad886c80b322543cf40018866000201dc8d10c850006045800108da37aa000c2fd0862322c000808b0fc2200c408883907d60c9478787a0804f007400f400181160004013846d00b2007c01d405981160004013846d026e007401dc3a907120e546a683e1058204040bb40279916022c000839107120e542368059180a009c040803b1c2616fc44e88e101da181c39180db166e1eac3e082530ecd00ee3ef87f110021f2c3da85c704a60a22013c08b072a30141c8838908b604ac7018421083e031c013801d057e0a7403380850b7e010c01d88b90c0e1c8c59b806104ea09443b38229149501862c4858d05920bd40af403b8b16339c10f8061020e22d41a682c9030203042f288c9188a30ac565803b141d02163f8880f0f961ed4123852480b30d7c02c80810f9e201441d87e310261fd41238ba10a820bcc39587290d5a1aec18b808503b502063c68b9280b309341af841f038220143f188130fea15041d382f3161600743e782bf048e2e8445a872b0e5220c435686bb05560c5c1dc81411555009e21082af049616242c6878b04e5000617e8431004e022c236835f0002322c03380590aae14d45858081014d01664068833057630c43ff4001804e322c045838b070a019c236800100b2384c44e4059961635dc04a813c80032c2c001830900ce0d7c20f801d116a0a7416180ff00b2249406080990b7e0fe410d84a90e561ca439184fb0de21b3c3608b370e42292c1b084450001020639587230d9e2cdc2c281951541009e22d808b06be04740e68b0b100a1f3c0e087650ec220dc104883b0fea084404082471566156407882d509be283c01340c7818e30e20e6c08b023a17e41ce827504a2095412d81cc823b022c23683091916093458581e50e521aec08e842f074a20140e08ab31d022a1208ece03038204b4559814113f103fe12d8b5304ea076408e80ff03e50abe4a4827680230044157434d8022161a10fc011043d032e00880ca86630044753432f80221652195c01107950c8e0088db2863b0044457431580222532051c01101450c2e008870885fb004417e42ff80220f8a03ec01100f90bd60088dfe85db00445b242e380221cf20eac01103a90b4e0088cee859300446b242b380223452151c0111a310a860088b78853f004439f4291802214ba0c3c0110b7505de0bb879a826f0e5c1ca825504ea085410b810110dd00de36085350b8e155472485ab071e39cc2668187006e0fdc1488580800316fc2ab8535071e16ac76984cd0dae04dc7248e73030e0b342c08001052302fc08d428f8e462cdc39586f11d1e2e94379826f84a2395a09bc4cd071e04dc7248581017e12e2126c5bf0b8e23aa11ec59d170108960b2854483cb2e040f28c33048e21d210dcb8118661f72108c7e310762014409868518b1082e2df83c0841304b441e406580ca20da00fc019003e0c343bd40ff81fe086a0fac3091cbd079665c8ca7196222aa0f0c8391002125406741db87d6395407686868383070441d41cd900a1fd441e87e30f9e1ee42e38288838320141f58812832b079c5f041378bb204da062c731002203140ca413d802220cc07688350ffe1f7462c87290d76395417e880c826f1554257412d8fc620ec40988050e86316208ec0791a1d03de5858067012b029c3918b37012a2a8206dc723166e1ca435d8e5517221f92067c80f17221fc2053c66f014e2e02060c7c70ffa1cbc3d840a7848e1de2045c4830832020e00886e2810320ec3f1883d1026146440240678bae177c407405586122cfc1ac849b0756149c02a40658fc60d8c3fa40598f9620e4400872f0f69015e0088e6880ab23cc41f405382160542024c381065d010621e8bf4807f0434316403b85a60b2201cc31d084d00ce49588fc805b0b3415940298a860822008c9bb005201540088053007211dc0ab4011805200b4019805300222d7409b4039805218e40248057008200fc01e848d136e258c2d788cf134d00ce0248057008200fc01e85b90916123418a841505ea1dd43b5876d0ede13244de85bc805b01240148057008200fc01e85b9091a00b418a803308ea0bd41914033805200b42dc831500aa01640248862805b11b4024802900ae11ac02c8393005a19ac020803f0a0a00e2016c6390092015c020803d091612343b8877f0f0617541bc4029806600a401688e500ce00ec032802d009233f4060881a80cf00ec0198065005a01242918529053e158417183530b720f7c29186270616082a019c0330a3a328201dc02900ca00b402485b9081a35fc1708d7707c900ce014802d00ce048c5f9803b0065019e040802900ca00b402485230a3a164c033898b0c4a26fc4e089b708be1132040c0490a46123424584fb0a3a165c25d806100ca0204014403b805a00a42dc80650f020732014c0830052122c2488c9904da0842019c577014d00a60418065005a033c0458049006600a429185b90a3a16d43138593041626fc4738957138224fc4ca82d50546113405b813b022610fc21e897703ca264401b863f0c82192c32e80690dd6) (ReplayFast.packedGroup 6 0x136c10b806f05421fe471a828f196d01be666828f00de1bfa036c263103637b46bb8de680b7050425e4021903219cc40c802100472c2c3e1402189b6008c010802d841e0bfc64540239c3a136a010c4db0f2e139c40e85430486205401785c5042a30241288b0d102d00765e5817f0aea05e40d887a502060872004c02115260074531802d15be043c01a800900b6290c09183731d0e2fcc4f180ab15b6008c16b806d15aa2b4c10181fc80db0084549800900b6290c743837313c604fc7128a7880b700845498009005a2b7c00e8a6315a6036407d80f70cb20eec458402d80422a4c00e8a630012049c5708ad317e6055c36e8adb0186032450a89e30616290c06c808d01f619743268069067a1074571402180b629e40108adf022e00245708dab148624440a1802d1c06344456a8ae315b6285419e84610fd2228440c800503ba298c6b4865b1b05016e0108adf02960024095863b1212363c00a8867061500f66d6803187a2020a010c02102962b84018841d0c7500c65708021001200b453c8909027235dc56a8a6300ea0c9456d8093077e0f1456c83e70bf200c4197805b05a500c625a8351058900b620e8ae08043052c5718021077e0f0c5318dad075e244415780d280430024571845f100e0f9c0108c1b09b50086570814b001207946bb8a15075e24447018adb08be046416b85ed0d9a35a200ec11f0012055c06f801d0192023200ec2fd0be100260048ae08027065c16740098012298c22d801315be11dc23a8d7715262b6c52180bd022200840f28a15003a0f5c56c82cb01662fda010c01315be11dc0048a631aee0efc0ee83ae803b2a4c0048a63024204d46578a7880270024531803d07ce000423c846f00260efc6bb800914c617c453c8adb05ae2b8c22d8a43003a278c0648d11142a0cf4010401d8012298c2f886de80270024531803d07ce000423c8adb05ae11bc571845b002603246888a15067a007453c80218e1a0c3c048401d9b3a337c2f840138012298c01e83e7000211bc23c89e300262b5400e80c31aee09a404680e500f217c461c8e11056a00840ba8180803b0024531803d07ce00044f184790172008c2378ae315b6116c0218a15067a007404685f100d2290c08a8ae3067a0b5c1f3864b0c9e1b3431f86a507fa0fec705837b1e2e0c3c26f8c6f05d22b9200ec00903e5004e09f8147013629e2004c02d003a00245708013000100b617f801d80122a4c4888a4300122a4c09a8a7915c210c4697400b803a01146d8400988b6078456d800914f20374570846f08ee2b8c56f83c305ae24041db865d0c9a002c5218f170276278c6e0832900e236e4036400b95c211dc56f846f15c60f0c0048a7901ba0edc32e864d08b6078456d8123002617fc4f180b90016030c44f8a1480170b5c087803507860edc32b8d090306197435c800b03b20c4456b82dd00622b64572833909a600b20ecc1831b520df456c84df0eee2b9204dce21148500265708e211486002456b81e115b6116c237847715c62b7c1e182d70136285448e83410dd62b6432e8db90d720c3c705409b95c638845218adb1a22359c6f189e3066e02e404d830f1b7207d204dc2d7078603640848bb506ed00261458e2100123c5c23b8ae080133884521810903c22b6c103845b03b6002468889e301722b84237847715c6076456f400983c22b6c0ed820705a2116c50a891d06ee1adc35a869b0c920a54004809a83b70cdc6f18a15067a076a103c30f062236744f141f39aee298a0f2cd771a22244208bc11715a5078623c8ae083b72b8c2378ae083b30f0c28441d788c62bc20e6c46108be2baa0e2c40d036506d64ff89df08be27e20cacb2900ea2bfa0c0c15502a6173a0bbc4310601022e045848482df15e4314415f97a610a20aec00108fd050660b8322827b0f9c3c4407780ee1baa09bc06f191504b62d9825d1a6a08546d6873a823b16fc2eb8c62821b3244106410782ca0032082cbc5105504063cd877d0b2d03fe21e83f11e4d03de0868dd30441036e2ec81d6818f000c64585f3080e3002059c0b306760ab2053c3ff08061df204ac2fd003501ee2df8d528037006c6f5806588d6000202ac56d06b1006e65480550002006c218860108ea11ac1f3802700f604ac6d5842d014e23e41d088b9008a36c403281e106fe0aec1c787bd045e1fb427e87a6808b01141aa85731e4501ee30080c701da35dc09680f70279006e000805508ea11ac218801b1bce0bfc2b8802701b604ac216807b10b602546d8837f0fea1ef43d38067117216a206dc2ff018f115444e40a78ae2312c61c825b07ba3c8c0fa401b824232bc082841300360054177851f0ef502560fb825b040d01ee6028c4a80ab0254000846b1bd61024205840100f6015441b8431100a03046f587cf0c1a091c395867b0f721f8c0e287a280ab01542ab80010812102c060840107ce10c417f80a704a2031c06d8723166e292c2ef87f681b714d430482410419031e2ab85c717021ca439186bb166e12b452585a70bbe0ed4063872f0f55031e43987c70526211444440558002102c200846b00aa01ee12a8de7195e08fa02ac0950ffe025400084090816100423a846b08620bfc02a8003064501563ee85c700aa107c04140559bd603041c687b30f920a243548083041e1fbc10c80550d96)))) (q (q (ReplayFast.packedGroup 6 0x1c437280770246104c0ae8cdf0152035203bc15302aa00fc091859880db12ac2428020805b01b40018d45005901b670e825b0e8100b664580d3026e00b2032c147000617cc09b81c909d200b6001802d02820212031c1af0b91017e2e0833e80b705ec0af405384ba0852028c47502f1013e0fd804f04ce387400180c700b5013e70e87408097152c196403f84da09ac37f403d8bae094c3108eb48077042c0d84039824a388a01ac2ef110d00c601a806d006229945248ae7009612fa01acae700da00f401c8eaf009e2c041f4803515fa0b5c0188a651492036401281890d3d00e60188a6500da292406c810901e600c4532806d14922334328403580a6013c22d803d160200c4532806d149200d458386af08be2a7c58280d1007201da01ac06d0076013c22d805100c6019457d82df007a2c040188a6500da292406c810901a20e6c1878035077e0fbc5bb82bf15f209e414a86970caa03ca01ac04f08b6019457d88a300c600c4532806d149203640848035007e017c5738193032e2b542c78b0880cb0144027845b007a2c040188a6500da292406c8109006a0b34031805f00ca062457c84b7061e0332032c06d0075018e1af803d160201b45248eaf07662c1419081cd10e101460298a1b007a2c040188a6500da292419b806300ca014457d4065866e014c50d803d160200c4532806d149203641a486af076e2c1432e864d00d20c944f64063809e00f458083ef007d014e027845b007a2c040318b0708ba2bf402982c7059a07640514053807a2c040278063160e117457e845f153e00c43578a6500da292406c8109004a00d4032833706962bec04e80f915f20624029409d807a00c403186af160229940368a4901b21a6433083b680cb01b45248de319c6076a031cb05083a29fc68889ed00da04ec524404f80da00c4027803d0d5e018c010806f1126376c420406380da067c032802080a718cc32b83b6809f00fc0188a6500da292406c802515ce1a7c01e8b01006229940368a490212062475786ef07f500fe01e8b01006229940368a4901b204240278ae701fa197c32c868d0ca60cd41fb8222807b014c027803f00c62a7c01e845b006229940368a49021200ec1de819f0c862bf40378b0702a2199433486490d7210c465e88911436002419e809d03d60dea029c03f00c62a7c01e845b006229940368a490212009401a803b15fa029431f866700a5029616582d115f62be413f806300da0ef46d2819e80c7075c01f405f804a320201fc0a5006229940368a49007e017c03182e705c20bbc57d8b051b062c2457c8afd006229940368a490212009432e86a31b5e2c1c057801315cd02be05e8d9b153d00fe0188a6500da292406c8109015e049c4548417077e178c07e865f0d1a2b9c01f8ac9021e00240c98226815f02bc53f8a9f00da0ef40cf841d160e066c01040af953e01b409a8a48814b01b433b803a80db01b468580e3010501b6052818f00d9029617f8851160a0c945828001184e0082036ca9f160e01b422d846108be2bf458082eb061501b617f814300d900c601880ba807b02f40528afc806300c406f81dd03a100c60648b0701be2a7c01e8b0108be00c201ec0df153e0324583803108c22bf401e803a8063008406480df015e00c424140af81be03240a184751609029605a80af014a27b42fb8a1a8177037c05d80c9028502ee6bb80df153e0324583802108c200ec57e40a5817602d40578ad513da286c65e80a5063e0c9c0ea40df81be08320edc8f714fd07661a58afa80733abc01c82e5064222dc1cd8db906c9075e23b8b04819303240c7c41d160903260eb8d77149229fc44988f701921d2a0c4cae7031e062455f41d79aee245c32141d19aee190a0e6c515086d06c606e8035017a371a0cdc461160a380c57e418995ce06240cb8ac909422c22087c19b021d043603a810c830313140e8417f8e561cdc11e8bb08167094c0f480b282f311e40004041881a010209cc75f1e39040e0818a97152a117454c41018036121202ec1750ad204e402e810082eb15a41ca84ea81df10f40778ccf178905761d4844716ea10bc23a83d282af07dc37285990506078a024c5650965011e0238048828f034c645406f97c601ba032cbe300c9050e5f1815c827f2f8c0c0409597c60252063cbe3018d03065f180c0814f2f8c053402797c6009a080cbe30201006e5f1801a80032f8c000401f97c6007a09ccbe3068d048e5f184d6823f2f8c3b1411997c608fa08bcbe3053104565f1879a82232f8c3c3410f97c61e12082cbe30ef9040e0e681d715d903de10a84b10c1500ee01d819e81a70bfc10640c3887a3c7408240b98a661382059c8570d1102ae1cf861c81371344267883281271564779408d91be20d2030c24900c101f62b582ec80e30c240dd856d00fa2e9a037c46f00c9008e198832a8043139c0118021103a14d40368439048e1fe42e3860d0e561c8c3678b3700de207c2ab829709963c6c5e287ad04a2201c00e881680df008403684530732322c26d406d80de1eb4273881d00da1f0c12380210a6a0a5c40f825d00da1f0c273881d048e008429a806f0f5a0a5c315881e80df0084273881d186e207c3cb806d0f86155c014825100de32ec40b406f8042139c40e8c37103e155c3cb806d0f86091c001802904a2) (ReplayFast.packedGroup 6 0x112c22387f51e361f9a060c0c101cb0bf43f340c1814e37a43fa87e501821f4476f80e4818300b43f887e5014e31643a887290fd6012635d86c10a8e000c6de401d80921e9c116802d0fde3b6406080a70a6a349400e80e985fa217a024c0a700ca1fbc29a8b0b0da61ef200ec5350e561c8c3678b37178a188c78d80490fda09443f3801d0f4d03963d3872f16161ef2071c5d70bce1c4c59b8ba504de2302070c03f00d9037e2e380230771036600186a9041e05040b640c184b6322c35487410812102c27a813f0181035612d804c81a73c8401040d18ee63952066c6f10d9e39e4724817103ce068a064c2670011031e33880f7042d030e0d582530aca187a002c005106502fe2fc8217042a067447140838106107c08c400d801a307a05dc00d0b490236006808c816f003449440b5801a0b62059c00d056102c60068184815f00343ae40ad801a1d6a054c00d1021029e00687f28143003441c409d801a200a04cc00d1079025600687cc811f0034417407d801a20d203cc00d0fc101ce00687a080df00344134035824e00d2034c00d0f6d0186459807c801b1854006405788be229202ac1210645013600182fd0282085a014c36704bd002e5d1818119550016005800500ea013441c80310037091c3924005805237ac005881b009a20e441d817f0d9e155c29a80050f6a096c3cf82490f8a104440785dd003500163cf883b0016013440d8839049201840f487c500620d7c004880f000a00fc0d94029805237ac41d40298016206c17e804e80370074416400b96163c8441d85570c2a20e429a87cb048e0a5c3da80030f3e00a40d4825104b220b42ee8057101e006c02a800b0fe211040348d5a80ab073c4fe8cc51c8a09d200dc79f0c2a20e43ab875900a210c400d87df039e00fc23b8cc50dda27dc4f3800913f202640c6805480d3171c400400b8702337c2188e7118ee112400c80a1001611f2031c0b103dd01662ad82b8801b2c2c006405586da046a006c549049e0154026889509b60034106816501da01a42a882fd081a01bc1dd80730faa018c03c880900aa01341b78557049e000c2eb854d00b232d455086d90e0a09442348c9b1de101e6106808f109a022412189e880e7175c21e8e550d7a1b0c59b86c50e3a18740618b5516f6154c634406f85fa1544127820d1aee013402a889509b615243e987ff001a05942ab853706de03fc0378e61109602cc432406f91aa13344258d310352090c3818679167501a602a889509b61524026855105fa0bc403487d31102231443f40698a920bdc02685c305fa093c10680ed00aa1afc3e040598a9a0dbc02a8557009a000c2eb87370e6a1ccc39c86ad0626174465a86930c6e145c2d883b108d204d4118814504ad015630a84e70a9201540df87a280ab016402a804d037e08ec12785150062090c44d871b110901660df883680ab06fc2a887e2809f10f4407404d8aa2185402c8895103601341278549175e20cc585888310ee2264044836f0526095c355869d020e1722026c0590486093c018404b9c520afa019ccdf089200ca021c7290e6a31aa019c3090862153c6b18bd7176e02841c083331c5201cc074829b0566045c14281ad12d1008e35e86bb166e1ca463540199bc601e45a180e90265005e04e8eba802b008c17f8015008600fc754401583f639145ae83050086382421581fb1c8a2d74182854b0066099c021803f03f2008c00a8017003207dc02780cb08e236641968d7d1a7638ba019c023008607e401f8033024a041408f82e705de147c026804b1c890136011803f008601340194023808607e4027803f00aa032c242858d0722384c2c48115004603d403481f9007e013c02a80cb0086121408a858d0722384c2c4802301ea092c1958920804700fc01988fb02520394212802280d309cc14f884e80ab010c027803f08fe127c26d404d9b56213a021c1f7016a108405780a7007e22fc021858d0b120cc4054404383ee00fc027806f175a152405a84211c0e013401080a7015e22fc1d0826713de015411a8043025e02b40d988f901d60f9c2d089df141a28f419e806902261fc43fa87910c9618642a188c700f50156703883d05b210fc11b87f305920152026c03f0002025402881bb009a1fca05ac0af014e00fc44e40af8a9200fc027806f064a382472284311d8e071401040a98b1202a416440a7814e00fc027806f0a9202d401080af016e02ec192856f02d502ee01f804f00de06ca05bc04f007e01bc05385491d8e02d601f82ff000102be763840c814f00fc6d58001004200fc027806f1b5606cc2c6858901c2029c13984210045029e01f804f00de06cc2c68589014e08e419540a9836e0caa037c06f0195029e0d9849f08420b22052c04f04e9028e17d8836813b394c14e82e508f9026605f80b713ed024600d848081170d7c1a182a71bad02160f581ed0c8101360fb804f03f6021405387a10f6e20e440881a70ace022c7048091040a10c41408e410099022e0bb882710061f8461a8161052602244984085807e022c1328803107a151c03887f31a7620bc24486e50f6e0f9c042804f014e1e8440881a70882178436486c70de21c9c39a809f0fc232cc0b8821304a20b9c71840858a8e01c43f98d3b105e0f9c2cc84c5010a100c04c8810810b13bc2cc815b0a8e)) (q (ReplayFast.packedGroup 6 0x2c2c3e48247014e20cc7908837007a329c3d9872b0e521c8c33d86bb0d822cdc00182fd04b2203441587171c761d1472a855d041639645d284c509a6026c14580ed01e2208c1158d951cee083c3ce88470799002612e8008804b0e9c06f400980563aac14680090dfe009413a402b80563aac0b78bd1012500ae14686ff004b0054012800504ce0132012c0250bc601d2012cdeb05fa00ac6d68021007e00e44308025167e05ec2db814100aa15bc0d98ab3064a00d2012c02105fa00ac6d6803f1c1207746578025006a243a01cc2fd005636b4010803f157200e470481dd006900e66d6803f0bd100d60da8057074100962fc803f04ce02942fa85cd0d4232ec45340098012332a00cc7b90f5604e4034400982aa00e408881830bc611dc58582fd05fe11ec01f800915ea295c0898019123200d42f781a1159e0c74560815914da05cc0f48166803311dc57a82ff14ae044c012847b164611cc597840908b61c4458e804b1bba016c00c804480730bf417f847308ee11ec22d803f024e104c1ed82ef05ce24640048b2f16462bd452b8b1d0daa064c08987108053007404c401b8bc6005e17e80310052006c01c801100ba018401c82fd005200c42a0801b0b7e17ec62c872b0e521c8c59b804904ca204c00886ad00da018c1f387af061e158c18d8a4b0872050c001871f1016122400b80810e1d005e128843900061d2417c81870f820eb41d580831a16005a036c5d704ca204a031c0030d820bcc2f384c511da0a2c031404998b20124394406180c200e400882fd003600c42df802910123b24132882880c300a401c801105e60bf401885410036018462c875105261cac3568063863202243ca40618072004417e80290062006c02ec7f70b7e3b24132880480730bf400d80310b7e00a41878389037601c422486e11a22151c0488db91866052c46187290e5a11dc3608663007201743fb8793011209244ff89f513f205241e1812b10922cfc0738d5680bb1d44149887b0f2900e640487990ff61c5c71d80890df500c6014801b00720bf40184039861e06ec03886e11a22151c04e8db900e6191c03740318152007404c85fd00220bcc2b18b910e6e00c401c854700e601bc043848700d23b1444b8094807300c42b480a9003a02640088b910e6a1b0439b86b30e66158c179800d0bae17f40ba803900de121c29e85c10df20694148830d057e01742c88597098a03142f3837f07ce106c070405d803a02642b185fd090e2e4439982f30a7a1be439a86c10e6e1acc37380ad015e0d7c1a183450552375c2e085d70afa13142c784c30bce1264004819307e606e40e580628073007404c85631a76139404540318152007404c801117221cd4363800d007100a600d8029003a026403c854b0722337c109807101520a2c008800d17221cd4363803100de34ec01cc09d0ed2023a018c01d01322e4439b86f10dce17040b1808f0ad235642628e6b00e500a600d80290062152c03883911d36338c0088cdf04262ddc1bf843900c2204c0e08805074e00547708edb0ad213142af8830806300a413287e2805300a41c480710dc214c42a585470fa60a9c68d87d90e561ca437886c102621f6c15e87d50e2e131400a8598805300a400880310e462cdc5c882fd0fa900c601485bf006231043c7403184921e3a014c0110ac6175c1c8854b1d36338c66f821316ee0dfc21c861d0e6e1bc4373828b086200a401885630bae0e441bf84390c3a1cd436086bb00721d144058287101100e61c8854b00ba09c40a984c5027a01b2018c5bf0fee1fec29d8163092e1d343fe40298022158c2eb83910a963a6c6718cdf04262ddc1bf84390c3a1ccc31a8cb90a960e441098cdf0862090403b81010072067a00dc57d01421d643ab80290fbe152c030839119be3a6c10980711076006c4078ce316ee004406784410e6e1cd439986f10d8e18d460788251a7620b440086fd013e1784155818b05b60fb450f84e3162d00a6132801b107600c405085410f960a5c3da8cb10e561ab4378825b0f3e00a412c8157105900c600d824b006100a61af8389169e004200dc01b0141002e02680d500d20194005808d0191002e014800b04ed00a606a806900ca00fc04680088017079c053801d01aa01a4032807d004201341288c8b013201cc45388690a72103c35484c50b0600a42ee80110016023a053cc8b0802035417f80d8805310fc014409384ba02fc13a401d814e1b3c34a8069003a01f405c801d00fa3c840108af700220d9c058825d014e1b3c359869500d2156c26280b31d3a19c415384390686142c04680928173077c03940b184ba3c8401080a70d9e007403e8bd10dfe2bdc04788e9002217d41b385cd017201ba053c0d3003a01f405383670161029e05382fd015210ec058caf70021029e36d8465013a0fa46ef80a8804f0434313401d8afa02c2008cb0b0fca004434a87f5003a009c01080a70bae03043f782590fda053c3f58547018e1314435835f01d20e1a063c0a7004e00842e380ef01c9030601383bb014e14d426380c100f5004605387bd0f4e00443fa82a50f210046096825d0022031a060c4c519da1fb2013c7e505fa029c06087ef0a6a346c3918b3701d637ac3fa8b0b0f7a009c05382470fce1cbc3d38d3f0fda036c00ec01d0fe103ae06087ef0872) (q (ReplayFast.packedGroup 6 0x1400180070016090400b80010b7e06f439486c10d8e1aec2eb86a7023a0bf4585800d01b6110400787fd04b22172007ce550e2e0fac1d387451c7603c426f84dd04f5003600085bf037a1ca439586cf0e461f043a387f7018600dc008400b9616175c000820d01da003417e800b10b21cac39487230de21aec59b8e5515421f041288253042a2154008400d802e001a005cb0b0f7e000417e87f70f260a9412287a901b6004a001c001000e0024002880505fa005c0e088130a6a2c2c1d387cf0006083407680bb1281000e2ed83a7000214d43b08765000616fc12081bd0f461cac39481a90cf61aec360807b07721d142f58d49098a137c26e80f10516365441483cd094d002605380078012003440280010042003400487a30a86346c39486c10d761cac33d87230b8e2c2c3e781a90176002c41880030ec21d942fd82fd10260e9c72c868f0dea001c10081ff01da20ec107802d02ca18f46f886ed038e09f4035800e801700040068009001620a42e2853b04b21ee401082fd1026201468d872b0e5219ec35d86f501da0834107870b0482059401784c50f46070c02a400b8012003412c87b91616000c01080010f4602ec2a182fd030e204c402800b074a0fa42e3872b0e52250433d86bb01da1a3c107828b02ca070c02b40118f560964405400d8042000400880150e32003430b82fd0e5e006412d82591016131c026880e802b0034000824705fa008400887f70f8a0002008c00d0042000417e802d002220043c987f70b7e150c15282450da21ea42ae801384b21ff2008c021001a0bf4016856f00ce00040088241048a08343ca80ed087a0092008c02105fa00046538723166e004428385430d621e52008c02100020034653872301861ca4360872b0b8e0bf40168067002a000c3488011002610f402787ab0f2a2dec12c84c51016016c0a787d5101200e4251805305160892009c0210002329c3968637001a1c8c06182fd005a10342b7801508ca119c1af80bd02960534031810303e22b72006c02100022c2c3df82fd0b8e1f042ef8719087a0fa41d3802d0086008c1dc87cb0d8e1b045cf844f0b3e2dea005c001194e19bc65c880100ca1ea2003c0210002131c2ec814f105200e4276400185fa027401480010aba023c2b2806919da1314003812b177e025428780a9001602842fe871709261c4c59b80708003001c0548029001602842eb80af015a0004008800d17221cdc39a867f0d661b3c36386c10036023c04e83a7191e01fc71d871700da0f2406e82a705522f5407d84c50aea130432e806902e20214009809706d214340e9401b803600a4054800100222e4439b86f100160284772803080370004054800b0142008400e8459008200a2000c007015200a400580a10bae02b400d8079013a0fac0008021087a1ac40558b490e6a0dac36386c1173e38ec38b819700750006054800b014202741f58337000e04ac2248e711dd601442db83ad002e00046858477063a035c52a8b2114d61bdc0788371080900060958e7100a2112400f800105fe011437b83c68037027400d806f015200a400580a10bae009c39a861d0d6210e401a8020804f002c05083eb0052175c360871700be3524262808f00b601b421c803e803702a4014800b0142175c04e8033004210f435887350d8e1b045aa8717054e131474880590091001e00d87350d8202a400580a100fa02a400d87350d761b040038027011e000c04a87330d261cdc33d800b014200a42628059099201bc01c804b00a601cc05b816503520adc59d80b500f20184023802b064210342b7800d0329009e04a8029001602842eb809d0e2e131467680690b520904068400780361cd4360802700ea023c36387370152002c050807300ee020426284c900de00e4003802107e200f400885e1013900f6054800b014200841f88029011e15742eb803d06120a44055835f002a0172040c00b01421b0403ec717013901de04786cf0de2002c0508ee500b214e400881df00d209842bd80cc80eb02a400580a1005210f4010809d000e016438b402780361cd436086bb0e6e1b3c05480290016028405780ad112e01a403a8439087a0034010809d000e38ec38b803509be137403c80271caa03c46ca407584aa006c00580a101521cd404e86c71a42323a00dc01b1616025200dc09d00e200a400580a10bae21e403480a904b2006a038c0710052002c05085d710f201a45e28259011d01c601480a9087a0084014800b014202741f585a30bae21e40348259011e005c02c80e280370e9c00580a10b8600a42fe808f09120c0c249843d00b200c401040078036001a018c031000d005e00b8006805b00b4003406580ca001a036c88d000d005600a800680c7032c003406190d6001a02ec423000d016e0c8800680b315f4059405782fa001a02acbf9000d014e2528006809723b4003404997fa001a023cedf000d00fe1718006807b15b400340398a8e001a015c383000d001600b8004804f14dc02c40078ffe0bdc03e85c7000e05a43ce4007804e20dc00385df05fa2032003c723166e1ca43638027106e00ac17b88790f6600e45e2861d10563b6427e8007054e2d544064039804e00ac22d82fd0145009e015845b0013002402985b31aee083c0cc8026806b10c401980468057008403e87550ea6) (ReplayFast.packedGroup 0 0x11e42001a000c0070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21005 : (runProg 6 (evenMask 217) (s21005,get4 s21005 0) p21005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z284 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h86 h90 h91 h96 h106 h109 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u96 (R u91 (R u90 Z1421 90) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s21005 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1254 57),(R (R Z6883 u64 64) u128 128),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2274,Z3158⟩,⟨⟨(R u65 Z219 65),(R Z5547 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u65 Z1692 65),(R Z7384 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2504 u128 128),Z3547⟩,⟨⟨(R u91 Z529 91),Z5843,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u117 Z1903 117),(R (R Z7762 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2716,Z3826⟩,⟨⟨Z966,Z6326,Z966,Z966⟩,Z2058,(R Z2880 u64 64),Z4683⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5042 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R Z7026 u64 64) u128 128),(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R (R Z1417 u26 26) u27 27) u32 32)⟩,(R u109 Z2330 109),(R Z3234 u64 64)⟩,⟨⟨(R Z328 u79 79),Z5657,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1762 u106 106),(R (R Z7460 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2602,Z3645⟩,⟨⟨(R u68 Z581 68),Z5954,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1961,(R (R Z7836 u64 64) u128 128),Z1961,Z1961⟩,(R u117 Z2741 117),Z3868⟩,⟨⟨(R u68 Z1012 68),(R Z6638 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2081,(R u57 Z2917 57),(R (R (R Z4919 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5108 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1500,(R Z7091 u46 46),Z1500,Z1500⟩,Z2418,Z3355⟩,⟨⟨(R u68 Z361 68),Z5738,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1814,(R (R (R Z7563 u46 46) u64 64) u128 128),Z1814,Z1814⟩,(R Z2663 u123 123),Z3710⟩,⟨⟨(R u14 Z663 14),Z6078,(R u14 Z663 14),(R u14 Z663 14)⟩,Z1995,(R u53 Z2761 53),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z1088,(R (R Z6710 u64 64) u128 128),Z1088,Z1088⟩,Z2194,(R u57 Z2948 57),(R (R Z4970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5226,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u91 Z1590 91),(R (R Z7201 u64 64) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2463,Z3430⟩,⟨⟨(R u65 Z418 65),(R Z5779 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1853 68),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2689,Z3775⟩,⟨⟨(R u65 Z849 65),Z6226,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2032,(R u53 Z2819 53),(R (R Z4117 u15 15) u79 79)⟩,⟨⟨Z1172,Z6794,Z1172,Z1172⟩,(R Z2238 u123 123),(R u57 Z3013 57),(R (R Z5000 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5023 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z6934,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩,Z2285,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u14 Z248 14),Z5553,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1706,(R (R (R Z7394 u46 46) u64 64) u128 128),Z1706,Z1706⟩,(R u57 (R u53 Z2518 53) 57),Z3583⟩,⟨⟨(R u4 Z548 4),Z5854,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z7768 u64 64) u128 128),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u53 Z2722 53),Z3830⟩,⟨⟨(R u4 Z978 4),Z6342,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2064,Z2895,Z4708⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5046 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1448,(R (R Z7036 u64 64) u128 128),Z1448,Z1448⟩,(R (R u109 Z2344 109) u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z333 u79 79),Z5661,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1770,Z7468,Z1770,Z1770⟩,Z2611,Z3671⟩,⟨⟨(R Z595 u92 92),Z5974,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1968,(R Z7843 u46 46),Z1968,Z1968⟩,(R u117 Z2747 117),Z3876⟩,⟨⟨(R u53 Z1032 53),Z6654,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u121 (R u109 Z2121 109) 121),(R u57 Z2922 57),(R (R (R Z4927 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5139 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u14 Z1520 14),(R (R Z7136 u64 64) u128 128),(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R u109 Z2429 109),Z3382⟩,⟨⟨(R u68 Z371 68),Z5745,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u4 Z1822 4),(R (R Z7596 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2668,Z3721⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z6126 u92 92),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,Z2008,(R u117 Z2781 117),(R (R Z4087 u15 15) u79 79)⟩,⟨⟨Z1129,Z6734,Z1129,Z1129⟩,Z2210,(R u57 Z2954 57),(R (R Z4975 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5284,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1635 96),(R (R Z7282 u64 64) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R (R Z2480 u46 46) u64 64),Z3472⟩,⟨⟨(R u65 Z431 65),(R Z5785 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u68 Z1860 68),(R (R (R Z7711 u64 64) u92 92) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2697,Z3782⟩,⟨⟨(R Z888 u26 26),Z6254,(R Z888 u26 26),(R Z888 u26 26)⟩,Z2040,(R u117 Z2833 117),(R Z4579 u106 106)⟩,⟨⟨Z1186,Z6843,Z1186,Z1186⟩,Z2243,(R Z3074 u64 64),(R (R Z5005 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5027 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 (R Z1339 u89 89) 90),(R (R Z6970 u64 64) u128 128),(R u90 (R Z1339 u89 89) 90),(R u90 (R Z1339 u89 89) 90)⟩,(R Z2291 u106 106),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z5568,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1726,Z7428,Z1726,Z1726⟩,(R u121 (R u117 Z2551 117) 121),Z3589⟩,⟨⟨(R u4 Z557 4),Z5860,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1937,(R (R Z7811 u64 64) u128 128),Z1937,Z1937⟩,(R u53 Z2728 53),Z3854⟩,⟨⟨(R u4 Z986 4),(R (R Z6446 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2070,(R Z2906 u128 128),(R (R (R Z4910 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5050 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1472,Z7063,Z1472,Z1472⟩,(R u109 Z2376 109),Z3319⟩,⟨⟨(R u4 Z340 4),Z5701,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1789,(R (R Z7478 u64 64) u128 128),Z1789,Z1789⟩,Z2635,Z3680⟩,⟨⟨(R u109 Z645 109),Z5999,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1973,(R (R (R Z7851 u46 46) u64 64) u128 128),Z1973,Z1973⟩,Z2753,Z3881⟩,⟨⟨(R u117 Z1065 117),(R Z6674 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2145,(R u57 Z2928 57),(R (R Z4932 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5176 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1553,(R Z7159 u46 46),Z1553,Z1553⟩,(R u109 Z2438 109),Z3412⟩,⟨⟨(R u68 Z378 68),Z5749,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u4 Z1831 4),(R Z7641 u92 92),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2674,Z3754⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z6154 u46 46),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,Z2020,(R u117 Z2787 117),(R (R Z4103 u15 15) u79 79)⟩,⟨⟨Z1151,(R (R Z6763 u64 64) u128 128),Z1151,Z1151⟩,Z2219,(R u121 Z2977 121),(R (R Z4991 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5306,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z7302,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,Z2485,Z3495⟩,⟨⟨(R u14 Z453 14),Z5802,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1871,(R Z7724 u92 92),Z1871,Z1871⟩,Z2704,Z3789⟩,⟨⟨Z917,(R Z6278 u46 46),Z917,Z917⟩,Z2046,(R u117 Z2843 117),Z4608⟩,⟨⟨(R Z1207 u32 32),Z6858,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2248,(R (R Z3099 u123 123) u128 128),(R (R Z5009 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5038 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R Z6997 u46 46),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩,(R u109 Z2322 109),Z3230⟩,⟨⟨(R Z302 u15 15),Z5574,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1744,(R Z7441 u92 92),Z1744,Z1744⟩,Z2582,Z3633⟩,⟨⟨(R u4 Z564 4),Z5866,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1949 u46 46),Z7825,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2736 53),Z3861⟩,⟨⟨(R u68 Z999 68),(R (R Z6566 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2077,(R Z2910 u128 128),(R (R (R Z4915 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5054 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1487,Z7077,Z1487,Z1487⟩,Z2401,Z3341⟩,⟨⟨(R u4 Z347 4),Z5720,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1803,(R (R Z7487 u64 64) u128 128),Z1803,Z1803⟩,Z2649,Z3692⟩,⟨⟨(R u14 Z655 14),(R Z6014 u46 46),(R u14 Z655 14),(R u14 Z655 14)⟩,Z1982,(R u53 Z2757 53),Z3885⟩,⟨⟨Z1077,(R Z6690 u46 46),Z1077,Z1077⟩,(R Z2159 u46 46),(R u121 Z2942 121),(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5186 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1583 96),(R (R Z7171 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R Z2452 u79 79),Z3424⟩,⟨⟨(R u1 Z389 1),(R Z5773 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1837 4),(R (R Z7672 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2680,Z3760⟩,⟨⟨(R u1 Z814 1),Z6206,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2027,(R u53 Z2809 53),(R (R Z4111 u15 15) u79 79)⟩,⟨⟨Z1161,Z6787,Z1161,Z1161⟩,Z2228,(R u57 Z3001 57),(R (R Z4996 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5535,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1659,(R (R Z7342 u64 64) u128 128),Z1659,Z1659⟩,Z2495,Z3528⟩,⟨⟨Z493,Z5813,Z493,Z493⟩,⟨(R u53 Z1883 53),(R (R Z7747 u64 64) u128 128),(R u53 Z1883 53),(R u53 Z1883 53)⟩,Z2710,Z3803⟩,⟨⟨(R u91 Z954 91),Z6298,(R u91 Z954 91),(R u91 Z954 91)⟩,Z2053,(R u117 Z2847 117),Z4676⟩,⟨⟨(R u96 Z1226 96),(R (R Z6877 u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2258,(R (R (R Z3103 u92 92) u123 123) u128 128),(R (R (R Z5014 u15 15) u79 79) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1331 90),(R (R Z6900 u64 64) u128 128),(R u90 Z1331 90),(R u90 Z1331 90)⟩,Z2275,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z225,(R Z5548 u106 106),Z225,Z225⟩,⟨(R u65 Z1694 65),(R (R Z7387 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2505 u128 128),Z3550⟩,⟨⟨(R u91 Z535 91),Z5844,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z7763 u46 46),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,Z2717,Z3827⟩,⟨⟨Z970,Z6330,Z970,Z970⟩,Z2059,(R Z2881 u64 64),Z4696⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5043 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1418 u26 26) u27 27),(R (R Z7030 u64 64) u128 128),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,(R u109 Z2334 109),(R Z3235 u64 64)⟩,⟨⟨(R Z329 u79 79),Z5658,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1763 u106 106),Z7462,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2607,Z3647⟩,⟨⟨(R u68 Z583 68),Z5958,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1963,(R (R (R Z7839 u46 46) u64 64) u128 128),Z1963,Z1963⟩,(R u117 Z2742 117),Z3873⟩,⟨⟨(R u68 Z1015 68),Z6642,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2082,(R u57 Z2918 57),(R (R (R Z4920 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5114 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u14 Z1508 14),(R (R Z7117 u64 64) u128 128),(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R (R Z2423 u15 15) u45 45),Z3357⟩,⟨⟨(R u68 Z365 68),Z5739,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1815,(R Z7567 u92 92),Z1815,Z1815⟩,(R Z2665 u123 123),Z3713⟩,⟨⟨(R u14 Z664 14),(R (R Z6098 u64 64) u128 128),(R u14 Z664 14),(R u14 Z664 14)⟩,Z1998,(R u53 Z2762 53),(R (R Z4068 u15 15) u79 79)⟩,⟨⟨Z1098,Z6716,Z1098,Z1098⟩,Z2196,(R u57 Z2949 57),(R (R Z4972 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5267,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z1592 91),(R (R Z7237 u64 64) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2472,Z3456⟩,⟨⟨(R u65 Z422 65),(R Z5780 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u68 Z1854 68),(R (R Z7686 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2692,Z3776⟩,⟨⟨(R Z859 u89 89),(R (R Z6230 u64 64) u128 128),(R Z859 u89 89),(R Z859 u89 89)⟩,Z2033,(R u53 Z2820 53),(R (R Z4118 u15 15) u79 79)⟩,⟨⟨Z1177,(R (R Z6828 u64 64) u128 128),Z1177,Z1177⟩,(R Z2239 u123 123),Z3052,(R (R Z5001 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5024 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u92 92),Z6940,(R (R u90 (R Z1336 u89 89) 90) u92 92),(R (R u90 (R Z1336 u89 89) 90) u92 92)⟩,Z2287,(R Z3183 u46 46)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z5556,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1712,(R (R Z7396 u64 64) u128 128),Z1712,Z1712⟩,(R u121 (R u117 Z2538 117) 121),Z3585⟩,⟨⟨(R u4 Z551 4),Z5855,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u117 Z1913 117),(R (R Z7790 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2724 53),Z3833⟩,⟨⟨(R u4 Z980 4),(R (R Z6346 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2065,Z2897,(R (R (R Z4904 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5047 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1458,Z7038,Z1458,Z1458⟩,(R (R u109 Z2345 109) u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z334,(R Z5669 u106 106),Z334,Z334⟩,⟨Z1782,Z7469,Z1782,Z1782⟩,Z2613,Z3674⟩,⟨⟨Z599,Z5978,Z599,Z599⟩,⟨Z1970,(R (R (R Z7845 u46 46) u64 64) u128 128),Z1970,Z1970⟩,(R u117 Z2748 117),Z3877⟩,⟨⟨(R u53 Z1038 53),(R Z6658 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u121 (R u109 Z2126 109) 121),(R u57 Z2925 57),(R (R Z4928 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5148 u86 86) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z7144 u64 64) u128 128),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,(R u109 Z2430 109),Z3385⟩,⟨⟨(R u68 Z372 68),Z5746,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u4 Z1825 4),(R (R Z7611 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2670,Z3725⟩,⟨⟨Z758,Z6130,Z758,Z758⟩,Z2010,(R u117 Z2782 117),(R (R Z4088 u15 15) u79 79)⟩,⟨⟨Z1132,Z6743,Z1132,Z1132⟩,Z2212,(R u121 Z2973 121),(R (R Z4976 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z5298,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1640 96),(R (R Z7286 u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2481,Z3488⟩,⟨⟨(R Z436 u89 89),(R Z5787 u106 106),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u68 Z1862 68),(R Z7718 u92 92),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2698,Z3784⟩,⟨⟨(R u90 Z899 90),Z6266,(R u90 Z899 90),(R u90 Z899 90)⟩,Z2041,(R u117 Z2834 117),Z4596⟩,⟨⟨Z1189,(R Z6844 u46 46),Z1189,Z1189⟩,Z2245,(R Z3075 u64 64),(R (R Z5006 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5028 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1384 91),Z6976,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2292 u106 106),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z281,Z5570,Z281,Z281⟩,⟨Z1729,(R (R Z7433 u64 64) u128 128),Z1729,Z1729⟩,Z2560,Z3591⟩,⟨⟨(R u4 Z560 4),Z5861,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1945 u46 46),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2729 53),Z3858⟩,⟨⟨(R u4 Z987 4),(R (R Z6490 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2072,(R Z2907 u128 128),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5051 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1473,(R Z7064 u46 46),Z1473,Z1473⟩,(R u109 Z2377 109),Z3321⟩,⟨⟨(R u4 Z341 4),Z5704,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1790,(R (R Z7482 u64 64) u128 128),Z1790,Z1790⟩,Z2639,Z3684⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6002,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1974,(R (R Z7852 u64 64) u128 128),Z1974,Z1974⟩,(R u53 Z2754 53),Z3882⟩,⟨⟨(R u117 Z1067 117),Z6678,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2151,(R u57 Z2929 57),(R (R Z4933 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5179 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1568,(R (R Z7162 u64 64) u128 128),Z1568,Z1568⟩,(R u109 Z2439 109),Z3413⟩,⟨⟨(R u68 Z379 68),Z5752,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z7642 u64 64) u92 92) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2675,Z3756⟩,⟨⟨(R u96 Z803 96),Z6158,(R u96 Z803 96),(R u96 Z803 96)⟩,Z2024,Z2806,(R (R Z4105 u15 15) u79 79)⟩,⟨⟨Z1152,Z6774,Z1152,Z1152⟩,Z2220,(R u121 (R u90 Z2979 90) 121),(R (R (R Z4992 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5523,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z7303 u46 46),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,Z2487,Z3500⟩,⟨⟨(R Z464 u26 26),Z5808,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u53 Z1874 53),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2705,Z3799⟩,⟨⟨(R Z938 u27 27),Z6282,(R Z938 u27 27),(R Z938 u27 27)⟩,Z2047,(R u117 Z2844 117),Z4610⟩,⟨⟨(R u96 Z1213 96),Z6861,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2252,(R (R (R Z3100 u92 92) u123 123) u128 128),(R (R Z5010 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5039 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R Z7000 u64 64) u128 128),(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,(R u109 Z2323 109),Z3231⟩,⟨⟨(R Z303 u15 15),Z5576,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1750,(R (R (R Z7443 u64 64) u92 92) u128 128),Z1750,Z1750⟩,Z2585,Z3635⟩,⟨⟨(R u4 Z566 4),Z5867,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1950 u46 46),(R (R Z7826 u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u117 Z2737 117),Z3862⟩,⟨⟨(R u68 Z1002 68),(R (R Z6626 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2078,(R Z2911 u128 128),(R (R (R Z4916 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5055 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z7078 u46 46),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2406,Z3351⟩,⟨⟨(R u4 Z351 4),Z5722,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1805,(R (R Z7488 u64 64) u128 128),Z1805,Z1805⟩,Z2658,Z3696⟩,⟨⟨(R u14 Z657 14),Z6018,(R u14 Z657 14),(R u14 Z657 14)⟩,Z1984,(R u53 Z2758 53),(R (R (R Z4052 u15 15) u79 79) u86 86)⟩,⟨⟨Z1081,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1081,Z1081⟩,(R Z2161 u46 46),(R (R (R u121 (R Z2945 u89 89) 121) u123 123) u125 125),(R (R Z4967 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5192 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z7172 u64 64) u128 128),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,Z2454,Z3425⟩,⟨⟨(R u1 Z392 1),(R Z5774 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u4 Z1838 4),(R (R Z7677 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2681,Z3761⟩,⟨⟨(R u1 Z819 1),Z6214,(R u1 Z819 1),(R u1 Z819 1)⟩,Z2028,(R u53 Z2810 53),(R (R Z4113 u15 15) u79 79)⟩,⟨⟨Z1163,Z6788,Z1163,Z1163⟩,Z2230,(R u57 Z3002 57),(R (R Z4997 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5536,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2498,Z3531⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5816,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u53 Z1887 53),(R (R Z7753 u64 64) u128 128),(R u53 Z1887 53),(R u53 Z1887 53)⟩,Z2713,Z3806⟩,⟨⟨Z956,(R Z6306 u92 92),Z956,Z956⟩,Z2055,(R u117 Z2848 117),Z4677⟩,⟨⟨(R u96 Z1228 96),(R Z6879 u46 46),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2264,(R u57 (R u53 Z3110 53) 57),(R (R (R Z5015 u15 15) u79 79) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1332 90),(R (R Z6916 u64 64) u128 128),(R u90 Z1332 90),(R u90 Z1332 90)⟩,Z2276,(R Z3180 u64 64)⟩,⟨⟨Z228,(R Z5550 u106 106),Z228,Z228⟩,⟨(R u65 Z1698 65),(R (R Z7391 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2506 u128 128),Z3581⟩,⟨⟨(R Z541 u79 79),Z5846,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u117 Z1907 117),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2718,Z3828⟩,⟨⟨(R u4 Z973 4),(R Z6334 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2061,(R Z2883 u64 64),Z4706⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5044 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u109 Z2336 109),Z3237⟩,⟨⟨Z330,Z5659,Z330,Z330⟩,⟨(R Z1764 u106 106),Z7463,(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2608,Z3651⟩,⟨⟨(R u68 Z587 68),Z5966,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1965,(R (R Z7841 u64 64) u128 128),Z1965,Z1965⟩,(R u117 Z2744 117),Z3874⟩,⟨⟨Z1023,Z6646,Z1023,Z1023⟩,Z2083,(R u57 Z2920 57),(R (R Z4925 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5132 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1509,(R (R (R Z7127 u64 64) u92 92) u128 128),Z1509,Z1509⟩,(R (R Z2425 u15 15) u45 45),Z3359⟩,⟨⟨(R u68 Z366 68),Z5740,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1816,Z7576,Z1816,Z1816⟩,Z2666,Z3716⟩,⟨⟨(R u14 Z666 14),Z6106,(R u14 Z666 14),(R u14 Z666 14)⟩,Z2001,(R u53 Z2763 53),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨Z1100,Z6725,Z1100,Z1100⟩,Z2198,(R u57 Z2951 57),(R (R Z4973 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5268 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1597 91),(R (R Z7256 u64 64) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2475 u46 46) u64 64),Z3469⟩,⟨⟨(R u65 Z424 65),(R Z5782 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1857 68),(R (R Z7687 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2693,Z3778⟩,⟨⟨Z864,Z6234,Z864,Z864⟩,Z2036,(R u53 Z2821 53),(R (R Z4119 u15 15) u79 79)⟩,⟨⟨Z1179,(R Z6831 u92 92),Z1179,Z1179⟩,(R Z2241 u123 123),Z3072,(R (R (R Z5002 u15 15) u79 79) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5025 u15 15) u79 79),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u92 92),(R (R Z6945 u64 64) u128 128),(R (R u90 (R Z1337 u89 89) 90) u92 92),(R (R u90 (R Z1337 u89 89) 90) u92 92)⟩,(R Z2289 u106 106),(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R Z277 u86 86),Z5566,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1718,(R (R Z7397 u64 64) u128 128),Z1718,Z1718⟩,(R u121 (R u117 Z2544 117) 121),Z3586⟩,⟨⟨(R u4 Z554 4),Z5856,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z7802 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u53 Z2725 53),Z3835⟩,⟨⟨(R u4 Z982 4),Z6354,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2066,Z2901,(R (R (R Z4907 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5048 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1469,(R Z7042 u92 92),Z1469,Z1469⟩,(R (R u109 Z2346 109) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u4 Z335 4),Z5690,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1787,Z7474,Z1787,Z1787⟩,Z2623,Z3675⟩,⟨⟨(R u14 Z607 14),(R Z5986 u92 92),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1971,(R (R Z7847 u64 64) u128 128),Z1971,Z1971⟩,(R u117 Z2751 117),Z3878⟩,⟨⟨(R u117 Z1062 117),Z6662,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u121 (R u109 Z2128 109) 121),(R u57 Z2926 57),(R (R Z4930 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5161 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u90 Z1533 90),(R (R Z7151 u64 64) u128 128),(R u90 Z1533 90),(R u90 Z1533 90)⟩,Z2432,Z3386⟩,⟨⟨(R u68 Z373 68),Z5747,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1827 4),(R (R Z7622 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2671,Z3727⟩,⟨⟨(R u14 Z771 14),Z6146,(R u14 Z771 14),(R u14 Z771 14)⟩,Z2011,(R u117 Z2784 117),(R (R Z4101 u15 15) u79 79)⟩,⟨⟨Z1134,(R Z6744 u46 46),Z1134,Z1134⟩,Z2213,(R u121 Z2974 121),(R (R Z4977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5299,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1646 96),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2482,Z3489⟩,⟨⟨Z440,Z5796,Z440,Z440⟩,⟨(R u68 Z1863 68),(R Z7720 u92 92),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2699,Z3786⟩,⟨⟨(R u90 Z905 90),Z6270,(R u90 Z905 90),(R u90 Z905 90)⟩,Z2042,(R u117 Z2835 117),Z4600⟩,⟨⟨Z1192,(R (R Z6847 u64 64) u128 128),Z1192,Z1192⟩,Z2246,(R Z3078 u64 64),(R (R Z5007 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5036 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R Z6981 u64 64) u128 128),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩,Z2293,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z284,Z5572,Z284,Z284⟩,⟨Z1734,(R Z7438 u92 92),Z1734,Z1734⟩,Z2576,Z3593⟩,⟨⟨(R u4 Z561 4),Z5864,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1946 u46 46),(R (R Z7817 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2732 53),Z3859⟩,⟨⟨(R u4 Z989 4),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2073,Z2908,(R (R (R Z4912 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5052 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1476,(R (R Z7067 u64 64) u128 128),Z1476,Z1476⟩,Z2388,Z3331⟩,⟨⟨(R u4 Z345 4),Z5718,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1796,(R Z7484 u46 46),Z1796,Z1796⟩,Z2645,Z3689⟩,⟨⟨(R u14 Z653 14),Z6006,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1976,(R u53 Z2755 53),Z3883⟩,⟨⟨(R u117 Z1069 117),Z6682,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2157 u46 46),(R u121 Z2932 121),(R (R Z4934 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5183 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z7166 u64 64) u128 128),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R u109 Z2441 109),Z3420⟩,⟨⟨Z384,(R Z5756 u106 106),Z384,Z384⟩,⟨(R u4 Z1834 4),(R (R Z7651 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2677,Z3758⟩,⟨⟨(R u96 Z804 96),Z6162,(R u96 Z804 96),(R u96 Z804 96)⟩,Z2025,(R u53 Z2807 53),(R (R Z4107 u15 15) u79 79)⟩,⟨⟨Z1158,(R Z6775 u46 46),Z1158,Z1158⟩,Z2222,(R u121 (R u90 Z2981 90) 121),(R (R Z4993 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5528,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z7306 u64 64) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,Z2491,Z3501⟩,⟨⟨(R u90 Z469 90),Z5810,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u53 Z1877 53),(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),(R u53 Z1877 53),(R u53 Z1877 53)⟩,Z2707,Z3800⟩,⟨⟨(R u91 Z945 91),Z6286,(R u91 Z945 91),(R u91 Z945 91)⟩,Z2050,(R u117 Z2845 117),Z4612⟩,⟨⟨(R u96 Z1216 96),(R (R Z6862 u64 64) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2254,(R (R (R Z3101 u92 92) u123 123) u128 128),(R (R Z5011 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5040 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7015 u64 64) u128 128),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u109 Z2325 109),(R Z3232 u64 64)⟩,⟨⟨(R Z306 u15 15),Z5583,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1760 u106 106),(R Z7449 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2599,Z3641⟩,⟨⟨(R u68 Z574 68),Z5868,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1951,(R (R (R Z7829 u46 46) u64 64) u128 128),Z1951,Z1951⟩,(R u117 Z2738 117),Z3863⟩,⟨⟨(R u68 Z1006 68),Z6630,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2079,(R u57 Z2914 57),(R (R (R Z4917 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5056 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z7081 u64 64) u128 128),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2407,Z3352⟩,⟨⟨(R u4 Z352 4),Z5723,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1808,(R (R Z7511 u64 64) u128 128),Z1808,Z1808⟩,(R Z2660 u123 123),Z3707⟩,⟨⟨(R u14 Z658 14),Z6022,(R u14 Z658 14),(R u14 Z658 14)⟩,Z1986,(R u53 Z2759 53),(R (R Z4053 u15 15) u79 79)⟩,⟨⟨Z1082,Z6702,Z1082,Z1082⟩,(R Z2162 u46 46),Z2946,(R (R Z4968 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5224,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z7187 u64 64) u128 128),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,Z2459,Z3427⟩,⟨⟨(R u1 Z398 1),(R Z5775 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u68 Z1848 68),Z7679,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2683,Z3762⟩,⟨⟨(R u65 Z840 65),(R Z6218 u46 46),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2029,(R u53 Z2817 53),(R (R Z4115 u15 15) u79 79)⟩,⟨⟨Z1165,(R Z6789 u46 46),Z1165,Z1165⟩,Z2233,(R u57 Z3010 57),(R (R Z4998 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5541,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u1 Z1666 1),(R Z7358 u46 46),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2501 u128 128),Z3536⟩,⟨⟨(R Z515 u15 15),Z5838,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1893 u45 45),(R (R Z7758 u64 64) u128 128),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2714,Z3808⟩,⟨⟨(R u91 Z958 91),Z6310,(R u91 Z958 91),(R u91 Z958 91)⟩,Z2056,Z2859,Z4679⟩,⟨⟨(R Z1231 u86 86),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2267,(R u57 (R u53 Z3116 53) 57),(R (R (R Z5016 u15 15) u79 79) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5022 u15 15) u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z1334 90),(R (R Z6931 u64 64) u128 128),(R u90 Z1334 90),(R u90 Z1334 90)⟩,Z2278,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u14 Z230 14),Z5552,(R u14 Z230 14),(R u14 Z230 14)⟩,⟨(R u65 Z1700 65),(R Z7393 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 (R u53 Z2512 53) 57),Z3582⟩,⟨⟨Z546,Z5853,Z546,Z546⟩,⟨(R u117 Z1909 117),(R (R Z7767 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2721 53),Z3829⟩,⟨⟨(R u4 Z976 4),Z6338,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2062,Z2891,Z4707⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5045 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z7035 u64 64) u128 128),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,(R (R u109 Z2342 109) u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z332 u79 79),Z5660,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1765,(R (R Z7467 u64 64) u128 128),Z1765,Z1765⟩,Z2610,Z3665⟩,⟨⟨(R u68 Z590 68),Z5970,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1966,(R (R Z7842 u64 64) u128 128),Z1966,Z1966⟩,(R u117 Z2745 117),Z3875⟩,⟨⟨(R u53 Z1027 53),(R (R Z6650 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u57 Z2086 57),(R u57 Z2921 57),(R (R Z4926 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5134 u86 86),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u14 Z1510 14),(R Z7133 u46 46),(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u109 Z2428 109),Z3368⟩,⟨⟨(R u68 Z367 68),Z5744,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1818,(R Z7586 u92 92),Z1818,Z1818⟩,Z2667,Z3719⟩,⟨⟨(R u14 Z669 14),Z6110,(R u14 Z669 14),(R u14 Z669 14)⟩,Z2007,(R u117 Z2780 117),(R (R Z4085 u15 15) u79 79)⟩,⟨⟨Z1101,Z6733,Z1101,Z1101⟩,Z2207,(R u57 Z2952 57),(R (R Z4974 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5282,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1634 96),(R (R Z7277 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R (R Z2477 u46 46) u64 64),Z3471⟩,⟨⟨(R u65 Z428 65),(R Z5783 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u68 Z1859 68),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2694,Z3780⟩,⟨⟨(R Z885 u26 26),(R Z6250 u92 92),(R Z885 u26 26),(R Z885 u26 26)⟩,Z2038,(R u53 Z2822 53),Z4551⟩,⟨⟨Z1182,(R (R (R Z6838 u64 64) u92 92) u128 128),Z1182,Z1182⟩,Z2242,(R Z3073 u64 64),(R (R Z5003 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5026 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u92 92),(R (R Z6958 u64 64) u128 128),(R (R u90 (R Z1338 u89 89) 90) u92 92),(R (R u90 (R Z1338 u89 89) 90) u92 92)⟩,(R Z2290 u106 106),Z3203⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z5567,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1720,(R (R Z7422 u64 64) u128 128),Z1720,Z1720⟩,(R u121 (R u117 Z2550 117) 121),Z3587⟩,⟨⟨(R u4 Z555 4),Z5858,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1924,(R (R Z7807 u64 64) u128 128),Z1924,Z1924⟩,(R u53 Z2726 53),Z3837⟩,⟨⟨(R u4 Z984 4),(R (R Z6398 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2068,Z2904,(R (R (R Z4909 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5049 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1471,(R (R Z7052 u64 64) u128 128),Z1471,Z1471⟩,(R (R u109 Z2347 109) u125 125),Z3317⟩,⟨⟨(R u4 Z339 4),Z5700,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1788,(R Z7475 u46 46),Z1788,Z1788⟩,Z2634,Z3677⟩,⟨⟨(R u109 Z644 109),Z5990,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1972,(R (R (R Z7850 u46 46) u64 64) u128 128),Z1972,Z1972⟩,(R (R u117 Z2752 117) u125 125),Z3880⟩,⟨⟨(R u117 Z1064 117),(R (R Z6670 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2138,(R u57 Z2927 57),(R (R Z4931 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5164 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R (R Z7157 u64 64) u128 128),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,Z2435,Z3390⟩,⟨⟨(R u68 Z377 68),Z5748,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2672,Z3750⟩,⟨⟨(R u14 Z773 14),Z6150,(R u14 Z773 14),(R u14 Z773 14)⟩,Z2012,(R u117 Z2785 117),(R (R Z4102 u15 15) u79 79)⟩,⟨⟨Z1135,(R (R Z6747 u64 64) u128 128),Z1135,Z1135⟩,Z2216,(R u121 (R u90 Z2976 90) 121),(R (R Z4978 u15 15) u79 79)⟩⟩,⟨⟨⟨Z199,Z5303,Z199,Z199⟩,⟨(R u96 (R Z1653 u92 92) 96),(R (R Z7292 u64 64) u128 128),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,Z2484,Z3493⟩,⟨⟨(R u14 Z447 14),Z5797,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u68 Z1864 68),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2703,Z3787⟩,⟨⟨(R Z913 u86 86),Z6274,(R Z913 u86 86),(R Z913 u86 86)⟩,Z2044,(R u117 Z2836 117),Z4604⟩,⟨⟨Z1205,(R (R Z6855 u64 64) u128 128),Z1205,Z1205⟩,Z2247,Z3092,(R (R Z5008 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5037 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R (R Z6991 u64 64) u92 92) u128 128),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩,(R Z2294 u106 106),Z3211⟩,⟨⟨Z291,Z5573,Z291,Z291⟩,⟨Z1735,(R Z7439 u92 92),Z1735,Z1735⟩,Z2581,Z3613⟩,⟨⟨(R u4 Z563 4),Z5865,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1948 u46 46),(R (R Z7822 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2735 53),Z3860⟩,⟨⟨(R u4 Z990 4),(R Z6554 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2076,(R Z2909 u128 128),(R (R (R Z4914 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5053 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1481,(R Z7071 u92 92),Z1481,Z1481⟩,(R (R Z2400 u78 78) u106 106),Z3337⟩,⟨⟨(R u4 Z346 4),Z5719,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1802,(R (R (R Z7485 u46 46) u64 64) u128 128),Z1802,Z1802⟩,Z2646,Z3691⟩,⟨⟨(R u14 Z654 14),Z6010,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1977,(R u53 Z2756 53),Z3884⟩,⟨⟨(R Z1070 u86 86),(R (R Z6686 u64 64) u128 128),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R Z2158 u46 46),(R u121 Z2933 121),(R (R Z4935 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5184 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1581 96),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2444,Z3422⟩,⟨⟨Z387,(R Z5760 u106 106),Z387,Z387⟩,⟨(R u4 Z1836 4),(R (R Z7666 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2678,Z3759⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z6166 u64 64) u128 128),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z2026,(R u53 Z2808 53),(R (R Z4109 u15 15) u79 79)⟩,⟨⟨Z1160,(R (R Z6778 u64 64) u128 128),Z1160,Z1160⟩,Z2224,(R u57 Z3000 57),(R (R Z4995 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5529,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R Z7331 u64 64) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,Z2493,Z3503⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5811,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u53 Z1881 53),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u53 Z1881 53),(R u53 Z1881 53)⟩,Z2709,Z3801⟩,⟨⟨(R u91 Z952 91),(R (R Z6290 u64 64) u128 128),(R u91 Z952 91),(R u91 Z952 91)⟩,Z2052,(R u117 Z2846 117),Z4619⟩,⟨⟨(R u96 Z1217 96),(R (R Z6873 u64 64) u128 128),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2256,(R (R Z3102 u92 92) u123 123),(R (R (R Z5012 u15 15) u79 79) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5041 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R Z7021 u64 64) u128 128),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,(R u109 Z2328 109),(R Z3233 u64 64)⟩,⟨⟨Z323,Z5586,Z323,Z323⟩,⟨Z1761,(R (R Z7452 u64 64) u128 128),Z1761,Z1761⟩,Z2600,Z3642⟩,⟨⟨(R u68 Z577 68),Z5869,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1954,(R (R Z7831 u64 64) u128 128),Z1954,Z1954⟩,(R u117 Z2740 117),Z3866⟩,⟨⟨(R u68 Z1008 68),Z6634,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2080,(R u57 Z2916 57),(R (R (R Z4918 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5063 u86 86) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7087,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2409,Z3353⟩,⟨⟨(R u4 Z353 4),Z5735,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1813,(R (R Z7530 u64 64) u128 128),Z1813,Z1813⟩,(R Z2661 u123 123),Z3708⟩,⟨⟨(R u14 Z660 14),(R (R Z6026 u64 64) u128 128),(R u14 Z660 14),(R u14 Z660 14)⟩,Z1988,(R u53 Z2760 53),(R (R Z4055 u15 15) u79 79)⟩,⟨⟨Z1087,(R (R Z6706 u64 64) u128 128),Z1087,Z1087⟩,Z2189,(R u57 Z2947 57),(R (R (R Z4969 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5225 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1588 96),(R Z7191 u92 92),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2461,Z3428⟩,⟨⟨(R u65 Z415 65),(R Z5776 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1851 68),(R (R Z7681 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2684,Z3763⟩,⟨⟨(R u65 Z843 65),Z6222,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2030,(R u53 Z2818 53),(R (R Z4116 u15 15) u79 79)⟩,⟨⟨Z1167,(R (R Z6792 u64 64) u128 128),Z1167,Z1167⟩,(R Z2236 u123 123),(R u57 Z3011 57),(R (R Z4999 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5542 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u65 Z1689 65),(R (R Z7361 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2503 u128 128),Z3540⟩,⟨⟨(R u91 Z522 91),Z5839,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u117 Z1900 117),(R Z7759 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2715,Z3823⟩,⟨⟨(R u91 Z961 91),Z6322,(R u91 Z961 91),(R u91 Z961 91)⟩,Z2057,Z2878,Z4680⟩,⟨⟨(R u57 Z1253 57),(R (R Z6882 u64 64) u128 128),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2273,(R u57 (R u53 Z3123 53) 57),(R (R (R Z5017 u15 15) u79 79) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21005 ok21005)
