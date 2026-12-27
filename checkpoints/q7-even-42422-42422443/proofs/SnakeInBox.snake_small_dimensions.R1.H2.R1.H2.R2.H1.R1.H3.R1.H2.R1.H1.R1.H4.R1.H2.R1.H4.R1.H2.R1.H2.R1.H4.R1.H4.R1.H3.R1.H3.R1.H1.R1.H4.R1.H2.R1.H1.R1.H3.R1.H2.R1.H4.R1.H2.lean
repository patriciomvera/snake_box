import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s31327 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98959536390151) (lf 8560118003799113007142) (lf 90117)) (node (lf 10846892702916925472774) (lf 8412499010814847860766) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 8855473103149164445786) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205353373736) (lf 122058408296460) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624254603) (lf 963865986695086126) (lf 999917878491414608) (lf 13624254603)) (node (lf 103915460059277) (lf 8412526040109193527340) (lf 103915460059277) (lf 103915460059277)) (node (lf 999913480043151502) (lf 1022435872601735188) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 909359) (lf 990900779202691086) (lf 909359) (lf 909359))) (node (node (lf 12013707411) (lf 1080981567239487574) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 9150548926545760272430) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332377) (lf 1022431476434206768) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147479) (lf 122055723302932) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618172539877081226) (lf 1008905279020367900) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224218816401005428890) (lf 8855446063959214129210) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025179345) (lf 5460875833932270125068) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195173) (lf 7674638256163890004000) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 131948911755271) (lf 120958090723376) (lf 1597579)) (node (lf 3825541159) (lf 8043618172535514284062) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 1022405085738827788) (lf 13758980291) (lf 13758980291)) (node (lf 9150634525732254580904) (lf 5903624714399380570126) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112709673787531) (lf 98964972666932) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 8412679162496524402732) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 124809469181978) (lf 14027432081) (lf 14027432081)) (node (lf 16175177937) (lf 7969687075554907602964) (lf 16175177937) (lf 16175177937))) (node (node (lf 83572884127876) (lf 1035953265466703877) (lf 83572884127876) (lf 83572884127876)) (node (lf 103915996995749) (lf 8486340042399976734772) (lf 103915996995749) (lf 103915996995749)) (node (lf 1117012018962432152) (lf 107764756799556) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130777) (lf 720660606935629850) (lf 16712130777) (lf 16712130777))) (node (node (lf 122606352326811) (lf 1008918473160097820) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416589985) (lf 8486466156383682871372) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 666609714825691148) (lf 843875) (lf 843875)) (node (lf 3178809) (lf 1044938478381236256) (lf 3178809) (lf 3178809)))) (node (node (node (lf 581639) (lf 981871589111578654) (lf 999917876880801848) (lf 581639)) (node (lf 15637815465) (lf 1035914782559600670) (lf 15637815465) (lf 15637815465)) (node (lf 486432745389064204) (lf 1022398488803180558) (lf 486432745389064204) (lf 486432745389064204)) (node (lf 1958115) (lf 999883789201260558) (lf 1958115) (lf 1958115))) (node (node (lf 11745239183) (lf 963872580610506759) (lf 11745239183) (lf 11745239183)) (node (lf 1071953480082833550) (lf 9150666019036560490540) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569923) (lf 138003474546720) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 6493992585651732906004) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 963857187447488540) (lf 5973155865) (lf 5973155865)) (node (lf 1515687) (lf 8412724202890844700724) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675210) (lf 124808529051710) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 966718) (lf 828746997992718362) (lf 966718) (lf 966718))) (node (node (lf 10625756950164884619280) (lf 1117010363385823260) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042086981) (lf 1080983764853276756) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 990876589812301836) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 999917875270189088) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253521) (lf 918828890909671468) (lf 122059078811710) (lf 1253521)) (node (lf 12550758539) (lf 8855446048566051340318) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 138003608616974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 990883187016384526) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436219409) (lf 1035940073407561804) (lf 5436219409) (lf 5436219409)) (node (lf 11879702697) (lf 918829987132964910) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881991) (lf 1044959919126413348) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131109) (lf 999895884231999508) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738724379) (lf 1116987273641295900) (lf 50031738724379) (lf 50031738724379)) (node (lf 2039993) (lf 1026922976333430842) (lf 2039993) (lf 2039993)) (node (lf 123710025162911) (lf 1044959921408114758) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326217) (lf 999913476820959258) (lf 3326217) (lf 3326217))) (node (node (lf 29140078370853) (lf 6641602572536254922782) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 9150566962934502342742) (lf 15503794375) (lf 15503794375)) (node (lf 9076870067985174806694) (lf 999889286625263628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309929) (lf 122058408493092) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548871) (lf 8926167068) (lf 122056931262502) (lf 548871)) (node (lf 10847144907794593103878) (lf 6862999530218191224862) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012103) (lf 8855464099248444571744) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 122055186432012) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476885643) (lf 981880382318559239) (lf 127558248792168) (lf 11476885643)) (node (lf 103915728511117) (lf 8486340038001930223660) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978770662473870) (lf 1044959918052671508) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958119) (lf 990910674807488526) (lf 1958119) (lf 1958119))) (node (node (lf 1728659) (lf 1008926169741606919) (lf 1728659) (lf 1728659)) (node (lf 1466515) (lf 8412724199592309817390) (lf 1466515) (lf 1466515)) (node (lf 66526963769369) (lf 1044959919931719728) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 999907978860085268) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888187405) (lf 1116991671687872540) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 9150611983537613340730) (lf 12685058221) (lf 12685058221)) (node (lf 15101321377) (lf 6493893502061884063756) (lf 15101321377) (lf 15101321377)) (node (lf 3326245) (lf 846777895753285664) (lf 3326245) (lf 3326245)))) (node (node (node (lf 873787397950750852) (lf 783713199668314117) (lf 990910677089189936) (lf 873787397950750852)) (node (lf 7046766629) (lf 8855274911780210950174) (lf 7046766629) (lf 7046766629)) (node (lf 1794251) (lf 1022418279878557708) (lf 1794251) (lf 1794251)) (node (lf 892971) (lf 666610814337318926) (lf 892971) (lf 892971))) (node (node (lf 918813498284261508) (lf 981883680853491719) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994319) (lf 8265123224305089069100) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206673) (lf 1022408385615937568) (lf 15101206673) (lf 15101206673)) (node (lf 132506789224625) (lf 6051252713483388846100) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302681) (lf 1117018060839911524) (lf 1302681) (lf 1302681)) (node (lf 134702859493557) (lf 963869282075836468) (lf 134702859493557) (lf 134702859493557)) (node (lf 6107578442) (lf 124808529936464) (lf 6107578442) (lf 6107578442)) (node (lf 136905641238745) (lf 990879889286758426) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671579279) (lf 1117004865827602460) (lf 10671579279) (lf 10671579279)) (node (lf 103366442483872) (lf 9150566957436944203852) (lf 103366442483872) (lf 103366442483872)) (node (lf 1892579) (lf 990873291277369356) (lf 1892579) (lf 1892579)) (node (lf 3309881) (lf 122056528609312) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598023) (lf 1026907585385365534) (lf 14765490238) (lf 598023)) (node (lf 3154485291) (lf 8265105202209998159902) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 1022408384407977998) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859787) (lf 6789122473134578204686) (lf 1859787) (lf 1859787))) (node (node (lf 11745353871) (lf 1026922978548154426) (lf 11745353871) (lf 11745353871)) (node (lf 62125695688745) (lf 8043591159733843034158) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972254741) (lf 1022408385884373028) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 7231862348601457147924) (lf 2023651) (lf 2023651))) (node (node (lf 1777817) (lf 1080950779503951900) (lf 1777817) (lf 1777817)) (node (lf 135252279705766) (lf 8855473082258443518004) (lf 135252279705766) (lf 135252279705766)) (node (lf 9224371956382669815962) (lf 16846143550) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2040049) (lf 103364428283930) (lf 2040049) (lf 2040049))) (node (node (lf 15100813471) (lf 1117012562409111580) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311491) (lf 1080987063388209236) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 6493974566855176880140) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260753) (lf 846768000416923684) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646745) (lf 1026915281966759980) (lf 122060286918718) (lf 1646745)) (node (lf 24741897609229) (lf 9150611968144450551838) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966988999) (lf 1022407285298987028) (lf 14966988999) (lf 14966988999)) (node (lf 7315497005) (lf 7674638246268285353998) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940559) (lf 123151745449991) (lf 14026940559) (lf 14026940559)) (node (lf 11879686289) (lf 8855355985369596788782) (lf 11879686289) (lf 11879686289)) (node (lf 14967038163) (lf 1022425978204897318) (lf 14967038163) (lf 14967038163)) (node (lf 958549) (lf 990893083023835156) (lf 958549) (lf 958549))) (node (node (lf 102815008776339) (lf 963865983540641820) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622809) (lf 8043744288718243676218) (lf 16711622809) (lf 16711622809)) (node (lf 14967070879) (lf 138003474939984) (lf 14967070879) (lf 14967070879)) (node (lf 3162383) (lf 1044957169676255258) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 8043555122140730982430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 9150593984532266614870) (lf 15503909063) (lf 15503909063)) (node (lf 57731273498665) (lf 792710504392294412) (lf 57731273498665) (lf 57731273498665)) (node (lf 3187075) (lf 999906880422182948) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 123154228576284) (lf 828759092620623920) (lf 286739)) (node (lf 11745419427) (lf 8264952079822667284510) (lf 11745419427) (lf 11745419427)) (node (lf 14564335817) (lf 9150666047623862812768) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803301) (lf 999907978323214348) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 24740957921293) (lf 1026916379263352839) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 7896125292435443646508) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 1022418280818081818) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 6051225691885624573972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004497941) (lf 1035947767908483079) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579237) (lf 8486529190285791756334) (lf 31339638579237) (lf 31339638579237)) (node (lf 103972048137830297449857048) (lf 1022424879901212728) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023655) (lf 999917874464882708) (lf 2023655) (lf 2023655))) (node (node (lf 17594132365324) (lf 981886979388424220) (lf 17594132365324) (lf 17594132365324)) (node (lf 4228341791) (lf 963882476215369804) (lf 4228341791) (lf 4228341791)) (node (lf 15101305041) (lf 990869992742436876) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 990893083829141536) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 810734797835190279) (lf 120958897029176) (lf 303109)) (node (lf 11342766245) (lf 8265060166213724373022) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1022425976460066828) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 5903651735997144842254) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 1035926877187244037) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 8412724198492798189612) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855446076609772716176) (lf 124807187529760) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 846764700808249364) (lf 958547) (lf 958547))) (node (node (lf 1761439) (lf 1080990361923141639) (lf 1761439) (lf 1761439)) (node (lf 103915996881045) (lf 8043744285419708792884) (lf 103915996881045) (lf 103915996881045)) (node (lf 50033282596890) (lf 15235514556) (lf 50033282596890) (lf 50033282596890)) (node (lf 16711884985) (lf 999889287564787738) (lf 16711884985) (lf 16711884985))) (node (node (lf 999887088878043278) (lf 125351037141020) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13624713411) (lf 981902372551442516) (lf 13624713411) (lf 13624713411)) (node (lf 4280131071041755430980) (lf 6125012663782550487052) (lf 4280131071041755430980) (lf 4280131071041755430980)) (node (lf 3350935) (lf 990899680899006496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598033) (lf 1080950779503951877) (lf 120960239239248) (lf 598033)) (node (lf 11745468587) (lf 9150548917749667250206) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 124807187382286) (lf 130306155323533) (lf 130306155323533)) (node (lf 1663147) (lf 990879888481452046) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 1116994971095728186) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 837765193840148526) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 522464291522641940) (lf 124807187562532) (lf 522464291522641940) (lf 522464291522641940)) (node (lf 2056403) (lf 747678906165018644) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 837764092583575580) (lf 12416458905) (lf 12416458905)) (node (lf 1405154423310975000) (lf 7896125300132025040954) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15034196186) (lf 124809335308356) (lf 15034196186) (lf 15034196186)) (node (lf 3162371) (lf 122058408411162) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 1117015860944044060) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 1117018059967332436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 4353927054535982596166) (lf 7305631306099873546252) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 3211609) (lf 990888686051000356) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1006739467) (lf 1116987274514333740) (lf 8560226106682844512324) (lf 1006739467)) (node (lf 3984712917445207425036) (lf 7895990184446622285868) (lf 3984712917445207425036) (lf 3984712917445207425036)) (node (lf 16040730767) (lf 1022418280415428628) (lf 16040730767) (lf 16040730767)) (node (lf 15906676941) (lf 999900281875922958) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 131950321729620) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 1026916379263664174) (lf 16174686353) (lf 16174686353)) (node (lf 16577716439) (lf 124809469280294) (lf 16577716439) (lf 16577716439)) (node (lf 7852433461) (lf 882808890990297108) (lf 7852433461) (lf 7852433461))) (node (node (lf 120409073901723) (lf 1035923578652311580) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820228122) (lf 8855401027962940342330) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332287299617) (lf 124809335472216) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277077) (lf 846766900636844064) (lf 3277077) (lf 3277077))) (node (node (lf 125906229469349) (lf 8855211861385427648542) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416071) (lf 8855473100950141190230) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 846777894411108364) (lf 66528037642341) (lf 66528037642341)) (node (lf 86870344319004) (lf 122060555976740) (lf 86870344319004) (lf 86870344319004))))) (node (node (node (node (lf 1204357) (lf 126452763508764) (lf 8560118009296671146032) (lf 1204357)) (node (lf 1035923583082487970) (lf 9150395795362336374814) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 5167996995) (lf 1022395190134030348) (lf 5167996995) (lf 5167996995)) (node (lf 136904835899561) (lf 999917873928011788) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 80999653353768227677749252) (lf 1116988374025961518) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1026915279752036396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716473473078722576) (lf 1022431474957811738) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194345) (lf 846761402273316884) (lf 16175194345) (lf 16175194345))) (node (node (lf 83418980732527781374738436) (lf 1035951068523839584) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 522448346657734676) (lf 9150620984139798331438) (lf 522448346657734676) (lf 522448346657734676)) (node (lf 136903762043033) (lf 124809335210040) (lf 136903762043033) (lf 136903762043033)) (node (lf 545000433883349080) (lf 6125039693076896153626) (lf 545000433883349080) (lf 545000433883349080))) (node (node (lf 34636831121423) (lf 1080966172666970140) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685090977) (lf 1080976068271833164) (lf 12685090977) (lf 12685090977)) (node (lf 15101272225) (lf 6124985642184786214924) (lf 15101272225) (lf 15101272225)) (node (lf 3244337) (lf 936852087324147744) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 86870344761374) (lf 999906881764360248) (lf 1351813)) (node (lf 11879653541) (lf 963857187447930910) (lf 11879653541) (lf 11879653541)) (node (lf 486432745389113412) (lf 124809334849548) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 1941731) (lf 846761401870663694) (lf 1941731) (lf 1941731))) (node (node (lf 9961448981879765196806) (lf 918836587491065914) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 792729753094504590) (lf 8486529189186280128556) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 6107619411) (lf 1022431475360464928) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 7969714097152671875092) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 783713199668314140) (lf 3825410069) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 9150548929844295155764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733439131) (lf 16846143676) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056379) (lf 792718200973688858) (lf 2056379) (lf 2056379))) (node (node (lf 53328528777241) (lf 1008923970718318620) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 1080981565829988436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644037) (lf 693631312589963276) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260741) (lf 7969930276531855818784) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187973) (lf 1116979577059786759) (lf 14899970236) (lf 1187973)) (node (lf 11745452195) (lf 8855419026968287068190) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 1022435872199081998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 925805) (lf 846767998940528654) (lf 925805) (lf 925805))) (node (node (lf 3288473613) (lf 963882479369502796) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 8412553062806469427246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 64877092331602) (lf 1022431475628900388) (lf 64877092331602) (lf 64877092331602)) (node (lf 1728691) (lf 792714902438805524) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 1008900880973791260) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515701) (lf 9150503897146556252218) (lf 1515701) (lf 1515701)) (node (lf 123710025195735) (lf 1022435875957178438) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 120956614328346) (lf 3211529) (lf 3211529))) (node (node (lf 12013887651) (lf 1080990361923141660) (lf 12013887651) (lf 12013887651)) (node (lf 12027664485213765386246) (lf 8265123247394833252438) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805324288199) (lf 999887087601975308) (lf 135805324288199) (lf 135805324288199)) (node (lf 3318163) (lf 999900283352317988) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1812062219) (lf 837765192095219719) (lf 990910678565584966) (lf 1812062219)) (node (lf 97318390292645) (lf 7527082324569524437036) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966907023) (lf 124804502372372) (lf 14966907023) (lf 14966907023)) (node (lf 7584211047) (lf 972855590743687182) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 1008923973201428566) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 8265105211006091182126) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348821) (lf 103365904982064) (lf 53332287348821) (lf 53332287348821)) (node (lf 136355885383860) (lf 122058408362004) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 981871590588432522) (lf 918833285130780700) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103916399583387) (lf 8855419042361449857082) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332220182560) (lf 16846143708) (lf 53332220182560) (lf 53332220182560)) (node (lf 3211553) (lf 999890387479085088) (lf 3211553) (lf 3211553))) (node (node (lf 8412526037914533249156) (lf 783713202218582046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 8855446081551400173658) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 103363488759820) (lf 66527500738601) (lf 66527500738601)) (node (lf 95666437472284) (lf 846773498109362214) (lf 95666437472284) (lf 95666437472284)))))) (node (node (node (node (node (lf 90119) (lf 102263507337244) (lf 103365233590310) (lf 90119)) (node (lf 88859811084653856798556166) (lf 8486285987109820284958) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 9150621008329054142554) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 1044938477039058956) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403045515) (lf 963865983540641799) (lf 8560262142076933308496) (lf 10403045515)) (node (lf 103915728511141) (lf 9150395803058917769260) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071971074081079438) (lf 124809334915092) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194343) (lf 999907978457432078) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 1117010364258517078) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 8265123225404600696878) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865737) (lf 1022435874480783408) (lf 66526426865737) (lf 66526426865737)) (node (lf 974951) (lf 1044916484390240276) (lf 974951) (lf 974951))) (node (node (lf 18143888236565) (lf 1026919677798285340) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126002723126591642) (lf 9150593969139103825978) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321433) (lf 5903597691702104670220) (lf 15101321433) (lf 15101321433)) (node (lf 3227941) (lf 990888685782564896) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 136347495137287) (lf 122057602351152) (lf 1335443)) (node (lf 7046766631) (lf 8264979101420431556638) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 1022407284762116108) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052579047833768) (lf 6051198666989325418510) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112711552835723) (lf 963869285229969460) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994347) (lf 8486466138791496826924) (lf 34637904994347) (lf 34637904994347)) (node (lf 15101206729) (lf 138003608715290) (lf 15101206729) (lf 15101206729)) (node (lf 16175177905) (lf 990876590349172756) (lf 16175177905) (lf 16175177905))) (node (node (lf 810731505810817156) (lf 1035953267547095140) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995733) (lf 8855274923874838855732) (lf 103915996995733) (lf 103915996995733)) (node (lf 9150593986187843141784) (lf 124807724630084) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775456473) (lf 7305631313796454940698) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805829775) (lf 1026932871938015260) (lf 10805829775) (lf 10805829775)) (node (lf 1515697) (lf 8855401037858544992332) (lf 1515697) (lf 1515697)) (node (lf 811075) (lf 7231790286609372577804) (lf 811075) (lf 811075)) (node (lf 3211577) (lf 936836688792502304) (lf 3211577) (lf 3211577)))) (node (node (node (lf 139271) (lf 981871586225405959) (lf 122060556140600) (lf 139271)) (node (lf 15637881001) (lf 1080950779504394270) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301387) (lf 1022401787338113038) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056431) (lf 6051252710184853962766) (lf 2056431) (lf 2056431))) (node (node (lf 96217938911371) (lf 981886979388424199) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071952929991475342) (lf 6862999539014284247086) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14698569875) (lf 124809469231136) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 6789140490831622602772) (lf 2007251) (lf 2007251))) (node (node (lf 1253525) (lf 1008893184392282140) (lf 1253525) (lf 1253525)) (node (lf 2023609) (lf 8486511179185817124916) (lf 2023609) (lf 2023609)) (node (lf 9224371956933029675162) (lf 124809065988158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 901182) (lf 7969822186842263846938) (lf 901182) (lf 901182))) (node (node (lf 10625756950164750401552) (lf 1008926169741606940) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97926090784102505085681668) (lf 1117012562409111636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229124) (lf 999883789067042828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293511) (lf 122060555943968) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384593) (lf 94566926155820) (lf 120960238354494) (lf 1384593)) (node (lf 6862972516324592599178) (lf 9150593953745941037086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 1044959917650018318) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 999890386271125518) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956877) (lf 1080976069681348684) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 7896125293534955274286) (lf 11879702673) (lf 11879702673)) (node (lf 14967054551) (lf 1022413883576811558) (lf 14967054551) (lf 14967054551)) (node (lf 8121131093) (lf 846777894947979284) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738740763) (lf 810743593928343580) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622825) (lf 1035930175722389562) (lf 16711622825) (lf 16711622825)) (node (lf 15101321375) (lf 972891875365814352) (lf 15101321375) (lf 15101321375)) (node (lf 3178765) (lf 990910675612794906) (lf 3178765) (lf 3178765))) (node (node (lf 55528894341157) (lf 6862963501421172195358) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036163) (lf 8412724221582542372950) (lf 14430036163) (lf 14430036163)) (node (lf 1908841) (lf 747674508118507532) (lf 1908841) (lf 1908841)) (node (lf 3342697) (lf 120957285416996) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155659) (lf 117656670355484) (lf 999907980068044838) (lf 155659)) (node (lf 11342766243) (lf 7527082316872943042590) (lf 11342766243) (lf 11342766243)) (node (lf 14027399365) (lf 9150612004428334268512) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404841) (lf 1044912086343729164) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624369291) (lf 1008901982968873006) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577741) (lf 8855274919476792344620) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1022405086678351898) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 999917874062229518) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 1026940570734198874) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 8486511175887282241582) (lf 12550824099) (lf 12550824099)) (node (lf 103971162662587912732344344) (lf 103366441852984) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130775) (lf 990906277163565076) (lf 16712130775) (lf 16712130775))) (node (node (lf 17594132414484) (lf 918836583665713180) (lf 17594132414484) (lf 17594132414484)) (node (lf 103916332548268) (lf 8855473085556978401338) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709890961617) (lf 846754804666581004) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162407) (lf 828750296527601696) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 783713205506916382) (lf 999917876343930928) (lf 1089541)) (node (lf 3825606697) (lf 9150422816960100646942) (lf 3825606697) (lf 3825606697)) (node (lf 1663115) (lf 103363489062924) (lf 1663115) (lf 1663115)) (node (lf 909411) (lf 7231790287708884205582) (lf 909411) (lf 909411))) (node (node (lf 7527046280383705464964) (lf 1008905281503756340) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 8412697176895033917484) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948497) (lf 1022413883174158368) (lf 16174948497) (lf 16174948497)) (node (lf 16174948529) (lf 6125039689778361270292) (lf 16174948529) (lf 16174948529))) (node (node (lf 1761433) (lf 1117018059967332359) (lf 1761433) (lf 1761433)) (node (lf 101716973625493) (lf 1008905279020630068) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107578394) (lf 118759873077336) (lf 6107578394) (lf 6107578394)) (node (lf 136905641107641) (lf 999887088541499418) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14966579355) (lf 117653516222492) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 9150593979034708475980) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 999880490532110348) (lf 1859779) (lf 1859779)) (node (lf 3326265) (lf 1044923081460006944) (lf 3326265) (lf 3326265)))) (node (node (node (lf 204805) (lf 1035914782559158277) (lf 14899707966) (lf 204805)) (node (lf 3959791659) (lf 8412679154799943008286) (lf 3959791659) (lf 3959791659)) (node (lf 114912724033677) (lf 1022413881966198798) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 846764700405596174) (lf 1859755) (lf 1859755))) (node (node (lf 783713206245908618) (lf 1035930177802911802) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 62125695688721) (lf 8264952088618760306734) (lf 62125695688721) (lf 62125695688721)) (node (lf 522465940991524932) (lf 1022413883442593828) (lf 522465940991524932) (lf 522465940991524932)) (node (lf 2023635) (lf 7969732111551181389844) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 1116979577059786780) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 9150620987438333214772) (lf 1515577) (lf 1515577)) (node (lf 123709890977997) (lf 1022425980218163268) (lf 123709890977997) (lf 123709890977997)) (node (lf 2040033) (lf 936852086921494554) (lf 2040033) (lf 2040033))) (node (node (lf 1008894837821472912) (lf 1026943867054456860) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840344261) (lf 1117015860944044116) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 6789122472035066576908) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293521) (lf 6789194542823244169252) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1646761) (lf 1035922479140667397) (lf 14899970110) (lf 1646761)) (node (lf 26941055082509) (lf 8855473070163815612446) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027382927) (lf 1022408384810631188) (lf 14027382927) (lf 14027382927)) (node (lf 16175177957) (lf 990888684574605326) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715085) (lf 125353251864660) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 963865983540953134) (lf 16174686381) (lf 16174686381)) (node (lf 14430134471) (lf 1022431475763118118) (lf 14430134471) (lf 14430134471)) (node (lf 958517) (lf 999900282278576148) (lf 958517) (lf 958517))) (node (node (lf 120407194820755) (lf 981880382318559260) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 8265105217603160948794) (lf 1531963) (lf 1531963)) (node (lf 14967038111) (lf 124809469624400) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 6125057710773940551712) (lf 3244303) (lf 3244303))) (node (node (lf 125905692565667) (lf 8264916051025648255006) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575462789314) (lf 8486529212276024311894) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642343) (lf 7674638245168773726220) (lf 66528037642343) (lf 66528037642343)) (node (lf 3219847) (lf 999907979933827108) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 123151744991239) (lf 7674674293757002055728) (lf 548899)) (node (lf 127005338427555) (lf 8412526032412612132894) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 9150621013826612281444) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 990906276626694156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42333143965709) (lf 1035923578652311557) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 8265060173910305767468) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192721) (lf 103364428587034) (lf 62128917192721) (lf 62128917192721)) (node (lf 508967238281003088) (lf 6125012668180596998164) (lf 508967238281003088) (lf 508967238281003088))) (node (node (lf 46732801155093) (lf 1080983766262743130) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 8855464071760653877294) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622509769) (lf 1022425979412856888) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023639) (lf 122060555845652) (lf 2023639) (lf 2023639))) (node (node (lf 1302559) (lf 1008908577555300380) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1008918473160163404) (lf 4228243487) (lf 4228243487)) (node (lf 123709890896033) (lf 999877191997177868) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326247) (lf 999900283083882528) (lf 3326247) (lf 3326247)))) (node (node (node (lf 565253) (lf 837756401035460638) (lf 122058408656952) (lf 565253)) (node (lf 11879653543) (lf 8486421095098641645598) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 1022431474018287628) (lf 44535388921869) (lf 44535388921869)) (node (lf 614443) (lf 6125012664882062114830) (lf 614443) (lf 614443))) (node (node (lf 81604190059559036492267526) (lf 1035926879268028468) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221927) (lf 8486511174787770613804) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 138001327063072) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 720657308400746516) (lf 974947) (lf 974947))) (node (node (lf 117658348617874) (lf 1117019160351539302) (lf 117658348617874) (lf 117658348617874)) (node (lf 6936804533563976614036) (lf 8265105214304626065460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610379350227) (lf 16846127292) (lf 122610379350227) (lf 122610379350227)) (node (lf 136904835801273) (lf 747682204699901978) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1318945) (lf 126450682986524) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1008923970718318676) (lf 14161584323) (lf 14161584323)) (node (lf 4280131071041755430948) (lf 6493947545257412608012) (lf 4280131071041755430948) (lf 4280131071041755430948)) (node (lf 3178821) (lf 999906880153747488) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335897) (lf 1080950780913909790) (lf 122059750867024) (lf 335897)) (node (lf 11611234467) (lf 8265123216608507674654) (lf 11611234467) (lf 11611234467)) (node (lf 130306960629957) (lf 1022424877082640398) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023323630321834) (lf 999887087736193038) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473615) (lf 1116994970222804999) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795126824) (lf 7896044228741662457902) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 522465940991410196) (lf 124805576114212) (lf 522465940991410196) (lf 522465940991410196)) (node (lf 2056371) (lf 999890386673778708) (lf 2056371) (lf 2056371))) (node (node (lf 14563942553) (lf 94563637493788) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 8043699252721969889338) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123160135155916) (lf 124809469526084) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195139) (lf 1044938477978583066) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 1035953265466703900) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 1080990361923141716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 4353927054535982596134) (lf 7674566187574735667212) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 3227993) (lf 999895885305741348) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1812045835) (lf 810743599364210734) (lf 990910678431367236) (lf 1812045835)) (node (lf 486415151055323148) (lf 8043564137036567134252) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 14966939847) (lf 103364025933844) (lf 14966939847) (lf 14966939847)) (node (lf 15906676909) (lf 103363622977550) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 136348368306260) (lf 14027071633) (lf 14027071633)) (node (lf 8855234388183685070992) (lf 1080959575597416494) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16577650887) (lf 138003608813606) (lf 16577650887) (lf 16577650887)) (node (lf 16712114405) (lf 936852086518841364) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073868947) (lf 1080959575597105180) (lf 120409073868947) (lf 120409073868947)) (node (lf 32438948806682) (lf 9150548933142830039098) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510280784) (lf 124809469689944) (lf 6510280784) (lf 6510280784)) (node (lf 3293461) (lf 990882088712699936) (lf 3293461) (lf 3293461))) (node (node (lf 125906229502117) (lf 9150359766565317345310) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 9150621006130030886998) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 7305739392490930634764) (lf 62129454227529) (lf 62129454227529)) (node (lf 94566925828124) (lf 1044956070835716132) (lf 94566925828124) (lf 94566925828124))))) (node (node (node (node (lf 1335429) (lf 126450682527751) (lf 103365904678960) (lf 1335429)) (node (lf 1384489) (lf 7527109338470707314718) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 666609717308719116) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579048063176) (lf 122060555780108) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000833945388945089052676) (lf 1116988373152940039) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 1116987273641623596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432137) (lf 1022435873004388378) (lf 14027432137) (lf 14027432137)) (node (lf 16175194321) (lf 693635710636474388) (lf 16175194321) (lf 16175194321))) (node (node (lf 83418980840616371656237060) (lf 1035951066443415559) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 522446697188851732) (lf 9150666020136072118318) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 1117015867454570696) (lf 124809469427768) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 545000433883349048) (lf 6493974574551758274586) (lf 545000433883349048) (lf 545000433883349048))) (node (node (lf 34636696870927) (lf 1116994970222805020) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 1117004865827668044) (lf 1548473) (lf 1548473)) (node (lf 15101206689) (lf 6493920523659648335884) (lf 15101206689) (lf 15101206689)) (node (lf 3260721) (lf 972880884343177248) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1613957) (lf 86867055984647) (lf 999907981276004408) (lf 1613957)) (node (lf 12416524453) (lf 981871586225848350) (lf 12416524453) (lf 12416524453)) (node (lf 360330306353922060) (lf 138003474382860) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 2056429) (lf 693632412101591054) (lf 2056429) (lf 2056429))) (node (node (lf 9731956875) (lf 102263507550266) (lf 9731956875) (lf 9731956875)) (node (lf 1071953480082866342) (lf 8855464070661142249516) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698602707) (lf 972865487086747680) (lf 14698602707) (lf 14698602707)) (node (lf 531488534281470002) (lf 990879888884105236) (lf 531488534281470002) (lf 531488534281470002))) (node (node (lf 5972893717) (lf 810734797835190300) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 8265123228703135580212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733373595) (lf 127555966140515) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986864191) (lf 990888685379911706) (lf 7986864191) (lf 7986864191))) (node (node (lf 53328528777233) (lf 1026938369496236060) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 1117010363385823316) (lf 1613893) (lf 1613893)) (node (lf 134705812644005) (lf 7305604284502109274124) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293509) (lf 990906277968871456) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253509) (lf 783720902088310828) (lf 127558114312296) (lf 1253509)) (node (lf 12550791339) (lf 9150566932148176764958) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 124809334865934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194637) (lf 7305658328797149446158) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 963882476215304199) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 8486340039101441851438) (lf 11879702701) (lf 11879702701)) (node (lf 64877092331590) (lf 1022435873675477028) (lf 64877092331590) (lf 64877092331590)) (node (lf 9224480056518695862450) (lf 7231916391796985692180) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50029859676187) (lf 1026915279751708700) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 963872580610719802) (lf 16711622837) (lf 16711622837)) (node (lf 15101321435) (lf 124809335324742) (lf 15101321435) (lf 15101321435)) (node (lf 3227913) (lf 122056125956122) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 1117019159478976540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736542807803314182) (lf 8412697199984778100822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608413863) (lf 8560009903114404757516) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178857) (lf 8560118002699601379364) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597722763) (lf 918829990421299246) (lf 999917877820325958) (lf 9597722763)) (node (lf 97318390292621) (lf 7896017206044386557996) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040648847) (lf 1022424877485293588) (lf 16040648847) (lf 16040648847)) (node (lf 925807) (lf 120955809021966) (lf 925807) (lf 925807))) (node (node (lf 1812111379) (lf 1026938371710943318) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 8412679163596036030510) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882133) (lf 124807187660848) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 1044938477575929876) (lf 2023543) (lf 2023543))) (node (node (lf 981886983952621714) (lf 98961684070428) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126003273486450858) (lf 9150566947541339553850) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025212121) (lf 127558584336488) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 6789194540624220913696) (lf 3244321) (lf 3244321))) (node (node (lf 8412526040113556504708) (lf 7895990176750040891422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 9150593986731289870426) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 936852085981970444) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 95660598853639) (lf 990888686185218086) (lf 95660598853639) (lf 95660598853639)))))) (node (node (node (node (node (lf 155655) (lf 112159112134684) (lf 122058408509478) (lf 155655)) (node (lf 10847144904496058220550) (lf 8855220868584682405918) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 9150666044325327929434) (lf 14027399367) (lf 14027399367)) (node (lf 136904835916005) (lf 936825693676224524) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476787339) (lf 981880382318559237) (lf 122060556337232) (lf 11476787339)) (node (lf 97318390243469) (lf 7896044227642150830124) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065159822) (lf 138003474448404) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1974511) (lf 990906276760911886) (lf 1974511) (lf 1974511))) (node (node (lf 1269907) (lf 1008926169741606917) (lf 1269907) (lf 1269907)) (node (lf 1532083) (lf 8855419035764380090414) (lf 1532083) (lf 1532083)) (node (lf 66526426865689) (lf 124809335144496) (lf 66526426865689) (lf 66526426865689)) (node (lf 974935) (lf 990899680093700116) (lf 974935) (lf 974935))) (node (node (lf 18143888236557) (lf 1035926877187244060) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107381) (lf 8486529196882861523002) (lf 12685107381) (lf 12685107381)) (node (lf 123710025179297) (lf 6051171644292049518604) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260709) (lf 999895885037305888) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 774706006252159006) (lf 999907980739133488) (lf 1597587)) (node (lf 3288670245) (lf 8412553054010376405022) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 1022408384273760268) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052578913616040) (lf 6124985643284297842702) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112711552868493) (lf 981883680853491717) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994343) (lf 8855401020266358947884) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948553) (lf 1044959918455324698) (lf 16174948553) (lf 16174948553)) (node (lf 16175145169) (lf 999883789603913748) (lf 16175145169) (lf 16175145169))) (node (node (lf 98966046916740) (lf 1080989263820882020) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447589) (lf 9150422829054728552500) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867454455960) (lf 108864268427334) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712114409) (lf 7674566195271317061658) (lf 16712114409) (lf 16712114409))) (node (node (lf 14966595743) (lf 1035940071326973980) (lf 14966595743) (lf 14966595743)) (node (lf 1515681) (lf 9150548943038434689100) (lf 1515681) (lf 1515681)) (node (lf 811043) (lf 7674512144379207122956) (lf 811043) (lf 811043)) (node (lf 3227961) (lf 972865486348337184) (lf 3227961) (lf 3227961)))) (node (node (node (lf 204807) (lf 1008893186875850782) (lf 1044956072177893432) (lf 204807)) (node (lf 8560118009301034123428) (lf 1116979577060229150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 1022405085873045518) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 6125039686479826386958) (lf 1958091) (lf 1958091))) (node (node (lf 10671480971) (lf 1008908580038639674) (lf 10671480971) (lf 10671480971)) (node (lf 1450033) (lf 810743596075876398) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 138003608764448) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007219) (lf 846766899831537684) (lf 2007219) (lf 2007219))) (node (node (lf 1319065) (lf 1026907583170199580) (lf 1319065) (lf 1319065)) (node (lf 1466535) (lf 8855446060660679245876) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029609626) (lf 15235514430) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7919747134) (lf 990893083426488346) (lf 7919747134) (lf 7919747134))) (node (node (lf 10805829785) (lf 1035947767908483100) (lf 10805829785) (lf 10805829785)) (node (lf 97926681079912863791333380) (lf 1026943867054456916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 8559982881516640485388) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 1044956070567280672) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646737) (lf 963864887183458348) (lf 122059749982270) (lf 1646737)) (node (lf 1417261) (lf 8486529181489698734110) (lf 1417261) (lf 1417261)) (node (lf 14966989003) (lf 1022401787740766228) (lf 14966989003) (lf 14966989003)) (node (lf 893005) (lf 846773496498749454) (lf 893005) (lf 893005))) (node (node (lf 10805715087) (lf 1117004866700378188) (lf 10805715087) (lf 10805715087)) (node (lf 16174686383) (lf 8043699246124900122670) (lf 16174686383) (lf 16174686383)) (node (lf 14564384967) (lf 103365233893414) (lf 14564384967) (lf 14564384967)) (node (lf 8121131061) (lf 7674674278363839266836) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738707979) (lf 837765192095219740) (lf 50031738707979) (lf 50031738707979)) (node (lf 16711622837) (lf 1080966172667183162) (lf 16711622837) (lf 16711622837)) (node (lf 14967070935) (lf 1022435876628267088) (lf 14967070935) (lf 14967070935)) (node (lf 3195149) (lf 999917874867535898) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 774706002963824670) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503777987) (lf 8486511197877514797142) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243941) (lf 999890386136907788) (lf 62129454243941) (lf 62129454243941)) (node (lf 3285391) (lf 122056797044772) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 117653515763719) (lf 999913477626265638) (lf 286731)) (node (lf 11745435815) (lf 7896017198347805163550) (lf 11745435815) (lf 11745435815)) (node (lf 14564270277) (lf 8855473106447699329120) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915977) (lf 990899679556829196) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7453250302387237781643) (lf 1008901980485435399) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 9150422824656682041388) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 1022407285701640218) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958063) (lf 122060555796494) (lf 1958063) (lf 1958063))) (node (node (lf 14161240211) (lf 1035947767908483077) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 8855446057362144362542) (lf 12550824083) (lf 12550824083)) (node (lf 103972048106303450790821912) (lf 124807187726392) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2040055) (lf 999913476418306068) (lf 2040055) (lf 2040055))) (node (node (lf 17594132414476) (lf 102260219002908) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638576082975) (lf 9150620990736868098106) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305049) (lf 639588117061419020) (lf 15101305049) (lf 15101305049)) (node (lf 3211559) (lf 7674674284960909033504) (lf 3211559) (lf 3211559)))) (node (node (node (lf 106501) (lf 783713199668314119) (lf 122060556075056) (lf 106501)) (node (lf 7046832169) (lf 918821191039942686) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 124807187365900) (lf 14698504387) (lf 14698504387)) (node (lf 909387) (lf 990873291411587086) (lf 909387) (lf 909387))) (node (node (lf 918828891447050372) (lf 1008905279020367879) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4058562945784431853606) (lf 8855419034664868462636) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 132505178579145) (lf 1022418281220735008) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 6493974571253223391252) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302675) (lf 1080990361923141637) (lf 1302675) (lf 1302675)) (node (lf 134702591025317) (lf 1026919677798547508) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107512858) (lf 124809066807384) (lf 6107512858) (lf 6107512858)) (node (lf 16712016089) (lf 8560009910810986151962) (lf 16712016089) (lf 16712016089))) (node (node (lf 122606218076303) (lf 119852807913500) (lf 122606218076303) (lf 122606218076303)) (node (lf 5033730115) (lf 8855473095452583051340) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 8559955859918876213260) (lf 1859747) (lf 1859747)) (node (lf 3162431) (lf 7674728328156437577760) (lf 3162431) (lf 3162431)))) (node (node (node (lf 204817) (lf 1035914784640122910) (lf 972885284268736580) (lf 204817)) (node (lf 3959808043) (lf 8486466131094915432478) (lf 3959808043) (lf 3959808043)) (node (lf 130306960662733) (lf 1022418280012775438) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056395) (lf 7674566188674247294990) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 1080966174076698682) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 8855247898978539700270) (lf 62125695672361) (lf 62125695672361)) (node (lf 396363501956268052) (lf 1022418281489170468) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 2023603) (lf 990882087907393556) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 783720896249823260) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119913) (lf 9150666023434607001652) (lf 66524279119913) (lf 66524279119913)) (node (lf 123160135155916) (lf 1022431477776384068) (lf 123160135155916) (lf 123160135155916)) (node (lf 1974497) (lf 972880883940524058) (lf 1974497) (lf 1974497))) (node (node (lf 2617548835) (lf 1035951066443415580) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 1035953265466703956) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 846764700271378444) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 792723698531827748) (lf 3342673) (lf 3342673)))) (node (node (node (lf 900812294652559492) (lf 1035922481221517356) (lf 127558247841854) (lf 900812294652559492)) (node (lf 216197523944275980) (lf 9150620975343705309214) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 16040845521) (lf 792714904921833492) (lf 16040845521) (lf 16040845521)) (node (lf 16175177933) (lf 999895883829346318) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 126450682986501) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 981880382318870574) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068487) (lf 1022435873809694758) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852564565) (lf 8560117993903508357140) (lf 7852564565) (lf 7852564565))) (node (node (lf 102815008776331) (lf 1008901980485435420) (lf 102815008776331) (lf 102815008776331)) (node (lf 34088820293674) (lf 8412679170193105797178) (lf 34088820293674) (lf 34088820293674)) (node (lf 1008928926708973726) (lf 1044959922079203408) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293455) (lf 6493992592248802672672) (lf 3293455) (lf 3293455))) (node (node (lf 125906229436579) (lf 8412490003615593103390) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 8855464093750886432854) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 990888684440387596) (lf 62129454243913) (lf 62129454243913)) (node (lf 95666437472263) (lf 999913477492047908) (lf 95666437472263) (lf 95666437472263))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353251864604) (lf 990893084902883376) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 8486313008707584557086) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 9150666050922397696102) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388457) (lf 999913475881435148) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42334217707533) (lf 1035923580733145134) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 963864884029325356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632368042000) (lf 124807187480602) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 508967238281003056) (lf 6493947549655459119124) (lf 508967238281003056) (lf 508967238281003056))) (node (node (lf 46732801187861) (lf 1026943869269082208) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 9150611976940543574062) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930391) (lf 1022431476971077688) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 1044956069761974292) (lf 2039929) (lf 2039929))) (node (node (lf 18144022454287) (lf 1026922976333217820) (lf 18144022454287) (lf 18144022454287)) (node (lf 1432179320012783646) (lf 1026932871938080844) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101304993) (lf 5903624713299868942348) (lf 15101304993) (lf 15101304993)) (node (lf 3178801) (lf 8560118000500578123808) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155205) (lf 837756396002066439) (lf 120958627594296) (lf 1155205)) (node (lf 12416524455) (lf 8855355976573503766558) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 1022435872064864268) (lf 42336231399437) (lf 42336231399437)) (node (lf 495455339215929386) (lf 6493947546356924235790) (lf 495455339215929386) (lf 495455339215929386))) (node (node (lf 9961376916589078724614) (lf 1080962875541815348) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 96218744414351) (lf 8855446056262632734764) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 124805307678752) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 7305631310497920057364) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 1117024657909678192) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 8486466143189543338036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350219) (lf 14899708003) (lf 122610379350219) (lf 122610379350219)) (node (lf 9187586568371679461560) (lf 999890387076431898) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 53328528793629) (lf 131948912214044) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161600707) (lf 1026938369496236116) (lf 14161600707) (lf 14161600707)) (node (lf 4280131069392286416932) (lf 6789095450437302304780) (lf 4280131069392286416932) (lf 4280131069392286416932)) (node (lf 3195205) (lf 990900780410650656) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598041) (lf 1080950779503951879) (lf 120960776110168) (lf 598041)) (node (lf 12550774955) (lf 8412697169198452523038) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 1022425976594284558) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8560009904213916385294) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 112159112200268) (lf 5435957263) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 8043618181331607306286) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 1022424878559035428) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 6789194534027151147028) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 963864884028997660) (lf 14564139161) (lf 14564139161)) (node (lf 1405189058262794264) (lf 8486421110491804434490) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14832845004) (lf 1044959921273897028) (lf 14832845004) (lf 14832845004)) (node (lf 3293443) (lf 936833390257618970) (lf 3293443) (lf 3293443))) (node (node (lf 11476983971) (lf 1080989262411497500) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649892996) (lf 1117019159478976596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 4353927053985891008550) (lf 7969714092754625363980) (lf 4353927053985891008550) (lf 4353927053985891008550)) (node (lf 3277145) (lf 8560081973902582349860) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2885787659) (lf 837765192095219717) (lf 8560262135479863541828) (lf 2885787659)) (node (lf 486413501586505740) (lf 8412499018511429255212) (lf 486413501586505740) (lf 486413501586505740)) (node (lf 13624729743) (lf 124807187431444) (lf 13624729743) (lf 13624729743)) (node (lf 15906480301) (lf 120958896685070) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027202705) (lf 136347495596039) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1116988373153251374) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1044959919260631078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114357) (lf 972880883537870868) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073868939) (lf 1116988373152940060) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916399648939) (lf 8265123232001670463546) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510280736) (lf 1044959922616074328) (lf 6510280736) (lf 6510280736)) (node (lf 3162395) (lf 999889287967440928) (lf 3162395) (lf 3162395))) (node (node (lf 6641602578041397330052) (lf 6641611579735509680158) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 9150666042126304673878) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 990893082486964236) (lf 62129454227497) (lf 62129454227497)) (node (lf 94560953008135) (lf 1044957170347343908) (lf 94560953008135) (lf 94560953008135))))) (node (node (node (node (lf 1204363) (lf 131948911755269) (lf 120958896963632) (lf 1204363)) (node (lf 2751782949) (lf 837756397747126302) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 1022398488668962828) (lf 6107521091) (lf 6107521091)) (node (lf 9150666052579048063144) (lf 1044956069225103372) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81000834017446539126980612) (lf 837768495663366196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 8043744281021662281772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206733) (lf 124809334964250) (lf 15101206733) (lf 15101206733)) (node (lf 16175194289) (lf 7305604288900155785236) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516071190675) (lf 1080987063388209159) (lf 99516071190675) (lf 99516071190675)) (node (lf 522448346657619988) (lf 7896044232040197341236) (lf 522448346657619988) (lf 522448346657619988)) (node (lf 1008925627905540248) (lf 1044959920468590648) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 545000433883217976) (lf 6789122479731647971354) (lf 545000433883217976) (lf 545000433883217976))) (node (node (lf 17594266632206) (lf 112155823800348) (lf 17594266632206) (lf 17594266632206)) (node (lf 1548465) (lf 8043744298613848326220) (lf 1548465) (lf 1548465)) (node (lf 8302034753247350751392) (lf 6789068428839538032652) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309873) (lf 120958896832544) (lf 3309873) (lf 3309873)))) (node (node (node (lf 122887) (lf 963857190602063902) (lf 999913478834225208) (lf 122887)) (node (lf 15637749925) (lf 1008893184392724510) (lf 15637749925) (lf 15637749925)) (node (lf 486432745389113356) (lf 124809469067276) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 1941707) (lf 7969687072256372719630) (lf 1941707) (lf 1941707))) (node (node (lf 96217938927759) (lf 963872580610506757) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 9150611975841031946284) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 1022435873407041568) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 999887088138846228) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 837756396002066460) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 8855419039062914973748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245066907) (lf 127558584074344) (lf 122610245066907) (lf 122610245066907)) (node (lf 966766) (lf 999895884634652698) (lf 966766) (lf 966766))) (node (node (lf 10625473221738958618640) (lf 1035945568885194780) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042021443) (lf 1008926169741606996) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474179749) (lf 7674539165976971395084) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342661) (lf 999913477223612448) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384581) (lf 810742499852582956) (lf 127558248530024) (lf 1384581)) (node (lf 11745452171) (lf 8412724190796216795166) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 138003474399246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194605) (lf 7674593210272011567118) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288604689) (lf 1008918475643289676) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526737) (lf 8855274920576303972398) (lf 97318524526737) (lf 97318524526737)) (node (lf 64877025181766) (lf 124809335046180) (lf 64877025181766) (lf 64877025181766)) (node (lf 2007157) (lf 7674638249566820237332) (lf 2007157) (lf 2007157))) (node (node (lf 50029725442067) (lf 1035922479140667420) (lf 50029725442067) (lf 50029725442067)) (node (lf 1515689) (lf 981886979388637242) (lf 1515689) (lf 1515689)) (node (lf 123710025195679) (lf 124809469542470) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260681) (lf 999907979262738458) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 1117024657037197340) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 8486484176279750525014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 6493992581253686394892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3228009) (lf 103365099372580) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10403029131) (lf 95666437783598) (lf 122060556255302) (lf 10403029131)) (node (lf 103915460059301) (lf 8043591158634331406380) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845455) (lf 1022425976996937748) (lf 16040845455) (lf 16040845455)) (node (lf 7584210991) (lf 122055320649742) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220755) (lf 1035945568885194757) (lf 1220755) (lf 1220755)) (node (lf 1482931) (lf 8486466139891008454702) (lf 1482931) (lf 1482931)) (node (lf 66526963769431) (lf 882802290632196144) (lf 66526963769431) (lf 66526963769431)) (node (lf 991351) (lf 936830091722735636) (lf 991351) (lf 991351))) (node (node (lf 981886983952621706) (lf 963869282075574300) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1126003273486450842) (lf 8412724206189379584058) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321437) (lf 138004280344680) (lf 15101321437) (lf 15101321437)) (node (lf 3277089) (lf 846773497706709024) (lf 3277089) (lf 3277089))) (node (node (lf 8412526040113757855876) (lf 8043564129339985739806) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973352521) (lf 8486529214475047567450) (lf 5973352521) (lf 5973352521)) (node (lf 108807751456828358694338600) (lf 972880883000999948) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 98959536390149) (lf 999895885439959078) (lf 98959536390149) (lf 98959536390149)))))) (node (node (node (node (node (lf 286727) (lf 112155286536199) (lf 120957419634726) (lf 286727)) (node (lf 10847144907794660253702) (lf 9150368773764572102686) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270279) (lf 8486529217773582450784) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803303) (lf 120955674804236) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624270987) (lf 981880385204600878) (lf 122060556402776) (lf 13624270987)) (node (lf 130304007577765) (lf 8412553061706957799468) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065127054) (lf 124809469132820) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194287) (lf 999913476015652878) (lf 16175194287) (lf 16175194287))) (node (node (lf 1466515) (lf 1008926172224684122) (lf 1466515) (lf 1466515)) (node (lf 1466531) (lf 9150566940944269787182) (lf 1466531) (lf 1466531)) (node (lf 66526963769417) (lf 138003474677808) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798679) (lf 990900779605344276) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 1080962874132037660) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 8855464078357723643962) (lf 12685107373) (lf 12685107373)) (node (lf 15101321425) (lf 6124958620587021942796) (lf 15101321425) (lf 15101321425)) (node (lf 3309861) (lf 8560081971703559094304) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 774706000279355399) (lf 999913478297354288) (lf 1597603)) (node (lf 3825541157) (lf 8486340030305348829214) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 1022413881831981068) (lf 1663171) (lf 1663171)) (node (lf 893003) (lf 846758103335731214) (lf 893003) (lf 893003))) (node (node (lf 774698310208405636) (lf 981883683739484212) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 9150548925446248644652) (lf 26941189316623) (lf 26941189316623)) (node (lf 16175079633) (lf 1022407286104293408) (lf 16175079633) (lf 16175079633)) (node (lf 16175145137) (lf 8559982885914686996500) (lf 16175145137) (lf 16175145137))) (node (node (lf 98966248267908) (lf 1080989262411497479) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916265447573) (lf 7896125296833490157620) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 114361826566224) (lf 1794139) (lf 1794139)) (node (lf 16712114393) (lf 7969714100451206758426) (lf 16712114393) (lf 16712114393))) (node (node (lf 122606352326799) (lf 1080976068271767580) (lf 122606352326799) (lf 122606352326799)) (node (lf 1450145) (lf 8855419052257054507084) (lf 1450145) (lf 1450145)) (node (lf 1876195) (lf 7969660049559096819724) (lf 1876195) (lf 1876195)) (node (lf 3277113) (lf 120957016981536) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335879) (lf 1008893184392282119) (lf 118759872987198) (lf 335879)) (node (lf 1400875) (lf 8043744273325080887326) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 1022407284896333838) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958059) (lf 6493974567954688507918) (lf 1958059) (lf 1958059))) (node (node (lf 11745222795) (lf 1008908577555300359) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688749) (lf 7896017207143898185774) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369477) (lf 1044959918857977888) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056439) (lf 738671706910261268) (lf 2056439) (lf 2056439))) (node (node (lf 1515673) (lf 1035914782559158300) (lf 1515673) (lf 1515673)) (node (lf 2023591) (lf 9150593965840568942644) (lf 2023591) (lf 2023591)) (node (lf 9224362949183415074970) (lf 16846127166) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712081633) (lf 999900282681229338) (lf 16712081633) (lf 16712081633))) (node (node (lf 10805829777) (lf 1080983764853276700) (lf 10805829777) (lf 10805829777)) (node (lf 97926681115941660810297348) (lf 1035951066443415636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8707908163813707907236) (lf 6125039685380314759180) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244369) (lf 1044957170078908448) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384601) (lf 1008900883457245228) (lf 120960775290942) (lf 1384601)) (node (lf 26941055131685) (lf 8855464062964560855070) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027415695) (lf 1022405086275698708) (lf 14027415695) (lf 14027415695)) (node (lf 892973) (lf 792711603903922190) (lf 892973) (lf 892973))) (node (node (lf 11879456911) (lf 123151745449989) (lf 11879456911) (lf 11879456911)) (node (lf 11879686313) (lf 8265060175009817395246) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631495) (lf 1022424878693253158) (lf 122609976631495) (lf 122609976631495)) (node (lf 958565) (lf 7969822183543728963604) (lf 958565) (lf 958565))) (node (node (lf 85231410240267290920763402) (lf 95663149137948) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622825) (lf 1116994970223018042) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 124809335406672) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244301) (lf 122060555894810) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 7895981169550786134046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 8855446079352376918102) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 846773496364531724) (lf 66527500755045) (lf 66527500755045)) (node (lf 3252619) (lf 990899681167441956) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 119852807454727) (lf 999917875672842278) (lf 548875)) (node (lf 15503532199) (lf 8043591150937750011934) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 9150621011627589025888) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915945) (lf 990900779068473356) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155085) (lf 1026916381478387758) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 918828887621337132) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843418129) (lf 1022413882771505178) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 5903651739295679725588) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 1035947769988956250) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 9150593962542034059310) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584074776) (lf 124806918291512) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 990910675210141716) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944663597068) (lf 963872580610506780) (lf 15944663597068) (lf 15944663597068)) (node (lf 4228341807) (lf 9150666026733141884986) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961569) (lf 7674485122781442850828) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227943) (lf 7969822190140798730272) (lf 3227943) (lf 3227943)))) (node (node (node (lf 172037) (lf 810734803271188510) (lf 103366441549880) (lf 172037)) (node (lf 7046897705) (lf 7896125284738862252062) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 1022424876948422668) (lf 14698504331) (lf 14698504331)) (node (lf 909355) (lf 999880490666328078) (lf 909355) (lf 909355))) (node (node (lf 918828891648401540) (lf 1026919680013271092) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4058499894839557275662) (lf 9150566939844758159404) (lf 4058499894839557275662) (lf 4058499894839557275662)) (node (lf 132505178579089) (lf 103364831240224) (lf 132505178579089) (lf 132505178579089)) (node (lf 974965) (lf 6789122476433113088020) (lf 974965) (lf 974965))) (node (node (lf 1761427) (lf 1080990363332509798) (lf 1761427) (lf 1761427)) (node (lf 134702591025301) (lf 1116991671688134708) (lf 134702591025301) (lf 134702591025301)) (node (lf 50033282596890) (lf 14765490275) (lf 50033282596890) (lf 50033282596890)) (node (lf 16712016057) (lf 6789140494130157486106) (lf 16712016057) (lf 16712016057))) (node (node (lf 14966579343) (lf 123151745450012) (lf 14966579343) (lf 14966579343)) (node (lf 13356277955) (lf 9150666036628746534988) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 5903651734897633214476) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 7969876233336327274528) (lf 3244351) (lf 3244351)))) (node (node (node (lf 335889) (lf 1035914782559158279) (lf 120959433932868) (lf 335889)) (node (lf 3959775243) (lf 8855401012569777553438) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301325) (lf 103363623280654) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056363) (lf 7969714093854136991758) (lf 2056363) (lf 2056363))) (node (node (lf 1140973581) (lf 1080966172666970119) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672337) (lf 9150395804158429397038) (lf 62125695672337) (lf 62125695672337)) (node (lf 522465940991524884) (lf 103365099675684) (lf 522465940991524884) (lf 522465940991524884)) (node (lf 2056419) (lf 999889287162134548) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 810742494416699420) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119897) (lf 918836584202731578) (lf 66524279119897) (lf 66524279119897)) (node (lf 123160135155916) (lf 1022435875822960708) (lf 123160135155916) (lf 123160135155916)) (node (lf 16644964576) (lf 120958896783386) (lf 16644964576) (lf 16644964576))) (node (node (lf 11208532131) (lf 1080987063388209180) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 1080989262411497556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 720652910354235404) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178841) (lf 7674638258362913259556) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138699) (lf 1080958477495304236) (lf 7969930296323065118788) (lf 1138699)) (node (lf 486415151055323172) (lf 9150666011339979096094) (lf 486415151055323172) (lf 486415151055323172)) (node (lf 14966988943) (lf 1022413882368851988) (lf 14966988943) (lf 14966988943)) (node (lf 16175177901) (lf 828740400922951694) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 126452763508820) (lf 14026940557) (lf 14026940557)) (node (lf 16174686377) (lf 1008901980485746734) (lf 16174686377) (lf 16174686377)) (node (lf 14967038151) (lf 124809335062566) (lf 14967038151) (lf 14967038151)) (node (lf 7852564533) (lf 103364025630740) (lf 7852564533) (lf 7852564533))) (node (node (lf 120407194820747) (lf 1026916379263352860) (lf 120407194820747) (lf 120407194820747)) (node (lf 34088820293658) (lf 8486466146488078221370) (lf 34088820293658) (lf 34088820293658)) (node (lf 1843297) (lf 120960775381080) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 6789140497428692369440) (lf 3195157) (lf 3195157))) (node (node (lf 125905692598437) (lf 8486276979910565527582) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 9150611998930776129622) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243881) (lf 999895883695128588) (lf 62129454243881) (lf 62129454243881)) (node (lf 131950321729543) (lf 999917875538624548) (lf 131950321729543) (lf 131950321729543))))) (node (node (node (node (lf 1138821) (lf 126450682527749) (lf 999900284157624368) (lf 1138821)) (node (lf 15503581351) (lf 8855247890182446678046) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 16845865059) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 990910674673270796) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42334217805837) (lf 1080959577006932014) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 1008900880974118956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226405969936) (lf 1022424877887946778) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 508967238280806448) (lf 6789095454835348815892) (lf 508967238280806448) (lf 508967238280806448))) (node (node (lf 83417800140907063963435012) (lf 1035951066443415557) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 522448346657734692) (lf 8855473078959908634670) (lf 522448346657734692) (lf 522448346657734692)) (node (lf 136903762043081) (lf 1022435875017654328) (lf 136903762043081) (lf 136903762043081)) (node (lf 66527500640313) (lf 1044957169273602068) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 34636831121435) (lf 1035930175722176540) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685090993) (lf 1035940071327039564) (lf 12685090993) (lf 12685090993)) (node (lf 15101272273) (lf 6051198665889813790732) (lf 15101272273) (lf 15101272273)) (node (lf 3211569) (lf 103364830937120) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 918821194328277022) (lf 122058139222072) (lf 1220741)) (node (lf 15637749927) (lf 9150503881753393463326) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 120955675107340) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 6789095451536813932558) (lf 1958125) (lf 1958125))) (node (node (lf 9961448974183116652550) (lf 1116991672560844852) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 9150593961442522431532) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107603027) (lf 1022424878290599968) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 7674566191972782178324) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 774706000279355420) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 8855401024664405458996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350171) (lf 15235530940) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056411) (lf 846773497304055834) (lf 2056411) (lf 2056411))) (node (node (lf 53328528793617) (lf 136347495596060) (lf 53328528793617) (lf 53328528793617)) (node (lf 14161633475) (lf 1035945568885194836) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 846761401736445964) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227973) (lf 999907979665391648) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605869320014184452) (lf 1116979577059786757) (lf 122060287737944) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 8486484145493424947230) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 1022431474152505358) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194661) (lf 999889286759481358) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 963882476215304197) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 8264979110216524578862) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 531473140380483654) (lf 1022425978070679588) (lf 531473140380483654) (lf 531473140380483654)) (node (lf 1859763) (lf 846773496901402644) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 981879282806915100) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 8855355991966666555450) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15034196172) (lf 1022431477910601798) (lf 15034196172) (lf 15034196172)) (node (lf 3178761) (lf 972862187813453850) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 1117018059967332380) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1117024657037197396) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 990879888347234316) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342681) (lf 990893084097576996) (lf 3342681) (lf 3342681)))) (node (node (node (lf 5033271307) (lf 837765197128482862) (lf 122060556238916) (lf 5033271307)) (node (lf 486415151055273996) (lf 8855220876281263800364) (lf 486415151055273996) (lf 486415151055273996)) (node (lf 14966939791) (lf 138001326964756) (lf 14966939791) (lf 14966939791)) (node (lf 1957999) (lf 122058408312846) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850316) (lf 981902375437156438) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 8043744282121173909550) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 1022418282294476848) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 120958896734228) (lf 16443547829) (lf 16443547829))) (node (node (lf 837756402512576650) (lf 837768490630152220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648923) (lf 8486484160886587736122) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510215200) (lf 15235530972) (lf 6510215200) (lf 6510215200)) (node (lf 3178785) (lf 6494001599448057430048) (lf 3178785) (lf 3178785))) (node (node (lf 8412490009117514285188) (lf 6862972508620426952734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 8486511200076538052698) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 999900281741705228) (lf 66527500738633) (lf 66527500738633)) (node (lf 95660598853637) (lf 6789194543922755797030) (lf 95660598853637) (lf 95660598853637))))) (node (node (node (node (lf 1335435) (lf 131950321729564) (lf 122058408591408) (lf 1335435)) (node (lf 3288670247) (lf 7896044219945569435678) (lf 3288670247) (lf 3288670247)) (node (lf 1679563) (lf 1022401787203895308) (lf 1679563) (lf 1679563)) (node (lf 8855486620552901755048) (lf 1044957168736731148) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81000834017453136398098436) (lf 918833288956182580) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 8265105209906579554348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948557) (lf 138003474497562) (lf 16174948557) (lf 16174948557)) (node (lf 16175177961) (lf 7674539170375017906196) (lf 16175177961) (lf 16175177961))) (node (node (lf 810731505810817156) (lf 1117015861816655968) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 8043618184630142189620) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867454570648) (lf 12617277502) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130793) (lf 846764701210902554) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805829787) (lf 963882476215304220) (lf 10805829787) (lf 10805829787)) (node (lf 1548449) (lf 8265105227498765598796) (lf 1548449) (lf 1548449)) (node (lf 827491) (lf 846758103201513484) (lf 827491) (lf 827491)) (node (lf 3326257) (lf 122058408460320) (lf 3326257) (lf 3326257)))) (node (node (node (lf 319495) (lf 963857187447488519) (lf 990910677626060856) (lf 319495)) (node (lf 12416589993) (lf 1026907583170641950) (lf 12416589993) (lf 12416589993)) (node (lf 486431095920295948) (lf 138003608600588) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 1941675) (lf 990876589946519566) (lf 1941675) (lf 1941675))) (node (node (lf 10671497359) (lf 963872583764852794) (lf 10671497359) (lf 10671497359)) (node (lf 1071953480082866318) (lf 8855473077860397006892) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14430134419) (lf 124809335013408) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 8560009907512451268628) (lf 2056437) (lf 2056437))) (node (node (lf 5972959257) (lf 86867055984668) (lf 5972959257) (lf 5972959257)) (node (lf 1515699) (lf 9150566944242804670516) (lf 1515699) (lf 1515699)) (node (lf 122610245001371) (lf 124807723647038) (lf 122610245001371) (lf 122610245001371)) (node (lf 7919747134) (lf 846777895350632474) (lf 7919747134) (lf 7919747134))) (node (node (lf 87046200935750735069642768) (lf 1080981565829988380) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042054213) (lf 1035947767908483156) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081079461) (lf 7969687071156861091852) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162439) (lf 990910676015448096) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646725) (lf 837764097616855084) (lf 122058944577598) (lf 1646725)) (node (lf 12550758563) (lf 8486511167091189219358) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 124809469083662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893029) (lf 7969741115451901263886) (lf 893029) (lf 893029))) (node (node (lf 5436088337) (lf 1035940071326973957) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 9150422825756193669166) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384979) (lf 124809469263908) (lf 14564384979) (lf 14564384979)) (node (lf 991349) (lf 990888684977258516) (lf 991349) (lf 991349))) (node (node (lf 50029725442059) (lf 1080958476085461020) (lf 50029725442059) (lf 50029725442059)) (node (lf 1515673) (lf 1008908577555513402) (lf 1515673) (lf 1515673)) (node (lf 15101321431) (lf 138003609075782) (lf 15101321431) (lf 15101321431)) (node (lf 3293449) (lf 990906277566218266) (lf 3293449) (lf 3293449))) (node (node (lf 29140078338083) (lf 6420241643651337650206) (lf 29140078338083) (lf 29140078338083)) (node (lf 14430052551) (lf 8855419057754612645974) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266394278) (lf 990882087370522636) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260777) (lf 120958896865316) (lf 3260777) (lf 3260777)))) (node (node (node (lf 11476770955) (lf 963865983540641797) (lf 1044957172629045318) (lf 11476770955)) (node (lf 95119232770189) (lf 8264952087519248678956) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065159878) (lf 1022431474555158548) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 909415) (lf 1044913185855356942) (lf 909415) (lf 909415))) (node (node (lf 10403094675) (lf 1035945570965700694) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 8855401021365870575662) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769429) (lf 1022424879364341808) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 120956211675156) (lf 8121147495) (lf 8121147495))) (node (node (lf 981886983751221386) (lf 981883680853491740) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1126003273486385306) (lf 8486511182484352008250) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123710025212065) (lf 127558584352872) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178789) (lf 792721499508572192) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 8264925058224903012382) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 9150612001129799385178) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205487591464) (lf 120958896668684) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 98964972404764) (lf 8560081975002093977638) (lf 98964972404764) (lf 98964972404764)))))))
set_option maxRecDepth 524288 in
private def p31327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475e3868349231e04ac1b1806ca3ab3c4c0c48e1aa3a73dd475e83151f2538c67188d83030e38828e8c3650665473e38691baa3970e3c8e551cd85d60a7a8e5c68122fd472609c910ea38f0bac12a8298a38b373474c51c3830e322a78ccf1b1d5a061c6e44eab849a42826e3cf191b8e061c7554fab8c0e1c243084e0b9e06382c0c48faa9b9b36dc6e681871e3d36de0c181891b6d1f4626487d0a38300d401c82df04a20a628dcc6f5006e00e417e91b8a35b087467a409f80ae46b404f51bf84b60b0a8dec113221d46ee1b083488c231a0c2ef45c38b4e1bcc30885c2a3730d8419c51b7807a02d41c980b6a36b19fc2e851b3893207043e487e50ef91d6e3f3875b00ad46c624c9199a332015a8d7c14700d91f4e0e087d30a1d1f468d781190fa21dbe3f5876ea35f0fe428851ada3421d628d5c77b038546a609e910ea34f0b5c1aa91078f4a1e623b2d1070ec9469637786baa3471ddc3b4c7e90ed11f4e3e987e70ef546863f58764a33f03cc036519d8e6e15423aec0570eba1f528ccd1990eb5466e3e991998fce1f1a176c2ed00d91e0e3f38782a32f03a4036417d82aa01b20bdc17d003a05ea3a2c6810e0a1d128cac2f105de01b28c9c2df23231a1c15f518f86924636082918b828e04ca8c4d1730a8e194c26184c104ae094c0145187836a15da8c2c30d061644ca8c1c0f500d946061f485dca2ff1cfc8bec6b706d945ee34a82c5057545d625c852aa2ab12e42944b4b959e096c34691791696455488d8b4d05ca45d28aac70522a945e638191778cfe1cf28bac217057545ce32486d50a8d45c612d9126a2df10a43295115860a445289dc41f08b1423e207806c87031ce48468381211e0c2c186913a8eeb1ddc3f48774a2db1df48b5c75d00ad423639c865104be098484651698ef61e963f387a48f531f643d451678bb618828b2c12900d9458e33791618852452289bc7390db20c2c18691370a91457e1fe910ea2bb1304014515b84b6194a8acc0c9090944ae296852b0c5a44aa867c73902ea10bc867873904c205d41c0515780ca01a40e551559672454e1f4861ca1eb1a1487a509d8e724272886c057221a0d5a8a8c10502f1453e130816d224d453639e90958d6a14aa28fc7392129146e28d80690a3d0e0e39c8382a2971ce40b89124a2931a1432951478856109c01451458e0619fc39f45d58b4217528a1c5a90d120fa438785e0a243107c89051418dd22cba89fc2370462171289ec5a90b5a086289dc42f226d44e60458173226f10b4014513584aa427a899c425084200a2898c02502f144be1c3909ea25b17942e9512b8d6a1cf2894c5ab0b5a00a2893c739060a0e0a892c4bb0ace1522891c7050e79448633a90f4a23f19ec39f511d8ce2194a88dc67b0e794466064911784b60afa156c249058e0ab288ac6470c860dea889c2eb052d1d161c78744a2231c341b08734a21f0d5402b910d8f4e1d763f2875ca2170c2408486da8567175c1598218867b00e411881cf03f10cce19986c50679029e01a8289014d44263b791078fd61de2081c4bb0a85040608181010db5059e001800502cd441617f837aa2071c4c099461d8e2218727c3d1031ef608bc7c35103845608b47ca5101839e07dc0fa86f7066d43fe0e781f6a1fb09441298218a1f719c4336861ea1f3075413150f788e643dc1f58469075e116287bc403080a116287ac73904aa194a879c68921e3107c3294f6b843e08947b550ef846a01b208fc0ff023d3dce7ba85371ee543b61158350a1d7094433a90e98846194a273c4ed09ce1b6a873c6a509614396204806ca1c70a343df50e18f7e02a433a8296a1bf104c39786a50c451efe01a80a68f031fac3c043698fd21efa1b3c36706d201b286ec41300d9436e0b890cca1b303f409250b38e6e156c85950d780c2147286ac4b509f2135a864c68d091142be0b5816f005114c68648c010a6242bc535420b860e0d741058348a15f42bc0b5816f02e22e2c21490d50ad215bc49790cb162e032434684850912101409490d700da12842ab50d7841a0b8416050d58ad21cdc4978541098200a4835838f162e434e064868d04b2084416150af8e6e15a485784b309762f4c5f8870521a313e426c50cf8db21522845d08b0a91433639c8255070e0dfa851c6692145432e1c790aca19314c48648a6aa137167c3778663213543265e984b70a5218b439e8705218f04c45f850c585fe0cea861c4f90ae543062d385c2a17f1c4c36d50bd8e7a1ad429450938e6e424a85dc3912173056485bc24b06e142a61b28336a1330c1436d45318a6242645c58391215142d639b84bb0aca42ce2148540a1631cdc25d8565215f10a42a45099a132427c12d8b17215b1a043a1509f8e720c141bd50998e72427a298c53107260e4458b8b8b060a096c1c28739070627645a48157036a4262298c5310e6e1ce46008b8b2157058c8524531a1522e2c3a08743060a1ad4382862d0d022fc458b825b0706055c2988c010aca27640da839f1f5142a64ec90a782b242961b786b70e81428e04b8274a1430bdc1b6509f87262c5c84ec30504b60dea84dc1e30b6942660c5811517a5425e0da8574a12b0c141be5093885212ec2a45091896e14a2847c5470db20e02846c5472117130426180288c3b16a434582170bc1186e30d806b0c39) (ReplayFast.packedGroup 6 0x7da974c70d0691423e01d908ea5cf131436d52e58d022c0a971c0d301a23e02970c07901694b7e06f80d51c8d4b76017803300623b2296dc7110bc14b66340824d22fd4b5e1fe8d6ca5ab0fe420083fd20e1499693280b88c031d643d68600a43f1bac90f51bb880646ea967c28503ed4b361eb84dca56b15f494a853725aa4ad45f387050e820e4c96752b5a56a06d48b892cca56b26fc38292b50e794b562b29294a5a71ce418290bea5a3053c0934191812e064217cc2f903be0c6a967d17116194b368568af3241e2bfa965c4f9022a4b2625a84cea58f03ac05752c58d1208542f052c38d12194a960c07d02f14afe0418178a57b038c05752bb8d021cfa95cc11506314ade38084d9896a1362941c4ff0ae919863309282a56b0c1434089732567096c1c152b1883610fa286d16b0a194abe3408b0c8a1b1f5428652ada3c60dea955c7050e814aa60828132a54f041410c801f02f114a635a862d0a51480e1ad9202a54b1bf43a052a3812e4a8608a818ea53f1a2438783e90bb94a760f186ef0b654a6e1c98740a14b0e4485250ad872642b294cc4b72469480e17e9202a52f1c942ee523d870e48f294ac57d0aa14a4e128829aa523094415f528f8dee1b6a946c2510ca54a2e245845ca513078c18b528782b64a1625b852aa5070f042da528189ce120a93fc2ff23c6441293ec3770db549ee8a38652a4f305841b747cb8f3a1f2a93bc70f0db549d624e841f245b1a2491652738ce249c637b90c0a4df13f438e4b178d022c5a26cc4fb09b149b61ce82bea4d709841bf526984b648aa933c3ff01be45b68b681bca4cb1d6c3b5526380d6019c29244db87ae136a868c4b521a142a637a90a8a4c3194414d525f81d6117292ec06300ce072a92dc5e30b894966315873ca4af441c16c525587ca00a2929c0610961494617f8336a49f122c2bb428f851e194a926c1f3249719cc2e552498496491e17b8372a48b1a343295243896a132a920c391214d48fe1cd8734a47b09541bd523b85fe1b6a91cc24b06e50c4e35d84cf06261c7291bc3ff045e46668cc8496a46b1bf4912523384aa48aa918c07f0f7d48be25b9224a3e7108c8f9522d87d211fa915c385220948a61d983cca44f0f5c26b52258a5218b439e52238bc60f5c2ee522183a607d290fc11509a148762f085dd046e1892849c0690976424c1ef851309ea486e0829102a433021c24152178ce20f2c86052158106032a909c2430c3d48461218622a41f13e42ba520d8f3a1d62905c14d024548263ac92078f3a0b5a8edc66123b506de0db910ea40b08bc11087e4a4071bd419b5201820a05da8ffc49d083e11fa171c2e305c201b28fec24d06e147ee07981caa3f3138429151f7897247d620d8528a3e7152c2a051f18456443a8f7c2410c3d0b9e17482e700d947b637184ff0e3147ae3ac879d05b1479e2ac91df897615028edc3c10b61473627e8718a38f090431144818c8a12028ddc3af07d546d627d8718a313106c84851018082479a04fc02d013d438639b9188a117169c8ed47eb8e6e422a3f4c03922011f9e01a90e08fcb16848ef47e38b4246d23f0c66f23991f7e33791c68fbb0c148dd42ad8cfa0ab22d8c59f0b61045e01781168ba316842e841e78062079a0f4c03103d1079601881e4878b00cc1e243c380660f0a1e3c033078d0276016809c813300b404c409b805a026a059c03d016502de01e80b6816b00f405a40b9807a02e2101c03f0405081601f8204840300fc1004209807e082208dc02f0235081e01f8206823300bc08c43db80820f6a1eec04107b90f6602083d88ba716842e947b98fca1ee23c2c7e50f091f663f287de8f371f943cd47c98fca1f223dec7e70fb91ede3f387b68f1f1f9c3c747b18f621ef23ebc7b10fc51f363d887d68f8b1ec43e647b58f621f123d6c7d90fc11e763ec879c8f231f643c847878fb21e1a3a9c7eb0ea51e2e3f587b48ea31fa43a847618fd21eb23afc7e90f15015e3b080568eb31d7c02b47578eb2015a3aac75700ad00563aa80148ea71d4c00a512d8cf2168489650ab872242aa2d9c59f0b6516d62cf85b48c2316a430851d9893e47628c9c25123250ace11982b2814f03b4053513f8b4e44fa88cc68d2231449639b912482071cdc08151058e72441287fc23121fd047e01b811ea1bf090c86f41f7807207da2a2c7370a89150e39b85428a931cdc2a445418e6e15022a3c7370a8d02b601a80ac815300d405441db8b5a076a1dcc5ab0771049601b8124824300dc09045e18b52178286cc03721b102ae01a80aa815f00d40574123806e048a093c037024d17162d385c48b93169c2e445df8b52177a2eec5a90bb907d601c81f483fb00e40fe41f9807207e20fdc03903f50f3e01d83ce879b00ec1e643d380760f4a1e8c03b07a10f5601d83d486f71ce41bd437d8e720df21bfc73906fd171e2d385c68b97169c2e545c38cd6170a8e0c66f238145ce39b91728ea31d4400a51e781c2479a8f4c0e1221d479e1f891b0810f032c04280870ca5479629b817a876b0fac2d583b50db5478e325826104be1b6c8f0c4bd097e00a23e8c13b00661f428efc67f0ba53eae2d482171f55477633181e304dd460638586850b52181c8c051db8b5a192c0fc82989c0f381c77f81891f4d37060c181891b814766342841f0909)) (q (ReplayFast.packedGroup 6 0x504e63a81831929503ea078756a823035c06f8c32a60b1dbc982540f8ede046a4d1c9a50bce268aa06c45507a52ed65da8bbaa81730b40c48c74a8130cac9dc4cf59ada15c46ba42d58d220b52671cce31a12087c67a4ce3845a088c67153d7880e4f5a6b5ccc31ad615c46b95407990215c463f540583063282a01ccb70306325aa00ccb9030632629ffc6a924254ff60c187d181f61f429fdcd6727f31a4468253cf8b4e16a49e753f78296049a9facbd10bca2f525cacb9b172e179c5ca53e981fe04929e7d3cf27d217ac2f889d2a7e71da405953b98b4e16b49dc4c099a321c5c6b84c079812301c2f88c0c9813179c2f58c08a7e3007405453ef9922323418a8c64a7db16bc65b53eb81ba47aa4d8c9b30bce26c25dac5a70b522edc2f38bb4a7d3169c2d489d90bce27529f3c0bf09094f9665f93e39ace15c46b853e18b4e16b411e81f8a7bf08f414c53dd996e132465e53db8b4e16ac1e853d98f5a1d629ebc5a90b5613841f542d5854e0b523ffc7ff00d94f563fc806ca7a7112420583cea76700dc9d953d199c2322418a8d1ca79f169c2d489d713ba17944ed53cd829a049a9e4c5a70b524f244da53cb841a09129e4c9b30bca26c29e3c5a70b52251c2f28944a78b169c2d48987278726142f28982a7834edc4bd53bf987206246415297997e30e40c4818519064a5c64e531d81de4c729c8c75b2721483690682d0a77b0cf415d53bb82de05ac89453b9847607e29dbccad194e0c5463353b5846608629d9c0ff00fa44a29d8c5a70b524ebe03480670c3d4eb62a38bfaa75719ec37e873ea2cf10248b3475d8eba142a9d4c7590f5243b29d3c6370c7e0afa9d2c5fd0fae1eac1aa53a3867a4e3c9d0c67321814e7e1c2851ea73b0524272939b880e14828b3c23722cd24ae38b85af12554e661d783d0a72f10a4242539589d613cc36d53918ef6070297ed10325f94e3e0e781f4a71303b43df4ff985563fe29c1c30b04be0dea9adc5cb047a43029a7c67505394a5e0a7811ea4bf1b849a7515d8e124a5c36d47f79c023f84135901e8c5703cc92f44db82e244dc9c84381a71225a438284db26b61fe44b384b5245e25ac1c0873d0c5619dc33f86bb12e20bd42d484290e2245749c783850fee25cc39c83790a72194c84c866b0e921be28aed3910e2215042a284c1098605d49ba918e87034e244b4870512ce48bc4b584db0ff2433c9c1838102e6427c328825f22ba15029c1c7f712e61d349c489690e0a259c917896b09b625b42ab90c30846122c39e8677270611fa9c9c4230a9615129c8c171271f4e341c151378db244da9c6c65104be09843f553898fee25cc9c4874d12d94e269c48966a717107c24f922ca7134d6c8bc8971271225d437e84ff0e32178c94f53898fee1d244b95387847607f226dc7f712e61d244b384db12d225d437e922f0aca25aa9c2c705244b12e491244db89b61fdc3a68972a7070f5c86a44db8fee25cc342896d0e9225d427e870526b645e44b887110e32178c26d85dca7030514099537f8db214cc29e908d0705473638091cc8ba3174438c83d709ee13d29bec5eb0e3144de2a4842f226d4dee25d84f4a6f30fa438784f4a35714f41c0496f8eb646aa4b1c70d213125368a581710ca20e0a3fdc5f10e311fde88d87f712da1bf43a589748fef4d6c3fd87f722361ad435b86fb0e061bf4382897112ea25a42d483050cb248f44a693790de61bd44b7896312ce078c2d985b506360c5c2f985f50226132488784930ae54de618287f90e724b4c8f184bb070625ac0ab852a86ff01f41bf537782e20df29bac215005143ce2d490f2a1331ce484c537388464492897c255225d07ce37b81f326e30e2419a536f8ab2040a9b6c21906914dae2ac91f2a6d305c428f536781b20b4404c91a10f2d4d9639f862f06d94d8e08684c4a6c308f40fe535f8c0a1cd29aec67b0cb61234349535b8dd2259a9acc5e3058a1a529abc49d22754d562ac84f4a6a70bfc8628335029a04829a8c1f30ce60a5a9a7c5f10b611866338845908c2430407786190c2e01b29a6c6cb0e6949fe39c927ea69714c460647238e521c8c36d5349855608029a3c31503c94d1687983eaa6871c44183821506914d0603d80e30f7e02a4065933f883e1a34946533d8d160aea99dc01f01ca068c10880caa6730524272813288c718dc322845c88b7118c31e845aa66f115c2238652a66b045c1a887738f521dca999c14b02414cc633985c4a65f037c3e38494a65b0a84065532b805a036c3aa53298c7e194422f532783120462992c0fb03060462091c32b02454c8e37b85caa1e310242ed90fb21e1121e087831509920ce459644818902121a16ac7590f3a0b52990c0f509614c7e0308522a63b113c2584a9b8c6e191422f4a95953613fc27e8a9495372a6c27c8aa6a51b19d4946531ba5a2048429286f502014c6632c8694a62f0fd43ad531585fa4ba2989c7110d16085c2ef4445888a114432953118b2e12c2987c10b0db54c3617e86daa617074c0fc53098b161472983c5bb03f14c1608b800b01314c0e26a851ca60303fc09052ff86860cfc36d52fd868a1b6a97dc5bd07a14be603e80a8a5ef02240bc52f583d21dfe102875f0efd1e1e3c38772a5e70ebc8dd860507a14bc61848028a5df10a42b48548a5db08e40fc52eb8476) (ReplayFast.packedGroup 6 0x85c38893130692178c1a5871aa6b31a2c15d93590bbd55562f18694a20b096c8825553817e1202aa8c0fd0265553e32f86e70b65150e2a18545098655362178028aa9708540ed5549898210b42a0554782b644aaaa2c6850ab61212aa1c66f04aa0a5aaa0cb65136a05845e0517b8d164c4c10b85e322f554fe343825105be19bc15d833d052d54f6128866f0ca543d6337842921e94dae25d936aaa77007c0118178aa73106c296437f815a01fc1bf552184920b1c8ee54158be2505230cc6f30c3143c611b90f0a55b1ce49564119826e04628aec5a922b94cd609c9334a3c71ce48f1551782825482a8ac4012a29490e3749242a963088ca584d438c72350a8d5c5332355422e31c908a8fd308c43f4531f86b24c7aa30c13928c111462278450a8df0feca37528f8b4e4a3a993c137264d4d1e1139346a5e7103c97950938ab6424aa6dc23d2a2d4c1e11e9306884b1094a6d54758b0251d2a33c42928cd497e32b925ea88318e4a20542d830a50b2091c14d02454c561ad9314a58b1c4496252cf84724b3a971c0d525c54b7e07092dea40b1c0c90247e58e061f923f1c7030fc51f7638687dca7e7034c16b93f30f2925961c08964aa4f038ca93546b80f651aaa9bc14b26014e662019398aa6b10349ed524d8dee493287fc03921fd0c0e34680c905850c061818300aa670624771529385be4a4aa98c6fd0e7907ce17e835903e502ee388868907d2178410792c5253e0c1439c85a922ba183425f84e923c204ac8a384890176521aa97c4150a4908fe277861c82fb08fc0be552d847207d2a64c3cd29920f42a95c3fd01c21d52a94c0ef015d549e03d868d019554960d495238d1a4852a90c71706a949c60fa927103ed547e0e681e6aa3b1bcc2e2551b8c7a1212a8cc68d0905545e2de81f8aa2b08bca89c1410eb5544633786acaa1f03b4a6e550d81ce4852a85c6470ca21222a84c7650385541e077844f25f154160ca944aaa07053ca608120aa0307dc01392faa9ff18dc3238296a9fb1e6c3be40ab81de02aa86ec24121b953ee04580890ca553e607a82410d520bcaa7bc0f309610c061808028a9eb1a1420f866d0ca553ce3f594f182e600a28cfc145233d48ee39c923aa6e3039c043531f85fa4dc2160c065263d0ae61608647057153be2d086790c6953b63029312a9d71bcc88854e985fe0e1485444518e6e114403e917328f15366a6c8458a9cf130c2a054e58b56169c03483d0a9c71a3c3a754e1874e1ab2a6fc0eb29bb01f43df54db8146095c04654d98cea1efc22d54d78d061772a6ac56723bd534e27781328fab45ac3ea850ea9a312048dd949f083e1a2424240ab889602aaa67c71506a951ee06f947aa99b51f41f5530f821a4c3aa65c071299552c615594b0a997033c04d54c98ce21712a63c27f0ca552661d59498a98b073410054c3888a02a2a60c019029e104403654bf880e01b2a5ec76925c152ee020896ea9731f1424a54b7834a072aa5ac7b500ad52ce29b854ea82f03bca0b54b18b9e081a2c2c7270e42442a270c40702a613842c2851ca95f0c541ab5455862a5152a34c58f02a6149214fc41528d10a5614a863f053d51a60a99468a95b00743df54ab8a6e1542a54c1872935529e20783d0a94b10241f553a183ea4e840fc54a388aa02a20aac1550e66105429054a181d602a2884c117221206f2947c2fd251d527e1d7840307995276206851ca93701cc04d549987e20f62a4bc63d091152560cf92a8a92701c406780b4a923442c0995169837a45a41aa47798ef2070aa47c07b01c602a2a46c1a928d9522e11e90e48fcf01f43f3548981fe514a98bc041262d521e00b806c865b0404090431f865a0c7c36d5477835651da982d1a12609046e3b9811aa90b01840328524a907442ca2d548187620f3a873c4130b22439aa3fc2430c4151f634485dea8f7010401983ef12dd4c9609b9324a8f301fc0408652a8ef138ca36547588220524271851ca5f7103c97d5473855602ca9c7c231271d50de0179436a8e3068c9a0546f8756173c1ed546d82924aa2a35c0e30f7d51a601a80eb00d94c462089310a8cf15a42a0546588ea11ec329546383564aa2a30c0fb062a045aa2fc02707ca0862314c06700d2176c311427784420d42136c26d0c5209daa2ec5bb0679516e0a484e3026551663ac87a906a1515e2748109026551561138350a8a7053c09050d780ca435aa28c219003e032aa27c21d039a07a29c8c0dd272104660df91090231437607a90dca89b00cc1fc916aa89701e40594db79b6e367aa24c93d071e24e26a1c64b0b4e16b4a2080a900c603b40fc82969a83350c2b88d40a88f020c8945445993615c464c54418c965102a0fc5711a2d3436a0f8d0ca887034462b5441853a4bb414d543f8d2232e2a1ec35b27714f2626493c8a877319c09d8cbca82b17ac5e651ada82a35541fb8d6c999333248d68ce08d4f1a9c30d5439827e04dc6405437a2d61dc408c543581c601ec0655433992a06146165431807200d414e542f803a0482a0ed16b0e2e5072a16c0d7285701cc04c52ed8b4e16b49765429829e1492a13c121066d5096a108336a8471b5c3648348a843050c07e8120a83f31d418a8cd0a83b1e9c1a9541b8b224c72a0ccd290ae234b2a0bc44f015133261148223199150561ff83fb1a99))) (q (q (ReplayFast.packedGroup 6 0xe141ac86bd28490c6618486fd254a0e441c98b6b15ae12d427d961886131bf448286e30e2624541848305129a250cad48a11022a0c644228b3b13fe4e2e340873c9adf55b41e483b896770dac1509171072a055c3b0818b031e1ddc06b81c0908b1b8c282834f0e390c6637e91450e7e297c340955713fd0c2648289150e2612ec37e86e3167604c44a18a23142235bc08a82f7071e27fc18d831903ba4e2c18383090aca288c422954d0aae108c2a4815702ee0dcc03e8089049627ac33a95c385b60a62aa6d5492a9a15029c5c34b0dfa1b8caab834914be07fcb2487e5234629742f1871714c2134c33595c2a51f0e2c1d44d6f9446591c5084b3b89761cdc371871302624a3c5114915920a1cdc38a964d060a593c9c58393216a42c42ab817502e644bc48a83811596222c08a912916760de4a7a874e922b42c40b981750e2a454cb0e85a72252219c45589151232199c6b7561d84b61c4c25d8737213245bc33886f8a717241437e964d0e6e10a42b290b521621cfc9d591450aae05d40b986812c3a2c349c58b0aac3b454c48c934b22525872b27c7132b52593637e964b0e820e4c56b917922a62dfab25c6fd2c8b0e443a0528f8dfa0bf41ac928f069229740ff964914be555cb2256498bce1f92ae3c385207f56a435e925096770df481f853727d23be2484c66f0535241648289090aa24a6459d4d6f8bce4a7259dc7150a361b8c5ec86fd096a13ec6b7905506260e1459d4909920a154494c8908a75319fc2ea503f86fa40a69f48ef692131c4c37189c32b522cec08a8909205204c452950298dfa0c141c98b032aae45e45fb4909a8423bfa482d5c70dfa48bc2a887150a361b8c482890917b212d427d90551ade0e6c1ce839f062640fc8da90291f7e132c11780dd027a0fec9d4560f8496472aae3c5510262583c0bd929914a6270c1c895c6ac8f0bdc9b2564593fe590e1c792baac7758ec4e65641a13a4e0c10c55a9a25e0c141c2835906925084ad4563f820a4bdab1ec067026558ee3718b4317ca58e608a959283db1bdc0f68338ac6f08ac9d4522382c24a1226bc70109f612d426b9223236958d612882db267958ce1c68eaaac6308cc179562f942204544a152f1860e4bc2a18c651085a10bca188028ac27584c5f25577885255da4d0c9a10782272aabbc5690a891716abb85c486430c8436d562d8aae42d2b15c1831de958a601c8037067555460a19550ac4f02b4a13962584c2449a0f8c603253d07b60f881ed0431588e06482b8ac43058c295561f82e24acab0ec66d2c21586e342849f0d5958668bc84d716fe0f5c30e561781924762ad8d1732b62151ab0ac6fd228a1cfc5f286812c27555c57c46118e221842af7c49f2bde5812b08c68722b5583e94c8b74aa7b1a1ca9e560d881a1492b05c17502e644a2ad7d4fb2b5d58261bc8652ac0f180c35655b18982130cad88652ac0b19b424f958aac07055c9425601893e57fe20f845cabfb10341ea5577807600e42e545c5aaee1712afdc1dd0635564e25a9592abf3084415d55f78846117aafac711069157ce3019312ab9b13ec8da95cd099557c62f186aca3c71c4c8f155efa8d6120aaf6d4790159565eac184b72b2e4ac2af5cdff04d63f7aaf4c6490db51f5620087d4abcf1b64977557d8ac655f2af2c6890bb9578e2f195daabc310a42a255df8d2241b29acc21326b1577687f8338abb71c3437a835b0e6957662d783c4abaf1bcc9ad534d8d864d32aeac3ff0eb5574e0c38dd6aba31a3424255cf82e2449aae6c5e307764302abec49d2af9572e38485dc8d9b1b143668734ab93178c338951ca4bf1c64263925eab8f05647ac55c58ca20a62ac3c6792b0d570e1dd85c6887b106c21e55c182ae45c2adfc1ff0ba956f60e78218a34719e42f586ff0ba506fe8d181bea4e72e149398b20ab7700bc01984d08f6f1f1c3db83c4ab7317ac37f871aab6f19c42e355b595a64a7c56d55b38852156c2a255b184ba096401455afa61e05daad6c42922b156ae2648fbea2cb198c2d840bd836202f48b255a98fd20ccaad3c4bb0db556960ab8372a36b1b8c8da55718dc655c2ad1c63306e545be346916eab430f0492f4db7830a36daacfc2170691567621b8f0aab371a3423f51b58e0246d2accc06900ce18927a2c1831e89565e0c384d0ab2b07fc1a58348ab2713ec2675585883e5612ac6c2590426076aab1d56303014c8e01c803505291716991958d0b895646010802502ed563e1d9958d881e0f32ac5c41f08bd43a633690e88cd3025c3348272ab133bdc6ff81891f39561e2f58694ab0b12742425583896e106c2975581a8f202a2abfc7692a5555f620f9158aaf703b405755798c6e191422c43b187620f4aabbc1ed005144c60109130aaeb51e49c454b9a972015aab9c5c50b92100c1d78671079955c638084fb0e393cee7c18edf03063ceaab7c7d70bf955b61f38028aad703bca6e55698d1a0aea90cc6470c96194490c5567829204ca99ec21726790ede1db84c4aacb0c2ca9d8382a27f44fc10c55638042131211ac067046a048419c556182e21574aafd38d226e0e0aaaec5632ab703240d8535b8b964d6c0fa5559860a45c425d81750982463c1088028a2b31a348ac542780fa02b29a9c2ff26a603fc86292eb066d4d4e17f935303ee019c11d9426aaaf) (ReplayFast.packedGroup 6 0x48ba448c8910dee2bc4b5c8b6095e3224437b8bcd21962bc2acac6ff0dba1b1435e85d32b2a1c6a5e6c6f711225acc5e6867f2a612c4634390e891231b7437e96bd049e13fc38e91ed27ea1d9437b830f16222244b5fc22f09fe15cc1ff9272ad7b2c4437b87652d7a2c4437b87652d7e245456c56bf96221bdc1c88a0102624adc57d56bda7561d3458956bb88521522b5cc6bd2b51567e84e83292b3d2c46b598b10ad6f56b4b5ac59128cd5ace1ac959ead4b108c2a4569b88ba155ab16d29f0d4a48b2acfc6c50d7a567a9ecd39d0c392c4658886f7122a45e49ec5415808200fcb4a53f5805e00cc26953d9970a4df637e9642a4e715d42b9813d01be5162907d42106652f3e1c2837c971b5a6c2a44b7f8cda5842588c6f716fe45e45884b7fa2f21bdc9348b850dfa4adc3a08beb07222dde0988a6496df138c28d4b638dfe4df25aac3ff28b12b6e9d386ac944f2f3c5eb85e717a5265ea0a93f48dc34f642ff420b89962dfc37085770dc22d8c2658b7f0416289c8568adb241e2dbc245868d132e4a1c5bb856521624e5c0ab80b103391b862658b7f04165ad451344cb932e2e2c5b7870509962d543708b629717132c5aa936b16ee2d8c94c96a489972d8c265918916ed132e2659273216a42c42ac820b144e1d2c3a68591171a2e2c9d5839315b61a34b59527396de132c382911b24e5430e23f88cb880e0faa265cb630dd22dfcb168b6f096a430c27c84cb091a2e2c46592b717195ad60da8996ac5b10c4b1656b3a72e48060419200ad63020c0bb56af8e161cd2484c2eb121147d6904822b045a1c6a8aac74116431ad48fa4181820a020c0c04a8988525a1a465c3bb0782170c5c2462d8e1a1cd2105c20b16fe04c45b7862d09f22d8a316c20b16fe15cc245813116de1c1439e862d0d02455456d95ad16ed082e0988b6f0e0a2d8c105922f16ed082e4cb96af16aa072410584290aba232c56d859122b1232e5b1813116de12d44658b850782476c921921f0bc613dc27d8b212bb62e32465c13116de232c59081152b265a92465c1f31512092433482c724e507b60f68348841704c45b784290aba2d8c46595b328ce552485786c30d96082c09496b1094616743a6874b27362e2c5c695a108fe2e1431b95ccad630fac03684a92aa55abe4cb8b6302622dbc38286e18e962e3437092738e9a2e2a370c4fb0dd212d426784cb236a1b8408a83bb0bc649cab56c55d23e55aae2f1929cad5309648b756a782a601b42038411090157ee08a95faad4b1d2c5c656a388fe120c064856c816701c405956a18512543a0bec40d0076039c0be472b8e56137c36d411f8296047ab4fc41f093e1162b4ec69d28f1491612d9244ad370204056569982c254e2b4bc41b0c69584639c9610abb30fecaec50eb8e6e43aaab2c25f2ac945be39b916ea1d31cdc8745545894e5512a8bc22f2a2d581e3359606a6a30e249a852778e6e49da330c6ed0cc15a5638193a8ac0319b4b0051db8dda476aad6c5692b59552e183954a890f0d2c24343138dca0c4a94ec663253947568ea8fc2ad2719148f35691a8d646ecb00568f893e11fab46c6030b8d51a68ab9468ad17179c8f656898ab212ec21490b526f2162c91656878192432200ac7ad00295a16126836c85bf0b7ca885683875e0f3ab40c685090559fe2ab9576acfb123432d8696acf719ec34956798e6e16a434590eaac0f1a0cb03527b8d0a49eab3bc7b507b559d6214855b0a9159ce32284608ff715ac9bc46e18dc21feab38c0c92cdf0b6cb36c68d252159ae0e4955cacd3094434382df05750a1e342866d093e0e74356427984f20a1c3295667a53e280a93ac55f24e9599694f8a269adf47848998d6f0051598e32782beacbf19c4899965f005159862f587e2acbf0f2422c55cd8dc65732b2ec249058e19a22e2c66b0dee1712138c249058e09c293bc5a924ed59660b08a52a4bf1b8c92f96588bc355b42f055938dc6564a95fc1ad257d596e03082f2acb3167c35d565787c60ee20a8c15103954d4616d9350a4ef12ec93b565589161102b29c02302ed594604b81151b41040e25d85492ca2040a9acc25926b159462118556a6a309449a8525f8dc617c492f564fa7d20494186837c929b05c42b391371299593633d9122abcb1c44af255cd896a5732a50c07d2941592633d9530ac8f09ac76b5073878241cab1dc4bb25a558e6a7d8176ac5f0e4439f561d896a1aeab0ac5b306221c6ab09c7c90f4d568e064868d22b2194415f555b85fa0d641a4538dab2a56e259dc777038114be25b82f702c2568c29749058ad2556a18cc2e505710c26323829a849f241437183090632093c48a8b3b096a13ecb0996152b9e05c42678115115615a49c65615ac5e133ab09c3051286587c3b2838096770c14524961f15f21d963409530849f4adc18c83090dfa2414371871516d626e45249615071e584c599811505ee211418d81dd049e10c42ab957702ae4fa40c783731dee023c123838b0e9e0e743378298849f292459d81570316063c1b980d7049e092c0e087650139584e1c786fd05fa45e4b09561984220d22b0ac6fd2c2a0bd49b255e78db24bc4216854896771bf48bc95e72c250c6618486e306322cec95283932c320e0457c96391595586618286fd0dc6555c8bc963a96770c6448ac3052b52)) (q (ReplayFast.packedGroup 6 0x13540098bc915de53fc4144013802649ba284c27f0dfa1cf4340917909b2132c0988ada8a0f09d406c826e8027141c0098055008a012c28492728a0f17e4113954e8027197c1a887a30f4e1ea43c0878b0f921bdc38c954f0b62141c01883c30012004c3ac81e5122324442bb80dd01ae09ca488c0e101b609ca37bc5f70e2e15cc2ba80df092d136613f8891065210c437e830f0dba592426c824f065e4a0c2b980df0e3a1c6409e85f70bf20d44b09849689b3132c194827f0dfa1cf4340922f0d865ab426c81312afa2bda2a6c423215e4492194c3290e9a132c098854d0652132c13f86fd0dba1bdc8bc873d0cee1a04414891115b72edcb598aea92231bf49c284fd15da15cc38c82e50192122c2f18ada90532ef49128bb28def132c36192548a9b132c13f86fd11221bdc37a830f0dba1b0c35e832f22f24fd438e88290a36495437e824f0e7a19dc8f685e3245e0cbc2a6891109ae17745ce939920e5244637e91ed245e2444b5f48298262132a194c6f506521d3a197c4ff049d0ca626581c906520cbcb24827e865f132c13f86fd065e2e645e095390e7a055caae8c12865f09fc448865f0dfa1b7435e9179245e30045d383c10b621cf42f1867709ae4a7c5ef432989961b0cb5a86c3112209fc26588290aba07242b781930dfa1b74b24873d0d02420419495ad1826476c57443298ade09fc38b832f207a0ca4829432f84fe1c5c44885f90bee1bdc36186c10d7e1af48848f93065e0c7c1d18ebd1eea3e14017813b0b5e44047d993991f6d442609f80df236542067e090810e3a1c6406f813d0bee46ca414c58d28cd132e13f93ad1052442412786bd2a8645e4ad484caaaeb0f8c23f55438d7a5accaa195a904fe4eb44149109049e1bf426c873d0d025a245695543a21209fc37e922f1052093cb24874d275a24545bc53558d861af49aa53adaa864eb413f88292212093c37e95310cfe19ec13f88910dee1bd418786dd0d7a556c26c94212aea2f34b59874d14d555d632f85e322ce553c38d87190b62089c2818505077a13241a887a106d20f64783857d1e11550eb25827ea75b4df413f52238f4e1e6c16844d989b209fa884c915105244249118b5ea213432c884522384fe1bf439e868104fe245437e910915a21cf433f96b30995442613f86fd0d7a1cf433f87410722556c4fc82171481304e33d868115e52ffe83581991d1920a648a882904fe1bf48bc873d0e8242b433b8391041609fc35e8bff2d662b425ffc20b09ae47b42f193132b692f36b3389fa905309fc37e873d0d020c3c36e8bff2d6620a44fc882d17992ffe8bc86fd1482212c4278bcd89fe47b4b5f871c84ff304c5ff827f179a304c86586f50a262c1c8bc96b31805144e0b0912a84ff09fc609856f0a261b0ca7f9222979b4eb437a9179179a567c4ed4bcdaa862f348845543979a2ffe8bc8bff22f92f3637a827f275a15bc28986c3179a2724a7fc0c924aa15a48ec4bcda70a2f329d6d3ad2446304e48a8c12a44709fc37a90cb15ea04c458087052445304e37a8c1316cd4eb637a8975215a252a964c7051381488e3a090d12445304e13f91090262304c8e5c70521a11f8627c92c887630e341b8427f8762144c13f86bd0dea1bdc33686c10d7e53d424f841f0fc21a14aad91cb2732459cb0095750d59472e35e955b03aa120c04295a904c51f8634282e50d5a556c8b382b5090519868bc8c0e84ff5b0437a851307620e24175866d04fe0a6c123825504a22e0c8e58b0e84ff1bd428983b10712198436086bf04fe53d2330c2eb0cda0a5caa182511706432c58743b19122197c28986f52d822f2c5d583c12d8a0ec417591db0bc619840ee87e129fe023cb2a951087635b04b6286f5156e2f2c4488bab0782197c37b86dd0d8627442ab80971bfe413cacb942707624eb2b62c6f52d822f2c4488bab0782197c36e86c3070a0e245c18ab713a2565c5fd90bb24aa298ab61c39106e15b063a68512ad7b0fa491692c5025e451a706c0971c1945f63a187410c5e45f23c2c7850f4d0dbe0ac873f0d6e0dbab5cc56f0e9d4dde1c29376a4ab155ca3345138dea144c3a75223871e2c02884d1790dea28ac10590ad2d662b7a5ffc6f507220e3c53696b3140d144e28986f522122ffc33d922322462f82911cbff0cf61d0c88485130dea45e4601813114b642b41c88b072b3e2dea884cbff0cf61cf438286f50d8610a42ad854902ae4424b4496b3182648768658b00a21345e437a8bf3122a04c426590a514d92ffe88486f522f230542898c052d122fd43828bff0e79442637a874e8a271bd4289874e97131c14917451397fe2e2437a91090a2624545b38af10415442637a8c130e0a48bc48a8b668a271a2437b86f50d861af42af937907d2144c90e4c138dea24545b94bff8dea19fc33d8681182a5acc58d4b899712448c25b96210dea488c4a58bcd826227025c4c6f522462eec09890ab14892d8633d8742962b04dc8844a698d120854242847f018a4952448c8910dea1bdc35e8b6117fe56a45c48bcd14d2556c0ff85690852432c58a96b32d0e304c1eb9694979b1bd444886f70d7a56a45c48391228a304cb598b150dea224437b86bd2b52432c5c44b6191221bd437b8bd116c22c54917870517de04c48568a6896c31bd437b889117a25acc6098af18e06) (ReplayFast.packedGroup 6 0x34fc3c6802f0d4e0bb46aa9213039a33549dc83251a45484e9a4820518a6173c23c8d4a85db0bb469f8147007e1e34121921319aa07349a4820118a60a8415281af019633fc00b807b290e30bc1f696dd0ead484e12185a70b5a00e4a1e806d28ce0fb46a6875701b6038461792cf19fd1a9e10f822319fe1a9c6aa42ed828e169c2d480652dc6087410f822319aa33fc6aa82ed24255b8e06680651a7e00fc3c685a70b521d5cb6c8d5528fe50f43998cd51a9e07341fe93491a9a03a462956e1807e088c3ab56df807e0d0467346a78b4e16a439786a6adbb036c86e8d4cadb7179c6aa56d987da5b041fa96d7aca2352a976c6d70d820a0c19b92ecadab1e841a856d38e2a5b462d385a90d4d5b3e146946aad9b01ec05356cb826e045a625c0d101ba312a55fc67b0cfe2afa6a0c5a70b521d2c3a6861a996b350465a56b38dae5acab64c0370b5a16ac04180ff00515b1e0c48c22ad8b1ddc0de52d7a5ae10041ff8d64a5af4b5c6ba53d38b4e16ac9e956c187f610046a756bf8b5216ac2b283eaad6b30bc61a84c918395aceb5692b2a7bb4f7463353eda7da331ab56c16902da44a2aeed5dd1a054ffe2d385a908264ffa8e1d1c318cb06240c28c64ad1f090448f568ba7720a5a889c64b0c72444ab43cc21195609ac6535677846e0862646cc8d191e09ac60f51c3a386319a9bbc415123d343e0328063123d332e113822b1995334e172937698f3334c687831518f1599e36b86c12849595687f834888971b2436086a50e690f3e22583ce85db169c2d6803904720bb40fb56518b5216ac27283eaac971b2436b82ef05ca44f41a453eda7da329ab14d4191961565eacb81caac3f0c5499a45d38e0e174ab09c031044e25baafdc31519b557a61c481f6abbb31bc2648cfea7f34fe46bd55b58b4e16a4ad4c06500c6187aad3c6792631567e36486d705620d22141c5a70b5a0a0c11c81f6ab2f190432581a3057d4fee9fd8d7aa87f331ca1f8caaaa8733742d78d50aa8319242d386390b56102ca8dc45f07a54ed69da8348a9ff179c69e51e9845647a2a23c105288d525e07282bea4075084901548b862a3f7aa33c413123d49fe009962924fd4eb606b8137031206f29bbc687222d465e2089196a527093c33052878ad63c4a941c6372a3542fe97890bea4e712e491a526f8cca17ac34952518c6e525a921c6df16c547f68bc820aa34f101c208847e968f45645a396868a8755248578542a1a7181cae54e0d8072522a60ac2ff26ed3016aa8920297f70e7414c4bf58cea4d5a5f4c3c11c192f5e8979426975f02a4057866f28f10ebe20f844b075e120a5c7d625015924d6b5c8934969b08ac8d34ac1860a085c8b8823f069229be0a3946293bb413c77b84c920a924d65eb8661126a30145608a6f250e277258dd67700ad2b063308935180a04c45fa8bfb244924d649a8ac114de55845608a6f17d22e3c2c890cb2b5a2c6a560c9dd158249045c74ac197d2152c95a8c1517ae2ebc4ee8935122a44bcaaf8b4d27d22b04a139650982b2fa495a8bd70a962ebc4ee89352abe055c1c98b1b24d244bc5a692a315812fa62ad90d314de2fa41c9839116362e3c12d909d073a4cf48bc8c14a1a756ccaa4893502e242bc5c791fd071e434a8fed549126a42bc0b88b8f02ae47f4869d0d3163546ce1088302a1cf1c1495d4c119dde3e5c0c48df8981f032c90a926a9817065473e4bfb8e0a04c45fa4be98e861d048a286810e0a305458d915317e92e0e20f95d0968f10141f54b0f8e0a1cfa55bc7372bd215224a6c21525b5189e2cf865f0c690ec612683b0888303bc873443b8882189c21d491f8b52169c3104661a9c6304448f8b83129a0e3c58786612c6a57cc3889313042e2adc60585e32ab64a745a34bcf8de257ea5d5c16124712dfe11e81f694c70c2c12f838293a351e4053442188422dfa48fc91f129b1d0c3a091790d021c146078b0f22a62fa248fc91f129a2d1c00982ff24560e144e8835923c6554492849d1929a2d1c17f937717f62f3c0ab922b0026247c8f1917517d125364a68a6307262c3c4e8917104b644bc55b86670e72247c34691b32a8e2fec214817502e644a43298bab182219ec8bd86609757274455b830f05ca43a433582bb1756509c605833d012e078c6f051b3a2e2055c8d98be90aca44ac5fd51b38d1a096c8978739123e1354382856d085205d40b985372252194c8d9911b182146ce4e8830f156e0b94874866b05762eaca138c0b067a377e04b81e31bbd2536182894c979710b41dc494d923e2f2cb0f894d161e2fa4892c70527152f2e5e5813117d12f2e5fd8b891795442637881150635440603e8028a1031cdcad35073857604ac1714fb383c6428a609c217019256b415c812921b92f060098039006e0ce2574c4a127cd07b617e801306b2556ca129421071207b4aee4235846208d256dc41f2d1d224611282d10f321e0c3ad800703c916c61df85f70b6120a633792928f930384a5c46ff8c6e11fa37bc6ff2d151bd60e882628bf305641b945d18dfe174226cc65f0b61132e3288458865319f4163931884ff13ec1e0924280271b0c265832900265ab426c827f0dfa592439e874d1782304c9349541225514263a689b480271bd4a71827f0dfa1cf4340862f09b20ca421884cb11220c3c36e86c30a12)))) (q (q (q (ReplayFast.packedGroup 6 0xc9c69840a7a896329c00883cf0c821b5c2d386390b5a1b042cd86ad259e029c19a459b80220f3c6538d671af634c41ce859a814f029c00e8ce6a897049ca21d4e5002150be1fe84952336142aa01c1c329fa0b42613c0dd01ae309a674c041007e33a29ffc13f27f304f468b53f3832a06fca8252eb81be510a69fcbc70bce2f12691c24f1655166e36486c10e6a30249fc893482fb00440be8d2329ca039432086490b4e068c0e5859b0b124e6423f4d239a7e05f2654c7490c3d329e691801082fb4bac00885a70b563114a5385812842331c65c83ff18ce4ffc61080db2806329c09c813b195a05f465e4ca7a7e6329c6a78ca9007e331c11480310076169c2d587572342511c64594232951500e9ff93f3007619043258639287e1ab4b438299288e500aa11c43107a5500e61091c312bd4ffea478455197d4fce66393f3195a160436486c12a6a32f439a871727fe0a0c65853ff8c8218e4a1f86ad12694fce9dc832519611e863d08660a5d700442c080110162190432492eaa66b169c2d583d31ace10c422a94cb18654cb63c8876c8d53169c2d486a8a3df0fcca8946a98d5247ba6a8c4b509a134fe00886410c9234fc6a893d325d7120c909c5a7273144f62bf94b69aab190431c94e09a7f355400881a51a7d35566aa8010a2030e7c6984d558b4e16aca068d769aa7169c2d583d2879f169c2d5840b079d3546aa093da89b31b9c26c4d4d828a525216ac10505a9160620593da834316040d080f31a97054c0e54d3fa7b616248ab4d238b4e16aca534d118a6e4a5267fc0ff19cf4f6c034812099ab067c0e54cb7880e594263dc4110a390046008942118f5325e1c487be98a7192431c969a985f0aa49f94c07889e155a4d1c41128511e862d385a9180d1df62d385a913451daea1787be8e670c3c86c43a18d4a186a103c44f2a510796033930081332a7c04b8b9e8023354c10381e500220264a0194ab1aa1081e6a8857d1aa5026604c85951aa102661d082070d921b5c04c925d0e5e0d2204ccd3f0e6630bc04c83a119fe081c68881390d921b5c0c9834921da1dac0d187a1192e314c3b480d30552512a399c20703ca00441d08187192e062465b873328461dae397819f24b91cbe320864b227a525c397473383ca00446a881890b2a32da397c1452b2d0e860f28011074230bc0c4921287430e9c0f280110742500a0f2c2071a22043c115822719fe4bb466a4099840e34442d385ad061e0c5466a8d23051a07ea008c72f1a9a081c6888139021e00bc36b85a90d82352c3be87a70ee21ccc3b58c53007a1d5c3c0809919aa0ce418a9461022e325c07c801103ca07a416a8c2f04d633fc4c283532da65b6a16ac5ad0b5600d488040998e5e3534399802f1a96081c68881390ed6314c01e875723421df43b8810f0c82192c2d386390b5a16ac01c92ed19fe0b54187811701f2002c07d8029192e01f4617809904ca2dfc87f8d550d5a339c15e8691054e25ca16ac207021e4bb467f803d1a2204e401785a70b5a0cf49f081fb19ce355413282d48ed71cbc6a687330efa1dc46a582071a2204e401785a70b5a4bac67f932d19aa00e4a238c9701f6045c187833d27c207ec6918ce71aaa099414696e1185e46843b5532d8efa1dc49758cff0e5e35343998d4b040e344409c802f062a518408b8c97000a0044a238757006a1e04617826b03c94bae1038d11021e4bb466a9461192e06a4acf950ca4270e9c65b477d8e5e484c3be4d4f84660ac489e477d805e1cbc6a68d4b040e344409c916b007e339c00282071a22169c3be833d19aa0c544004d4b87da0ff41f896d71a9d1df618793348ed701cc06c80988e5f1cbc65b839f1a451cbe3b580d10e5d1dae1038d1102721dac1038d110ef61df43cd92eb19aa352c187932c9a97081c688810f25da33fc1158139005e169c2d693e103f60cf46aa826519ce4c5c1688d4b054e11ac629532d840e344408792eb19aa4bb467f822b0ef61e9409c8350a5d71dec3d286a782725152270c5a70b5a2dfc1c493e0840f16a4270932d19fe0e9465b8137040e4bac3bd86a721be3552975c0dd0ed706f469f81990e5f354c2378c528d4f4cb467f822d074a32dc06e81372dbe00bcb6c875a840f081c2708189185e541c6a843a1ad42348a103c72f196e081c8d08c970d4e30bc0c3876b074233fa3b5c0d925d650aa397cc970d4e30bc10391a1285a4bac3b58d228d4f325c07d96df09c2081c3b79467196e500c09b8117061e4ee466a872f0d4e08941148cff27fe3552397c4e10e5e03bc01a8d4f2d820fcc6aa81471a96090c87246a79a461a9c3b5c39719fd1a9e65b8137192e00bc06e875b0ed61a9c6299505055234fa353c4e108de354a270c02f1a9a1a9c1a08ce724264cb467f83a5196e04dc69f821f007e0a942709208a8cf0e6469152eb8b4e16b4132826b25d633529a4c0fb2d954cb61cb8d22a4273534399c0e101aa036c67f8c53185e5b3469146a787da1a9a103c341040d1cbe3978d5507ea352c2348d528e5f090c39994668d4f169c2d48d4d07fa46b46a7873328fd13862d385a90d1e1a446aa872f0c35081e67382071aa50bb60d49214840f34fc3c685a70b520bb40298137027632dc6a784e1034a516c6a5801d040e3554399841528fd081ea5885cf18a6081c072932c85db) (ReplayFast.packedGroup 6 0x32418c4c19883e11825fec59f23492e2e27e87010e392e168e0892496c73ae46ea81871e4d25de1c386a8905300dc01a91c490473aecae98f288ff73ec4ad58eba8f831bcc92547a19b3e3ac40c28e988f0f04f47734779a50a243a394c32f16c51af6389801305fa4202354c2db2645187e17e83591781173e1d580570f6a4c0c1ec458181ce58c2243c2370812176c30f43d388065a0a1d0c169061a4aca1cbd3470f0e5182141d2d100260cb20bed293135d05360be899b0dfa05344c7873d22f21a04105915312c905f60a6898f22f2082c94f8729029a263c361917904161fec8a9893d215a25920a6c14d132605f427c898c82fb05f413dd64d133105f6382868502fa266c8bc898d041612d491390d282fb47f434286bd09ae26320b2c27b246105360a6874b133505364c686fd029a05944c79689171619fc3a689990bd656520b2c4fb096a1bf40098977062646d42d085e30416489caf2414da45e2642053c5572d4a154204dcd0501a6316a028c1611639004600880d72822034460c846f1879004600880df00a24bacb668d2880a3026c05386410c921224a3a8035013616b400885a7259e034462380a718aa002c04f8c630b5e014406686d70d8231640a68165189208cc1a0806d189a050c2438c4082cb002c1d585af28de1f043c0878b289e0f1c18784c921b231020a6c09b0022034425184a5029a0e5c628414d81a2026c62c800b0022027c63185ad0b4e4b3c62385af0d921b0439a8c4d0f421c5c0dd89d6814f034404d846918bd026e05395070135029e01a807b225203e4008809f0b5a169c967846f08d61b5c36086c90daa2adc0088d4f0086002c019864b0b4e16a46788cdf194235746bf81cd075616bc2e7946f17fa1f043a9838302ca2e1204fc4130d51026e2378d768023037406f8c4b184e340403d94171a09003e2d385a90741002e00895350022169c2d594a702fa169c2d485ad013e002c10d814d013635d4007822d0452088c6818ced259e0a0c1e982188137004405385a70b56503404d43cf8b4e16b467192cf1991026e005809b0446053404f8011014e4f4c0be858119d615c41e745818682027a141d40b05065b1c63443d38b4e16b40fb8283287a20a49e743cf80a6013c10d85a70b5a0d046358c2519924ee40fb830f04ca06241e7409b8016027c04d93b9064a34f21e7d3050ef10536005809f2812026e1a08cc8801f35d41148cda801750840058ca71ab2003c0be8011014e4f4c6b280df1aea169c2d59439190200bc98b877b07a6115462b8c34801f004405393d3013e05f41cd94188017004405393d302fa0f3c0be8c31013e004405393d325ae329c411813f0b4e16ac0a6802f0eae015c8d0876f0f6a0f4c00880a727a6329c0be85711aae10c422a8c330312026c005800f264e13e41ec414d82fa30c42b8809f0022029c9e992d7194e208c09f834b0b4e16aca03940d029a0f4c2c08c23186610c4614c757234230a2618c0110b4e16aca1180a700224f4c96b809f194e30c262bc17d0312070a618c82302fa04fc1a5801127a600ec2d385ab27b60f4c03484552822308c3ab805723421f1424a8c331852160464c81892996315a614c1852935308e0178031005a308c60e4823868233a208bc183022d0f3e06692eb282201eca51411781f650da04fc011014e045c04f817d27fe4f4c96b85a70b560f4c9cc843108aa30c461a8c33008215c406f9421183a00bca5c4117879e08b4117822919ee045c66643cf9a3a08ac1138d0919c2045ea1092ec813f045c0be93ff0022029c9e992d7013e0f3c0be80d7005a00442d39399297635821e7c17d002206240c28c8919fe329204fc17d0022027c1e78189030a31c467f8c90879f004405393d3013e045c0be80d7005a4ffc96b92132976344a04fc11702fa035c01686c90d821cd49ff8011014e4f4c96b85a70b56027c1e78c8127b60f4c9cc806908623564980931719361d9c0c28c28879f05f406b802d0022169c1e7818527324f4c2d385ab27b60f4c03484310b0252e4020942118f9160663f930119310f3e38b83cf02f9027e08b817d01ae00b436486c10e6a4ffc00880a727a64b5c0c49213013e1c5c1e7c82312dd027e04f8d58822f05f49ff8011014e4f4c96b85a719ea0f3ca0385811a2e027c9cc8d58813f08bc0be818901ae00b40088041262e1d9c01687570ede169c2d685ab27b60f4c03584310136027c0058265022e07dcafd458182fa004405393d319ea0f3ca03818901ae00b49ff803b0ae234541178581194e355c98b8767266a315ea238c56994f484c008458182fa062400880a727a6035ca2285812426355a2c0c073005a169c2d593170ece508c04d43cf82fa035c01693ff0022029c9e985a70b564f6c1e9939900d210c4980944500e6061404d8767079e4c5c6ac85711aad0f3e1e7822f283d029e0088581014d247e2d385a9194e247a673c243211d329e225861e9853026ca65807318b25b2464d4c239846502461440a78022169c2d58639014e1924a8d43cf845e08a468a940919b1029e0be8011079e029c06f8d66814f329c0538d7a8b370bac35640a78b4e004405393991ab60104641802f1ae20f3c6b38d53086205f4a1c8ca725ae4f8c99793172a2a088c68c834119dd0c9e64e81831905029ea218127014e)) (q (ReplayFast.packedGroup 6 0x4c4c8bd85e30c7e4a2c34944c79032045445943c584ce196433d80350072155c04e83c504ca094435483872b8618f4b1a892f22f21d0ca6a820b072221321e2c9030aae099c32c867b00320c6401c803b04d222bc37985c90bc61a4c24688ab022a2042134c805022a227a133c01912060c6404e87491869079e3a5831883230f0484d409da3720c6200cc3190fe202741b5801903220c648dc80190fe20f1434783190e9609a413381e3013a19ec125917f0722079c132836b006e0e2c41785671df1079e04e80190fe20c640f3868f0e960f14134826703c646e449141e786d60c640c8d1b904ca00dc01a838b1836367c5e0826b03c63b5c17288b48033064400c8039006a0944ae18655125d006601c809d06d600d412895c30c7a0b6c00c8017097615942a4817703524e9a0c8c09d06d60c6401b81910cb246e4497917d07160e4477c8567104906462638318813b0c640c881e7013a131e3a4886e813b06443f881e710be096c01a803b0cf619642ae809d10c2108c263845d09161a4c8b785af0015131e48186e903221fc40f3855d013a131c2f185af0bca3544436929f10c9131e31b89030dd206440f3855d10c2108c04e86590cf61a3c42f926904b630cc98c854b089a0b1443382bb0fc207fc43287e50aca48b461341e7806a00e412891c10d520e1cae188cd0cea157445c409d898e19643f8873706321c541508037006a00ec04e8c1d1b521d2c2ab842303ce1d9c6d6967b0e4a122c61e8463251a21a23b3c319006a00dc2638c1d0072178c3488da5089a547499f886883cf131c32c867b063200dc01a80390076366c34a82db0bc621a437985c8813b19ec3cb86950d2e0ffc11480db03ce02743b387bd22f217f20f3c229001a01d403b81e729de55bc3c44797844a036416887990f2e1e0c8d081e7001a02722aec68f06321d2c13444c78632131c3798b8483231fc418c803b0f461eb40f18bc10aba06cc0c888150b86207a60dc037006a367c13580971dae0b9440f4bc186321d24414c92511c61bcc61e455d86321d243d18037006a207c13480971b4236540c78dab032e157442947ad8f5a0c643a488b48f5b0c64934874911991e8e13287f106321a3c3a58269078a099c0f187a32372240c374868f04d2016c02c803700ba017c1c5889f0ffe22ac21187e11146452c41781b50aca3af23d1c7f10d1e0c643a58269078a099c0f1805b00b200dc02e805f18921ffc44e88ab1d6220a40da8171105d0f1601b8035073e0e9cb238d9e84d3016402f84310aae12c461842678fe219ec33383190e2a00dc01a802b0076099c7788d9f1d6231cc135826901ae3b5c5e0863507460fec11483ad1dc60f1409e87ac84cf1fc401b8035073a1e8c13382691b351e8e3f8839d18360e6c33d8667006e00d401d863518a2368c6ca82731b3a0eb4112813d18aa1e8c3c583c52bb20fdcb3d4c55a99e0c62628c39d0736199c18c8715006e00ac01d826b1db63b547568bc1075a089c09e80d707f657643d6c7bb0f161eb43ab94150bf9306e01b8035183609ac6364c4b872245f2405cebd1e1a15c478847f19206016c01b803900be312c62887f10ace157428e8ecb101613e440847f198a2312c02d8059006e00e462a8e910fe2156c0e58ea9032e3b1a62acc51006e00e429b8ecc989700dc01c8ecd18963a4429b8c51806e00e47674c4b806e00e401a8d97030a3b141cf8ea898930c6401b803923a130f601c803b0ce2172a61ac8b5022a207a619c03500762184437845b091659ea5e0c67b0d2925de12d933c8f8300e401d87c0905300dc01a88291b9a3ac401b80351b6d24be8bc892f12ee19ecb26886504a245ea4bbc3191f5658d4437492f90da23fc8e0964d125d248e45a964d1145240e18c91b91142240c431917911de53b498996ab11d5240e12891c111e219ec32c873d0e0645ec47748fb858a4462263c319007200ec5c285c30b9619cc4374319863223ec8bc8c3311dd0c6647d831912061bf401a803b22f248bcb2484c70bc64c4c497890f2c0223841e0827f0016426c47f86bd1165131e48186fd11f61b7c8bc859f063209948b2871b0e320d2c26386bb05ea555c5e08c268b6316c412586fd05ee078c8ee884524be141c8fa48fba2f2240cb2486df0dfa30d44bb85e30e3223ecaf988ef0e9a0cba47dc9032c9225dc2f188eb124646d48a988fa986b240cb24897711e224bc2f19153236a24024bbc03900764c4c49789230cd6171a18cc9030632218c8e0964911e10c6648186df0dfa0c644bb830522f2555c4364319920600d401c831910be09448e082db119a0a6433a867311725684464431992061bf4a9887410cf619fc61a886f063221b261ac67f0cf64704b1a892e970b2e144344903806a00e4479890310e209448e082db126a0a6433a867311ca24a48ed85e52c6a24ca481d17912664c4c10b87110bc6556c45b929d125257cc49a964d22a6240a619d313042e1c44b1a85e32ab6218c94e88a097d304c447d48af80b6016401a803b00ba017c619885d115e2fa43ff4c33806e00e401d8c3307823f9c78281e3022a1fca619c037006a21a440a8097022a36a2618c037006a00ec6d4959d1e09309e436929d116524668a98918984b0b9488c4c2384b645c41829153042e1c44181918e863347041c88825042e) (ReplayFast.packedGroup 6 0x27402d8191026242b4412405b859a016c02f90cb10bd017e04e841f002e027417c867b00be196402d83032196232445d8675006a00e401d845d09161a4c34b85e30be2179416288d104160a6438686471006177408a846b06220aa439f86b50d6e487c2d7831a862300dc01c803b1c4616bc715430380b6187c181405f80b6187c02f8303a196227202fc09d187a1bcc02d90cb11a222ec00b86fd00b6432c33d873f10060e4c08a88332b2604c445f405b859a027400b867b003200e401d887d10ee216c33a805b111e1f042e388990bc61bf4b1783c51055016e00c805b0c3e21ca02dc09d059a006442d8675002e196433d8035007200ec02d967b0d2a122c16295c508b9016e00c887705ee0274166885b0cea00d401c805b06da091c5fd934e80b7006400b8877013a0b3442d867510fa0be432c867b006a00ec1c8882b00b60b1434b848b2bfd016e17b86750032016c02c80350072017402f8299048e4f541b9811502c2055c18d88870b5e4dcc6a88880859b027417c80170cb219ec00c802b04ca0c0c3f6887d10ee092c8bf83910c3e20ac43982f706220b341678433111e16c40f1929d0be60c5c8de831a8867006443e809d003600e401d86712bae171c44c85e3078b04c48da88808623006401c803b0d2a47742f195b7111d0c0e04e80170cb219ec01c803b2c1e0b1c30f889d2a42232433895550b8d0be636e86e90dce30f44754269914254844754191806a00e412a8387269d027600b82f903220c0c1c983c50dd21a3c00c8059006e00e402e8433013a20dc44f912f0262218417988d904d20b1c38284b51dae31b4760839b0d760c4476a443383ce0be204ec01705f2064432c867b0d1e006402c803b00ba027489782f30fe60924163869704e610cc21b8cfd0c69027600b82f903220274897965d10b9027600b82f903220c0c1c983c5022a597404e912f1049027600b82f903220f1404e8131225e219c43295930e9621c21e2c8d5225e218cb2e880886072d8400b419185f2079c00c887d10f60be443983c5225e0c0c42d8191111d0f1600b80192c92226217cc09d002e19ec00c82f911161d2c1ded53111310be6865861f013a231444e82f9072620cc09888bf0e9622ec468880305f70454ac942f9802e4eac3a588d0813b006404e82f910f6432c45c42f9802e027417c805900be1a3c2b784b10032016c02e83bd0c3e21cc2ab82fb27a90ef630f8017013a0be402c805f0d1e15bc25890cb113a155c40182fb822a30c217cc01910fa432c45d409d802e196433d80192c9a027443d8881091a1a4c2f1801922f24a7c44a409d802e593432c867b013a23642468697225e0b1c432409d8ade42b404e8131237220e441b912f0606155c457409d8ade538c00bc2fb002e006401c803b05f2170c33585c7013a23cc43e85cb0bc623bc340959485f3005c00c887d077a005c431861f002e23ac124868105f2016c02c805d00be189c1e28097086a426c3ff43c585f20924332801704ea078c45043bd8c3e0f1426392d9002e00d401c83bc898f0f1400c88730cde00d401c87df05d621dc14c82f7048e0db21e2c01707890be600b82f905f50f1600c8035007221f41c783bd8fbe22ea18cc68321a50bee00b88f085f300d401d960111a9005e17c87490c3e006400b86fd0e06226445b893305f6239413388d1225e21c40c889290cd6027217dc0350076580200bc0172716006401a803b2c0221ea00bd38b0862187c00c889910e61fe408a95931102005c098882a802f00643fc8059002e064caa380cb110e42d421495450aad0be600c88970d021fbc374802b0036017430f88b504ce2334897886f0cce09241e2859f03c64a7484d91dd0c6a09d4283822d077e0ef403b83190e2a1f7410c85cd0bfe1f6c3eb805702260c6c17c82fb0ea10c6600c88970d020c621e2c61f116a0f144718019112e00e401d8925105219c449a85c70dfa4a6c2f18853236a04c448043c58032225c3408267119a44bc4378191124a0c0c18cd53112690c0e00c801b007200ec02e87dd04321bcc30285c884cf0e3c75541e7806e00e400983852189027601c803b2d19006604e80190e061c1413381e7123223e200cc31906060f1421880191206446c4898bc1096e2ff417b88cd2c0645c218cc30304ce006448188a711562e24451927515e222ca181c30304ce240c18c91890e962372181c0190632099c3a5890684cf099c00c8903006a00ec181960112262e2491789010e06454c298430384ce240c18c84c7171248bc8c483030e06238c8c088e0898f099c00c83190e92244a1e2c7490631099eb2686590cf6099c1e285e30d26123446c917922a623821e2c2671206593400c917906064a7c487918911c10c0e00c890311ee462446c42678cb219ec2b78019006a00ec20f826701920c0c2458697058a4e9c2a884608607099c064841f0d1a593401a803b08ba4564a8c86390c7618fc2b5830322f223fc878931284cf15bc00c80350076099c2a8845a84cf1a34b2686590cf6122c34b967b058a178c26383c50e8611ac1c882bf04b6099a263c0191206210441e922f253e1c0c42643c58cb2240cb3d85e30cf6006488d91790e8615dc37d81970bba1de2133c8bf253e47f200cc1e7063246e41e2842304ce196433d8019120600d401d9179098e))) (q (q (ReplayFast.packedGroup 6 0x213c89789ef117209c44a388e1116e078c84d929d0056064418d83fb0bea4722470c5a70de62904b1d928514ad237e89787dd060a45c45318383273e086431f88dd271e08dca8e88b70e9222ec46f813113de548450148df95fa548455148dd91ba2852294c7410a521d0a46ec13116692366339951c91ab00bc09b80dd0ea906fe0a7949c8167033c0df80b291a31a2496d83e501920b0c12e8259025a00a2466c5e316462a2c94e8b869193276c4e0915312e9231656e88bfa2a62dc245dd0c714d522e6536813117e522de5bb8bea91634e642ae489d828251621b8c16106e1224e11895bc8c2312ac9f3460b841e182c3084833825220ca435c413096110ae344914307d24a7c10a823710962134215922d0912104c074812b00d9212e94f9143046e08541f487110d12227427a812f029220bc00b8488902f071c0e2806c8d7300b40188033005e3b346cb84551d9116d6375831a89a301f40bb443fa2f209c221dc359075109c60168033102e237c332827125622432138c8ed0852205c46f866504e224b4342802d006200cc01786e90b6a10ec21f84d11aa2248424586330d7223f413a831b0aca21ac458847f293e493240bc817121a09c449686850066002c425866710d643ac44990f52196082a425c8ed0dd209c449686850066002c40b890d21d2091c0168031005e09d42688d5110d61ae447e90f521625694105481791da1ba425b95ba84e3205c13888df117624340168033005e10ec0c7848d02ae245cb3a88ed09661ba426842718066002c34782710416212c48687370cb222dc435933f2196224a45bc02d006222da138c8b9083e1964019800b006216d449086710ffe224c138912f10d509c6016803104e122ee32c802d00664ac245cc6e911d9212e4968659005a00c48658893109621ac45bc24b04e9212e85596711095005e00b9196916b005ca2348b3802e5aca457c0172d5922ae00b94be914f005c85f48a3802e557a2a1c0170a85228600b90728a9b005c2a6489f802e304a44ec0172d79226600b8a68912f005cb534895802e49ea447c0171add178600b85e09117005cb2f44db802e136a443c01725e1220600b90ae90fb005caa6487b802e579a43bc0172b6121ce00b91e290e3005cab0486f802e55b2436c0172ab102f600b80bc90d3005c8cf40bb802e02ea433c01726e90c0600b830090cb005ca794863802e4372430c0172775217e00b937e8c33005c30c485d802e44da42dc0172355214e00b92ac909b005c8f042e3802e0b8a424c01721150b9e00b82e69083005c8eb483d802e461241cc017211920de00b90e09067005c8ca482f802e451a415c017227120a600b91328fd7005c3f54825802e43ba40fc01721c900a600b802880db005c0364367802e0d9a40cc7390e6e05ea40ac29b04ae09540bb4811802e10448c1472b8e161caa3c4c0130f11017e06b805e901301048f7480585fe49fa3b3c6850ecd1bbe32786ee846b004c11a4803a792002a283c0890a0d1ffe39c92448ff3104c48f47f3828a33523f8c145296d1fbe0a2913c8fdb107c57446dd8de21b723f0c18326910176215805c8b030ac42c047df843a53123e0c569151110862d584208f7b12f4b2b40b3819e02ca3d6c01324751e8e009931e866b004c19a433b80260cea19bc013066d1be600986f88f2f0b8410682b88f130bf4a12477980264d4a3b3c41f2bdd1bbe31f92188dbb0bdc95c46d38de24ae2358c63d28611aa611593908d2b0ecca5346558c3e189e2ed83b48c3f004ca2e45ff869204248c545c38de24b2a2ddc6370c7a120a2d8c13f027a1c722b3c391216d157624e91ff0902549c54d4507802e097ca78447d829e50a423e870b0a3911f60a7931a839b07341cb447788fa11dc329433980260ce2269c4d3065e198427c8a5089a728f451c84fd1489133600990d8898f051ca2b92fe886b00b4614443381a24fca1e2c5af09922cb218fc23b0db60c7c98385bb0c4a51fc341894c86c70d8c974428baa5202a41459478877b01940318622863b032434691be86231bf43818c0286071b7c375914085f300bc0168d948507053c14142cd802e582c840429d81c21d72136c2a9054e401a134ce6b1cc20a9473d41e78cba0924163826e83230244167826c8173005c369918522b5028e010802502fd027633a825701460a62046c0170db2595c014405f830a5424a16405d84ba031c046405b89a61ac4266405984b60aea01dc017235d00e606a80b8806f18dc323829c806b06240c18db280571bbc944401b9db237a40c48f7e8033004c86240178032016400d803b00ba005c347867b0cb2027417c805b03220bcc02f887d10b6079c439802b111e19c4aeb83bc805700643f68037005600e40f1929d0be217cc2fa889906c200d416782691d8a0c741cf91a91d5109a600c81150ff100d601b8035005600e434b8ddd1d823f2c06d91bc80bf016c0f3809d002e19ec02f82c72632178c1669521060642b41888269121621245c48be8862300e401d95b68607017c00b82cd2a42196433d82c7013a016c34b848b006a00ec211845d0c7e19c4ae790ad10910b3600b86590cf6017c163809d00b61a5c245803500760b34453842308ba18fc85695cf105d0b364508b89114604c4856882e80bf005c04e805b0322017cb26886480bf) (ReplayFast.packedGroup 6 0x3aae31c864908c12f2e9c1816917953aa61558ffa9d470bf419b4e9ba71e48841a44e9984a6150a74bc2530fd53a5618083369d23019403085209cd710341d994c89a07340c68a8fcb045240626abcd571f7537062f685f314c936a66e08ea3030a36a26dac0351d2936b66da81891d2d319670181891df5307e0c181851b5930768e18c2118ca30740c18c1e924b09044924e698be617b44e9426d84da09a2730d3d71561383e0c48e0e9cb704f48864e2ba9b202a2712cef303063d2a6edc63d24c10c2631b8308851f3afc6ed81871e5909f613e828e9ba7061c6e94deb831236426f4c2fd067137860e881fa9bbb4f2c0364dd5905e120a148c291298d373631e95c499db04dc6764dc9a7de065c63c4db999c2322465288051a3933b609e8cec9b6f04dc09e8ee499ab33547584db39dba404c18a8fce9b4719643494d97827a45a26cac041007e00f472d4d83805e00cc0168da29a034e849858d00994332846c14d8f845608947614d89905e11fa681cd151a05328606e8ca09b07328407080d91ba535be0178031005a365a6b0c6911f79357620391f89ab3107c2414ce999d2089c1178ff2899718fc2654d579f061a447e24d5381be0ffc4b74c9181ba3242678ccf11d6d318e6318c909a9f0374a014d29844a08ac7b74c6381c2318a68ac22d044a08ac67f8fda9a0733fc67e4d018b5a1b6a67fc21b2746306a67ec227045e3f52678cead0d223afa676ced50d223bb2675cf7b0d223e5208dc227062a046a674cfd704524112671c78103d133567c483151ee133262b8902a994f00bca074c51845e31423c3cabb0f0d328665080d701be37aa650cdc901b63e02636c82f2191033e6368e47019e372264dcc9b1942036c06a8d829943374c0678e4c9937035c06f80d11b1d324697192df1cd102ae20580aa98db035c0688d8898d7105429140ab81de02aa634c86f0771306660c84b0823704e408d835698c7034c7264403880601b262fc0f700d9241e135890698af034c06c8d8298ab0d943a740b5816a1da4b6240aba90e02aa628c401283931262c281328f730a941548e248ee319b4b4f43c38ce6045e37990c0801304dc99281170ee200243dc83c2987b05242914c358ade1cdc2a88d7898671cdc2b64c318c72192422e4c29807e00f47224c27984e40541128fd6984f089c1158fd09837306c613822d043e4002613cc1b1fee088c80c4c1b844208bc1158ffe982704f4b094c03829222aa5fdc22f2ba92fae11394ae97d32c741c78ac6979749ac0144873860a21ca5e0c94b012e27ca5c3c02726b51e866e687a086330c641054b85881612c25bbc17f179600a22efc5df258922ce45987fe8bbf0f8410a806d0bbe090c1a44b75802616a4388930c968f09442d386730ca502e636b80b8962f092c8bf432180260c82574c1d103e92af6117802f02724c5a55dc13b027e05047574ab98c8619342414ab18c9219042414aab803a04b40654aa18106022415f47b787ee1edc24a4a9b87fe125a54cc1cf0566103c2de90ff04f220a4a404a89a2164e02543c1530a392a06033965a94eb169c2e595d70046074c9734a698d1a5a8a4f6d14517e1256e74d8f21031236e2499c11503c63b32497cfa71dfe060c7ac492d9e8e3a9418a8f309253061c0c28eb2924b039c03649239242250cb2c8a22924324844c9815b16e924860ac81631385247e48f8da501be365248fc0db01ae3ada48ccdab1bee0c546f04917a28a2f1a489c41f121f1a2424146a9846e01b2254c13d0d51128e25484a300d9243637685b29217380477c81891f3d241e2d788ea9207019403582f2920305848ba42e1a71e07f417082ba91ff08948f548fd80d6019c28e46018b5e0fec30048f995860e4c50448f1871e0e444fc48ef8d0a4e5a475c8eb150e23bc47889ec8a5b508429648ef91de45e455c48ef91de23ac54388f9071e29d41b0821726264c54306860f071604a4171806d038e0ea247cc8eb150e23bc1b088f9219629d247cc8eb11de085c989931526c22a041c590d911ef3f7481783151ddd23be47b88ef13d923de4758a8711e349044ad48ef91d62a1c55e88ef15622a648658a7502621d3455091b511e22aea477c8eb150e2af436f86fd02622a848e6964322f2178c4778a748cb714ec0bc452da62a43fc472441b8836196c246843d0a5923ce87f833891e3178c2f588efa6262ae2475c8eb13da04c45509385155623b62b484da91d742b48bc8a7518462ae2472c2fd06b60ce21bec5e5253905a6186816906f9238e77c83151fc10b0e04182c291c301a492948df847a090c19c48dd968e19448d9882e91a3085c46848bb8cfe19ec58b48b98e261c448dd48b787660f42402c0fb2c3d1ceea3c94c28d5f033ca15443d8aee061421e45f58976159442545b181be1c7438c85b1246d14ae2d386f30db5064638286fd0e0622e446f87030a5604c44a387030a5604c437d86fd0e0a22e418281910d6e1abc35a873b14ae0b3400985f511b91cee0ab90948a571c1438186b5149a1cec0ab81710a562f7239dc7050e061bf446f88b88beb0c3c3798725116e29049f4921f022a0c6c2d78f0283231bf4382870311721bec35b86af11be17d40c88749117517d60ab873b0e0a1c0c0b88131229a2f720c8c8b911be055c526819111ba0e144024191949a)) (q (ReplayFast.packedGroup 6 0x7cb29405b8e4e016c26f92d280b7005c27b805b0712244c0ec8b8116862ad20ecc1d92482144c51f41d9927e06d40988a2880b70e7c39687270e2a005c27b838b25a207642ab8c610dd24fd44898317170224745a282f7022a1b74884805b1dbe3aec78a822701ba04f430043178dd24fd418b85130a3242d459e451985ee045436e910900b63b7c75d8f1503ba089c1dd80dd037216bc92589270c010c5e49f8b23036a04549438a2883b3005c0ec89b518362d920ecc38b0cea1cb41cd85190a2e005c65b831717022d1486582f7161a442412881dd03b20a6218bccb7002e10c43968727073613dc6a49241062e04c450b4317802e13dc1cd87270e5a10c465b8d49219649041c586750a32145c17b910903ba04c418b8a049a931ba49fa88cf127e15cc59181b90376045402d83bb07ee33fc8cc4cb7802e244e4cc8c4b122531864da8b652482290c865967115e5306e920813114852d0e09890bb14c128fe09886bd14b124fe2ba8b80922704c44a446e387262b7234bc1dd2a39122632c8696802f0e7400b8d490c8219242718cb7116a122200bc68f002e1d3a2c2c3e9122515e6330824f1725005e396801688fb1524217887a88c73314651819518c10f460818550802f005ca7141ef845208bc60d833d1f95023618781fa802f0e7c00b85570aa2108c385872709761cdc0468517216215947ac930f03de0e2c19083d11f2a56440bb94c90106118c24241ef8e161cdc858930f09763d6421185190a2e19d41e88f952b2205dc22e808303dd0f462b290b10352139424041ef83de0f4218bc6e303b302946ee408d873e02320e9c5851989023600b85571a92154439b844d0e4e1c2c25d8f59011a56bc9878177010619dc840851708fa0bf434780170a2e4c7406785570892360c17a8727089a43042a8848b0e621c5427b8cff071602740ee833d057213942fa8d9503a6076451e8b2b16be58cc57741d98cb21a4c2bc81d9036a28fc2f28a4083b324fc4c689672c6625ea0e9c1d31ba619643499109168217945a141d38cb21ba4349857903a644240da8a130bca28520e9ce6923520c5c9e1408d8e16005c2a884bb1a921c9c39b930f1eb242042ab8449084611343478517263a05bc213808d060207640e98dbd85320e2a6a4c017216215426a2c105258133f67b0819720c93216330824f1479005ea7180170e5a138c7b845ff8db217fa44fc89f26251e1e09b878697d704e45f546118d0a18420c0c1a903012bc60428f0695b703ac6de496382163b6a448ce611a0521de1158cfc8f7b0874a8f47298d0a2b6a213c4270f791b8e12895c28cf300c4448436f87220dba21ac0d70869178637187288b9f19e493744718e6e21da233c70f0bc1005e28b80170a3204c43988f6f073e002c0198d7b197e341468c8d45045a04f41fd8467002211ac2e78d5a88cf3414116800b0066169c2d4809b18b60aa40cc803d1b824992122cecf04d636aa0ebcff504d6387a00bc70b0a3204c40eb846708e2005c23784df048916166a48197194509167b78d790e4e258c39387310b0a1b6c97e82fd048a09f41c54269990a3bb466041d789c6075c1cf8bfe83af138c09890b50e4e14647b7870b09aa137c2728f810db6161497e81d704d227f44fc8af117992ffe5ff8fc29f2b1b6c9878eda9b9b51e46e64f8d820a00a2740c041007a3a027c0c6430c9a12222e7c0410b9d3dee37484ce9ee34214816869121113dbe396952e9a071924320848499ff33fc6814f598e7249f26f1c2a71bc53b5660d938f19f9373676a87be8dff3d646e686fe9b6f0ffc2fe4ced99da36da694cd291eda089c7bd4f07856a43e2707ce0f1e0d3d7e14690e300c607da7accdcd0532191c23f4f2d8b5616a4324864121853c965ba90d89e434194aef902297eb523c5fa946a9ac33f1c6b08f849e33221cafa4eed8306327a675cceb1f190af607b8eec83af1a34a858c6d03ae0af2785cef71f3a060c7a74f05a03e417434890529e073d9c78981831f853bfe8669231070516ee20f85bb08b13bee26895889de3543cac44ec1826e3ba275bc97d270a25fa709c7270e9d36be97094931b5d317e62f8fba9aaf36d462b86911aae317e78581891c25236601791c883df23640f7828d18bd3a7e079931091d7195c32e88ea9ba725b4865899296133b044754ab396120b1c5594dc581d248526ded3f1266536b603e817b29ce05da62bcdc51f89033e62b80ce9b3b36b40c281831b3936966d28e9f1b7a3c926d2cdd31b7a06146d24dd39ba63ada776d3df00d92ace47585e51565170657485c10ca52c2658585e516113b9629e95629637124458d4edd861600a276dc07d06ee05da702ce051f453b5633a82810ca500d601a8f189d9b107ca8c4c5781ba315a765c6750535324631b967298c732446314e1d9c3a3e72764c1831df53b1e054829328f13b0e144957a9b534f8414c48239b52208a754cf5f1e16060c7dd426da80231fa134c26d04d23aa48104e059c0a062477e4ebf9efa3afc76b4ec18bca257275fc1891bcd3a9ea9a8eac9c3b37fc0c28f4e9b8b3c540c48e1c9b6b3afc7c148f391e6556a632cc651f41307e60f8dc51d4d00d66da8035030a366a6e2c1891b89380e7a98efb030e380a6dec183031236f26f5cdeb1c593afe6f681891dbd3ab631c864908b1) (q (ReplayFast.packedGroup 6 0x3d2477781871bf1108e211854690ef37c477181871e7d07be43b81ef1fb6089480c46458c8a3b1c057464588ae373231ec3830715108e39b863d0c8a108cac04b87970e3aca314c4090c521aa20f7c22d03dd2cbe00583bb186129d60868ee48b8307f42d386f30ce2170453a46cd805e00b46cf44ff8d9a13fa594cb6709fa2d6a27fcb9109fe2e9227ccb2909fe13e459c4b29965213f45974b879c42066c7474a75970e29d2674cb4704a24ef265bc6c10d921cd230ac6150c2601b235fc6bf1c9111c62388cb71f4933562059228996f11c4793819b1c9d324603c819b185d209641294cc982706640cd8f28981701eca1a8c05842200a25c2c041007a3a0a537c47f2a4612024d5c70d1dd925b620786a8924f0a9410f920c91c330d499b486b90d6065c605486b9eb6066472048378c7e191c356476da72e5aec2408689098252949a646cd89fa13e45cd46bf9e3a066c7c545678e6e10a474b8cb688e311c47ab81951cf111c60cb81991c7911466988037806e4162219c115166506b63a48840806f00dc0d684330a3e11c4a358e1d035e05f43a4845088e33e7482a813f1e9e39d40ca80d1038252f43bb4433835a43342198471035e15b2238c037035a433421985690e6e4d0470e89b91326250c3829644886700dc0d68e9921b23c2c77b8f4f20aa3e7473a9049132604ec1c78432835b00dc35f8471035a15b42b3817328d64274a8683a906b2482cac48943215a25b2238c1ab0d7e00dc2b3946314de55440338061213e4274182833729ba0ea4574958915021aac409894312da0e4c238456782ae0414aa88efb1326250c2b389588d7f00dc89789270356041439b853f2aa21afc77d8dd28d7f54f416d807688e3419c7d390351cf63f8c83180d107fa304a03bc077075111464c98943139e0b9e1c88b60851713e44e041f3936e13f44d5417f81de05fca9440b5a40e1db201bd0591b8200dc2b686bf016a126c09482e703e502d635f86ab0e9e0e8c01b856d035e11a42368e8101ea02d49908b8510d650841f686cd08a23c2c854828b1b0611449a686cd03261c341a4852b067a3adc6748cd50f0e11c235fc8371b81111635f8e8882ff48c422240b5806e249c6ca817f11c206a40c989271c3602d4a109588816b3f0c8438e8d027e035c03880b491c30414470417f820a01f4ab5912f02fd249e0d5856c91c305ec97b909e895f12bc70f483787520d843a784a50956387a35fce850ae239420f9c49f0942126c35f874f1c3e0b8c0f946bf893e0ea41b3874e8d2b1a3415f4471a2da035c0688d9088a31afc36387348483129449340379b8200dc714869500ee10a42a386cb0d861d3c39a88370a8a11b425084510752151423684690826151c26084c329f20904238805d21f62534014445188a21efa41bc4290a8a151c470957728ad0a1614283a88d2b370401b8e292aee10a42a3854508da20dc33a88e128ad0d9e250849b06cd01de1b0874e806f00dc1b0807685d359344e040379b8200dc71483a90e9e1c340f982e902de15a4aa48543110e5862174c3a91c5200dc3a78157180a4fa477881f3213a0b1424582e90cf61222174cd49129107ce07a94f905e61b341198362806f3704714874f07521a54379867305d21cdc897870d03e63ccc888930f10c604a4b1c84d102ee324401b801f29b51a56714874f07520ba48978f33084619d434a85690a824d3409488628d2b108c39b8f5908da36b42a084610d2a4d327acc1052c713cce470886b08524d34a3185409e2b1c9438f86da9e0f03bc97c40779c521d3a03ac07700ea18d2776c013261931460a08c509db73b6c27f84f916013b6e57a84fd15d52cb637486e70dd62cb2768d69d27113a661ac87889cd35124730c39107262592714ce291b8138ee00f92709c67102c20283b89c5312ac25286ab1c3e0ea237ac65328f21bd270fc35f06ba01b26f7d06720c615c47d34d439a8601f4a204dedab5221aa6f5c737085215a474c8cb69bc746ec9384dc1a0aa3e742b890509b2b36547e14601895e12b40364229845218026cad0850ae2421a6c6c73722c52106330824f10822d7a6c3cf01206e0c547f24d49a14a26622a6c69b0a9932de3379148915f192c36b88af07053186a3580ad2a52020424240f7895e03da61dcc9f1982061461d4c1b9dc206246f74bf7a84228fa53ccdeb1ca128fe53c8ebd1bb2061c79546e3947e0e443714b4396862d165a282a50552361a5a2cde31b192d0e3dc8187167b2cf415282a91c652cf671d82a71e651ee63dc8ed1054e38a253cca791d4a06146d54a798312060c6e14849862a09ac53c44cb8cda194413084cb08c212bc3df4841a1962bba2a6c6a10ca5145e20a84110d590d9606e80d71bdd040e0818f8301b2375a081c0dd01ae37b202dcb3d0206016c32586d70d821c2c166838282072cf485a8b3d0aca0d941c4855700b60e7459e85ad0b56040c2a682d50a2e192c36b863910920a64031823110810d962ab84e307160d9402d8b3d0dae169c2d685ab0a2e040c2a69489067243fc0fb806310812cf602d855109c635da1bac30d06ea22521b6d68506da092c4ef405b873a016a51fca29071e28124b3d2411359254e33f8bf6927f1bac5954927895601b2489c66d2c3514661f1872880b71d2402d4317931a259cb07895283b3) (ReplayFast.packedGroup 6 0x487c2f88f7b16da13dc09483bb022a2a4c0e4812705ea31cc4ee8c771d6216442aa8ef3086219c487980df0f6e091c1d6863485eb2a4c388856307360e2c17a89b906910bd636282f5179e492a318d385163e2dec17d8b5c8bbf1a2438884290bbe36742f1967b091611fc9cb83e1153e02fc70f45058e06446a14ec657013218c404c85050fc60a744ad4505913e1b4a14ec0990fc6196433d90cb11ba1b4c14e8b0110fe220c57e8af70bd60584ac191a324864c6410f85030a0a1f24b3d48dd8cf6026444f953116011f8e3f1889f1176448a3f1c6d311b90a7645d88dd053a2bfc1268bde853b19648658b0110fe220c57e86df0bd64c648d19243043e0a743f148dd920259348658b048da7158cb3580a3020a23722efc12925de13042ef4631952623442b181c90c62256c33d90cb15d62b1c29782f70da62bdc1a5842915520f9454f81b126862202318ca9311a2158c0e487050c6224d4b218af3158b0bec5664631a70a1c14468867b219618c45838aed05f62b22318c3030e2223443448631158a2b3c8da95710bc60d2c2ee8d9d153e06c2318c4290e22234417b8aa907ca04a42ef815702de367431885e30bb62bd438d834b1e31177e344871125de06c436c84c3018a02fc2ef802895531a24af2847f0bc6122c6d14a9f817e03141f283e102523c64107806c95271c442b1955b025226e610a820f094604b4417889892b7432c57f46319ba618c41b9495383fe4c5244fc5632d6e130c260889f11b924fe966861c86e31d3404c424d849a0e3c1b848b38dfa4aea3ecc4b30a910a76b3d829d2b71195e3a580988be31b9432b85f12c2a2ff2296c24b214510ce3ec85fc88430d846cf852c863719841278aee838f58048dd8728837f468c1529586818759344dc4099818602640d6c74902f9030e04c89b90e0a446c4e740b98cde095486d90cd05d60e1c18d829a813302e404c81ad24d24e7c0ab843312b502e60d68c15013306fc0d680990cda02e420f88b315f21a040e340b9835a06fc4768e15013219b449f825b07421a1c66982e5084202e415d80c300524e3cac687490cc249cc4a99530927f06b447687050e7a1a049128b0288671c148ba92e50e7902660d681bf184a06b44768e150866154c49f8bd9173e2be404c86670d020924b4b9627186d24fe8918681160647dc573443395522a7c8fb8a928637154ca508450838f54c43a48660837f06b40df81c717122ecc94984330aa20c6a219c1ad182a071a18dc2ff070a42a40b4933308a1071e0df8b8917ce2ecc59984330cf624fc9498bf9153e1cf435b81c7063624740f18be297f32e2421981ad21b61544866838720512e260d6964d17922e244768bf89c2b44bc0d64e1391a22372120c5690481383e33691d92d221ca26fcc7111b9f085caad47458d061c443049511080a535a120c2e50192568c3cb8129048106b63a286610dfa4a4c0d688d122ee2f1a3a2c7490e8906b60d68744853b05041f9829c8e8b1d143a7491d8de6181488847458e8a071c48e9177269524766e787458e8a2e04b268b6a8e8b24745f388d10e8924766fc9315042e24726fcc67b219637e498994ed0bc61cf43828b3317c658d494e8a9e9bf3448c57c4dd38dd2587249fc6e9127d373e33d81c70e79372e1f095e49b8304a40364d9f87121e226ced47d2bca085463dc3e51101306e38486f326bd2df66ce8b7c9807383c7da4be58dbe1c62390d0ff1bd106fe0df851a89533d4c7648fa0837f06fc25489af13722e242b489c2864f0c9c65f4321a82632c20e3c7050e062f920dfc749183606fc6cf81c70aa2435c9cf88af25a2208c39087271dfe1b6484c41bf9836154447e90d71b3e071c63d8dc1064206fc0a795030ed6116a190c1c71b3e15446e584a911fa435c4118f0b0e4251ac3df8021003a51d460184c51d4e2ae419088e49b974b441c58f0a9b8315440578dada842208a63dd6711b5a31ec39e870516d5247648e8dc10e0a2d845b5838f15f1370639e8dad8cf64aba63dcc7b02c2432c5814d9fa8ee12a263dc91d2c9a256a60dc5690951256e8958bd891c7238c819492992b624a46e781831b41301636a86c91b3d2df67578dcb030e3c725a2cc1b1f09174e70a8f0d03123ef2254c72d09510c2e12f830b03b512a63a4814918f612a40e38b450362174c86685810fb9174e0e38b450362032425480e7025a0d84386814902420e743938dd30ba615447854b458292435c47e81a911561202254c72d06c212a25a0ce071b6a0aa453c44a9a1ae12a4596c4111617052428e491d8e8a2f9a43dc2d10f7206245a244a9838e1d240c9887b0aa22c2ca449043210a42248168f131f860ffc348802f123a12a2585c8fd038e0524a108c0300da10348219085205a41f483b8f031f8604f4115947a90f723f439087491c26174c214814900da22ac8d395250901174e0e384db11fa06c40a49421180604b4036887b08525aecaf080c52bca469c3f584b30db2155c33b92e9242e07fc0e783390ba62f9c9a58b81161a1c1cb2145d396162dac5be820b0bca174a585cb2d1616301435b82f7225a2d02585d0cb161530162d087030d7521ee061887b156e4ba42608c049b3f1b5c4308ab69b230aa41558ffc9a93083ca3e474597021d1458641c7834a071c47e81a3112d10ce2198bb29863)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c12684f91ae607146c6424d8e0a09341b3d1250b862bd20b7c8af224102e6b3882eb0d0a084c2b7816f0172024c0af83670dfa0bccb2181612a722b8a179d38b15a5024e33787050786024c179927321962b221e1c2cb075b448c3409385160d02e686683871a8602e20b7c2130ade59fc430816e86cf48745b942f38e0a4e2c56142cb8dca13f42b9848b2be24732126c4fd0dca1c620e2c5670fc6071c140905682df155c6f540b98d0a1ce412a912101720e1c48482c1175d05ae5988b1d049a2b1a0afcb6915ee4df45f04093964a590c567406b802a0146b5c8212802b1d2400a821300d6024c0af805117be144c8bc8b710a621c241f086890e72084c59b8aa5083e15bc1d681290aa22ee42e090d90a3a24cc48e8bec80a3024c00a806b02be07140b7912b00a2144c8bc820b11a205aa0b7c67b02de23448bc8bdc838b04440e241eba02e3f4c18a8ee0838b0054035809302be19ec0b7873d2256055c53182130ade064c2a8914f03221f74094868907c20eb486c812d00da147440b88230d8a00a405f84a1123a121c1d785ba82df2a745988af72a420b1c5ed93190ce2178c34b81e682bf44bcb38815f225645e4289815704160f841d682130ade154444f415f95ee432c8978b68812701ac109964d02de1c14b26922527162c12035c0150126057c2b484db00d629ec58e960f158e032434687c12b5a1e5c09487ed080a01b2035c56909b60e2c109806b01921a343e095ad0fda10142458367038a2dc455282f704960dcc3cb8157102e02f20e2c67b0912368c16285e32c460ea49c781c51bb901ae2b484db0ade0bcc0b582f7219629c412595a500d505ae5428ad32a420ca40f3865d16d9057e04980152ce2436c151967121b615a420f816b0cf645e40f590cb02be2bf20f5c569083e082c0afcaa907ca177a049c15f002a15a410984db071634dc049856909b60e2cad6848b0f821c142b4964d0e7a41642bb867f089a06cc29896a918f624120afc2132ce2024e892964d159a170c57940158e92024c109856f0aa600540af83c303d659c41c582cb153a2e74246809709350f0e5ef8ba32d322dc20f5c1eb16622c9c5f4915483d707ac165c51308362d420f5caf704ce2da20afc0150126084cb26815f02df448c33f88d10a61057e3829385160a590c5bc401581261c54897816f002a2a945ef8ba316421cf431786810cd223ec57f4015842619ec32c801516622c9c0aecb210e79005633d801522320b14b3e8b9d2b8244aa00ac67b03d62a445ce8ae311ae236c39e912b04920b1ca90832903ce45e4359815d02be18d424481e103be36dc20e801483d7106c54e965d15ed05be89780932c9a4e148918ba7155a18bc340866911f62c12049c093042615bcb3f815702e20e2c0f5816f05e619ec1658a7b163a2fa458b42f3954a2bfcb078b7085970b2c17b90cb06e6092c53842cb950a2d44b2e8ad282df225c0b741eb8f8256b420282f28127084c2b7967f02e259c404981eb05472c748658ac683d715bcb3f817102df1c14b268b232c862b32049c2130ade59fc0b888dd2ce205ac049888082d72bfc1338b70812759c40b7816b02ae196404982f704ce0dcc5718633091a4d7421c85e307761b141e18afd0bca2bea049c6590cf659c40b7816b02e2055c1328b5115a622f4460935d2cfa178c11682cb0d8a082c2d091450bca17b415182a516da18d4b4a86f30ce64cc420c83d9222207ac14687c306d24b440d4913f0f3a21ec04948ddace2084c2b7967f02e2055c44bc7052c9a1cf43178681248e2b723b6c2f71755126e6ff952920a10bcea7b932100ed01ae2b482f306c210a439b85490d861b6409491cf11ba019403589030936086403b933b112e1db246ec70d076a147488886a90942554a179c68907c20eb43f6881705e601da30bc6f30c2e485a39ac6f30c2e0f0c20687349177060c716489f902e04a4093806d014a208a441d0d9104522062b4856f10ff155c82c45df8cea15a4214873721e6095c12985de8fc719d40b7816b0ad210a439b868921e6094c2a188810a720f945bb844908fd1f267c88f451dd11c6e7748f91031237d2369cdf12a663e22304d3e92b1117be342946b23b231821d0c02707d5084e12380990326084c3a681111176064439e42c9896a487a088d119073a4272049c67b031a062c049811107420a9416487e50bda1d521d0d319091217b42f7932a8427026412382130e9a1d2c1d08934863b1b7c3758b3884270264123874b042644bc304831d07431b7c37e871a863b2c04553867b058e4c642f186d28427158c0e483a101920c74aae821302da3e341f28c6c8c13026412386090dbe1c0438dc5630d120c1438881290da6178c38d834b0692083c10a85db025a128c6c446d3a29e04b4362c7112bca51f41f288668c134e1443885630d122c1c8978aaf2cba18245d4465d83ba572232bc711158118c6a1088e48c1f096c8bd460d91a2082a051c0a326c509ce32e82c7049209ca304d58523fe1fb41b845f1a94a12021f0c3e10c1a57922efc8810fd50eb6384860f1a910dc61f08e1f153d0a763048dca848f0dc414e80990e96091c5b28b71256e24d2123c29d01321d2c123850504150bd637486df16cd091e04c8a930ac6072433d86590bbe18c45b48b7316b62c7425b86fd022a) (ReplayFast.packedGroup 6 0x544414883a905021b9445e85ab08e6529446e9681286a0a845b782d30b821e643d288e705e60d4427c87d491cf31e49f793b7032e060ca038c8491af581c46b442381de301c8b9842291cb1a6414848dd9a5208ac6c7822503063cba46dcf7d1dae060c79b48d78df249da45ec5a90e6e10a4961488381fe134241ecbc1146d13b60c38eb482a303ac0a841fd95d244740fe447398de32ac0c18c8e8073177c01c856c820f154419340238266008c083936c878733a49c740398bbe00e48ab925d073e05ec3a783c321b21fc4277886901ca5a0420f855302d50f0e01c810181d61fc2054c5df140a590c51440398bbe05ec2a888830e9e1544054839d07360e2c1468c270502177c0bd868521b23cec3f6832704d224bc9a086e529ea4a442398465175e2104a428445182600e2054c5510bbe05ec785883d024a049c03480610e9e00740548675004a0bac3b88913093e4f6c97d94a70b720f0c14b864f02010f0e34286c70d9213b49a08d59175d05b65e5816d005107161e181c4915f3c040c48fa8914b0954918489f9de637ec0c48f98912f36ec74e81891e45198e3318b62851f307c1474885ac1a1172440c1891c3121ee76c9011062a3f3205ace311b5e0a9c05a48618bb659da00ac56b002920f6093812500c252b2419c39b074a56223f6c7ed027a3b023f6cf9102723aea39dc0ef0e751f8e994845f107a0e0a34dc69b02fd1f567c78f4303063b9a165c2cb1dd51f4e336849f2bfe25b448943c3854a0f0a3e3d00320360a9c73947c1857259a4a35479d828204e477a4291a7c20a423c3c03d00591db639c96088ebb3dac7bb821d1ed900b61549208800300bc01680011b4236046178d9a8a1f08bc38b850f0fa600f472547298cba371a372c2810526194a22dc45b2af22fd4ac2416b9bfe05ac7a742a38cc2093c47388e9054500e67548e81088a0aa401c86978ae23c3c0c18f6280733aec7df8039005e55fa334c3fd07e241e2287c7170fa913fe28784ff21060fec83746298c52176c1de46638cc6369c0c28ea08cc706240c18dbe8cbb19746cc81851d2519760c481831b6118d631a8fb907f23eb231ac3fd07ee3eba24ac4950a1f0ff428745c18f0e2aec2e04633957616c220cc4191f3517b601780311d89177e09880148b8316c47c745bb9c8e1a4472a45b1827204f475c450f87ee0ffc83a44ff87f2100483841c787fa12548cd81c686cf0d9c7cd41178c0a045a24dcf971e92060c77744899e9a37f40c38ef4887310e4758813b1f35121e1fe83f7209910f601f803d1cb110e609f81371de9106e7128f98883358ac7a64405a86632c21f0cf1f0ae23d321ecd20d124e0f0e1548e58875b3d2c77981871bf50dc611e81f486cf3bd40c48dfc863b40c4a458ef685e7348c33042cb9f2606246fb42a387fa1d72126ce27030638e20e3c3fd0a1d07167fc8e6482df3d4477c81871c0105960768165266d05ae0c38ef682bf3b5c6f381871e6d05760f1866304e902e627f80971529024e7878fbf0312385a035c2c70911005605c801502d601ac0498b3916621bf439e85130d022c746128ac6812701ac05c816b002a024c0e3815d0dfa057c0b7876d038a48bc5ad41c5802a02e4049816b00d6071c0ae86fd02be05bc61286fd245e1cf43408aea82df127c0b7873d01920b94766867f1226588c5ee860322cd057e10981c702ba1bf42b7824d071607140af876d05e50936612816f0cce1cf4895862f0d0219fc5718afd087a428c334848b03c60b14b038afa82df4e2c57b415d97c205bc6128b0122f21a048958bf302ba055c14e8ba50a3e20cc24f82872c0e178c94e8bee838f2a9c54e86fd22561cf40b08681150a3094538416f97c2144c5b9416b802a024c05c82130ad2136c035816f02d629ec58e960f04822b1a0b7c5690bde10a4308872923b20dc40e3416b82d615a426d838b0ade59fc0ab816f012e49245a8416f8bde155c6ff416b8ad2136c5538a850dfa590c1208a70817305ac00a80930172084c0b782a307165ae434784fd0e0a15bc93986df049a29f445488a5038a15d42b984310b610a8e1098015012602e40b5816f2d723094126c70524e64e2c564416f8e0a489459f416b812600540b5821301720144342816f086219b434786e509fa1c1493982cb0aea15cc17281bb03721c6438e873d15361a043e3888511122fea0b7c6850d1e13f4382927302de032417293a7059505be37285750ae606ec0dc87190e3a1cf41ff834d0c5e1a045398ae5110a2224904866882d702e4109856f02d605bc1c5824d038a107cb2689352c2e0b9424f866d1226588c53485db0aa243da0e2c68d0192154c3a78d331a620b9480e93a72c4657b49c795ea82df593449a8c25075905ae9c28aae8173084c2b484db071602e40b784fd0ad2084c2b7816a82df15a426d8b2515065934b07893504822b3a05cc56909b60e2c109856f0e9e02e427e816b8a36415a05cc569071617bc70087050ade02e4b0b8366817359fc0ab80b9012e49245ac40b9951a0bdc1b9862f0e79024e0358685002a084c17596710172244c2f1816f038a024c0b5815f05461bf428982f285472dcc58082f7071e49e2126c705270a2decb218b06838b071418e82a3049a1bf438c91ed1db6590c594424d96e6099c58041c5893e15a447780c50ade)) (q (ReplayFast.packedGroup 6 0xc6e45c848284ef508413b42d784560b5c883835084ef00341c2831b23ca191c31f82d3061e1d3c347892907360e745be803504560d7c5788729054a0dc416b87990f4a09dc2e0837589c6094a1b8c46f19410d7e18d8551001a0e1418d91e5073a033c01a839b16fa08ac3a7868f0c8e193c31f830f0a663bb427882530b820d1c8768b430f4e1e6c16b431b9b5a191c327863f001a0e147ac42d387120032160c6cb06590a1e35e8256806f14cc2a8402d80160eeca13956b1d59003601b802d0c961b5c00682d5070500de169800d005a177c3a782870582113c22380370e724d046698a63073a0e6c8938261114a20dc03280612d0213bca698861004a3c641f542d980d2019c3114287850e0b4e01b851f00190b06006802d070e00dc5c74287801a0e1c01b802d0e72177c9a0874f0d36298c5c7866d22761a14143876729ea107c1ba8dcd081e20e4031856d0b0a139c2dc8620806f00340168037225e537a01bc74f005a0034897956b29ba543ca1387390bbe4d04160866d225e445484f86ad006e14dc0d040378ca2018c03284cb290a00dc43985b90c4211e427792da85830de4a7a40a58ec22cea016c74f001a00b4052851e85230ff48f54257a2c215b2052d0d9073e00b44118551005a0034893863f22e21a142ef839f073a0e6c5be892914c60e1c85882530cc61704052803504561a3c2ef86610e2e0a3c35283711b4a35bc1fe8ca12362211c856888c84a7145c61e424da81632c2045c08b0a7e05e2016c00d005a1b5c325837b29560e7c9f481fda77e32fa0d0d63f213d00b6a55874f03420e9c0d0802d001a07f484e85df001a0e949c1909f060a022441b8d4d020a13c40bc834911ae59da0fec5df05220686304802d873e00b200dc01b0d22382a081c44d08861db2016c74f001a0de439c85df27d252ac0d0856d03fa317c0168105257d00b6a55839d02064fa46da839b28ee04142778669005906869f4800d2956381c3478379070e1ce429f839d073615340d08db519421c6c1698c5f18ae51dc2e0824d0bbe024c38b85711bae20f41c98b4c849b198438b8092805b1c6c1158e070d1e00342ef8cd314f200f4154945b06361704049802d0ae20be20fec4650a99068634c869f0ed900e600f801d04ae2252006d0d9001a0e9c01c800d034207540fe874f0e6e0bacabd866d06423b420fec00d007206840ea950f05d61d3a0eac7a10a6e56220d0c39d0019029628d866304a6134a006c5df001a06840a893cd0e9e0684052946b001a0d7c1ae82c100721a3c1cd8f0b11b614d4103849b0836318c0ea84a9045a0ffc0fe843905b219ac9c385ed0f0e093472542d99e16081c34286ac83fb3574b4041d5a8d63c2c103841b0642126c46d868f0e6e1a6434f95ed0ca651e40fe952f083207541a087c083ab098c42081d507c215c43ae8c911c9502963a782c1001a00e439b83ad0a6a0e6c0528687168e54fa052c00d00721cdc0d082c1075a14d421180a50d0a5442052c039001a068416083ad0e6e14d421182d90736236c337826506ba1a644729113052e51e405290fd08a2177ca1a841b29460f62052c0390e6e06842ef800d05820eb429a88e50d32108c16c94350736106c46d82652c0e1d1470f80a508f24b6c1e983d9a5ba038424d8439090e10f41ec8927044a3f2223cc5db121d0b661af82d888a302942ab44238cde505c03f839b2d1615321e2cb3d0f720a9415481831c890eb61cd8f0a85831d3c006839b034200e429b82c129ba52141d642c1801a0e6c01c853705820eb62b2845085830684006835f06ba0b0401c82d98aca1a1463595108583180478341a1801a177c9e6839b074a20cc8f287a082bf0eb40af86911c0500363a7800d02020682129c3931db506860d0800d21b2094c16082d905e703943f842d982be0eb4070887704561b3434782d905e600f43ce848907fa00b461842f382d6177ca3442d99c4e362c0c38e388583094c0d0800d21b2177c8fd8153091221dc24581b30d4a380c38b85770cc1068600681010bbe076401c85372b2200348ab925d21b20b04129903103ea068416983cd1fbe3bdc80e8dff209e414421b884885a719b4afb41a18bbe00341299157007214dc86c90310342564435086a505a6127c1e642d38b8e3f7c77b904f20aa416c18a83c48583177c006866f073e041440a4291a2ae49744344253873e00363a790d90072003429b82532b120e2c1298039001a14dc34290d90e6e0a442378469180609943478db50e3608ac06782d90f321e9433785df0d4a315ca8b8abd1eb24a5c640429180720034129866f0d0a177ca8882910c9636a2148c6850cde1cdc7ac4253807200343a785370aca0a4412994dd05820e2c01b425385221a1421487370dca094a148c53700160eec3b892f91e0e523c03296bf1561094e29b85650403146c228400d8e9e436414887a10072177c1c5868516fa208c60e87a10852159439b827d2a7a363412b8253001a127c2ab400d9ade0994342868f006a08ac6508da52a220b643cc87950f3e1e3c3b487c5001a11e406582c10cc60ff44048499112e15c42768dd0801b08acb4088610e522d0c10087df001a02dc7188d850312388a148c74f00721cdc3428291093e12ac5d786d508450a4694786850d1e00e4214856521b21cdc2ef82650cde) (ReplayFast.packedGroup 6 0x169c6168cd1120e34f2221c01119560364610441b802a1c5420d800a8883002c2d389a1135d10f600583bb0c7216b411d92708877004465c80e11955108e6968d3d100631d220dccbd18ce1f446454419801632c46968c7527fa3252191c3231996089466643d9a78e2522196c32d27f232f21d6c00b07ee0fe46b24399a87250ea016c00b07764f7200ac0150e620e64b338015005a0e9c398874b0dae177c92e872f25d10e661cf802d802a0f641d68399075a00b43a58c071a61103e02d851c87b300b41d6824d0642541c69843af8672177a1d6c0150e9600b4208805b16150e66a448404805b50841cc802d0e96002c1dd86490c721b041d681fd08ba30142a943998e960e641d6c02d0bbe005436b85a70b5a0eb403e8731066e3d7c19c43ad805a00542ef86c90dae169c190873106720a34b2a402d802a1d2c016805b049a0b54190402d802a00b4796435f99865014643402d802a1d2c00583bb0dae1cc41cc835f00b60c8419b94ab1d5a350c016439980160eec324863903fa307422e94b286bf00543a5800b077619241af807d07320d7c1b8c74b29550d7e1368321002a1cc49eb800b07760d7c8d686d70d822244a1a80e328d6523c03d96cd0542438c132843108e60ce40708d1506e20b443cf87c5092e33b4a1f4399a1ae38aa1afc72d00290a1ea47889083cb0a345bf415183ca1fe200ad4210029041e2278440802b041c00a8399196e067c1af401582a20054083874b00160eec36486490daa1b5c31c86c1156e0e6465b835f0bbe237c3fc845d0a9e0a1a1ccc3a5020d054608386d70b4e16b41d28cb706be0e642ef4015820e1d2c00a94ab220100563a5801502a2155c14341518e96041c00583bb0c9218e431587f0802b041c3a586d70b4e16b40a88cb706be00541ccc8df06720eb419b435f8e96169c2d4915724ba32a20a8c39902a242a42ef410786be35dc1d7824d0d921b041af810707b21d2c2a8923f07c3192c36b86390b52027c86f87f911be08f418d8dbc87b30ebc3a583c580160eec62943af85aa041e1af874b0d921b5436b86c1156e041a1afc35f03fa0b54193435f8e960d7c60394ab18390d7e3a594ab0e9615442b2835e86eb310c622818318810d7e1908c1d0dae169c2d485ad0b560d7c65b94a506ea177c46f8339075b0a340fb43758b82002c13683f706423074558943528d65b341508265051a11cc07088dd06e3002c01982d1241a1e6402080070f06344c66b934718f90d7e1cd8320865b050409f8cac8647332c67b431b8c9216b42d582c182ea2192143cc9d1872061c641416580020b0418d828700020c8c0d5942102ca3c2a18dc3230356000418d432380020b04000800d002650842638ea2863750843d041658d3a0592169c661049e34fa160c7370aa234ca0b2c0ed02ca2eba143c0010876003213bc26b0cf1098e1ac920e80030e7c000425384a60b54a10832684af190431c837484a750840fe41d183564792000c1d1026207440068385000215940bd825283a300040e885690356094ea10810683a300041cd800d2aa20e2436486d70b4e23ca07bc71309d23bb2000c39f000101be01f803d185239742b88e5e8003508403780010ad2154201bcefd1f46060c7aa40018e9e0e741698001006e01bc07b839b28d6003417e833912261a143b883af25f503dea359427015e02b4a94801f0e9e0334030806300ca00341cd91910f921a3c79d830f02620bf404c8523067218cc6f781f705ae581c10c83c480df00dc000806f0aae115c2a8874f001a1cdc143406f8e9e000403780f704d253d207bc00d006e0e1405ac10509a101be169803728d61d3ca1380af015a54a4040806f0ada13bcb40406f80c2515c2a340378e9e0e6c1ce800d00de02d42a98037000206bc07b94f50d8e04a43e9955a816b0744037803700020e7429a85330e6e1a3c0c9800d006a153465081af16fa08ac1878eed068e1ca45a182d7027a02d20e8d4ab00df0b0401bc74f006e467401b800100de53d42a9406f801a00dc00085331dda13c412b866d0aad00de000800d070a0e6c1ce874f10461c6c01b817b0a7e2064006830f0a9a3284900868f1b6a381c53c82a905ad00dea3b85c08003003416980130c7e193c323800113a205fc91895ed00ca018c037833103a2115401b85cb1e4a1d3c310883683a3003403782d3000248c403086470c9e18fcaf6817f28d61944009845906360cb2037c2d30002003403786470c9e18fc4e8838507360bf4a3583ad0d960d7a037c74f0c9e18fc323800113a20b4c0bf86512bda1164a3c8837073601bc0e885bd1ebd01be6f4800c80030e74a10827702620e6c13b82d3001a0e1419194ab05fa06bc006833903a200d45be822b01321d3c34789290326191c31f830f019e0004129866300de0ae41a383ac80df08ac347826300de30bc71885711b4a1a941478c510e2e234c1c7889a8647508413b82c18356208a13bc6470c9e18fc006838505a6004c13b89d128d605fc91895ed00c20dc4191833111060b0401b84550db6172c03180650ca21d3c41b86210bb2243a160c2c10ca2191c32792810ad90b06328864f0582151a1d6c64f002600dc36d437185a609dc91880610c8e193c31f946b13a200341c28013098e515c1afc6510c8e193c31f82fd1dda0d1c19c82b90de9))) (q (q (ReplayFast.packedGroup 6 0x9346a08d7f0e9a4f3a0e6d421005a1b2436a86d70b4e16b436082d5064215f455b85550862073416292cf06760e8c686874d08ad073616a8321075a005400583bb0c821b5c31c86c10876073419b8d410d5a33fc0fc41cd88760b541d680150016190431c8341039a1ab41e781f9a79e35d46638c89083632920e6c0150c8219242d385a928fe072e204847e838700542d385a9144d046e00a800b0b4e00f462c8c4d1256311a016c02d165e15f432486d50aaa152445a8d02805b50841ce857d0ade005436486d50dae1b041cd82d5156e15542188d410e9a046cb678339005a070c2ef93cf27a220020e1d46b04ca0c8c1cc8015286a0a840e193cf08ca353c68441c38876002c1dd826d08e612543e582d0805b51ac13296cf06461b5c19c843b07320eb42b7800b00661d6c3bd802d0326177c0e08464805b10ec191800b00661d6c3cc9435054200b4a5c82d11b65046e16a86c90dae046c0a7c1cd04620d2208dc43b0c961b5c19c83230c7a099408d803d000e0dd46268c41188e0e5c621411b87320eb400580330eb61dec1af81c308c900b600580330eae52e43b78cb918fe1f8464c4015802a053c6984015805a0dc400a84110236164c0a7864b0dae169c2d683a70e923a7c98e8ecb039607ec1ec83368397053c00a802d0b260dc42088749263a0e9c3258e9f1d961cb40d3c44719f5046e1d2802c802b00b41d381a7002a1cb418d4015829e069c39880150f124b4200ac14f034e00b43a4872d0b1e1cc400a802d0b1e054c31c864900160eec31581cb0d8215443f78c04802b1b5c19b80150b4e16b408d8d0d03f20cf41b141a786c20dc465b802d0e961d24ada93b10396069c6bb4371805a0d842ca8cb70e920dc42a841a78b5216ac0d3856b294a2ac21b8d5b5005a4ec40e586c1034a301218dc00b07763ab431c86410d5a0c6a0a7c39f005902360058cd10b5e34f2016c37106c21b5c0468487066a00b422e814f047220442d385ad259e112c39680152602002c1dd91ad0c9218e42308cbf1af634646b38c39193a04f41178437100e10d2243d0d908b9112e016845d08960d841b8808d029e1b5c2d385ad25a20cd4967823910220f1222ec36106e24bb40468d0d0dae0ce416280150e92115e2d48985278a569c4c3444b805a1634220c5831aed0f861138ca687b3162c208814f0a3a04bca294371811a0ea4398802c86af002c0198cbf1cb6346218dc0150635046e4bc898713024f142468d6c811b0e74016805b06e22cb40464107867236f2046c10700160eec8d6843b023616a42d5802d00b6232c38a80330b4e16b465f8d5b1a0a4fec6bd8041045a1cc468c813d22d608a49f587a719ba0994046835686e300b408d801500160eec39685970e8e3ab418dd3fb0016169c4da89d50782269a08dc02d0236016e28a805a8237046c01692d1029e048400e858d21ae23f4a608557192e2cba08dc39d005a1cb408d858b00b60c6c47e81cc863700b408d858b08220d8432586d70c720ce43a4941b053218f41c594ab03cb0c6c2a8411b873a046a0a8c13702a1046e08d81070dae07341188362839b002c1dd86c90daa1b3c2d385ad0d8257a4680411b823600b42c6805b0b1a52ac796411b8dae0d84083864b067218f4016858d00b6005408d4151827a31c208dc6390dae0ce42d381ef0c821ab436a80a7023606bc6dc93c5276e37241ec411b91fa1b2432086d70b5216b4948936c820f1cb4016c02d02360d8465b874b002a002c1dd86490c72041c980806727661fe422e8440820f00b41b08cb702360544016811b0e96002c1dd86490c724eccb4d402d82360d8465b874b00160eec32586d70c7200b40e6833727c2041c9f287f90896104c04f80630fce3062083c361039a32dc36b833727c234342f180150c9618e40f2844b013e041c14b800b0776169c4c1897b130e253c37695dd2d6a23ac13585b283cb046c01683711ad50736016811b06c232dc3a5800b077618e40e693e50ff2112c209806305aa30620e6d4ab0aae15446b5844f07c100b61b08cb70e96005436b802d066e4f846868980805b0d8465b85e30e9600541ce832d001600cc2d384871396204c4d781dd005a0efc191801112dd046e00a874b06c232dc0f284570ff208dc11e844b039a002c1dd863900c6104c60c80670ed60d8465b84570ff208f40f280150e2a002c6b88d1919ba320c264811a839b099468c8c9d19ba33bca1081cd1905115e0f2874b002a002c1dd845689130cd486c4487aa9e272a23cc221043e33da0f2d42103c910661c490d883cb0d841968cb70e96005400583bb0c961b5c2d386390b52079419b93e11a1a10643fc844b013e041c10d8ded052e10c4232894f130625ec4008c8d077e10d4b5a44198e2a58a420c44598022501ca2280fb032e2c520f2c361196e192c31c81e50ff2027c083823d05320d8465b86d711be192c36b863c83cb1d2c00583bb0c9218e40f2969a8837132400441e586c21d2c65b85a70b5a155c218839d03ca00541b0846500220eb419184590835119636b8339005a4f0222cc323075a005438a800b280e511422880090992345ca30877317d5106e1b0832d0e96005400580330836204c4b744579d5a11069f2844088a3336c2b88cd8864b002c1dd86c90daa1b3c2d386c104760c9468044478016) (ReplayFast.packedGroup 6 0x523c21496bb090a4a0c2608647029d072e2aa88a3071610a40e541d18d1a2d1c12882bb22ce11fa0e6c1cd10d63cac0cd8e52839b21ac7d441cb80121cdc2a486c30d96130c08e963d292201a4acc86232496175c13e41c39456432c50341a786b23a8a0a9c0092c7505464578e08829f22f42f8414b893a116a00ac6cb002900461158010823b1b2c2ff411b828216c2083c6c31cd503ce590911a813f124c58d409b9bc20b82046c70709b900b62048654802b130c436401186963b52007cef11e15002e113880480130024046801102a60054292952f082235543a740098012004400583bb0c9218e40078eab0c5600b499993f7023a1dac1c48d30805b002400583bb0ee200b2007c08d001e50840048d7b001635c4008801519061324083809b187210dc6b380f3074a302408d89b6813700246bd8d710016320c2648107027600b400a83f9002200cca50948f22e6316c01e809f0d560e94682809b181208b45e191f70a19027e00892c70c8218e42cd400f801202340a78009013e30e400a800b029610dc0078d66829700246b8800b0992027c61c81d10022267408dc1870fe6327204fc0150b52169c30d8009291e316c01e8d7100222b6c641813b00164b1c13283f90d1e00cc6988ec3051a341404d88ff19b90046004811b011a005400583bb290a498c008814900da1044756808d002a002493181cd1af635dc6b3800b0296027c3be8437050e30e20a5c0090296027c6bb414b802a002c2d381511351027e04681a68023002408d808d002a498c0e68d7b00160eec0e187710236004404680150012498c0e68d7b0396069c6bb40118012046c046801524c607346bd85a90b4e002c1fd948507761b2436a86cf0d822f545e895430bd23404187801511ea002465f8011136e052c04f41cd802a4dda0e5c5a70b5226c20d3c009002a000469841518782275a08dc0091ae2002c08d84c9029f5084641411b8016002404680150b52169c08d82d327ca32fc6b88d7708d2356c1d58041027e00441fd803303861aac682822d00ae1ed43d883c7029e135428685e707b9053e08d8009011a00542d485a705a635c45da84fd04a626da0a5d40906ad046e08d80091af5046e004801500160eec08d800f1d59046e00a800f011a005400493e50af20eb42d485a70b5632fc6b88d67002204fc08d94a50812459c26a968f28fe33bc23c82a282370024005808d002a19841278cbf1ae204fc6ad811b0a161f3c1b494988237023400a8661049e0024005843718720b548b991f71779023600484410119041e00a85a70b522e52046c74d0119027e004832725f207f2046d421005b00542d485a70c3600240058d711af6320c26481c280130024016826d0746592a004c08d001200b4360810702960c6c04f91fa820f041c0048d36820f02342d385ad020e0cc420c81fa820f0054046802d0c721904191800904da1ab44d1839b065a054422185510d1e192436a85492d92002c0198d7f19be346c6b9811b0e2e08a204fcc050aa1023604683a7013e192c31c81070536069c0838015001e0cd2083c02d002a190431c8363020e1ab43a74107811a03ac04f8009005a1b5432586d7074a0cdc9f087e7014d027e1cf808d839a053c1268009020e027c36b85a703964bb419b8d0d011a260a0e5c3a3020d027e00a86410c92027c0e5968e839b041c2d385ad259e053c12b86d7067600542d481cd2a1e0c841d18d0d13062614a7f8988839b00b408382eb04d9053e1ce81078c9618e41918107029e0a6c0d3c1cd034d053e08383a9064600b43208639029e4ee41b186ad18a9053e0838323002a19043258639052e081c35682d5064207e2083c3230d921b5c0838325029d041e31c8641064600b4004826d0d5a0d8c32586d705320e6c19c810703ca18f219acb2f005a155a191c015001e0c6e01681510789074600a8d0e82a3002401686d505aa029a004c00902a203c43f7415183a200240a8832306361aac1b841d18012005401683230c961b5c2d385ad001a0d7c19a92cf080a0dec0e8415182a20c8c004802d0b4e16b41af8375259e0f121bac6d709110dc600a81f886bf0e8c004415182a200b4004832306be0b1436b86ab07460cdc9768d0d08ad0d8e0168c0682a300b40048323063605441d192ec82a3002c1dd91ad06be005436b85a70b520cec1d18d0d100226044c48983130a4fb42f386f7002205446448ce107c234721afc0150dae169c2d6800d049a4b3c19d4323873a002218dc00904af0054b684009a84200220e6c6d70b4e16b40e681fa83f34f3c69e4009805a002400a825704d9002618d81f9001200b400a86d70aae0e9419b800d1226108a18dc009075200b40fc85570c8218e413686ad095a12ba136c0150e9d07e6004802d04da005436b85a70b520e9419b800d27c205f4686897b131207e44c1426d802a003c004802d29560c84b14817c83f31bdc4c24009801200b4a5581f9180e1b2432586d707360e0c0a781078c961b5c31c810683f30054000817d0c8218e435693cf073e33d46634009805a154429b8557073e10c400a800102fa003c1d6800b087607e41cd84e10646119465a944508b2114400483150992345a0fcd40718cd00b62c8858d0059070e00a85a70b52265c0e141cd887a0cda016c595284215f40e6802d002a)) (q (ReplayFast.packedGroup 6 0x14ec13ad591079a09b60328a6e84bf041490d937b0265095e0e6948f147d094e3c286a6849b10a4acd41f9802215542be874b114614ec0fc89350dfa527c103c73d0cee11fa0fcc009293e07440ab89152c9a44bc0fc9649174907e6b248bbb16724a8c55341d1a6aa58ea0b6d38302d900463a6801083830e441c98ade829f295c61189fc8153296437e929b160a4a948bc83911802308c5bc401d8e2613d41eb966126f2006e501838f04150066098821280235084004814f09fe15543a5801100360c3c00e881d126a20844d389b50cca00644cc86bd034e0bf41ac81f9137e0e242e083392ae2257c0ee822f28b2092c04a8274803b004400d874b0aaa592400486bd05d1006e3a580110aaa15bc00d8935130e1bf42ad801d0262252494d812f025625cc34690b1084e424c9cb808300520b8c0bb825f2bf100764da8935108a208440e81f9137e12d427d9571062608bc6b18d531975006e2aa814f0e9600442be9649003621c44cd90cb2b5a25d200dc9890cf6252cb2689c10e264dec00d899b072258cc8a288c8803700241eb87130976228c182909902ea1be4129824d13b60d2438195be8023053c2aa856f003600442be800900320c3c27f86bd034e0bf41ac8213073a0e2419c85c1003a32840ee8d83015207041c881508383233c0e840a9946a28a429689f080231d2c00d814f0ade15f42ef893509fe155405481c10022242c49a81fd0bbe0e741c5810502ee020c0a8966d0dc507f63d08663051e0e6c38b8b7c802315542ef84ff126a02a40e088a302e644bc0ba890b07360e742e082cb002213fc65085d31b061b148d8917912610706a47829b057902a62ef885110aa290c51a8a170dfa0454ac98845149e1c4c9bd83d70382247c0fe8a290152432c17b86dd262616d41a68a6b0eaa19fc2ea875f0fbd07f6897826d13e107062ef829b016a42c200cc38505fe006419b823b247a48ac9c1863f24e1006e004874b0aaa053c2be856f03fa12ec389813126f61af41eb81c104ae4c4c15d801b0722082c169838b040e0a62169c25105b65a540ff956885771c4c4518305085242740ba839b069208441f1886484af1554389937b04ae0aea00dc01b291e0af605a81cc857712ec389937b07ae19ec1b782bb26f2082a15dc7032cc24a6c56f425780120f5c35e871311460c14b1d829b02ea1be400d8253049a0d240ff83930cf65a54a988b18849b44bc1cd835d213e4e0c0fa863f0b8d070600481fd0aaa12ec389812f26f60f5c35e84d5049a4c4c0e0825709fe0e2c21c8299284e05dc6c18c6506ce227c041869119363afc28783a30da50a665c6828684af094416d8257016a05dc04193a705720a640ff81dd05765a541058a4105ee442212bc287291e59ba0e0c2a109fe0dac14d909d1b06006c1cd839d072a170465087af0ec21e943bb81c11f0e33c4675875b06a2045441d424d89761c4c9bd83d7049a070cb3093790416432c501424d87ae228c897817504a6095cb30824c84a70c14097871307ce219c437834907364e0a126c9ef1466597450141fd89fe09341ac85c1034e0e2432c82fd06b20ce41ce8915061e084c0fe964d04a64c4c15e8d83003632841c8820b05ea23045b995872c6e56e2129c1a70712094c00e801a857b523c0568797274e38ea00ec0ad015e00740308132849b084c126867b057a0dbcb26964916e50af610981fc857728648d18a14850f1e846d2828f073a0a1a126cb610aaa228c29c853b225e228c0ba81570cf607f4b26824d2626427412d839d2ad207fc108886507720f5cb4a8aa3166a2e849518bb6854710a4ae8429b97ae228a00dcc111c0a0e7400d429787ce219a143c6910069053ea10874b029e04c42aa88710ade091c0e585e3223607e20a7c555029e15643a582870aaa12ec85882bb08124de414d42878e9615540a7855907360e7414b82bd001212ec15d84092b221af4143838b12c6221c09582a2857b12ec23e8286857713d438782d924350a8e044808325060af214bc5550ab20a5a14dd211238e0ea214bc8a306ee0a1e38983490c524dea0a7c74b0bc6053c0fc867b03961cf20fcc935136a46d44df41cb8dfa4b220a7c74b0afa072c0d381cb0aaa0e6c1ce8385029e56442aa853b0a721cdc5ba83bd294a29ba0e8c2cb2c6e2d120a7c0090e6e053c0e69341147d053e2e0830f029e360c3318da516fa00d465083fd2c6e20fc42c84fb1075072e2aa81cb0a7214ec0e881f9040f02d448541f983f20ea40b99135213a2a0409941f9a19e05cc9c1830500520ee43148409231e1c4490841d183960e742aa853b0e6e07e414382070716074405a86e302a1081e49a85550a7614e42f1838706f2509c103815107262bcc8da8afe850f07e42aa853b0e6e0a1c1c581d1016a094c0a8428783f2155429d8539070e0de4a13820702a219ec126426d812e36aa126c393049907e62aa853b0bc61cdc0fc867b03ca1cfc143838b03a2070c181826d0e320e3c50e84fb143d0a1e2f181f90a7614e41c38379040e095c136832913ce46d44f2426d93ea27ec17d89f884af28dc503965d13e5094e33d8391072654c456f424daa621cf43828b0084535924b268b00840f05d4ab4862904220ee443241fd8cf6079439e41f9926a293c8da8a4283cb1bf43828a50839715540e587a1029f) (ReplayFast.packedGroup 6 0x248c8958a5286fb09bc2b6826f12860b9c006837d017606421beca53245e026a137c37d13fe09bc8658a2286fb09bc51184810cb20df44f5824b0cf610f450882f70dd6491c0ab8923090e297c2d0870329de1aec20b87d8890f085c233811d2d7510f621e8df914bd10f64a1826f14460d6400984590e1a10f4524890114a61cdc0e89567057510f615d805b0f110df624096350a0a297a137d12f128627ac240843d0cc20df44ff8487142209bcb2e8a30890f5084a74426f89020b1c124952104de29740ee86f30ce2496c194437d93d649a4508848904b61ce4240868d083e070c3388a5d06fa121a244c94313d628c404b868d18c2155c70d44879846297a240c4590e922982233c71322f6085c345935904ba04bc23344798132250a207c3fd02821d621d0c40f0a490c2620488610bb60e8214ac2950612376c674447786860a0a239c4130d51009e97d802729b51196121881e88c315c4820445d841605840b1894688b7016cb5744598cc210f6127809a864315fc21e426f8cce09ba173c01310e648aa04dc09b08b628f204dc09b215a2bba04dc459165626bc2308b930aae11741738b5f04b61a3485a8327176659345e48cd3064219ac95e8a97178a026c6ef446188ba116459582e716be096c1e48bc9060a308c91e8bc7152e0df45e28671064d11764d784590bbe28f4aa38bbc88b30b9c9348b5e85cf116c22c8bc905ce28f222cc36b0e92198442086df08b22cac17e86610dfa116c51e95570722245a22cc30f08ba116451e445d88c20e4422e4461a1562ef222ed145178e17d49558bb288b704c404c44598bbe26ba228c4591746114488d86fd0e962e9222cc74d08a1115e008859c88a3115c4cf85df08b230542288b5088b3267c5ce84590a262d4222cc553133e115c2ef939f070a06ac82c4457945e115c5ce9547133d115e517899f08b22c9c22b8a9108b62d44856917915c6308c5d0445b85ee092c2fc4457933e490422b4459933e28bc22c838524822d4222cc45916a22e7c4cf8159036a155c7ce8d4d1e9d116622c885b10fd11669348ae306361bec9c54457a25e2d42228c36b08a215bc123899e88a315a4865967f0aae4954571810d2a92384a225d17926950a7614e896b270a25a44b290ab08950a764b28c4b127210a42b4845112e618448bc89710c160a746e0445192ca59346258969089704c449c44478a7a0f3a221d315039e18c2220c93f13b110f62bd801088774e5c2408689119510e6914852a886b20bcaba8028885b1a24916937907d2253425f882e80d719f403540118b220042213d59104ad108e115925706a9040e92885ca8013002408140f7801203da01cc0090071106e004873a82cb00240b2441980121b92202c0090d350f9e004864487c300242b343d9801223821e7c00913550f260048b10878b002476843c180123c520bfc00902fd0ef6004854c875b00246c643ab80123bb21ccc00929210e5e00495ec84fb002413e4381801231221bbc00915110dd60048a9886e3002423b436780121ffa13cc00904f10c7e004831e86c7002497f435f80121af2141c00905050d7600488a686af0024840435180121caa19dc0092c210ce600494fa866b00249b8432d80124cfa193c00922dd0c9600490e886470024a9e4321801243d218dc0090f590c4e004947886230024a38430d8012520a17ac00928c90ba6004939485c7002497e42e18012426216fc00926810b66004934485a7002439140878012021a0e8c0092215070e0048652803b002436d4011802200740e1854b0e961d344e49649138d070e169801d0e96074416f8131096e070cb109235133507464db874d03a10b4e3a6874b003a0b4c16c82df02620b4c25b81c285bf072c91742d9896e48bc91a870313b642b416acc2307010b4e4db81d1ac9226d20e1d235129506fe0c48d9282db078c88440a9840a0aba00ec0a90e96070c008854b05a605b4098855f0e9a007452c416d8152157c3a6801124ea152c3a581c305a60b7c0b689fd14b6296452b88b30cb206fa0e1c74d05a9007693a801d0d1a2e0c8ff80c1018e0f8c1ef87131c3e221c1a4812b041a01b200ec2d9223e04c400d81c30e261b7c00e86d903a10b5600880a90e960b4c16a42df80121ce4008841f0152152c3a5957d0d1a2e0c3ff956523fe031c33883e30df200a4186939485ab49d416c82d482db177c1c2939f24664e0c0b4816c85b31bf4381813114d90b56917917922362f4a169c74b015200442a5874d2a8e45e493a83112236300215dd5e312a61f9213ac67b2631081e48a85de83a34e348d1416d82da1de41e48426815300443a5856f0426152c3a681d1040e02a449a4207ac9259345f041d1aa8e07949178a3924e62912008c0110aaa527c13a801103a21554a4f874b0afa072c214820685371cf48bc8705137909d62ac829a83fb45c41c041f9938e24d493989be83a315bc00c857d03a20044a4f85550e9607e415d9421090209d4a4785392b1e07f213ad49f085209d4b5d42bb849a070a0e8c55510e21d2c2aa8011293e07440fc83bb03ca1d3448a911b0575074600481d085930bf4aab42bd8d0e0b7a15dca43142e0b2452742998ade158410941f98e9a07e212bc021004e10b43f541f9802207e42be94210aaa0a6412b429b8e264dea14cd49f0326)))) (q (q (q (ReplayFast.packedGroup 6 0x15603c8073189e0c44615404d8b4a167c026404b80a616942d0859f009634ac09d814118e6342c1a08ce5040a1e343c090d9009b0c3c19581e9199d012e02680530b4a16840258193033e068c6498d1f189e01e402a8ce5040a4cb4a394055982e0d041a38d0b02720a0c639404b8096011402985a50b4616841018c4f00aa03e408280fd192631cc03c81390ea6342c3c68341040a339202ac05500a604d460b85a50b4616849c093392206135426f8d2507560f743e18791040a0d0a101c05500a604d460b85a30b42039410193812672440c26a84df1a4a0eac1ee87c30f2211e41a1cce50682342c86c813918e5080e02a8053026a16942d185a1004a04bc55580fd054231cc09c8d0b06820d0c67282030f261ed41ed8d25080e119441244798b4a168410241ad856254320bec6bf032e066471b40c382fa030c89589c282fb030c0be892108f2248a061c1ad139e13841af80c289c305f44c9848709c22564b1a84e689c305f44c9824b130242841c884e089db05d4085417d82fa13840c9912f12b206b44e784ed053a0b1c1c987dd06c212a49c79421130223dc1ce887a89db06b44e7865904b619ec8bd84e7a2f22732270c26f08f304c423c44dda6262612265c8d1020d131e340829c895f130c01442419896090408343e5853626fc25789bb0dce131c14e874905ca27040e595310cfe26f499e825d07c9131e14d89bf098e1d244e044c7a6fa263a257c98f090e0a6c4df84af0e9254c44e044af853626fc33f95f313790a6e5b084c7053a0e3c4c7912f12aa0b1c257914f0cf60a6c09693190bc61b12263c4af0cf6234414d44af895e041a25fc391162d12be32c867b22361c0c4de8b61215a0e4414e917b04b6263a20ec5930021044e0898501099d0c6690d8348837727e46118a40813f0a7420e8ad7013e1b7c212830f06322b4c27e870110f221d42ba8573037206ec38e91cd045e2d52212c31915a6027c20e8ad709fa0a742ef909713ed107620e874d15b9107618c964d15a50c6604f86fd05162b549178ad0851717d48fe409f85162b4c098809e85172b7c1458ad72c9a2b74568870521aa45e41eb831885171d2c56f409f95be1d2c5688adf13ee2b5c1458add22361c0c10583610cf619643a1964d15a621e443a85f507d24a7c3448ad50bc618148959091263259ec56c8197082e10742458491092624342ba8483044a1404a1a809f221e48341358df285171d2456f41f388b20a2c0f9437186e2109224bc4971f5112ae4268e3288c311847c942ff8e260eaa156c4ab055a2b8417f964d22a61142156c2ad095d0d5e33d917e855b24541ab82ad095f432c5a742ad85fe44bc54782ad223e07fc37e87dd17350d5e1c9835685ff0bfc255d179172d0bfe17f8357095642b457044ab9896308c5a74357895628b217fcb99095e04c42578a2d05fe2d3c1af90ab07690bfe257874917361c3c00982ff06ae0ed418d84b3246912be25784bf182a2d3c388955b042e432c57044bf972228b43a48b9b0e0212a4b228b4e895f0ed49c28b908957177c4ce43b589560ed45ae44ab935a24542ef8a3b095642b457644ab984645e45df44a9870a0b9caa881a6876b0ed48658aec876b0ed4254813122462ec2254c67f11a22efa1dac96714750b863a682e10b1a42d2170c2e1076a271c27b855f0856490c4e242e185c24a641dac131020e14548569179053a4f644ed43658abe10aa170c515136e0b849d5850885c3145427b874d136a04c44db86fd020e0e4c1c8829d131a308c4d985eb17c903661b28f8501b23762166c1a9020a0c1417082cd002a04cc03082ec85930f0420487250bb613ac1da40878c8e18fc074808684bf097c4514097812e2eb2083c2c9129212bc25f9179128e12a414e8711095624dcb07893d0e720a0c08394e91275041e164894909520a7425589372c1e24f4182873922f2251c38884c70bc612fca9081e7128a0774379852b020e1722254c4c70bc612a2263d179128e0b244a484ab126e0ca414e93130592252425589370cce0ca414e867b097e13dc8bc89470e22085caad84671276250437587050e5a1c644a544bfa2f2251c1648949095624dc25f8709098e178c3028329128a0a7494e8dcf1275131e25f82c9129212ac49b84a9053a576c49d952129d62512254d179095112fe1648949095f59244a544ad80b60e060a4838085930b2414e86810e9254c44a542c9a2f2251c9899179128e12ac49b85e30c0e180c4a589450dbe1bf494e82c9127512ae8bc8947225e24f48659635053912a6989894687cb1874aab83e5110d0b8e0e882e2894715f42c885950b1a115a0a5c8b102951266664902688c3118481e4497a0d215c483244959f8222047884099813209ba225d64d089512268a1856c890f432c14e442da53e28521f0c4bb0e6e1c2c295410b82163b740bb432fa53e450c11b812b094610b2180c01306020072145c32f051500e6337873700720f82240c61f003910f64c485df143210f49208b24887b28648568b4a86271a3488b405d862601721b8c08506e10df67bf8e67032a3ce2137c26f22f2297a137c48104de5934524426f887a288c137865713fe1c44240830506fa1cdc4a1835f09762844006852b14ba548489789ea887b120432c867b219659348bc89ff1492119c52f437d86fa) (ReplayFast.packedGroup 6 0xaa44fb816113f901561cf8d32809f013c02b82df28d601541c4839f21b209a202bc04f28d601541c485de80ab013c02a8d3305bd0156a3585df0346098c1ac8284809f508402740538ade000470d404f82d60e7c411404d8b2647ea025c13f01be50bc12781c68077045404d403388261284036403184d6017a016c23d0b7a5402013c04b009a34ac0168ce5004e051c68f80311a42013c63980330436088c10f8d3b19f2423c43180f101ce03b46938caf189e30ac2b8818903320aac0594033809e31cc01780311a42009c0a3802d19ca00fc0268d2b009616942d185a1040a1e4c3c887b500a608ec02a8cf90076349c1fe8759019a100c019403b881603d401d4055804e014c11d85a50b4200b467282050ebe1ddc0278c73005e00c46908d1f007e0134695804b2a56349c2058869007632bc07780e91856313c0cc93ac80a716942d0802d19ca08143c68781006234840138147009a34ac2cf8ccf0f7a099402983fd0802349c69d8863048633e4055826b1855014e2d285a1005a3394102878d0f02167c66787bd004e013c3c987d70f2231cc01780311a42051c01f804b0eb203346738d3b0bf60b3c09b404f804e00b467285a50b42167c07e90d902460c3c667821d25e900c6018942118e500c60268d2b07f2009c68f8147005a33942d285a30b4200c43dd87b30f220da410282090446087c1558d3b19f2313c492840900670f6c6924027805a33940268d2b0b4a16846858221040a1e343c5942118e6009c69083f90061009e685802d19ca08842d285a1040a1e340268d2b0f261f5c0198d3b284231cc7518781009e009c667404f8b4a167c18a81e8806716842cf8717045e10042fe402d8682342c0268d2b009616842cf802d1a761c5c1178401274900c62d1859f09920f1a016c3411a160d1c1a28c170b4a167c0168073068e0d1460b86c300a601540278cf9005a08dc1a08d0b009a34ac025804107e6015c69380e1006634841d992fb241e333c86c803118e60c54b1b4057882621a465780dd00663484ac784491a5d014e0278cf9005a08dc1a08d0b009a34ac02585a30b4213542758d2500820fcc1ee87c306d21ea4876830f21b231cc01788d52a5632bc693841310d1013e029812f026204ac4318d2700ae13ac25e8d25009e035406d8c4f181630aa02bc053005a0d046858347068a305c2d2859f05fe015c00e4053805a0d046858347068a305c2d2859f00a601ce00e83ab00af187c86c8ccf18e60c5412981e880a70d1c1a28c170d860424029804f00ab3494204862680a70d1c60b80531a4e037c06a8caf189e068c1bb4053819a08dc209886908e632bc09480d701a230ac62782b12869013e0268d2b07e6010401683411a16012c60b85a50b3e00cc6908375241e333c86c803118e61d5c18a8ce28067013469583f30082012c2d185a10b3e00cca2680570f4e1ed43d883dd078e13ec26483530e6631ca016c2370682342c1a38345009a34ac60b804f0276089c1158109199e33e40e7837505663484039802d00aa1fa40fb814310c6014c30985811ba901ce2748d3480ab09e435883b680a7168c2cf886300da349c07880ed195e30ac2b884370f6d013660b8149009a014c02a8ce50682342c751813b045e089c11586c30212137c69d8ccf19f21054354833d271e073c1ba852105ba16dc08b913e80ab014c60b8221043a088c02a8d0b199e34ec38984df09ca0cfc1a88415063d015611082231a16055469d4053809a31cc0178149009616942d0805319ca00fc102875f00aa32bc1018073189e03443aa83ed0a4201e469383f707e20ffc6908d2525e634ea03cc14900f234ba039c2030b4a16840298ce5040a1e3401f804d18e600bc2d1948d192603ec3a98073185603e40d78d3481f3305c16f407988224c2202ac2030b4a16840298ce5040a1e3401f804d18e600bc60b85a31a9a324c07d80550ea5014e0268c7306820d141a38d0b1d4604f4657805300f210342cc8a8680f3353464980fb005e305c2d285a301f21b0c1bb85df0346002c6278ccf007a01e49c781cf04624e843a88265053e1d8c3578c2a81f303e40258c170b42167c28d8a870e2a0b4c1f683551a7610cc3d34053827a32bc1a08d0b068a0134639802f0096168c2d084d502621394692804100a634841f783dd06d21d54066813480a7137c0a48c17081a014c69d82d30b3254ba029c02f0292014c0a087c3019a1ea403686a70462333a0a0c4e51a4a0104025805307ea52d209ecd1f0682342c0a4819f05060504690840d04060524188813d0a4105060a48283033e0d046858d1f009a31cc01782030622365c0a0871500824e7469243118326065c9548c9282830a0c025814122da0fec69d428381be03746938cf904662042101c4e31a69067e02683411d460d1463985df030606246498d2f18560414a3680b500fa4ce426f837b270644d41bf80290ca211541dc4141882a1aa429080cd027b1c546cb413b982e0884117822719ca34ec6678345068e120209bc3a319f104d66a580f98b1e34ba029c5a30b4213542728d2507ea0f72026c053009a342c60b822101f1014e86c8c170b4a1684029875f040a03e667283470505014e026830f1a16012cb6a404d982e11da025c5a50b42014c0258caf026e04f46398d0b06824364672877f0099)) (q (ReplayFast.packedGroup 6 0xa2c06180f90392158c104898b1336053422b82e1131a0f94939827f236a26444ca85e32b9a10a4ad686370cd619cc23f829d133225441369572841303e414580c30ac6127410481c908ae0b84b2683e484130a2c061874d133103e607c899b0dfa09ec1f2828313321bf414580c3041239a488f427b84f603e607c828b931a0a541f2828b21a10a5614a898d051648bc4c884bb0e6e15bc0a686850aca42c485a85570cda146419c835c852b0a14145c7050e060f94105828b133219ec21591530ad639a43a1428b8dfa1d244cd4285a2362662141c991245e263213cc5570a8901461738051095109b60ee81e684a750846f4424f9382093c1294263894656ca129c24314a249045b9424394a245e4856824317e5093e1038b7322f2432c5f988d11601090e6118b00847b009c49a423984c221cc44786f883ef0df40fb82391e3508ee9cc806500c622dc8ae821884730df40fb819b1c8d086e379821a845f08bc5ab874916b21bf411c8a1b04761cf211cc239047a0a2c228423d845e2d5c3a48b590dfa08f48bb820a847b090c2f1822f16ae1d2411e8b58848708bc5ab874916b246d4156423da626027c1c992a484771a0433f860d013d08e65a98239270a114211ccb531316551c0988a1a845f08bcb268450845f19ec32c8239143642b48bc822f013d08e62b5842b23f908be233820a845b50840a842118e6e12bc180420d845a1b82071c7a1020d01eea1a820d01c601b4108952700f604cc605882f095610d2114d04b1ea2065c7cf422788ba295a112c4e30701088e11582251fb105b6113867b0cb259344fd8ac7036a0dbc88d953122f215d404f82230d6e2bf427b912f06c2306c5388aeb02da2bea113c2270e9608a2113d64d15f1088eb2690ad22f22c043078bf28443394471f94211175087e609892e80ab206402a421d9a8a381a10dcc1b227d05ce24885f30d25050e53181430705051e92c86ba828300542148540827f527c1e68cd504d904968a98a06804f538c10d81070946215c42c802702820e6c1ce839f070a0e1c21e813f13e6296c2ad821d114629440ab81732166291409284b3254204546a887ed1dbe133c0488ee907f247c20a0c027020e128c254909f027e194452d91e72c9a2942013c107094628ac8658a07044210f409f82f714b605040138223028e055c9b781e5043d088e0838027027e296c39b843d05ee0b6c1289635052a29b416f8703057e5a4c10f4141871658d40a042219456432c5038df90281087e5288dd314890876083830f027e296c9b588a3107a29140ab92a084371ba452242098ab642d4858807901660a8a102c2391d35080e014884d18d1071674385711d1506560e287c6828f10f492489f281bb051c06e417d8d7e05f47a081951cdd07de0cc81971c6907ce81181eb9cda06647c241e989be0bfa0a4d42102923ef47b08f0d0306041a0e3c4991f09069619c865b0385055604f88bf041504d6a10813503460e9c15c81a502aa051c14e85df073e069a0b5c16b055207aa0b5ce711c5e0c5472b4135873e068c0d281c9068e0d141a0816b041a205c74c8134833f190cb314135826a436447187e900e6464c3a7416b834a07240988341068e05ac10788171d32177c09a90d911c601cc28d81f320ad05ae1a08893241e04d486c88e282ab05542ef835902aa177c1cf878882ab0e7c0e483a502d604c41a38e99026a43640cf88f7067a08c440b873502a9067e09a90d9271e23da0b5c1a3034a0e9c15c80dd053905560f9851b208d0176346805c829333f47de41479b22398c1528e6c82870984014413f8bbe04fc9c28a5106ca05068bc8a6c827f177c006938522f2294409ec42b14d904ee1c082ba826f003408341138cfe448a086d36b0ab610a439b854b0ce24e4c8f993570aba127422f954900fa04341e582d91116534412c943481a7034c1158112826b177c07741239d4603ba08bc3072c31044e154920c81fb10e41ea40f589461d3a068d38303b102163a4874d08b20e9c3a4874d02ca0bac042839d001e1aac61a8d9501a2522470e4085810a50841d3874901ea03f2042c08505d651aca8783a70e9203d40d8408585e20bac918957b010a0e9c3a480f50e9a1a741ec826e821309bc0988098810b508404283a705d61d2407a950f074e03f61ce890a810b0e9c3a480f5039a128c0c982e505e2032c04286850aae0c942a840f586420592078d179138903be078898701ea1c0c38280ef130a25f4083915301f742b414e40ef81de25fc9c2911b12fa1c0c2b5842b130903e63a680c281eb03bc4bf922f12f503c6077897f0e9210f4a98927312fa131c8bc9153130903be07c80c301ea1bf4078897d09fa45e439e8be50d02178c07740f981f225ec07a86df0ffa20042a589790e9a261cb26897d06ca261492195b90b9e4814281848f113903e607c874d130d03e685a964d12f903d621e8749130e59344be80f18bea45e44c240ef89ba0a72076cc33088e15b206ed00920460a9c73e404b8ae2012a06dc67506e1035e378811281ab157c19740d18d460f12066c82b0581017619c805c810f193c04340b383524802055c6d908f901e62c5841c80e74e3c39a833c80bf015c47c838f13e9015e1c88393084901560278c9f1a66317402a8cc1032a1cdc32786430e720e746a382bf1a0e) (ReplayFast.packedGroup 6 0x4a40968024800b0d041298004801733146518185187d00161a090d9000604c400185df018a02fc06481a3032609dc0208129025a0094018846b061246ec00288ab27361d2c47e4005800a010c005892d1d4a2c54795400b801600140218f931dd61184820903909920462005c04500163fbc7f48ff51eea3fb42b8871727f9011602180471d7a3c4478b87171b2d00c67ae903b1e12002c7f54025841e0854362806d105e104c44c4003830609dc0248341000655440128de90062085c02f4031aaa200c402080450416230446184b9011901161c88f5b1b0e058c4544031807e010441f884f0e0a4ea2012c0032aa20d1c0c18277039e08c403d80c1042e00949c7801300620534a358a3e806301040a283770c76357c7068de2804b01ec06380c104ee060c0018045046255441a38341006205149c0806d004a039474a833d00e6052407a804f0299052630a84a50579039613b81830682000c022839f006355441d4828d006101ee13b81830006554402fd435006203945559380808b554407382b1155650d49c08031947e0532001c277085608cc0c3847b08ea13ac0188ca305fe000c1e18892800709dc01883411e8e08cc79e818709ca3d94097812b00f6370c2358f6107be010c0228f3104d6000c07286a91ed21c5c3488422800709dc11980311e7a0d04097812b00f6370c798826b1eb6328c0c3846b1ec20d140c18003008e0ea402f82a104aa4d9a018c18709ca11ac23d8341025e04ac03d823308560d140c18277006210d406388932cee092c0e0839f00be05220e0c043008a40cc3fb9057203e3c140e0905c8497010c0229023206e41a47048fe520da3c8413581c18e2e108a018c18709ca11ac1a08347025e04ac03d8233068a060c13b80452676073c08b814900be408c24b8fa91fca00c4704405f89d6139422b824b186a118417482ff099a017c40591d3062a15c47f7418786820d1c097812b00f608cc13b80411eba41848128e11030e007c99d81cf022e032c7db8feb01d2065c13586ff104d061e0208341025e04ac03d8e112076418413b8f5d046610ac0c1882f030e1b0c42684df018e41ecb3b911120fe1c5c0e08858830f01041a0903b1abe10ac17f90d91e12061c0058feb11261a341e1418384ee45c413e873906d609dc01f804104fe060c804900b1e6a3de412a816684ff03940d196250195060e13b827d03060e7423a847b04fe3e1439c8385070e06f49c790d91bb23dd451f826b0fe909fe13b827d03061ce412a827704fa298c0c1839d10c211d4235847b0e72012440781bd04fe0a2c7048f2110421ab4489866b100e0f4c82f843720c90a2e1b5816684ff3d847b48f3d0d2220844899539100d095623a847b17ee06f620c946a830709dc1b580411eba41840de82551f6e059c0c1827f1e1248cc86c425581ca068c377912682cf010c022819702cd06f602082771eba0dac0218045060a0e0c12a80870326068c7db827f02cf059c3ba81bc84ff0614a358e1084fb147c13bc049049b06a413f41ad810604140d49383086a4aa4030909d05d90126020873708520a9485891df0bea06a4a1082df009203a423580790fe63c247088fb7031245e440d40498e6e0a9485881a905be10a4a10804100923c24537824d20c2384407282ab03123eda024c2a5216206a414581ad04fa1cdc15382df2842020c08285f5097611ec27984e5086a0c6c99d81cf08ae09dc24b8117055612542e9857123a601241c9883085573984083428b84fa0a9c15290b1035200fc020900b09e60f8c145834884fb0a9c15290b1010604140d484bb08521cdc01f804106820d8c805835f08f611ac1f184350a0e034418582f504fa16fc9c342a7854a02cc85842a5854a0d1c1a2834108521cdca1082a705be0aac6a6948d255202cc0d6806900c20b34a9282ed00260f0c1508c23056a05041b38011009209dc159880d0226206a159c4950ae2174c1de844d096109de8bc891a8093010c02280491bb23e148e982771ee90aae39b88a32d7605343618377147d0a9e21494210352031447687eb029a073c1d742a5807e401401f8041201611ac806847b08521cdca1082a50352068c05f88ed2aee3de40a683e70cb90a9601f94211da61cdc08e82df0a9215046f28d4d291a3de4008900f0ae20624061429f96c24a9449a4295ac9a27ea145c4ed10b90a16650846f019d0a0e38885dc84b310a419d42119412289494e89e283db096412e821082c3058408340f78e260d6c173874b025e4c541af82fd0026041c210817b0f121544221805b08b6013c02a8c1b059203dc63681ec847b0a0c33d953104790a0e11e86fd06be29649178a4284ff020c8a8427b93f6308c52642138ade177c1af8212829b05341f2424b911a0e3c463423381ce0ac4119842b28a10906aad83590f1250841c48720839305341f28749020e03e41c881c921560824125835f06ae271a104c35f12ad07261c49202829b1c1407c814d2c860a720a6d2ab029a03e41c89671020d05360e4814d041226d433d95310e9626da104c14d0e960724104895f2c922582104c0f90e0a12d4b07829d2c9a45e422041c98e9a053607c814d090e312c265844a829b03e40a68317270a09041da414d81861d2426a81cb21a103e614580c30e960a2c061899b0dfa03e4253828481f3))) (q (q (ReplayFast.packedGroup 6 0x1d7c8db80a8827b27bc2fa89e682430484083917901561a0439e86fd01d245e4006813d04850486044826f020e45e42e191230d0206ea055ca030bea27ea044c26f011210f405581211426197c074867b2c9a2834233917914290486044843d04de02aca768a150e06446c07440ab93ea03a48658a090242284c0558a0b091a01ac89789e08243432c50486812246283489789e10652178c2f2842c815727d407490cb141219c489787dd13c24e3c163951d0bc609d2044d649020e060c504937d13ea1a3438a800d0a26283c21384290dfa1b7c0a48a152aae04843888217011202aa0a4c107030628242898a0f008a1c5400686df0cfe448c50684bb216a1c4c2e885e30292155a0c1c6fd03064e2c4fa41838dfa308c8bb8a1482d709ec50f4109a2f2027c084820a82d327f408a8a54816309248e98d8702d602c4a3582af123206241224089a31e221c04482c282cf1a3c14f405184b2014201cc03900a105967078050808b0114028416382ca01420b0c40500a1056e2f7805082b358140284155879201420a5c3ad00a101de34780768293244c02841418d1e2a02091c68f275d0486b168050823307c402841178b8a014208ad5f300a1044e1928050821b0c8c02841099f56014207bd18100a103d6301805081d31d2402840e78d0e0142072c68500a1038e341805081af19b402840d58cd60142064c49f00a1031e3478624818b1d3402840c1aa6e0ea205fc4970552071472940a797d61e149a340a589b6050204bc39321cd02360018b84810b136c12f407b852e04ca028c051010a551c03d4051811a04c40288a42811b01445dc9385010b0214098808c810b01441da8085011b01445218c4b16ca42b48bc8af318462f4a042c051010a30545b280511772014438290cb15e61cf46fc867f17a502162ef807b936a014602891cb00a201ec04b808d166e021460a8b7121962bfc6fc80a6810b025c0468b3700a201ec2b78bdf22f24a149a58157010a4e7c8658b70812f01ec18785df137e0236098807b80f6312c03d80510ade023437d87050e061bf4527934b126a0d8407b8a1704ce281430e9313042e1a2c08b812f081221bc12e88a0811b014403d856f245e590c52c8a0522f24d2c30e85f507ae4354527407b811a28a4428885500a215bc89784a913e2285c33391792696308c502868104921d9439e8911126a1ad43ee80d7271e01ec533909b077e4a7410691dc811b025c02880a7014a0e4c254912f184629dc566808d0fba4e3c86c807b16260a740f1811512664ad476740a580a215bc856874122f214a4382934b18462bfc2fa8b04812f014404680970dc602945459635014f45e429840a580a215bc1329179269653b46fc88cd2625025e028856f0e824514382934b215a2312046d6b900a102164688afe80a3014404b8085011a029414e874b122a2b1449a40a580a249a404680850e96308c49a917913b20bec5a4408d811a014404b8aff22f2308c5f8405180a2025c04f808d16e21c1425a9179127e082a028c08d00a20e44052814d02b22c3c31796c2814b02341f2808d012e2bfc028839121722a94b1a89ec812f42b402840918a9604340a5408d811a12dc91a89350e960212046c0850e96023404289350122025c170917901aa276204bc6fd00a24a6c04b8b05184645e46004097810a157c897936b114645e40ab873d0bea2afc5a480972541024649a808d09aa014404891790eca0552048c9350dfa0e449b282f7214e261a046c71300a20d7c4e3891516f2432c1c890b9160a2ab49a8824080a30214028810700861d2c438813103f10146042801900a228a43a5893526fa28140468a17047a37e4527811314d50236514874b126a4df4502852f05f61b7452c8a4f069612ec2ac8713025e045c251887c80a302143a5801906d61ba449a86fd00a2285c08a8845060a44bc4f8808d0542555c8b88a6b02ae4514950818b072a0244052408d8eca2812042c109018602340ac8085014e0ec458640a7ac6a30341c89144811b02148978b80810b030c55a8085161a042485d8b81184645e46064085a15a042203dc6f30c0a5474ab986372b9501ce25190b480bf3e7c73b8199209501261d1804909461544098936902990126098814d2706012481f80ef226a54b418e404982d20114b278121220a48cc5404045809204c402240498e9a0e7402280850e920e9c0a6820126d21542022c74d28420124022855080931d241ce82eb010a0e9c1d181231d460804389820506390116a10839d010a041c172829d05d60bbc2ab83a30d3a0c941c980450f122ba2023c401221d011647b833301dd01061cf905907a2029c36186d10d960dda01fc0a70da2064c16f83d12aa228fa012c025007e08a460780e9222a06b201fcc0f01ce50d403183a9225e427c254836115d21fdc4ef876513e500c624b8458804b50d405982292842038a002c68f01e9000e01f804904ee060c0018f35000a03248048025118620d40ad80f8804b00940b08842804b00fc8028197073e3de2002c03f000609dc79a8183009240240128f7903460014018838d02c62222012c03f000640148048041201611d423d82771e6a060c0cb802502ce00c4021c131029900c61c7882c804b33cc0c281bd1bc9001604f81a3072620d2001c003019202fc06280051126) (ReplayFast.packedGroup 6 0x6c05480070ada016c05d8551009e01ba05dc46d0836029e2a88268800f02c404e800100160e2c14982810e6e001c236841a800f015c01c801b0162002c39b82df013a02a4256800700df087c222400781620e2c005828900ae00e439b82df18c6006c04e80a9036a07dc1cd817d045612b438a8265051a155c22a8b870c6a236401e8007014e390a005c057013a00e400d90d90f42208c00580db064202ec065839d0002318c6d280350e2a03a4256839b050e198c2e08b7d0aa21c7c392822b0a6600741aa80a9068a1ea40da806f05f2103a06dc00b00ae00e40e6801a8197027401c848b0036461c05440bb8016015c04e803900361cdc231929500a9002e02b809d007202ec39b8055252a002a05dc057013a02ec86c8a3e817702c41c58057013a00e405d800101d2013c2ab855108de036c19685650196018409382870e3e1c941cc40bb80ae02741908dac8163015c04e80390036436478587a10936128c05881b5015102c600d8f1f1966066c16f8e4a80af015c1cf8f511a72027401c801b2096066c86c8e7705be05ba02bc589007202741cf80b10202436400d8057186102c61cf803922ae497443482f30fe200e41d382b9033e027400680b100c203ac05d871f0e4a0366a2b82e28177027486c815e8163048404e40ab81d203140b1403f839a006c16f803f104501ae16f81cc805f01ac04e80a90072006c0da80ab03b2036406f83a5023e0e9c92e80e3203e40cc77c822b005e04e407980bb0162461c2ba80e1052103ce13294df03ea1fda071c1b501be0e94006853701d240c405d901c81bf3e7c29b8f9c81b30e7c04e8039003602a40da806b01560e7406c838b0e6e037c7e1839b0a763e4c7d480bb021a015a05dd4e30e2a02ea06fc09d0072006c05481b500d60e7406c800d0a6e1c54074839b01763e4206cc39f1f0614dc7c240ab813a02a401c801b036a03641ce80ab073e3c6a055c09d0072006c05481b50156037c00640bb845606d405d40df8e2a06d41cd839f01d23c7411580ba81b302740548039003606d478f8f51074e003479b801b036a3c7c1d28f3f04561c5407480bb8aee0384248818b11b202c601e819c80d702740548039003606d40bd806b215a45e40c5818d013e082c087808f042e58d4244838b02dd02ae1cf8f2a815300e400d8c4b003602a432c911b0cf62d84381870500ae082c2338b6a815311648568108813b03e4035c0391896006a021c0c5018500e62ef8042804f0d7c0a6401b80360314013874b00370274054964d00d600e439b801b06be432c14a8df9149a178409d824e815300e400d835f013a593451c409d84de01ac865801b00720d7c18780e90a36134c1ac80450ae615d424580df0366041c0dc816308c20b5c815408981b20b2c16b8b4480d700e400d826f00d628741af91cb143d01ae254801a8073006c2548039144212a49c28a1f22f2082cb328df90162178c04f8a250d02553ca9881dd14561e8c074832913c500e601c81070a26432c4fe4039a2f2006c6fc80bb14ad006e044806b013a006c01c8a2104ce27f4b1a931313d2178c94e8a55015205a201cc01b0b9a01ac044803901ea038c079871101d203dc17b826706da281c05584d711e103ce044806b003600e407a811926260454079411981120bdc035801b007203d4375842902321c1489181470c5e12cc92381570a92041c090c0e90019046698981150bc6046207ad64d0bea287c13380f513f500e6044801b0242099c01c964d0bea049201cc01b0bea006c044812104ce00e4092d63513f500e6074808902420bdc891862f06e6055c09b8038824309bc39b801b0b9a01ac090822f024a10a42fa810d143e449404f4125ac9a4d7450f85e32cc90486035801b2cf203de04f8681224617d450f401ba2f201ac105917d0036027452b80f713de09440908705149a04bc16d868d21622a840bb4121a236052a07bc0890dd601ac105826f05ee09c4427809d14ae48e40ab80f72236051c07484b3216229b4b5d8a4d171613f48e6800d069e0d342b992670ae903de17b923902ae1c148588a4c813b01ac0448527270a02742949179225603dc11380f5a626178c08c80a901e904668a989e7253a292a07bc01b01ee099c4ef8bcd13f6178c058929d140103de50f9665016203ce2f18210813b0224035938522f202740798a2b049e29b4133812481e748d4259806b013a45e489593850a4e041c1138513001a212c50f409d813a02ee2898106813b45e49c28a1f041659941f4914301ee178c058867b01e64c64512833d217a08bc16284d9082e027496283bb025e080a058c11901531814013d649004d01ae083806b015202c405d917914ad02ee21580bb001902c60358a4722f2448c340814e81530224083806b225e4e14895917902ae45c428f9127073a0484054827b0ada279c340873d03ca03a43ee836104da50840ff839f016102a60548872824345e45018191271502a6215929f0e4a0032035d12f00d501d62ab80a480d70224083917900d60a8412d807502aa0c9c06a80a90c5e308c4f78a651f6628ca054d17906d6448c39e816b0bea064203ac25b0cb219ec88d917b032101ae044826f22f2048432c867b2c9a446cb248b610d6602ac09e806b04e6079c16383292a420924249807503c2077c6db87db0ed2)) (q (ReplayFast.packedGroup 6 0x2b40bf8eff18c607dc0be84710d72018411d822b06aa03643d587250f9a4b548f8803d005e06d40cb8511254222b2017c5bb1c99006609a839f213e098432891150a3e0c149c183a5001e1ce4254802b24ba04140a2921b25524bdc18c8853109a59044378203050645742dc800d047257f4042400f805e0064007803b004e0e7c0d0402f801e006401d8027020a12a4017804102f100be007802e80a30e1403c40198ade0064015402f8056177c01d8027073e128c6a290d923a9005e9da83a8802b463400a92a8801f005c254874b225e161c06284a30b1200ac2af802f00a243648c6800f07510146897802f09520e74028802b21b20414954808b00d2019c03094dd08be355c33880c680a300ac254912f0006509c86c92a900c248545a0816c805f00ac39c91270c7e191c01783971b5900be893863f0056000c3f1943500b5005e0628299002d00560a083a88007000c8b88083213900266a2855123a9000e84e811122e20c149348739002a0e740288075073e0f0486c80031a22015c189400380a21ce4088801500ea1c34182852b24d242741cf825b21b20d848b8802f0782009c1ce912f0fba4e3c0f78715085200ac61180a50aae10fc039946b056e070c004845309fe3284001807c80e701cc84e407d9ac246a4165407580a2009ca714051804e00ac93480e900a2035c0068074808301f402040918cc634440494087801a00aa041c39d049a0c4a025c4951ac2012c2e940798bbe00aa039c39d0625015e01582df08de355a024c3c1050d010e36c84c3098214e40a1404180565084485403f80ae00ae015804300e601042b6803f2a7644c400d8551020a3534014808317fd00ae021801b00e6030c03c85270082053401580490396021c25480ef060642b4048873d01aa035c317867f137a276c40d89d304e226948e68b8b02ba47742fb834f012a47d2043c02b008a010c00d8041029a25dc07d40798086006c020814d225e25548bc809705aa2572021c041029a0124021824f0056011488c87650539010e020814d00560114891868122320a72020c04300f2010407c4079808604c400d912b02ae42b40fe4043826200ac021802b00f2021c06a8091803600ac856829d00a2308c078408780f200ac074801b010e275c856829d2a62308c33f89d2810f01e4897802b01d20b9c2b780870df2054a043c0ef003627244ab85512aca42b494e81e303f60a742f38ff1047e271203cc02b01d2006c00380f906be0e4495289c880e700ac0624049805603a2020d0ab00e500ae01580178082053400b8385273e01241ac80c11d450106098802b802e00ac254804080571d2c00b802b095203e2015c01b0722059a00bc007225e005c14e964d215a01cc14d4017800e03bc33d825b0cb21ce4182909d22e245ec1cf839d0736055cb2480790e961f7406190d9271e593414d80170262170400d873d22f21adc138895d103626cc94289c509760f841e081ef13a6078c0158173036e3dca03cd17913b501ce098801a80d700ec0a684d123a9009e01380c504c61d2c2ad80052a9242cc36c806b2a6e0e941cf80d1066e0334003406b8ab610a40138091018a1d2c002954904c642cc09f807900e65084035845708763a4490a406b89861b2c3619549003610a42458f071b8a47540a6829d231a04cc89781750a0e571c432867d023a58f40a08e9b042a07cc03582c70b922c246d140798d1a009c06282630e96156c00295492166029436584c3000e5ac40f6926d1d31009e131821302e2009c003406baa9652940818122809b05ec008403b8076001c008839f0a3d00eea1081a7073e004600d81d300360734a1082df0076013401f8007003607a400380111046031407c867b034e002c85584bf0411013603c803b007e115c272804c8077021c0358007007e115c893874b273a00ea043c06b000e01e6235804c80d701ac16f882309520532035c4a3007d010600381c929c500fe020803f003615447e18f67032e41aa02ac55300a900fe21480410a9212ec39b801b2842228c01f814c809b0c141c1803b8c8e194412d808708fd00e60da803a805f51b4393815280170e241c3800780160e7c005800702ae00e42c4802e8073002c1d38007007207640bd84291a9a02cc0a284bb23be212c02684a30546121492e82190cee065404f809d00720dbc00d400b801600e4003809d00f2027401c800702f6002c03580b503a901e640c801b00be5ac416f80ff1215015e07480c50019002e02b806b001602740a8805700d6002c1c58265013a00e400d807900e301c40cc81bf1c5d01c61ce81f3019e3764729807107360b2a038c2a900e208ac16887950ed202da03cc0b3000d015e03c839d00d6015c005838b04ca00e4003959102f6206404e801b0a6e14f400682851b6a1c54703947701260e6c054871b0b8206d411582f90162315c1e0810b010629e41aa82a9244502c6348840118be11bc53c803d01a501e6035800b013a02c42c3807923a902c601c809d000e05ec005806b0162160c25191d48163156c22b406ba7d2001a02bc007018a055c017400b807202d4003c0390036015c005800703a601aa003c09d0072001c1908055001600e416f809d000e0c8402b90d900df24bc02dc01b18260882003d0d901620274000800b07160a4c14080570072) (q (ReplayFast.packedGroup 6 0x18ec321864d00aa08dc019848328d61544ac54015801a002c1cf839b0012006c0018005000e0bf4aad80110002004c39b835f01b20074186942101da18c4210844300c214cc31688231836438c2db805d2ced004600382fd00260c842af9551002a1cdc00e8a75002100560bd8011904624bca35805a800b1c34002801102f6013c0bd942100dd00460138000801b002400d8003073e0134013800d00221c34a71401180120034388801b00060e7c026800706be0e741cd800b02ca00eca138007009a0d7c01d830f284251b405983470b820374044400d8036000c003839f009a0d7c01d881900260eac0e894210a7201aa004c0510262091c0088c35002a014409882470ade538c1cf801102620144123856f002a146c0068d950012002c0b08158801b0e6c0988051048e15bc00a851b002200241ce839f0016538c00b946b089e318c006401781920e741cd839f1942003600681c6802b004400480510262091c2b785df002a0f3c17e812d02521c348e7801300a20e6c1cf800b0c62090411a84430c2e19c441483a10c5a086c01680bd0c3214e40514015826230d412340118012014409882470ade177c1cf8001025204b40d58011002a1cdc2a88c3a802b0f3c00a85331b5900561e7841f098a1c3400f40118bbe0bf40288131048e15bc00081ab025a06bc094870d239e00241ce839f0016004420f80170f7e019403184a100320f3c00a801f8766154430c82408033067c55c830928be1b141f540178ade008400a9421014d005626283ce80231c3417e8737079e090411a84430982185c01480a100d900260288131048e15bc2ef82fd073a0e7c0058011002a04b400b91cf0e1a155c00c81ab004654a405780ad00ca018c010801f010201fc01287372842435c07e8ea90d2e1fec00440258aae1a5410c86890906131418483cf1afa341c3488d688047155c6d640198262091c2b785df0aae00642218542803304c4123856f0bbe155c00c8d79079d00660d881310145005e0288131048e15bca718010802b177c00b94e3088606bc00c401180a204c4123856f0bbe0bf41cf80e9002a0004a478017002206a4096827904ae1944217802903b60cc451f40118ade06a4096834704f210bc00840198aae150a00bc5530302013a00ac39f000204a40d8800b0262064c04c80150262146a00ad4272602155c04980b900a5004639b82fd0026007426081170481003e00385df0006006a006c461001a002c01585df061e0b5c05f946b005650840d48a3e801b508408d40098136123415640038326000c39c912f060a12a4004851f224e00ec0158647002200341ce87150fba0d8407484ad073e5084021938f001e24a42e083c10aae0b7c0bf84550d7207dc0be803709fe47a4348803d1cfd0046004819300760c84001800f0326162401d400f805650844974009801e0e7c0c984a9020a00240158003213e4bdc013800d2095003e0c9800f0022009c6a24011a84200ac00184a31c0d003e0c9800f001212a489780032ad600ac006822c801f00442a8800f0012064c254802b001a00448978003002a4aa403094dd0459005629d812b02a6005422c85570df2125c3388884802b537403283a10061003e0048193095200ac0069421001e000c608943500bd004600481930952000c015800d20d5003e00481930006427401594210002003c052821c801f42741ce825b020a1ce42ab800f057e01640d2824d068e19c437c82cc801f538c073400981d22d84001c73900060064897830500124e0c28f909f222a0984008801b001e1f743868361020a005400b812b109a01ec8ae4011840e00aa007c0190012003c008805e802b00548c680450751003e0c984a9001e021a008c009213e18fc88a800303261ce419a8019001e01dc254803f03260092004c05128420044015800f0046000400c8009001e006489780110046538c0179421005600041bc802b01ca044c2ab91d4805f00ac000815a804700440ab8051003600ac1c2912f001e000c0748023011e06340c781b5007229fc1398aca804744bc1c287dd271e1ce402884ad2842004408283610e1a1c541bc802b001e0e7418280190006008c1e08725046e0b24017804323aa010401a85390bae4a9a021c85f09d215b2020cca11ade170400d81eb0ba60b2c24a808d0446457a017c70d059a0932011d12f070a1f749c7873900a212b4a108011020a03a41b0870d003600ac007839d0032000c0178d571a22155c2a8843102ea010490a86c500c6018401184d5009501061ce81eb0ba61a440eb8070805f003c1ce912f070a1f749c783610e721c341828051095a4d3429581ef01d223ac00d802b000650846b7801106f200642458dc5019e00bc31b8677008647540f585570d26122c00d90f30081010ea1085c10e2a00ac688809108d21c6c62b8e81008d00be39c852b28420414015803523aa36d462b8469005e457455940358aae11340d2402f8056006c0da924e8023014400d802b001e0e741c28305225e0064001873914c6449c008863f0c8e00343ee836101d25084112821b005e36b401a855100860f04024828f091611a48ae8041a30e2aca017c051003600ac0078003224e09845318385003200440068739284208941b085c10c7e1f7410d912f271e03a438687150c8e0e74182808f286a) (ReplayFast.packedGroup 1 0x2b001e3a641cf800d01560034004801b0006001c009839b073e002c002955b0022000400a856d09d20bfc09584ef08b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31327 : (runProg 6 (evenMask 217) (s31327,get4 s31327 0) p31327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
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
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h46 h47 h62 h63 h64 h75 h78 h91 h95 h96 h103 h106 h128 h190
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3531 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31327 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3987 u78 78),Z7586,(R u1 Z4 1)⟩,⟨(R Z938 u27 27),Z4931,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1838 4),Z5828,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2692,(R (R Z6845 u30 30) u47 47),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z208 65),Z4218,(R Z7834 u47 47),(R u65 Z208 65)⟩,⟨Z1110,Z5082,Z1110,Z1110⟩,⟨(R u103 Z2025 103),Z6150,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u63 (R u53 Z2821 53) 63),(R Z7018 u46 46),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4606,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5282,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2255,Z6470,Z2255,Z2255⟩,⟨(R u57 Z3002 57),(R (R Z7142 u47 47) u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z651,(R Z4792 u78 78),Z651,Z651⟩,⟨Z1498,Z5568,Z1498,Z1498⟩,⟨Z2485,Z6713,Z2485,Z2485⟩,⟨Z3489,Z7428,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4035 u78 78),(R (R Z7656 u46 46) u95 95),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z4971,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z5970,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2716,Z6886,Z2716,Z2716⟩⟩,⟨⟨Z258,(R Z4274 u106 106),Z258,Z258⟩,⟨Z1129,Z5159,Z1129,Z1129⟩,⟨(R u103 Z2060 103),(R Z6282 u47 47),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u128 Z2899 128),Z7063,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4673,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1319,Z5335,Z1319,Z1319⟩,⟨(R Z2292 u106 106),(R Z6537 u30 30),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3084 128),(R Z7298 u95 95),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z735,(R Z4842 u78 78),Z735,Z735⟩,⟨(R u96 Z1649 96),Z5675,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6739 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3581,(R Z7451 u30 30),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4090,(R Z7724 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5016 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1950 u46 46) u166 166),Z6030,(R (R Z1950 u46 46) u166 166),(R (R Z1950 u46 46) u166 166)⟩,⟨(R u117 Z2742 117),(R Z6929 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4387,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1180 u95 95),Z5187,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2126 121),(R Z6336 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),Z7083,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4742 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z5397,(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨Z2342,(R Z6578 u95 95),Z2342,Z2342⟩,⟨(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R Z7344 u95 95),(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4873 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1729,(R Z5764 u106 106),Z1729,Z1729⟩,⟨Z2605,(R Z6775 u46 46),Z2605,Z2605⟩,⟨Z3644,(R Z7480 u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4142,(R (R Z7779 u47 47) u95 95),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z5038,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,(R Z6092 u47 47),Z1975,Z1975⟩,⟨(R u53 Z2759 53),(R Z6967 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4494,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1213 96),(R Z5248 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2220,Z6394,Z2220,Z2220⟩,⟨(R u57 Z2948 57),(R Z7115 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z609,(R Z4765 u78 78),Z609,Z609⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5545 u106 106),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2434,Z6646,Z2434,Z2434⟩,⟨Z3359,(R Z7385 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z875,Z4905,Z875,Z875⟩,⟨(R u103 Z1797 103),Z5793,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2665,(R Z6803 u47 47),Z2665,Z2665⟩,⟨Z3799,(R (R Z7528 u30 30) u47 47),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4010 u78 78) u106 106),(R (R Z7602 u47 47) u95 95),(R u1 Z11 1)⟩,⟨(R Z943 u27 27),Z4938,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1854 68),Z5839,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,(R (R Z6853 u47 47) u95 95),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z218 65),Z4223,(R (R Z7849 u46 46) u47 47),(R u65 Z218 65)⟩,⟨Z1116,Z5110,Z1116,Z1116⟩,⟨(R u103 Z2029 103),Z6162,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7027 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4623,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5292,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2261,Z6486,Z2261,Z2261⟩,⟨(R u121 Z3027 121),(R Z7155 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z663,(R Z4796 u78 78),Z663,Z663⟩,⟨(R u96 Z1537 96),Z5574,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 Z2490 128),Z6719,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3496,(R Z7434 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4053,(R Z7678 u46 46),(R (R u65 Z34 65) u67 67)⟩,⟨(R u4 Z986 4),Z4975,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5986,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2725 53),(R Z6892 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4283,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1137,Z5165,Z1137,Z1137⟩,⟨(R u103 Z2065 103),Z6298,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2904,Z7068,Z2904,Z2904⟩⟩,⟨⟨(R u91 (R u75 Z525 75) 91),Z4682,(R u91 (R u75 Z525 75) 91),(R u91 (R u75 Z525 75) 91)⟩,⟨Z1327,(R Z5373 u106 106),Z1327,Z1327⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z6546 u30 30),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3092,(R Z7303 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u75 Z742 75),(R Z4846 u78 78),(R u75 Z742 75),(R u75 Z742 75)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5684,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6744 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3586,(R (R Z7458 u47 47) u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4098,(R (R (R Z7737 u30 30) u46 46) u95 95),(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),Z5022,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1961,Z6050,Z1961,Z1961⟩,⟨(R u117 Z2747 117),Z6935,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u103 Z327 103),Z4398,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1189,Z5200,Z1189,Z1189⟩,⟨Z2151,Z6350,Z2151,Z2151⟩,⟨(R u121 Z2936 121),Z7087,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u75 (R u68 Z581 68) 75),(R Z4747 u78 78),(R u75 (R u68 Z581 68) 75),(R u75 (R u68 Z581 68) 75)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5408,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2347,(R (R Z6592 u47 47) u95 95),Z2347,Z2347⟩,⟨(R u128 (R u96 Z3308 96) 128),(R (R Z7353 u30 30) u95 95),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u96 Z794 96),(R Z4880 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1744,(R Z5770 u106 106),Z1744,Z1744⟩,⟨Z2610,Z6781,Z2610,Z2610⟩,⟨Z3692,(R Z7491 u30 30),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4166,(R (R Z7788 u47 47) u95 95),(R u68 Z172 68)⟩,⟨Z1082,Z5044,Z1082,Z1082⟩,⟨(R u103 Z2008 103),Z6114,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2763 53),Z6976,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4563 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),Z5254,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u75 Z2228 75),Z6422,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7124 u46 46),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z637,(R Z4775 u78 78),Z637,Z637⟩,⟨(R u96 Z1439 96),Z5551,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u103 Z2442 103),(R Z6660 u46 46),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3382,(R Z7395 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z888,Z4913,Z888,Z888⟩,⟨(R u103 Z1808 103),Z5799,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2670,(R Z6820 u95 95),Z2670,Z2670⟩,⟨Z3866,(R Z7543 u47 47),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4022 u78 78),(R Z7634 u95 95),(R u1 Z15 1)⟩,⟨(R u91 Z954 91),Z4945,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1862 68),Z5847,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2703,(R Z6866 u47 47),Z2703,Z2703⟩⟩,⟨⟨Z242,Z4231,Z242,Z242⟩,⟨Z1121,Z5129,Z1121,Z1121⟩,⟨Z2047,Z6250,Z2047,Z2047⟩,⟨Z2878,Z7054,Z2878,Z2878⟩⟩,⟨⟨Z452,Z4631,Z452,Z452⟩,⟨Z1290,Z5298,Z1290,Z1290⟩,⟨Z2268,Z6502,Z2268,Z2268⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7164 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4818 u78 78),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1569 63),(R Z5663 u106 106),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u128 Z2494 128),(R Z6727 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3505,(R Z7440 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4059,(R (R Z7693 u30 30) u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4995,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z6002,Z1924,Z1924⟩,⟨(R u53 Z2732 53),Z6917,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z4293,Z281,Z281⟩,⟨Z1161,Z5172,Z1161,Z1161⟩,⟨Z2082,(R Z6310 u30 30),Z2082,Z2082⟩,⟨(R u57 Z2917 57),(R Z7072 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 (R u75 Z538 75) 91),Z4695,(R u91 (R u75 Z538 75) 91),(R u91 (R u75 Z538 75) 91)⟩,⟨Z1331,Z5382,Z1331,Z1331⟩,⟨(R (R (R Z2321 u47 47) u61 61) u173 173),(R (R Z6554 u30 30) u46 46),(R (R (R Z2321 u47 47) u61 61) u173 173),(R (R (R Z2321 u47 47) u61 61) u173 173)⟩,⟨(R u128 Z3097 128),(R Z7317 u47 47),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z755 u95 95),(R (R Z4862 u78 78) u106 106),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u65 Z1692 65),(R Z5753 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u178 178),Z6766,(R Z2581 u178 178),(R Z2581 u178 178)⟩,⟨Z3613,(R Z7464 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4105,(R (R Z7755 u30 30) u46 46),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),Z5026,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,(R Z6062 u30 30),Z1966,Z1966⟩,⟨(R u117 Z2751 117),(R Z6942 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4410,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R Z5225 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2161 u46 46) u170 170),(R Z6362 u30 30),(R (R Z2161 u46 46) u170 170),(R (R Z2161 u46 46) u170 170)⟩,⟨(R u121 Z2940 121),(R Z7098 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4754 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5523,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z6614 u46 46),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3317,(R (R Z7359 u30 30) u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),(R Z4886 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),(R Z5776 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2634 u179 179),Z6786,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z3726,(R Z7508 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4178,Z7806,(R u1 Z176 1)⟩,⟨(R Z1099 u150 150),Z5064,(R Z1099 u150 150),(R Z1099 u150 150)⟩,⟨(R u103 Z2013 103),Z6126,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2785 117),(R Z6989 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4574 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1228 96),(R Z5271 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u75 Z2234 75),(R Z6438 u47 47),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u57 Z2956 57),(R Z7129 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z641,(R Z4779 u78 78),Z641,Z641⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5555,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2472,(R Z6674 u46 46),Z2472,Z2472⟩,⟨Z3417,(R Z7401 u30 30),Z3417,Z3417⟩⟩,⟨⟨Z905,Z4917,Z905,Z905⟩,⟨(R u4 Z1825 4),Z5807,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,(R Z6829 u30 30),Z2677,Z2677⟩,⟨(R Z3974 u78 78),(R (R Z7561 u46 46) u47 47),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u78 78),Z7641,(R u65 Z21 65)⟩,⟨(R Z966 u67 67),Z4949,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u53 Z1877 53),Z5954,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2707,(R Z6875 u47 47),Z2707,Z2707⟩⟩,⟨⟨Z249,Z4242,Z249,Z249⟩,⟨Z1125,(R Z5151 u106 106),Z1125,Z1125⟩,⟨(R Z2055 u39 39),Z6270,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u128 Z2890 128),(R Z7058 u30 30),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z462,Z4654,Z462,Z462⟩,⟨(R (R Z1311 u30 30) u154 154),Z5304,(R (R Z1311 u30 30) u154 154),(R (R Z1311 u30 30) u154 154)⟩,⟨Z2278,(R Z6518 u46 46),Z2278,Z2278⟩,⟨(R (R Z3073 u64 64) u188 188),Z7294,(R (R Z3073 u64 64) u188 188),(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨Z713,(R Z4822 u78 78),Z713,Z713⟩,⟨(R u96 Z1644 96),(R Z5668 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2499 128),Z6735,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3547,(R Z7447 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4082 u106 106),(R Z7709 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5012 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1945 u46 46) u166 166),(R Z6014 u46 46),(R (R Z1945 u46 46) u166 166),(R (R Z1945 u46 46) u166 166)⟩,⟨(R u117 Z2738 117),(R Z6922 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z306 u39 39),Z4374,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R Z1176 u95 95),Z5178,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 Z2095 57),Z6326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z7077,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4734 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1338,Z5387,Z1338,Z1338⟩,⟨Z2328,(R (R Z6560 u30 30) u47 47),Z2328,Z2328⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7334 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z771,(R Z4869 u78 78),Z771,Z771⟩,⟨Z1706,(R Z5757 u106 106),Z1706,Z1706⟩,⟨Z2600,(R Z6770 u95 95),Z2600,Z2600⟩,⟨Z3637,Z7474,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4111,(R (R (R Z7763 u30 30) u46 46) u47 47),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z5032,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,Z6082,Z1971,Z1971⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6961 u30 30),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z346 4),Z4478,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1208 u32 32),Z5229,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R (R Z2212 u11 11) u47 47) u171 171),Z6378,(R (R (R Z2212 u11 11) u47 47) u171 171),(R (R (R Z2212 u11 11) u47 47) u171 171)⟩,⟨(R u121 Z2944 121),(R Z7109 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z602,(R Z4761 u78 78),Z602,Z602⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5529,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2428,Z6634,Z2428,Z2428⟩,⟨Z3352,(R (R Z7366 u46 46) u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z854 65),(R Z4894 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u39 39),Z5789,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2647,(R Z6790 u47 47),Z2647,Z2647⟩,⟨Z3756,(R Z7519 u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4199,(R Z7823 u46 46),(R u1 Z186 1)⟩,⟨Z1103,Z5076,Z1103,Z1103⟩,⟨(R u103 Z2021 103),(R Z6134 u95 95),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2807 53),(R Z7004 u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z387,Z4594,Z387,Z387⟩,⟨(R u57 Z1244 57),Z5278,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2243,(R Z6453 u30 30),Z2243,Z2243⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7134 u30 30) u47 47),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4787 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1481,Z5562,Z1481,Z1481⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z6692 u46 46) u47 47),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3470,(R Z7420 u47 47),Z3470,Z3470⟩⟩,⟨⟨Z914,(R Z4927 u106 106),Z914,Z914⟩,⟨(R u4 Z1833 4),Z5819,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2681,(R (R Z6839 u30 30) u95 95),Z2681,Z2681⟩,⟨(R Z3982 u78 78),(R Z7568 u30 30),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3994 u78 78),(R (R Z7588 u30 30) u95 95),(R u1 Z8 1)⟩,⟨Z940,Z4932,Z940,Z940⟩,⟨(R u68 Z1848 68),Z5829,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,(R Z6846 u30 30),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z212 65),Z4219,Z7835,(R u65 Z212 65)⟩,⟨Z1113,Z5085,Z1113,Z1113⟩,⟨(R u103 Z2026 103),(R Z6154 u46 46),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2833 117),(R Z7019 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4610,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5285,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2256,Z6474,Z2256,Z2256⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z7143 u95 95),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z653,(R Z4793 u78 78),Z653,Z653⟩,⟨(R Z1499 u95 95),Z5569,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u128 Z2486 128),Z6716,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3491,(R Z7430 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4039 u78 78),(R (R Z7657 u47 47) u95 95),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),Z4972,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),Z5974,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2717,Z6887,Z2717,Z2717⟩⟩,⟨⟨Z264,Z4278,Z264,Z264⟩,⟨Z1131,Z5160,Z1131,Z1131⟩,⟨(R u103 Z2061 103),(R Z6284 u47 47),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u128 Z2900 128),(R Z7064 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4674,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1320,Z5336,Z1320,Z1320⟩,⟨Z2293,(R Z6538 u30 30),Z2293,Z2293⟩,⟨Z3086,Z7300,Z3086,Z3086⟩⟩,⟨⟨(R u75 Z736 75),(R Z4843 u78 78),(R u75 Z736 75),(R u75 Z736 75)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5676,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6740,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3582,(R Z7455 u95 95),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4091,(R (R Z7727 u46 46) u47 47),(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R Z5017 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1952,Z6038,Z1952,Z1952⟩,⟨(R u117 Z2743 117),Z6932,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z321,Z4391,Z321,Z321⟩,⟨(R Z1181 u95 95),Z5194,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2128 121),(R Z6338 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),Z7084,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u75 (R u68 Z574 68) 75),(R Z4744 u78 78),(R u75 (R u68 Z574 68) 75),(R u75 (R u68 Z574 68) 75)⟩,⟨(R u91 (R u75 Z1377 75) 91),Z5398,(R u91 (R u75 Z1377 75) 91),(R u91 (R u75 Z1377 75) 91)⟩,⟨Z2344,(R Z6582 u95 95),Z2344,Z2344⟩,⟨(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),Z7348,(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4876 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1734,(R Z5765 u106 106),Z1734,Z1734⟩,⟨Z2607,(R Z6776 u47 47),Z2607,Z2607⟩,⟨Z3649,(R (R Z7483 u46 46) u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4150 u106 106),(R (R Z7783 u46 46) u95 95),(R u68 Z169 68)⟩,⟨Z1070,Z5039,Z1070,Z1070⟩,⟨Z1976,Z6094,Z1976,Z1976⟩,⟨(R u53 Z2760 53),(R Z6968 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4498,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1216 96),Z5249,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u75 Z2222 75),Z6402,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u57 Z2949 57),(R Z7118 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z615,(R Z4768 u78 78),Z615,Z615⟩,⟨(R u91 Z1429 91),(R Z5546 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u103 Z2436 103),Z6653,(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨Z3372,(R Z7388 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z882,Z4907,Z882,Z882⟩,⟨(R u103 Z1802 103),Z5796,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2666,(R Z6809 u95 95),Z2666,Z2666⟩,⟨Z3800,(R (R Z7535 u46 46) u95 95),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4014 u78 78),(R Z7615 u47 47),(R u1 Z12 1)⟩,⟨(R u91 Z945 91),Z4940,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1857 68),Z5840,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,(R Z6854 u95 95),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z219 65),Z4226,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1118,Z5111,Z1118,Z1118⟩,⟨Z2030,Z6234,Z2030,Z2030⟩,⟨(R u117 Z2845 117),(R Z7028 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4626,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5293,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2264,(R Z6493 u30 30),Z2264,Z2264⟩,⟨(R u121 Z3028 121),(R Z7159 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4814 u78 78),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5577,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2491,(R Z6721 u30 30),Z2491,Z2491⟩,⟨Z3498,(R Z7435 u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z4054,(R Z7679 u47 47),Z35⟩,⟨(R u4 Z987 4),Z4976,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5989 u30 30),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2726 53),Z6893,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z277,Z4286,Z277,Z277⟩,⟨Z1146,Z5166,Z1146,Z1146⟩,⟨(R u103 Z2066 103),Z6302,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u128 Z2905 128),Z7069,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u91 (R u75 Z529 75) 91),Z4683,(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,⟨Z1328,(R Z5375 u106 106),Z1328,Z1328⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R Z6549 u30 30),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3094,(R Z7304 u47 47),Z3094,Z3094⟩⟩,⟨⟨(R u75 Z744 75),(R (R Z4859 u78 78) u106 106),(R u75 Z744 75),(R u75 Z744 75)⟩,⟨(R u1 Z1663 1),Z5690,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6745 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3587,(R Z7459 u95 95),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4101,(R (R (R Z7738 u30 30) u47 47) u95 95),(R u4 Z149 4)⟩,⟨(R u53 Z1032 53),Z5023,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1963,Z6054,Z1963,Z1963⟩,⟨(R u117 Z2748 117),(R Z6936 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z328 u67 67),Z4402,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1192,Z5201,Z1192,Z1192⟩,⟨(R (R Z2157 u46 46) u170 170),Z6354,(R (R Z2157 u46 46) u170 170),(R (R Z2157 u46 46) u170 170)⟩,⟨(R u121 Z2937 121),Z7090,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4748 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,Z5409,Z1394,Z1394⟩,⟨Z2376,Z6602,Z2376,Z2376⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7356 u30 30),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R Z806 u78 78),(R Z4883 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1750,(R Z5771 u106 106),Z1750,Z1750⟩,⟨Z2611,Z6782,Z2611,Z2611⟩,⟨Z3694,Z7501,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4169,(R (R (R Z7791 u46 46) u47 47) u95 95),(R u68 Z173 68)⟩,⟨Z1088,Z5047,Z1088,Z1088⟩,⟨(R u103 Z2010 103),Z6118,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2780 117),(R Z6978 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4566 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1223 96),(R Z5268 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u75 Z2230 75),Z6426,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7125 u47 47),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z638,(R Z4776 u78 78),Z638,Z638⟩,⟨Z1447,Z5552,Z1447,Z1447⟩,⟨(R u103 Z2445 103),(R Z6662 u47 47),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3385,Z7398,Z3385,Z3385⟩⟩,⟨⟨Z897,Z4914,Z897,Z897⟩,⟨(R Z1815 u67 67),Z5802,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2671,Z6823,Z2671,Z2671⟩,⟨Z3868,(R Z7549 u47 47),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4023 u78 78),Z7637,(R u1 Z17 1)⟩,⟨Z956,Z4946,Z956,Z956⟩,⟨(R u68 Z1863 68),Z5854,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2704,(R Z6870 u46 46),Z2704,Z2704⟩⟩,⟨⟨Z243,Z4233,Z243,Z243⟩,⟨Z1122,Z5131,Z1122,Z1122⟩,⟨Z2050,(R Z6253 u30 30),Z2050,Z2050⟩,⟨(R (R Z2880 u64 64) u184 184),Z7055,(R (R Z2880 u64 64) u184 184),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨Z456,Z4634,Z456,Z456⟩,⟨Z1291,Z5299,Z1291,Z1291⟩,⟨Z2273,Z6506,Z2273,Z2273⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7167 u46 46) u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z705,(R Z4819 u78 78),Z705,Z705⟩,⟨(R u63 Z1573 63),(R Z5665 u106 106),(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2495,(R Z6728 u47 47),Z2495,Z2495⟩,⟨Z3506,(R Z7441 u47 47),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4066,(R (R Z7694 u30 30) u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4997,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,Z6006,Z1928,Z1928⟩,⟨(R u53 Z2735 53),Z6919,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z302,Z4294,Z302,Z302⟩,⟨Z1162,Z5173,Z1162,Z1162⟩,⟨Z2083,(R Z6312 u30 30),Z2083,Z2083⟩,⟨(R u57 Z2920 57),(R Z7073 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4698,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨Z1335,Z5383,Z1335,Z1335⟩,⟨Z2322,(R (R Z6556 u30 30) u46 46),Z2322,Z2322⟩,⟨Z3098,(R Z7323 u95 95),Z3098,Z3098⟩⟩,⟨⟨Z758,(R (R Z4863 u78 78) u106 106),Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5754 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u178 178),Z6767,(R Z2582 u178 178),(R Z2582 u178 178)⟩,⟨Z3632,(R Z7465 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4106,(R (R Z7756 u30 30) u47 47),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),Z5029,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1967,Z6070,Z1967,Z1967⟩,⟨(R u117 Z2752 117),(R Z6943 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4411,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1204 u32 32),Z5226,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R Z2162 u46 46) u170 170),(R Z6366 u95 95),(R (R Z2162 u46 46) u170 170),(R (R Z2162 u46 46) u170 170)⟩,⟨(R u121 Z2941 121),(R Z7104 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4758 u78 78) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1418 u27 27),Z5524,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z6618 u47 47),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3319,(R Z7360 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),(R Z4889 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u106 106),(R Z5779 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2635 u179 179),Z6787,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z3727,(R Z7509 u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4190,(R Z7808 u46 46),(R u1 Z180 1)⟩,⟨(R (R Z1100 u30 30) u150 150),Z5065,(R (R Z1100 u30 30) u150 150),(R (R Z1100 u30 30) u150 150)⟩,⟨(R u103 Z2014 103),(R Z6129 u30 30),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2786 117),(R (R Z6992 u30 30) u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4578 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1231,(R Z5273 u106 106),Z1231,Z1231⟩,⟨(R u75 Z2235 75),(R Z6440 u47 47),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u121 Z2974 121),(R Z7131 u30 30),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z644,(R Z4780 u78 78),Z644,Z644⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5556,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R Z6678 u47 47),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3418,(R Z7407 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z908,Z4918,Z908,Z908⟩,⟨(R u4 Z1827 4),Z5808,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,Z6832,Z2678,Z2678⟩,⟨(R Z3978 u78 78),(R Z7562 u46 46),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4031 u78 78),(R (R Z7643 u30 30) u95 95),(R u65 Z22 65)⟩,⟨Z970,Z4967,Z970,Z970⟩,⟨(R u53 Z1879 53),Z5957,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2713,(R (R Z6878 u46 46) u47 47),Z2713,Z2713⟩⟩,⟨⟨Z250,Z4243,Z250,Z250⟩,⟨Z1126,(R Z5154 u106 106),Z1126,Z1126⟩,⟨(R u103 Z2057 103),Z6274,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u128 Z2893 128),(R Z7059 u95 95),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z466,Z4655,Z466,Z466⟩,⟨(R (R Z1313 u30 30) u154 154),Z5307,(R (R Z1313 u30 30) u154 154),(R (R Z1313 u30 30) u154 154)⟩,⟨(R Z2289 u106 106),(R Z6522 u47 47),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3074 u64 64) u188 188),Z7295,(R (R Z3074 u64 64) u188 188),(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨Z719,(R Z4823 u78 78),Z719,Z719⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5669 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u128 Z2500 128),Z6736,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3548,(R Z7448 u30 30),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4083 u106 106),(R Z7715 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5013 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1946 u46 46) u166 166),(R Z6016 u46 46),(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u117 Z2739 117),(R Z6923 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u103 Z311 103),(R Z4382 u106 106),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨(R Z1177 u95 95),Z5179,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2121 121),Z6329,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u57 Z2929 57) u61 61) u185 185),(R Z7078 u46 46),(R (R (R u57 Z2929 57) u61 61) u185 185),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4735 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1339,Z5390,Z1339,Z1339⟩,⟨Z2330,(R Z6561 u30 30),Z2330,Z2330⟩,⟨(R u63 Z3229 63),(R Z7339 u46 46),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z773,(R Z4870 u78 78),Z773,Z773⟩,⟨Z1712,(R Z5758 u106 106),Z1712,Z1712⟩,⟨Z2601,Z6772,Z2601,Z2601⟩,⟨Z3639,(R Z7475 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4122,(R (R Z7764 u30 30) u46 46),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),Z5033,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,(R Z6086 u46 46),Z1972,Z1972⟩,⟨(R u53 Z2756 53),Z6964,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4479,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1210 96),Z5230,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R (R Z2214 u11 11) u47 47) u171 171),Z6382,(R (R (R Z2214 u11 11) u47 47) u171 171),(R (R (R Z2214 u11 11) u47 47) u171 171)⟩,⟨(R u121 Z2945 121),Z7110,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z603,(R Z4762 u78 78),Z603,Z603⟩,⟨(R u91 Z1424 91),(R Z5542 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u103 Z2429 103),(R Z6638 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3353,(R (R Z7367 u47 47) u95 95),Z3353,Z3353⟩⟩,⟨⟨Z859,(R Z4895 u78 78),Z859,Z859⟩,⟨(R Z1788 u39 39),Z5790,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2649,Z6791,Z2649,Z2649⟩,⟨Z3793,Z7520,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4206,(R Z7824 u47 47),(R u65 Z202 65)⟩,⟨Z1105,Z5079,Z1105,Z1105⟩,⟨(R u103 Z2022 103),Z6138,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 (R u53 Z2808 53) 63),(R (R Z7005 u46 46) u95 95),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4598,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z5279,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2245,(R Z6454 u30 30),Z2245,Z2245⟩,⟨Z2999,(R Z7135 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4789 u78 78) u106 106),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1495 u95 95),Z5563,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2481,(R Z6694 u46 46),Z2481,Z2481⟩,⟨Z3471,Z7423,Z3471,Z3471⟩⟩,⟨⟨Z915,Z4928,Z915,Z915⟩,⟨(R u4 Z1834 4),Z5820,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2689,(R Z6842 u30 30),Z2689,Z2689⟩,⟨(R Z3983 u78 78),(R Z7574 u46 46),(R Z3983 u78 78),(R Z3983 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4002 u78 78),(R (R Z7594 u30 30) u47 47),(R u1 Z9 1)⟩,⟨(R Z941 u27 27),Z4933,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),Z5832,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2694,(R Z6850 u95 95),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z213 65),Z4221,(R (R Z7837 u46 46) u47 47),(R u65 Z213 65)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨(R u103 Z2027 103),(R Z6156 u46 46),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7023 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4621,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5288,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2258,(R Z6478 u46 46),Z2258,Z2258⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z7148 u46 46),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨Z654,(R Z4794 u78 78),Z654,Z654⟩,⟨(R u96 Z1527 96),Z5572,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2487,Z6717,Z2487,Z2487⟩,⟨Z3493,(R Z7431 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4050,(R Z7670 u47 47),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),Z4973,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z5978,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2718,Z6888,Z2718,Z2718⟩⟩,⟨⟨Z270,Z4281,Z270,Z270⟩,⟨Z1134,Z5161,Z1134,Z1134⟩,⟨(R u103 Z2062 103),Z6286,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u128 Z2902 128),(R Z7065 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4678,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1325,Z5337,Z1325,Z1325⟩,⟨(R Z2294 u106 106),(R Z6541 u30 30),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u128 Z3089 128),Z7301,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u75 Z738 75),(R Z4844 u78 78),(R u75 Z738 75),(R u75 Z738 75)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5677,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6742,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3583,(R Z7456 u95 95),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4094,(R Z7728 u46 46),(R u4 Z145 4)⟩,⟨Z1018,(R Z5018 u106 106),Z1018,Z1018⟩,⟨Z1954,Z6042,Z1954,Z1954⟩,⟨(R u117 Z2744 117),Z6933,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u103 Z322 103),Z4394,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1182,(R Z5198 u106 106),Z1182,Z1182⟩,⟨(R Z2131 u106 106),(R Z6340 u47 47),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2934 121),(R Z7085 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u75 (R u68 Z577 68) 75),(R Z4745 u78 78),(R u75 (R u68 Z577 68) 75),(R u75 (R u68 Z577 68) 75)⟩,⟨(R u91 (R u75 Z1381 75) 91),Z5399,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨Z2345,(R (R Z6586 u46 46) u95 95),Z2345,Z2345⟩,⟨(R (R u63 (R (R Z3237 u47 47) u61 61) 63) u191 191),(R Z7349 u46 46),(R (R u63 (R (R Z3237 u47 47) u61 61) 63) u191 191),(R (R u63 (R (R Z3237 u47 47) u61 61) 63) u191 191)⟩⟩,⟨⟨(R u96 Z790 96),(R Z4878 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1735,(R Z5768 u106 106),Z1735,Z1735⟩,⟨Z2608,Z6777,Z2608,Z2608⟩,⟨Z3651,(R Z7484 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4154,(R (R Z7784 u47 47) u95 95),(R u68 Z170 68)⟩,⟨Z1076,Z5042,Z1076,Z1076⟩,⟨(R u103 Z2005 103),Z6106,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6972 u30 30),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z365 68),Z4502,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1217 96),Z5250,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u75 Z2224 75),(R Z6409 u30 30),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u57 Z2950 57),Z7122,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z619,(R Z4770 u78 78),Z619,Z619⟩,⟨(R u96 Z1433 96),(R Z5547 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u103 Z2438 103),Z6654,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3373,(R Z7389 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z885,(R Z4911 u106 106),Z885,Z885⟩,⟨(R u103 Z1803 103),Z5797,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2667,(R Z6815 u47 47),Z2667,Z2667⟩,⟨Z3823,(R (R Z7536 u47 47) u95 95),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4015 u78 78),(R Z7620 u47 47),(R u1 Z13 1)⟩,⟨(R u91 Z948 91),Z4943,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1859 68),Z5843,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2700,(R Z6859 u46 46),Z2700,Z2700⟩⟩,⟨⟨Z225,Z4227,Z225,Z225⟩,⟨Z1119,Z5112,Z1119,Z1119⟩,⟨Z2044,Z6238,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7031 u46 46) u47 47),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4629,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5294,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2266,(R Z6494 u30 30),Z2266,Z2266⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7160 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4816 u78 78) u106 106),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1567,Z5578,Z1567,Z1567⟩,⟨(R u128 Z2492 128),(R Z6722 u95 95),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3500,Z7438,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4055,(R (R Z7682 u46 46) u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z4992 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),(R Z5990 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2728 53),(R Z6897 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4287,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1151 u151 151),Z5168,(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z2068,Z6306,Z2068,Z2068⟩,⟨Z2908,Z7070,Z2908,Z2908⟩⟩,⟨⟨(R u91 (R u75 Z531 75) 91),Z4693,(R u91 (R u75 Z531 75) 91),(R u91 (R u75 Z531 75) 91)⟩,⟨Z1329,(R Z5376 u106 106),Z1329,Z1329⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R Z6550 u30 30),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u128 Z3095 128),Z7305,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z746,(R (R Z4860 u78 78) u106 106),Z746,Z746⟩,⟨(R u1 Z1666 1),Z5698,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6746,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3606,Z7462,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4102,(R Z7743 u30 30),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),Z5024,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1964,Z6058,Z1964,Z1964⟩,⟨(R u117 Z2749 117),Z6940,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z334,Z4406,Z334,Z334⟩,⟨Z1195,Z5204,Z1195,Z1195⟩,⟨(R (R Z2158 u46 46) u170 170),Z6358,(R (R Z2158 u46 46) u170 170),(R (R Z2158 u46 46) u170 170)⟩,⟨(R u121 Z2938 121),(R Z7091 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4751 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1409,Z5412,Z1409,Z1409⟩,⟨(R (R Z2395 u106 106) u126 126),Z6606,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7357 u30 30),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4884 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),(R Z5774 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,(R Z6783 u30 30),Z2613,Z2613⟩,⟨Z3696,(R Z7503 u95 95),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),Z4170,(R (R Z7794 u47 47) u95 95),(R u68 (R Z174 u67 67) 68)⟩,⟨(R (R Z1097 u30 30) u150 150),Z5048,(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨(R u103 Z2011 103),Z6121,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2782 117),(R Z6979 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4569 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1224,(R Z5269 u106 106),Z1224,Z1224⟩,⟨Z2232,Z6430,Z2232,Z2232⟩,⟨(R u57 Z2954 57),Z7126,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z639,(R Z4777 u78 78),Z639,Z639⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5553,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2450 u127 127),Z6666,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3388,Z7399,Z3388,Z3388⟩⟩,⟨⟨Z899,Z4915,Z899,Z899⟩,⟨Z1818,Z5803,Z1818,Z1818⟩,⟨Z2672,(R Z6825 u46 46),Z2672,Z2672⟩,⟨Z3907,(R Z7554 u47 47),Z3907,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4026 u78 78),(R Z7639 u46 46),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),Z4947,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1864 68),Z5863,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2705,(R Z6871 u47 47),Z2705,Z2705⟩⟩,⟨⟨Z244,Z4234,Z244,Z244⟩,⟨Z1123,(R Z5148 u106 106),Z1123,Z1123⟩,⟨(R Z2052 u39 39),(R Z6254 u30 30),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R Z2881 u64 64) u184 184),Z7056,(R (R Z2881 u64 64) u184 184),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨Z459,Z4650,Z459,Z459⟩,⟨Z1302,Z5300,Z1302,Z1302⟩,⟨Z2274,Z6510,Z2274,Z2274⟩,⟨Z3052,(R Z7168 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z707,(R Z4820 u78 78),Z707,Z707⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5666 u106 106),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u128 Z2496 128),Z6733,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3545,Z7442,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4067,(R (R Z7701 u46 46) u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z4998,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,⟨(R (R (R u53 Z2736 53) u61 61) u181 181),Z6920,(R (R (R u53 Z2736 53) u61 61) u181 181),(R (R (R u53 Z2736 53) u61 61) u181 181)⟩⟩,⟨⟨(R Z303 u39 39),Z4298,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1167,Z5174,Z1167,Z1167⟩,⟨(R u57 Z2086 57),(R Z6314 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),Z7075,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,Z4710,Z546,Z546⟩,⟨Z1336,Z5385,Z1336,Z1336⟩,⟨Z2323,(R (R Z6557 u30 30) u47 47),Z2323,Z2323⟩,⟨Z3102,(R Z7329 u47 47),Z3102,Z3102⟩⟩,⟨⟨Z762,(R (R Z4864 u78 78) u106 106),Z762,Z762⟩,⟨(R u65 Z1700 65),(R Z5755 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u178 178),Z6768,(R Z2585 u178 178),(R Z2585 u178 178)⟩,⟨Z3633,(R Z7470 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4107,(R (R Z7759 u30 30) u46 46),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),Z5030,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,Z6074,Z1968,Z1968⟩,⟨Z2753,Z6944,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),(R Z4474 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1205,Z5227,Z1205,Z1205⟩,⟨Z2189,Z6370,Z2189,Z2189⟩,⟨(R u121 Z2942 121),Z7107,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4759 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5527,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6622,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3325,(R Z7364 u95 95),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z849 65),(R Z4890 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),(R Z5780 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2639 u179 179),Z6788,(R Z2639 u179 179),(R Z2639 u179 179)⟩,⟨Z3729,Z7510,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4197,Z7810,(R u1 Z181 1)⟩,⟨(R (R Z1101 u30 30) u150 150),Z5067,(R (R Z1101 u30 30) u150 150),(R (R Z1101 u30 30) u150 150)⟩,⟨(R u103 Z2016 103),(R Z6130 u30 30),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2789 117),(R (R Z6997 u30 30) u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4579 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R Z5274 u106 106),Z1235,Z1235⟩,⟨Z2236,Z6442,Z2236,Z2236⟩,⟨(R u121 Z2976 121),(R Z7132 u30 30),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z645,(R Z4781 u78 78),Z645,Z645⟩,⟨Z1478,Z5559,Z1478,Z1478⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z6682,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3441,(R Z7408 u47 47),Z3441,Z3441⟩⟩,⟨⟨Z911,Z4921,Z911,Z911⟩,⟨(R u4 Z1828 4),Z5811,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,(R Z6835 u46 46),Z2679,Z2679⟩,⟨(R Z3979 u78 78),(R Z7564 u47 47),(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4033 u78 78),(R (R Z7648 u30 30) u46 46),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z4969 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),Z5958,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2714,(R Z6879 u46 46),Z2714,Z2714⟩⟩,⟨⟨Z251,Z4258,Z251,Z251⟩,⟨Z1127,Z5157,Z1127,Z1127⟩,⟨(R u103 Z2058 103),(R Z6278 u46 46),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u128 Z2894 128),Z7061,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z469,Z4659,Z469,Z469⟩,⟨(R (R Z1314 u30 30) u154 154),Z5331,(R (R Z1314 u30 30) u154 154),(R (R Z1314 u30 30) u154 154)⟩,⟨(R Z2290 u106 106),Z6526,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3075 u64 64) u188 188),Z7296,(R (R Z3075 u64 64) u188 188),(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z727 u11 11) u47 47) u143 143),(R (R Z4839 u78 78) u106 106),(R (R (R Z727 u11 11) u47 47) u143 143),(R (R (R Z727 u11 11) u47 47) u143 143)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5672,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2502,Z6737,Z2502,Z2502⟩,⟨Z3550,(R (R Z7449 u30 30) u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4086,(R Z7720 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5014 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1948 u46 46) u166 166),(R Z6018 u47 47),(R (R Z1948 u46 46) u166 166),(R (R Z1948 u46 46) u166 166)⟩,⟨(R u117 Z2740 117),Z6927,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z315,Z4385,Z315,Z315⟩,⟨Z1178,Z5180,Z1178,Z1178⟩,⟨(R u121 Z2123 121),Z6330,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R Z7079 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4737 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1340,Z5393,Z1340,Z1340⟩,⟨Z2334,(R Z6562 u30 30),Z2334,Z2334⟩,⟨(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191),(R Z7340 u47 47),(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4871 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1720,(R Z5761 u106 106),Z1720,Z1720⟩,⟨Z2602,Z6773,Z2602,Z2602⟩,⟨Z3641,(R Z7476 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4126,(R (R Z7766 u30 30) u47 47),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),Z5036,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,(R Z6088 u46 46),Z1973,Z1973⟩,⟨(R u53 Z2757 53),Z6965,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4486,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1211,Z5231,Z1211,Z1211⟩,⟨(R (R (R Z2215 u11 11) u47 47) u171 171),(R Z6386 u46 46),(R (R (R Z2215 u11 11) u47 47) u171 171),(R (R (R Z2215 u11 11) u47 47) u171 171)⟩,⟨Z2946,Z7112,Z2946,Z2946⟩⟩,⟨⟨Z606,(R Z4763 u78 78),Z606,Z606⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5543 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2431,(R Z6642 u47 47),Z2431,Z2431⟩,⟨Z3355,(R Z7380 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z864,(R Z4898 u78 78),Z864,Z864⟩,⟨Z1789,Z5791,Z1789,Z1789⟩,⟨Z2660,Z6794,Z2660,Z2660⟩,⟨Z3795,(R (R Z7522 u30 30) u95 95),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4214 u106 106),(R (R Z7827 u46 46) u47 47),(R u65 Z206 65)⟩,⟨Z1107,Z5080,Z1107,Z1107⟩,⟨(R u103 Z2023 103),Z6142,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2810 53),(R (R Z7006 u47 47) u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4601,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5280,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2248,Z6461,Z2248,Z2248⟩,⟨(R u63 (R u57 Z3000 57) 63),(R Z7139 u95 95),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4790 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1496 u95 95),Z5566,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u128 Z2483 128),(R Z6696 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3472,(R Z7424 u30 30),Z3472,Z3472⟩⟩,⟨⟨Z916,Z4929,Z916,Z916⟩,⟨(R u4 Z1836 4),Z5823,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2690,(R Z6843 u30 30),Z2690,Z2690⟩,⟨(R Z3985 u78 78),(R Z7575 u47 47),(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4003 u78 78),(R (R Z7601 u46 46) u95 95),(R u1 Z10 1)⟩,⟨(R Z942 u27 27),Z4934,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1853 68),Z5838,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2697,(R (R Z6852 u46 46) u95 95),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z214 65),Z4222,(R (R Z7843 u46 46) u47 47),(R u65 Z214 65)⟩,⟨Z1115,Z5109,Z1115,Z1115⟩,⟨(R u103 Z2028 103),(R Z6158 u47 47),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2836 117),(R Z7024 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4622,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5289,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2259,(R Z6480 u46 46),Z2259,Z2259⟩,⟨(R u57 Z3013 57),(R Z7154 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,(R Z4795 u78 78),Z657,Z657⟩,⟨(R u96 Z1528 96),Z5573,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u128 Z2488 128),Z6718,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3495,Z7432,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4051,(R Z7675 u47 47),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),Z4974,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5982,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2724 53),(R Z6891 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4282,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1135,Z5162,Z1135,Z1135⟩,⟨(R u103 Z2064 103),Z6294,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u128 Z2903 128),Z7066,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4679,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1326,Z5354,Z1326,Z1326⟩,⟨Z2295,(R Z6545 u30 30),Z2295,Z2295⟩,⟨(R u128 Z3090 128),Z7302,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z740,(R Z4845 u78 78),Z740,Z740⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5683,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6743,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3585,(R (R Z7457 u46 46) u95 95),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4095,(R (R Z7736 u30 30) u95 95),(R u4 Z146 4)⟩,⟨Z1023,Z5021,Z1023,Z1023⟩,⟨Z1959,Z6046,Z1959,Z1959⟩,⟨(R u117 Z2745 117),Z6934,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4395,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1186,Z5199,Z1186,Z1186⟩,⟨Z2138,Z6342,Z2138,Z2138⟩,⟨(R u121 Z2935 121),(R Z7086 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u75 (R u68 Z580 68) 75),(R Z4746 u78 78),(R u75 (R u68 Z580 68) 75),(R u75 (R u68 Z580 68) 75)⟩,⟨(R u91 (R u75 Z1387 75) 91),Z5400,(R u91 (R u75 Z1387 75) 91),(R u91 (R u75 Z1387 75) 91)⟩,⟨Z2346,(R (R Z6588 u46 46) u95 95),Z2346,Z2346⟩,⟨(R u128 Z3307 128),(R Z7350 u47 47),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u96 Z792 96),(R Z4879 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1736,(R Z5769 u106 106),Z1736,Z1736⟩,⟨Z2609,Z6780,Z2609,Z2609⟩,⟨Z3691,(R Z7486 u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4162,(R (R Z7787 u46 46) u95 95),(R u68 Z171 68)⟩,⟨Z1077,Z5043,Z1077,Z1077⟩,⟨(R u103 Z2007 103),Z6110,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6973 u95 95),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4561 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),Z5251,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2226,Z6418,Z2226,Z2226⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7123,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z620,(R (R Z4774 u78 78) u106 106),Z620,Z620⟩,⟨(R u96 Z1438 96),(R Z5548 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2440,(R Z6658 u46 46),Z2440,Z2440⟩,⟨Z3375,(R (R Z7392 u46 46) u47 47),Z3375,Z3375⟩⟩,⟨⟨Z887,Z4912,Z887,Z887⟩,⟨Z1805,Z5798,Z1805,Z1805⟩,⟨Z2668,(R Z6819 u30 30),Z2668,Z2668⟩,⟨Z3854,(R Z7542 u46 46),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4019 u78 78),(R Z7624 u47 47),(R u1 Z14 1)⟩,⟨(R u91 Z952 91),Z4944,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),Z5844,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2701,(R Z6865 u46 46),Z2701,Z2701⟩⟩,⟨⟨Z228,Z4230,Z228,Z228⟩,⟨Z1120,(R Z5128 u106 106),Z1120,Z1120⟩,⟨Z2046,Z6246,Z2046,Z2046⟩,⟨Z2859,Z7053,Z2859,Z2859⟩⟩,⟨⟨Z440,Z4630,Z440,Z440⟩,⟨Z1288,Z5295,Z1288,Z1288⟩,⟨Z2267,(R Z6498 u95 95),Z2267,Z2267⟩,⟨(R u121 Z3039 121),(R Z7163 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4817 u78 78),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1568 63),Z5581,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2493,Z6725,Z2493,Z2493⟩,⟨Z3501,Z7439,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4058,(R (R Z7688 u30 30) u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z4993,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),Z5998,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2729 53),(R Z6898 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4290,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1152 u151 151),Z5169,(R Z1152 u151 151),(R Z1152 u151 151)⟩,⟨Z2072,(R Z6309 u30 30),Z2072,Z2072⟩,⟨(R u57 Z2914 57),Z7071,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 (R u75 Z535 75) 91),Z4694,(R u91 (R u75 Z535 75) 91),(R u91 (R u75 Z535 75) 91)⟩,⟨Z1330,(R Z5379 u106 106),Z1330,Z1330⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6553 u30 30) u46 46),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R u128 Z3096 128),Z7309,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u75 Z749 75),(R (R Z4861 u78 78) u106 106),(R u75 Z749 75),(R u75 Z749 75)⟩,⟨(R u65 Z1689 65),Z5702,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,⟨Z3609,Z7463,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4103,(R (R Z7744 u30 30) u46 46),(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),Z5025,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1965,(R Z6061 u30 30),Z1965,Z1965⟩,⟨(R u117 Z2750 117),Z6941,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4407,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1198,Z5205,Z1198,Z1198⟩,⟨(R (R Z2159 u46 46) u170 170),(R Z6361 u30 30),(R (R Z2159 u46 46) u170 170),(R (R Z2159 u46 46) u170 170)⟩,⟨(R u121 Z2939 121),(R Z7092 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4752 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1410,(R Z5522 u106 106),Z1410,Z1410⟩,⟨(R (R Z2396 u78 78) u106 106),Z6610,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u128 (R (R Z3311 u126 126) u127 127) 128),(R (R Z7358 u30 30) u46 46),(R u128 (R (R Z3311 u126 126) u127 127) 128),(R u128 (R (R Z3311 u126 126) u127 127) 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4885 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,(R Z5775 u106 106),Z1761,Z1761⟩,⟨Z2623,(R Z6784 u95 95),Z2623,Z2623⟩,⟨Z3725,Z7506,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z175,Z4174,Z7803,Z175⟩,⟨(R (R Z1098 u30 30) u150 150),Z5051,(R (R Z1098 u30 30) u150 150),(R (R Z1098 u30 30) u150 150)⟩,⟨(R u103 Z2012 103),Z6122,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2783 117),(R Z6983 u95 95),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4570 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1226 96),(R Z5270 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u75 Z2233 75),(R Z6434 u46 46),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u57 Z2955 57),(R (R Z7128 u30 30) u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z640,(R Z4778 u78 78),Z640,Z640⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5554,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2454,(R Z6673 u46 46),Z2454,Z2454⟩,⟨Z3413,Z7400,Z3413,Z3413⟩⟩,⟨⟨Z903,Z4916,Z903,Z903⟩,⟨(R u4 Z1822 4),Z5804,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2673,(R Z6826 u47 47),Z2673,Z2673⟩,⟨Z3959,(R Z7558 u47 47),Z3959,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4029 u78 78),(R Z7640 u47 47),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),Z4948,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,(R Z5914 u30 30),Z1871,Z1871⟩,⟨Z2706,(R Z6874 u46 46),Z2706,Z2706⟩⟩,⟨⟨Z248,Z4238,Z248,Z248⟩,⟨Z1124,(R Z5150 u106 106),Z1124,Z1124⟩,⟨(R Z2053 u39 39),Z6262,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2883 u64 64) u184 184),Z7057,(R (R Z2883 u64 64) u184 184),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨Z461,Z4653,Z461,Z461⟩,⟨(R (R Z1310 u30 30) u154 154),Z5303,(R (R Z1310 u30 30) u154 154),(R (R Z1310 u30 30) u154 154)⟩,⟨Z2276,Z6514,Z2276,Z2276⟩,⟨Z3072,(R Z7170 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z708,(R Z4821 u78 78),Z708,Z708⟩,⟨(R u96 Z1643 96),(R Z5667 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u128 Z2497 128),Z6734,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3546,(R (R Z7444 u30 30) u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4074,(R (R Z7702 u47 47) u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z4999,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R Z6013 u46 46),Z1937,Z1937⟩,⟨(R u117 Z2737 117),Z6921,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4302,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1174,Z5175,Z1174,Z1174⟩,⟨(R u57 Z2089 57),Z6318,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),Z7076,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4733 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1337,Z5386,Z1337,Z1337⟩,⟨Z2325,(R (R Z6558 u30 30) u47 47),Z2325,Z2325⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7333 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z767,(R (R Z4865 u78 78) u106 106),Z767,Z767⟩,⟨(R u65 Z1703 65),(R Z5756 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,(R Z6769 u30 30),Z2599,Z2599⟩,⟨Z3635,(R Z7471 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4109,(R (R Z7760 u30 30) u47 47),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z5031,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1970,Z6078,Z1970,Z1970⟩,⟨(R u53 Z2754 53),(R Z6956 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4477,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1207 u32 32),Z5228,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2210 u47 47) u171 171),Z6374,(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,⟨(R u121 Z2943 121),(R Z7108 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,(R Z4760 u78 78),Z599,Z599⟩,⟨(R Z1420 u32 32),Z5528,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6630,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3351,(R Z7365 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),(R Z4891 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5783 u106 106),Z1765,Z1765⟩,⟨Z2646,(R Z6789 u46 46),Z2646,Z2646⟩,⟨Z3732,(R Z7518 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4198,(R (R Z7812 u46 46) u47 47),(R u1 Z182 1)⟩,⟨(R (R Z1102 u30 30) u150 150),Z5069,(R (R Z1102 u30 30) u150 150),(R (R Z1102 u30 30) u150 150)⟩,⟨(R u103 Z2018 103),(R Z6132 u30 30),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2806,(R (R Z6998 u30 30) u47 47),Z2806,Z2806⟩⟩,⟨⟨Z384,Z4590,Z384,Z384⟩,⟨(R u57 Z1242 57),Z5277,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6450,Z2242,Z2242⟩,⟨(R u121 Z2981 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4785 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1479,Z5561,Z1479,Z1479⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R Z6690 u46 46) u47 47),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3469,Z7411,Z3469,Z3469⟩⟩,⟨⟨Z913,Z4923,Z913,Z913⟩,⟨(R u4 Z1831 4),Z5818,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2680,(R Z6836 u47 47),Z2680,Z2680⟩,⟨(R Z3981 u78 78),Z7567,(R Z3981 u78 78),(R Z3981 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4034 u78 78),(R (R Z7649 u30 30) u47 47),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z4970,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5966,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2715,(R Z6881 u47 47),Z2715,Z2715⟩⟩,⟨⟨Z254,Z4266,Z254,Z254⟩,⟨Z1128,Z5158,Z1128,Z1128⟩,⟨(R u103 Z2059 103),(R Z6280 u46 46),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u128 Z2896 128),Z7062,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4662,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1316,Z5332,Z1316,Z1316⟩,⟨(R Z2291 u106 106),(R (R Z6533 u30 30) u95 95),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u128 Z3083 128),(R Z7297 u30 30),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u75 Z732 75),(R Z4840 u78 78),(R u75 Z732 75),(R u75 Z732 75)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5673,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6738 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3551,(R (R Z7450 u30 30) u47 47),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4087,(R Z7723 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5015 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1949 u46 46) u166 166),(R Z6020 u47 47),(R (R Z1949 u46 46) u166 166),(R (R Z1949 u46 46) u166 166)⟩,⟨(R u117 Z2741 117),(R Z6928 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u103 Z316 103),Z4386,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R Z1179 u95 95),Z5183,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2125 121),(R Z6334 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),Z7080,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4741 u78 78) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 (R u75 Z1370 75) 91),Z5394,(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨Z2336,(R Z6570 u95 95),Z2336,Z2336⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7343 u30 30),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z780,(R Z4872 u78 78),Z780,Z780⟩,⟨Z1726,(R Z5763 u106 106),Z1726,Z1726⟩,⟨Z2604,Z6774,Z2604,Z2604⟩,⟨Z3642,(R Z7479 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4134,(R (R Z7773 u47 47) u95 95),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z5037,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,(R Z6090 u47 47),Z1974,Z1974⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6966,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z352 4),Z4493,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1212,Z5232,Z1212,Z1212⟩,⟨(R u75 Z2219 75),(R Z6390 u47 47),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7114 u46 46),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z608,(R Z4764 u78 78),Z608,Z608⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5544 u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u103 Z2432 103),(R Z6644 u47 47),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3357,(R Z7384 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z869,Z4904,Z869,Z869⟩,⟨(R u103 Z1796 103),Z5792,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2661,(R Z6802 u46 46),Z2661,Z2661⟩,⟨Z3797,(R (R Z7527 u30 30) u46 46),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4217,(R Z7830 u47 47),(R u65 Z207 65)⟩,⟨Z1108,Z5081,Z1108,Z1108⟩,⟨(R u103 Z2024 103),Z6146,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z7007 u95 95),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4602,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),Z5281,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2254,Z6462,Z2254,Z2254⟩,⟨(R u57 Z3001 57),(R (R Z7141 u46 46) u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4791 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1497 u95 95),Z5567,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2484,(R Z6702 u47 47),Z2484,Z2484⟩,⟨Z3488,(R Z7425 u95 95),Z3488,Z3488⟩⟩,⟨⟨Z917,Z4930,Z917,Z917⟩,⟨(R u4 Z1837 4),Z5825,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2691,(R (R Z6844 u30 30) u46 46),Z2691,Z2691⟩,⟨(R Z3986 u78 78),Z7576,(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31327 ok31327)
