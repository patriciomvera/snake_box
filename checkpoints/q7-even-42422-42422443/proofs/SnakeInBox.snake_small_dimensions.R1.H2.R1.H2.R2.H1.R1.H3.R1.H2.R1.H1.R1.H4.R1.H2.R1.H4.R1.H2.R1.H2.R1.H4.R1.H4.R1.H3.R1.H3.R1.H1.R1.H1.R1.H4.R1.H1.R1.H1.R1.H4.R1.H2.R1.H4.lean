import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s40233 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 1153035864554209312) (lf 90117)) (node (lf 8412490009117514285188) (lf 1135033558256893957) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 8855401024664405458996) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 882808890453426188) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597722763) (lf 3449251) (lf 140750240481328) (lf 9597722763)) (node (lf 103915728511147) (lf 1026932871938015260) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232104501263) (lf 8855473096552094679118) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194343) (lf 103366442205198) (lf 16175194343) (lf 16175194343))) (node (node (lf 7674638256168252850316) (lf 1134993975837704197) (lf 120958896291932) (lf 7674638256168252850316)) (node (lf 1080961229026328720) (lf 7600977379558972555294) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 124804636852246) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 1044936278552674324) (lf 1007675) (lf 1007675))) (node (node (lf 51129237020685) (lf 1144013270325116980) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916332548268) (lf 8486529189186280128556) (lf 103916332548268) (lf 103916332548268)) (node (lf 120960776274080) (lf 140750642700356) (lf 120960776274080) (lf 120960776274080)) (node (lf 3211543) (lf 140750240268310) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3260753) (lf 882806693040783396) (lf 1204363)) (node (lf 1384489) (lf 918821190502694940) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 9298077849736501100602) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 1153030365653811212) (lf 909355) (lf 909355))) (node (node (lf 81000834017453136398098436) (lf 3441023) (lf 118759873773656) (lf 81000834017453136398098436)) (node (lf 8707709976289488486564) (lf 1035953265466703900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416623758) (lf 9298194966416557129828) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419363561) (lf 140750240202766) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3556974613) (lf 963864887183458348) (lf 17181425758) (lf 3556974613)) (node (lf 29140480991253) (lf 9298122870339612098590) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108004270019068102) (lf 101166881726512) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609204256956) (lf 8117450179329202356244) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 88521357582479) (lf 1080966174076698682) (lf 88521357582479) (lf 88521357582479)) (node (lf 2621488) (lf 9371756733043346669614) (lf 2621488) (lf 2621488)) (node (lf 13134568226422340206628) (lf 6493893502061884063756) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3326241) (lf 6493992592248802672672) (lf 3326241) (lf 3326241)))) (node (node (node (lf 122887) (lf 3375461) (lf 140749837746214) (lf 122887)) (node (lf 15637881001) (lf 1080958476085461020) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140421) (lf 9371972912422530613306) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194661) (lf 6493929531958414721038) (lf 7584194661) (lf 7584194661))) (node (node (lf 96217938927759) (lf 113254932381703) (lf 140750777417798) (lf 96217938927759)) (node (lf 131403519221903) (lf 8412490003615593103390) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 101164465807372) (lf 14027448465) (lf 14027448465)) (node (lf 8892402629997261095088) (lf 855766402504769556) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963853893275631750) (lf 837765192095219717) (lf 7969930297422576746566) (lf 963853893275631750)) (node (lf 6936804533563976614036) (lf 8486285994806401679404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 15235252408) (lf 1810643) (lf 1810643)) (node (lf 141304359002353) (lf 1153049057888632852) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10805829777) (lf 1026932874287022156) (lf 10805829777) (lf 10805829777)) (node (lf 6778626117) (lf 9298086850338686091310) (lf 6778626117) (lf 6778626117)) (node (lf 57731273252903) (lf 1153002877862707212) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 882806692772347936) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3285391) (lf 1044936280431722544) (lf 1384583)) (node (lf 11745452171) (lf 963869282075574300) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 8486529206778466173004) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 7969714093854136991758) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 139646903238684) (lf 12752224350) (lf 2214731789)) (node (lf 3288703017) (lf 7527082316872943042590) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 1022424877082640398) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 855774099086278676) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 1080959575597105159) (lf 1153042464845299792) (lf 14563877013)) (node (lf 101716906541208) (lf 9371783753541599313964) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364353055) (lf 120958896332892) (lf 69825364353055) (lf 69825364353055)) (node (lf 3260681) (lf 1153018271696814102) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 1026938371710943318) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393167559) (lf 7600896326860307644468) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243941) (lf 720652912501719052) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506491) (lf 104464342827040) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 990879885260718112) (lf 286731)) (node (lf 1368103) (lf 1135039056553410672) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 9371972909123995729972) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461608) (lf 140750105968652) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171595) (lf 3187075) (lf 8560181059691454447664) (lf 1171595)) (node (lf 103915460059277) (lf 1144026463994478620) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644899552838074382) (lf 9372026966613175435342) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 101164599984142) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220755) (lf 1144001175697211422) (lf 140753059151976) (lf 1220755)) (node (lf 434227) (lf 8855355976573503766558) (lf 434227) (lf 434227)) (node (lf 48934106488855) (lf 124807187529760) (lf 48934106488855) (lf 48934106488855)) (node (lf 208915598884956) (lf 972880883537870868) (lf 208915598884956) (lf 208915598884956))) (node (node (lf 1302559) (lf 918836583665713159) (lf 1302559) (lf 1302559)) (node (lf 1135011022429913260) (lf 8855473077860397006892) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1153042465383121056) (lf 1044959921408114758) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3326231) (lf 8117459187627968741398) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3424597) (lf 140749837729828) (lf 1597587)) (node (lf 3288670245) (lf 1035914782559158300) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 8486430117691059191866) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 972854491634925580) (lf 1958125) (lf 1958125))) (node (node (lf 918813498284261508) (lf 86863432089605) (lf 17181409464) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 1080990361923141660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 9372081021903331885156) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347177) (lf 1153030365788028942) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83572884127876) (lf 1035922479140667397) (lf 1153030369411907652) (lf 83572884127876)) (node (lf 1387137825643986964) (lf 9298185920734395400222) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108004270018969750) (lf 103365905178672) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2089087) (lf 891794096388620308) (lf 2089087) (lf 2089087))) (node (node (lf 12819095703) (lf 1135009369605242938) (lf 12819095703) (lf 12819095703)) (node (lf 21475229728) (lf 8412553062806469427246) (lf 21475229728) (lf 21475229728)) (node (lf 130307766132901) (lf 7969633027961332547596) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309861) (lf 738678306127511584) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171591) (lf 3506533) (lf 990896382766972966) (lf 1171591)) (node (lf 3959791659) (lf 837765192095219740) (lf 3959791659) (lf 3959791659)) (node (lf 51132458639373) (lf 9298239979323086733370) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501029) (lf 7305586271203111387150) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198697611) (lf 125353251864604) (lf 140751448506448) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 9371720695450234617886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432081) (lf 1022424876948422668) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 1153003977911222292) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 918829986595848197) (lf 8117540278809540624454) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 6862999537914772619308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 120958627897436) (lf 1810525) (lf 1810525)) (node (lf 141304291885296) (lf 855771900197208086) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 2885984291) (lf 1135019265209892940) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 9298122879135705120814) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 855766401967898636) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424565) (lf 104466222415904) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384581) (lf 3457393) (lf 891816092124102704) (lf 1384581)) (node (lf 1417261) (lf 1135006070465789980) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 8855473095452583051340) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007367613317292) (lf 1153009475066789902) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5436088337) (lf 837756401169678366) (lf 107764756758596) (lf 5436088337)) (node (lf 7583703057) (lf 8486313008707584557086) (lf 7583703057) (lf 7583703057)) (node (lf 6241804357) (lf 1022405086275698708) (lf 6241804357) (lf 6241804357)) (node (lf 16443547829) (lf 828759098391920660) (lf 16443547829) (lf 16443547829))) (node (node (lf 7969822190145161576596) (lf 1135002771930857479) (lf 990910671586295896) (lf 7969822190145161576596)) (node (lf 172631513325610) (lf 9298077842039919706156) (lf 172631513325610) (lf 172631513325610)) (node (lf 1576329145188204574) (lf 17181409379) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3244301) (lf 972878684648833046) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044227608580) (lf 1080981567239487574) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 8855274923874838855732) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274569) (lf 855780695619272716) (lf 7047274569) (lf 7047274569)) (node (lf 3408193) (lf 8117450185926272122912) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 1153049058693939232) (lf 77978150488493595035746308)) (node (lf 127004935774371) (lf 1144052852273938437) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638012103) (lf 9298239976024551850036) (lf 15638012103) (lf 15638012103)) (node (lf 1080992018976014504) (lf 104463000649740) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1663115) (lf 3416479) (lf 1153040263674527792) (lf 1663115)) (node (lf 103915728511117) (lf 1080977167783411740) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 9371972927815693402198) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 990895281644732430) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 810742499852582956) (lf 140750643249220) (lf 12013723795)) (node (lf 417811) (lf 8412643126002923978782) (lf 417811) (lf 417811)) (node (lf 12617996333166656897046) (lf 1022435873407041568) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 141304224719085) (lf 140750106034196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 52228882882575) (lf 963872583899070522) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551866527) (lf 9372026947921477763116) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 140752723771472) (lf 811043) (lf 811043)) (node (lf 3490077) (lf 8117540252421261557782) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106501) (lf 3473751) (lf 1153029267752779812) (lf 106501)) (node (lf 11879653543) (lf 783720896249823260) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 8412679170193105797178) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 1153042460281896972) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 95660598853637) (lf 120959031246940) (lf 1171471)) (node (lf 11142328842871013457934) (lf 1144046255204073500) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12396716465226540220432) (lf 9372081028500401651824) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 141303419347121) (lf 990869989656068110) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237015) (lf 1080958476085460999) (lf 1153035866970128452) (lf 1237015)) (node (lf 101716973740181) (lf 9371981904228622581790) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401625) (lf 1022424879364341808) (lf 5973401625) (lf 5973401625)) (node (lf 1720444884832075870) (lf 1153035863748902932) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1318945) (lf 1144016568389681159) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 9371783754641110941742) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 828743704692031500) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375405) (lf 846773497706709024) (lf 3375405) (lf 3375405)))) (node (node (node (lf 204817) (lf 3424615) (lf 936839988267057190) (lf 204817)) (node (lf 3959775243) (lf 1026916379263352860) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939107644646129676) (lf 8486430127586663841868) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 8559964868217642598414) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842263877932630150) (lf 126452897726492) (lf 1044956072177893468) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 7600842271570151194654) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1022438071088152588) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 855771900062990356) (lf 2007267) (lf 2007267))) (node (node (lf 5972893717) (lf 927837189810274350) (lf 1153042464174211142) (lf 5972893717)) (node (lf 170427658059798) (lf 9371756731943835041836) (lf 170427658059798) (lf 170427658059798)) (node (lf 68725718491165) (lf 12752224355) (lf 68725718491165) (lf 68725718491165)) (node (lf 3416479) (lf 8560009908611962896406) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 963883579015348302) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 9298185929530488422446) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 6051252709085342334988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408183) (lf 990895282852692000) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646737) (lf 3391859) (lf 103365904941104) (lf 1646737)) (node (lf 26941055082509) (lf 963872580610506780) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 9372026965513663807564) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211023) (lf 747675609777618958) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 963857190736281630) (lf 108864268386374) (lf 11879456911)) (node (lf 132503030849709) (lf 7527109338470707314718) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241853461) (lf 1022424877485293588) (lf 6241853461) (lf 6241853461)) (node (lf 16577781975) (lf 792714904586289172) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302667) (lf 918833288956182580) (lf 1153049062452035672) (lf 1302667)) (node (lf 12685107371) (lf 8855364991469339918380) (lf 12685107371) (lf 12685107371)) (node (lf 17248788689) (lf 120959030550620) (lf 17248788689) (lf 17248788689)) (node (lf 3244303) (lf 104466222333974) (lf 3244303) (lf 3244303))) (node (node (lf 99517413499043) (lf 1035953265466703877) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093574) (lf 7896125296833490157620) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227497) (lf 792710506539778060) (lf 62129454227497) (lf 62129454227497)) (node (lf 3547567) (lf 7674737335355692335136) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 8117360116132747804708) (lf 1138823)) (node (lf 8486285992611741450374) (lf 774706000279355420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 7896125300132025040954) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 8560172032700990390284) (lf 893003) (lf 893003))) (node (node (lf 42334217805837) (lf 3539325) (lf 1153049059767681072) (lf 42334217805837)) (node (lf 130304812884133) (lf 1035945568885194780) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071971074416656582) (lf 9298239994716249522262) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129454063665) (lf 972881982646845454) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 918828890909671468) (lf 118760007254104) (lf 1220629)) (node (lf 12550824099) (lf 9371873817837565493278) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 140752723410980) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224522429) (lf 990896381559013396) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10551960966121102950414) (lf 1035930177802911802) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 139650796044446) (lf 7896017207143898185774) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859747) (lf 140752253313116) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 1153042460952985622) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155205) (lf 3277151) (lf 828759099599880230) (lf 1155205)) (node (lf 12416524453) (lf 927836086473162780) (lf 12416524453) (lf 12416524453)) (node (lf 1663115) (lf 9371909862027747311674) (lf 1663115) (lf 1663115)) (node (lf 1859755) (lf 5903624714399380570126) (lf 1859755) (lf 1859755))) (node (node (lf 81604190059559036492267526) (lf 98964972404764) (lf 972885284000301124) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 6862963501421172195358) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178595533) (lf 720652914447876108) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 1153049057485979662) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118208171548823) (lf 1144008872278605868) (lf 8560280149878373056580) (lf 118208171548823)) (node (lf 101716973625493) (lf 6862972516317008347180) (lf 101716973625493) (lf 101716973625493)) (node (lf 729113) (lf 140749300326448) (lf 729113) (lf 729113)) (node (lf 1153061708850118846) (lf 990873288190951444) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2214830105) (lf 963882479369502796) (lf 2214830105) (lf 2214830105)) (node (lf 14161600707) (lf 9298077843139431333934) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 7674512144379207122956) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408175) (lf 792721501656055840) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598057) (lf 3342697) (lf 882806693846089776) (lf 598057)) (node (lf 12550774955) (lf 1144009971319816220) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 8486466156383682871372) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 846764700405596174) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140973581) (lf 131950455947292) (lf 107764891746372) (lf 1140973581)) (node (lf 62125695688749) (lf 8855220868584682405918) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761491) (lf 1022398488803180558) (lf 1761491) (lf 1761491)) (node (lf 2023635) (lf 720657310548230164) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 1035923578652311557) (lf 972891875030270032) (lf 12416393367)) (node (lf 12416614568) (lf 8412553061706957799468) (lf 12416614568) (lf 12416614568)) (node (lf 16980353229) (lf 114361826566224) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 828759098526138390) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 1080977169327194190) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 9298239972726016966702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 846764700271378444) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359035) (lf 882809991307231264) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7379454317793767374980) (lf 3252619) (lf 972881984928546864) (lf 7379454317793767374980)) (node (lf 90673421184014633310388236) (lf 1135009369000722460) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232238784583) (lf 8855401038958056620110) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927727) (lf 7674638246268285353998) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 1035914784774340638) (lf 140751448539216) (lf 14026940557)) (node (lf 132503030833297) (lf 8486340030305348829214) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531274456747098132) (lf 103364160151574) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 3080280) (lf 882806691967041556) (lf 3080280) (lf 3080280))) (node (node (lf 102265185779850) (lf 1035926877187244037) (lf 140753058463838) (lf 102265185779850)) (node (lf 103916399665325) (lf 8486466138791496826924) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564335777) (lf 1022438074846249028) (lf 14564335777) (lf 14564335777)) (node (lf 3227925) (lf 103364160110614) (lf 3227925) (lf 3227925))) (node (node (lf 125905692598437) (lf 1144039658604183652) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 9371864822732938641460) (lf 5436416071) (lf 5436416071)) (node (lf 7584161833) (lf 882806691430170636) (lf 7584161833) (lf 7584161833)) (node (lf 3195205) (lf 7969930276531855818784) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 972865486751203360) (lf 90119)) (node (lf 8412526037914533249156) (lf 1144040757645852677) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 9298122882434240004148) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 972880883000999948) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155211) (lf 3473785) (lf 7674728336952530599984) (lf 1155211)) (node (lf 97318390292621) (lf 1035940071326973980) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465414) (lf 9298194954321929224270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114734831) (lf 104465953832974) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 1134993976442454046) (lf 1044956072446328924) (lf 1204243)) (node (lf 1080961229026295952) (lf 7896125284738862252062) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106587159) (lf 1022413883174158368) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 140749837598740) (lf 2072701) (lf 2072701))) (node (node (lf 1279072873855819796) (lf 1144013270459334708) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 1135011022429913260) (lf 8855464070661142249516) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140752254075040) (lf 1022431477910601798) (lf 140752254075040) (lf 140752254075040)) (node (lf 3227927) (lf 882787996645490710) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3342673) (lf 936849888569327652) (lf 1335435)) (node (lf 2751782949) (lf 927828389891653660) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 9371864826031473524794) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 8117504218126684389388) (lf 811051) (lf 811051))) (node (node (lf 112711552835723) (lf 3473791) (lf 120958897029212) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 1080989262411497500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 9371981942711529554020) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419363537) (lf 882783598598979598) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3557007381) (lf 1026915281966759980) (lf 140753059168360) (lf 3557007381)) (node (lf 169328347856932) (lf 9371909846634584522782) (lf 169328347856932) (lf 169328347856932)) (node (lf 972895731106496662) (lf 101166881923120) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609204125884) (lf 8560172037099036901396) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 105014166282391) (lf 1080966172666970119) (lf 105014166282391) (lf 105014166282391)) (node (lf 2621472) (lf 7527109347266800336942) (lf 2621472) (lf 2621472)) (node (lf 13134568224772871192612) (lf 846754804666581004) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3178789) (lf 828752502127362080) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3391845) (lf 891816091453014054) (lf 188423)) (node (lf 8560118009301034123428) (lf 1135001672419213340) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 8855473085556978401338) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 828744804337893390) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124972175) (lf 113258757996572) (lf 990906279579582544) (lf 113810124972175)) (node (lf 105015105904783) (lf 8486276979910565527582) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178595473) (lf 103363489062924) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107209818288) (lf 7969669061156398088212) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 963857191877664902) (lf 837765197128482862) (lf 8117504250012521594950) (lf 963857191877664902)) (node (lf 9002857885867424759972) (lf 8855220876281263800364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 12752191587) (lf 1810635) (lf 1810635)) (node (lf 17249067261) (lf 6493974572352735019030) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521290481808) (lf 1035940071326973957) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681079912863791333380) (lf 8412679163596036030510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208364209916567371846) (lf 5903633720499123699724) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3309873) (lf 990893083829436448) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646727) (lf 3375473) (lf 140749837828144) (lf 1646727)) (node (lf 12550758563) (lf 1026919677798285340) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 8855464088253328293964) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 8117288046444081840142) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 139646432673799) (lf 17181425852) (lf 3288473613)) (node (lf 3288702993) (lf 7600869293167915466782) (lf 3288702993) (lf 3288702993)) (node (lf 6241853523) (lf 1022431474152505358) (lf 6241853523) (lf 6241853523)) (node (lf 1108019663920054450) (lf 7231862348601457147924) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416458905) (lf 1080959577141149742) (lf 1044949469739335760) (lf 12416458905)) (node (lf 1531963) (lf 7896125292435443646508) (lf 1531963) (lf 1531963)) (node (lf 1576329145188270158) (lf 124809335242844) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3293449) (lf 103366442270742) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 1026938371845161046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 7896044232040197341236) (lf 118211393151171) (lf 118211393151171)) (node (lf 7047274597) (lf 1153009474932572172) (lf 7047274597) (lf 7047274597)) (node (lf 3522875) (lf 140750240350240) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3375437) (lf 1153042461624074272) (lf 548875)) (node (lf 6912598055) (lf 1144046255673950320) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 8855473082258443518004) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 882809989965053964) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 3219847) (lf 1153030368069730352) (lf 11476787339)) (node (lf 103915728511141) (lf 963883575726948380) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300615) (lf 9372081009808703979598) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 140749837549582) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 1144001175831429150) (lf 972885284402954308) (lf 12013707411)) (node (lf 3959857203) (lf 9298077834343338311710) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 124807321747488) (lf 52232641470487) (lf 52232641470487)) (node (lf 1711436586065690716) (lf 990895282047385620) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 18144022421519) (lf 918836587625283642) (lf 18144022421519) (lf 18144022421519)) (node (lf 138551150149804) (lf 9298194935630231552044) (lf 138551150149804) (lf 138551150149804)) (node (lf 827491) (lf 140752723689542) (lf 827491) (lf 827491)) (node (lf 3375389) (lf 891795195900248086) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3490133) (lf 140750106165284) (lf 1597603)) (node (lf 7046766629) (lf 1080950779503951900) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 8855364999165921312826) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 8560262104693537964044) (lf 1941731) (lf 1941731))) (node (node (lf 7527046280383705464964) (lf 86863432089607) (lf 107764891713604) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1135033558256893980) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 9298240003512342544486) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057856721) (lf 8117504219226196017166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 810731505810817156) (lf 1035922481221517356) (lf 7969930296323065118788) (lf 810731505810817156)) (node (lf 169328347742228) (lf 9371972897029367824414) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108003719927611542) (lf 104465416609840) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 210015244730478) (lf 1153030366190682132) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 12819095695) (lf 1135009369000722439) (lf 12819095695) (lf 12819095695)) (node (lf 1597507) (lf 8486340039101441851438) (lf 1597507) (lf 1597507)) (node (lf 134705812644037) (lf 8117206980551277395980) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162407) (lf 855775199403229216) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3539301) (lf 140750240399398) (lf 1237127)) (node (lf 3154468899) (lf 918829986595848220) (lf 3154468899) (lf 3154468899)) (node (lf 100344827939109294114947140) (lf 9372026955618059157562) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 7969669057857863204878) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198828687) (lf 125353386082332) (lf 990910677626093656) (lf 113811198828687)) (node (lf 8781505959783715651750) (lf 6641611579735509680158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 1022425976460066828) (lf 16174948553) (lf 16174948553)) (node (lf 679987) (lf 6493974571253223391252) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 918829990421299246) (lf 972886377472131142) (lf 2214797335)) (node (lf 9002857885867424645268) (lf 7527082324569524437036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369933) (lf 17181376611) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 7305631311597431685142) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 1135019265344110668) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 9371909855430677545006) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805324288199) (lf 8117243009348296425484) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473717) (lf 882808891795603488) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646725) (lf 3482023) (lf 936852088397889584) (lf 1646725)) (node (lf 26941055131685) (lf 1144013269854748700) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 9298194953222417596492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 738668410522861582) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 918821194462494750) (lf 140750643232836) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 8855247890182446678046) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241804309) (lf 101165002678292) (lf 6241804309) (lf 6241804309)) (node (lf 138554908639412) (lf 846773496901402644) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12550660243) (lf 1135002772669693998) (lf 8560280160873489334360) (lf 12550660243)) (node (lf 1414197357163462698) (lf 9371864818334892130348) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832836817) (lf 17181728956) (lf 14832836817) (lf 14832836817)) (node (lf 3260685) (lf 990893083158347798) (lf 3260685) (lf 3260685))) (node (node (lf 95119098552483) (lf 1080981567373705302) (lf 95119098552483) (lf 95119098552483)) (node (lf 7896134315035445444742) (lf 9297996781644673400884) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274537) (lf 7231916387398939181068) (lf 7047274537) (lf 7047274537)) (node (lf 3440961) (lf 882793494203629600) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 828759099465662500) (lf 1138821)) (node (lf 127005338443943) (lf 1144052852743716988) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 9372026952319524274228) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 140750240186380) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 3441021) (lf 1153042462697816112) (lf 1155085)) (node (lf 130304812916909) (lf 1135020364117164060) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967695) (lf 8855473100950141190230) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 103363623239694) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 837764092583575557) (lf 108864402604102) (lf 14161207443)) (node (lf 12550840499) (lf 8486430102297896402974) (lf 12550840499) (lf 12550840499)) (node (lf 12617969311018801217558) (lf 140752723378208) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 141304224719069) (lf 882809990501924884) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1288047087694561294) (lf 1026922978548154426) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 140200551768223) (lf 9372080991117006307372) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876195) (lf 124809066037336) (lf 1876195) (lf 1876195)) (node (lf 3359007) (lf 972859989193064470) (lf 3359007) (lf 3359007)))) (node (node (node (lf 172037) (lf 3490135) (lf 990882084283973668) (lf 172037)) (node (lf 12416524455) (lf 810742494416699420) (lf 12416524455) (lf 12416524455)) (node (lf 1695947) (lf 8486466146488078221370) (lf 1695947) (lf 1695947)) (node (lf 1958091) (lf 140746884366348) (lf 1958091) (lf 1958091))) (node (node (lf 25840603766799) (lf 95666437472284) (lf 12752191582) (lf 25840603766799)) (node (lf 11142328842871013425166) (lf 1144052852273938460) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12396716465226540187664) (lf 1022395190134030348) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057660081) (lf 1153042460416114702) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080563219) (lf 1080958477629521964) (lf 8560262135479863541828) (lf 2080563219)) (node (lf 103916265447589) (lf 9298239963929923944478) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401673) (lf 1022431476434206768) (lf 5973401673) (lf 5973401673)) (node (lf 141304358953151) (lf 8117540251321749930004) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2214846493) (lf 1144016568994218042) (lf 2214846493) (lf 2214846493)) (node (lf 13624713411) (lf 7896125293534955274286) (lf 13624713411) (lf 13624713411)) (node (lf 134705543946405) (lf 846758103201513484) (lf 134705543946405) (lf 134705543946405)) (node (lf 3391789) (lf 855780696961450016) (lf 3391789) (lf 3391789)))) (node (node (node (lf 335889) (lf 3457383) (lf 140748629196838) (lf 335889)) (node (lf 90067113590792198824411146) (lf 1035923578652311580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114897932) (lf 8855365009061525962828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 1153003977508569102) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574581174406) (lf 131948911755269) (lf 140752253812828) (lf 7600842271574581174406)) (node (lf 8781505959233624260750) (lf 7895990176750040891422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 712787) (lf 124803965763596) (lf 712787) (lf 712787)) (node (lf 2007251) (lf 7305631310497920057364) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 963865986695086126) (lf 140750776680518) (lf 5972959257)) (node (lf 20804059158) (lf 7527109346167288709164) (lf 20804059158) (lf 20804059158)) (node (lf 1810637) (lf 107764756799556) (lf 1810637) (lf 1810637)) (node (lf 3449251) (lf 1153009475603660822) (lf 3449251) (lf 3449251))) (node (node (lf 12013854883) (lf 1035941170838618117) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649892996) (lf 9371972905825460846638) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805189808295) (lf 6125039685380314759180) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424567) (lf 103364831199264) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384601) (lf 3424627) (lf 1044938479454978096) (lf 1384601)) (node (lf 59926403915789) (lf 1026922976333217820) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 9372081008709192351820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 828759097989267470) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 1026907583170199557) (lf 140750777450566) (lf 14026940559)) (node (lf 132503030849705) (lf 7600896314765679738910) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973254165) (lf 990873288526495764) (lf 5973254165) (lf 5973254165)) (node (lf 139654554501334) (lf 1153018271562596372) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1532063) (lf 927840488210939956) (lf 1044956066809102428) (lf 1532063)) (node (lf 12819325107) (lf 9298086849239174463532) (lf 12819325107) (lf 12819325107)) (node (lf 14832771233) (lf 1022425980218163268) (lf 14832771233) (lf 14832771233)) (node (lf 3260687) (lf 891816090379272214) (lf 3260687) (lf 3260687))) (node (node (lf 125905692565667) (lf 1080989263820882020) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 8486421107193269551156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258185) (lf 1153018271025725452) (lf 7047258185) (lf 7047258185)) (node (lf 3457347) (lf 8117459193125526880288) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1153018272636338212) (lf 1204359)) (node (lf 1035920284480454790) (lf 783713199668314140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 8412634134196832010298) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 1153029266142167052) (lf 892971) (lf 892971))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 12752224440) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 1080981565829988380) (lf 130303739076749) (lf 130303739076749)) (node (lf 936862535504150670) (lf 9372026971011221946454) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577312605488510992464) (lf 990896381156360206) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677893651) (lf 918828887084204039) (lf 140751985426520) (lf 1677893651)) (node (lf 12550824083) (lf 8412679154799943008286) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 103365233893414) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664395965) (lf 104463537520660) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805829783) (lf 1035930175722176519) (lf 10805829783) (lf 10805829783)) (node (lf 1144019321196232862) (lf 8412526041208705155118) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 140753059471464) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 1044917583902130198) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1220741) (lf 3318163) (lf 846773498109362214) (lf 1220741)) (node (lf 15637749925) (lf 963864884028997660) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 8486529196882861523002) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 846758103335731214) (lf 1663147) (lf 1663147))) (node (node (lf 81605370651179753903570950) (lf 102263507337244) (lf 990899682509815876) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 7527046288075924013086) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858316945) (lf 1022407284762116108) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419117745) (lf 5903633724897170210836) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118208171532435) (lf 1144008872412823596) (lf 1153042464039993412) (lf 118208171532435)) (node (lf 134702591025317) (lf 7527055302971760164908) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 140752723509296) (lf 14564384969) (lf 14564384969)) (node (lf 140754603131070) (lf 8560280123490093989908) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 2214830097) (lf 963882479503720524) (lf 2214830097) (lf 2214830097)) (node (lf 14161633475) (lf 9371864819434403758126) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 7969660049559096819724) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440943) (lf 1153018272367902752) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 972878686393663536) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 837768490630152220) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 8855401037858544992332) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 855771899660337166) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731791) (lf 138547391594524) (lf 114361961513040) (lf 2214731791)) (node (lf 3288719401) (lf 9297942726354516951070) (lf 3288719401) (lf 3288719401)) (node (lf 14430134467) (lf 1022413881966198798) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1153009475469443092) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 1035923580733145134) (lf 8560262142076933308496) (lf 14563877015)) (node (lf 12416614552) (lf 8486340038001930223660) (lf 12416614552) (lf 12416614552)) (node (lf 69825364418639) (lf 124808529936464) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 846773497035620374) (lf 3178761) (lf 3178761))) (node (node (lf 55528357404707) (lf 1135020364117164039) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217785703672605851654) (lf 9372026949020989390894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 855771899526119436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391803) (lf 891817190561988640) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006739467) (lf 3375481) (lf 990896383438061616) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 1144016568389681180) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523106831) (lf 9298122896727891165262) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 792711606051405838) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 1080950779503951877) (lf 990910677894529112) (lf 11879587985)) (node (lf 797232803100295312) (lf 8855274911780210950174) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1531272257321074708) (lf 1022424877619511318) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 25233784920) (lf 936849887495585812) (lf 25233784920) (lf 25233784920))) (node (node (lf 18143888187405) (lf 1035926879268028468) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021045) (lf 8855401020266358947884) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248755873) (lf 124807723860036) (lf 17248755873) (lf 17248755873)) (node (lf 3277077) (lf 140750106050582) (lf 3277077) (lf 3277077))) (node (node (lf 125906229469349) (lf 1144039658738401380) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 8486430114392524308532) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 990893082487259148) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227973) (lf 8117504229121800667168) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286727) (lf 3227975) (lf 8560262115688654241824) (lf 286727)) (node (lf 8412526040113556504708) (lf 1144040758250029158) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 9371909858729212428340) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 990895281510514700) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 3506553) (lf 8117450194722365145136) (lf 11476770955)) (node (lf 103915460059301) (lf 1080976068271767580) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364581849158054887438) (lf 9371981930616901648462) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175194319) (lf 882806691564388366) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 1134993976576671774) (lf 140752253845596) (lf 1543675923)) (node (lf 1080961228892078224) (lf 8412634118803669221406) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 124806919094304) (lf 52232775721031) (lf 52232775721031)) (node (lf 1711436586065690716) (lf 104466222317588) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1279072873855819788) (lf 918836583665713157) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 138551150198964) (lf 9298185928430976794668) (lf 138551150198964) (lf 138551150198964)) (node (lf 140752254009504) (lf 1022435875957178438) (lf 140752254009504) (lf 140752254009504)) (node (lf 3277079) (lf 1153029266813255702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3375445) (lf 990893084097871908) (lf 1597579)) (node (lf 3288670247) (lf 963857187447488540) (lf 3288670247) (lf 3288670247)) (node (lf 5167996995) (lf 7896134307331279798330) (lf 5167996995) (lf 5167996995)) (node (lf 614443) (lf 936825694615896076) (lf 614443) (lf 614443))) (node (node (lf 112711552868493) (lf 3506559) (lf 12617973854) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 1135032458745249820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 9298240002412830916708) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 7969885230639977381902) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83417800140907063963435012) (lf 1026915279751708679) (lf 7674737355146901635140) (lf 83417800140907063963435012)) (node (lf 169328347856916) (lf 8486529181489698734110) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108004270019068054) (lf 103365904982064) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060608667254972) (lf 1153029266679037972) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 105014166282383) (lf 1080966174210916410) (lf 105014166282383) (lf 105014166282383)) (node (lf 21475229728) (lf 7600896323561772761134) (lf 21475229728) (lf 21475229728)) (node (lf 134706081112293) (lf 7231763265011608305676) (lf 134706081112293) (lf 134706081112293)) (node (lf 3195173) (lf 855774099891585056) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3424613) (lf 990895283255345190) (lf 319495)) (node (lf 1400875) (lf 1144008871808172060) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 9298194943326812946490) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 846759202847375374) (lf 7584194637) (lf 7584194637))) (node (node (lf 113811198713999) (lf 117653515763719) (lf 114361558089808) (lf 113811198713999)) (node (lf 105015105872015) (lf 8855211861385427648542) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 124807187365900) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464106941382832) (lf 8117243013746342936596) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963857191810515078) (lf 837765192095219719) (lf 936857580453101638) (lf 963857191810515078)) (node (lf 9002857885867424759956) (lf 9297942734051098345516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 15235268792) (lf 1728715) (lf 1728715)) (node (lf 17249067249) (lf 828750302432985110) (lf 17249067249) (lf 17249067249))) (node (node (lf 1335331) (lf 1080976069681348684) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 8486466139891008454702) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208364209916567371814) (lf 6124994649384040972300) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3375413) (lf 101165807943712) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187973) (lf 3408241) (lf 104466222546992) (lf 1187973)) (node (lf 12550758539) (lf 1035926877187244060) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 9298185946023162839116) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 720654012013346830) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957261) (lf 139647037456412) (lf 972885284268736580) (lf 5435957261)) (node (lf 7583703085) (lf 7896017198347805163550) (lf 7583703085) (lf 7583703085)) (node (lf 5973368901) (lf 1044959917650018318) (lf 5973368901) (lf 5973368901)) (node (lf 16980549861) (lf 738671709057744916) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563942553) (lf 1135002771930857477) (lf 140751447769168) (lf 14563942553)) (node (lf 1414197357163462698) (lf 8412634126500250615852) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1576312102153994270) (lf 12617277534) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3326217) (lf 104465953898518) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 1035945568885194757) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 8412553066105004310580) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584161895) (lf 738667311011233804) (lf 7584161895) (lf 7584161895)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3440973) (lf 1044923081460269088) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1144046255204073479) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 9298194940028278063156) (lf 14027399367) (lf 14027399367)) (node (lf 1049465172316979368) (lf 972881982512627724) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624270987) (lf 3375485) (lf 8117504237917893689392) (lf 13624270987)) (node (lf 97318390243469) (lf 1026933971449659420) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 8855464093750886432854) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 104466222268430) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 783720902088310828) (lf 107764890976324) (lf 14161191059)) (node (lf 483379) (lf 9371864810638310735902) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 1022424878290599968) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065690716) (lf 103364025892884) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 52229017165847) (lf 927843783054671877) (lf 52229017165847) (lf 52229017165847)) (node (lf 105015911243935) (lf 9371981911925203976236) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 124808529166416) (lf 843875) (lf 843875)) (node (lf 3391773) (lf 936831192174034966) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 104464611262500) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1134993975837704220) (lf 7046832169) (lf 7046832169)) (node (lf 1679563) (lf 9298086856935755857978) (lf 1679563) (lf 1679563)) (node (lf 1941707) (lf 1153040261258608652) (lf 1941707) (lf 1941707))) (node (node (lf 918828891447050372) (lf 86870478536732) (lf 114361961480272) (lf 918828891447050372)) (node (lf 26941189316623) (lf 1144040757645852700) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716465226540220488) (lf 9372026979807314968678) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057856689) (lf 1153035863346249742) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 98966046916740) (lf 1080958476085460997) (lf 8117504248913009967172) (lf 98966046916740)) (node (lf 103916265447603) (lf 8855473070163815612446) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777753) (lf 124807321878576) (lf 1777753) (lf 1777753)) (node (lf 210015244730462) (lf 8117504222524730900500) (lf 210015244730462) (lf 210015244730462))) (node (node (lf 105014031999119) (lf 1135009369739460666) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 8855274920576303972398) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 639588119208902668) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211559) (lf 8560036935707285307424) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3359079) (lf 891803991993270310) (lf 1368199)) (node (lf 3959808043) (lf 927837185984806940) (lf 3959808043) (lf 3959808043)) (node (lf 100344237589254090412032012) (lf 9372080998813587701818) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693613) (lf 8117243010447808053262) (lf 7315693613) (lf 7315693613))) (node (node (lf 6420178585566483398790) (lf 126450682527749) (lf 140751985377368) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 6862972508620426952734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 1022431474018287628) (lf 16174948497) (lf 16174948497)) (node (lf 1666398938913718322) (lf 828750302298767380) (lf 1666398938913718322) (lf 1666398938913718322))) (node (node (lf 5972893719) (lf 918829990555516974) (lf 1153040265150922822) (lf 5972893719)) (node (lf 20804157478) (lf 8412526040109193527340) (lf 20804157478) (lf 20804157478)) (node (lf 6241755165) (lf 17181728952) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 7969714098252183502870) (lf 3195139) (lf 3195139))) (node (node (lf 11476967587) (lf 1144026464464650316) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 8486529190285791756334) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 675616916227932172) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522869) (lf 936852087324147744) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253521) (lf 3506545) (lf 972880885416919088) (lf 1253521)) (node (lf 26941055131661) (lf 918836583665713180) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 9371981929517390020684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 855775198195269646) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 927828393717252126) (lf 972886383780364358) (lf 9731956877)) (node (lf 97318524526761) (lf 9297969747952281223198) (lf 97318524526761) (lf 97318524526761)) (node (lf 5570600981) (lf 103364025933844) (lf 5570600981) (lf 5570600981)) (node (lf 17114783975) (lf 855780696156143636) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302675) (lf 1144009971790233646) (lf 1153042465382170712) (lf 1302675)) (node (lf 12819341499) (lf 7896134299634698403884) (lf 12819341499) (lf 12819341499)) (node (lf 17248788697) (lf 17181409403) (lf 17248788697) (lf 17248788697)) (node (lf 3162383) (lf 101165136855062) (lf 3162383) (lf 3162383))) (node (node (lf 99517145063587) (lf 1135024762902249558) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486430125394151096454) (lf 9371783757939645825076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584161893) (lf 7674638245168773726220) (lf 7584161893) (lf 7584161893)) (node (lf 3473729) (lf 8560172043696106668064) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 846773497975144484) (lf 1204357)) (node (lf 127005338427555) (lf 1144052852273938439) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 9372080995515052818484) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 7969876222341210996748) (lf 893027) (lf 893027))) (node (node (lf 42333143932939) (lf 3473789) (lf 1044931877553291312) (lf 42333143932939)) (node (lf 130304007577741) (lf 1144027563506122780) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 9298194958719975735382) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 140750105985038) (lf 1974385) (lf 1974385))) (node (node (lf 1466515) (lf 837764097616855084) (lf 114361960742992) (lf 1466515)) (node (lf 12148170915) (lf 8855364983772758523934) (lf 12148170915) (lf 12148170915)) (node (lf 12617996332616565440534) (lf 103365099675684) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141304224719037) (lf 936853186030469140) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1288081172622204950) (lf 1026922978682372154) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 105015844126878) (lf 6862999539014284247086) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892579) (lf 140751984681048) (lf 1892579) (lf 1892579)) (node (lf 3408159) (lf 1153040261929697302) (lf 3408159) (lf 3408159)))) (node (node (node (lf 303109) (lf 3162463) (lf 1153042461892509732) (lf 303109)) (node (lf 15637749927) (lf 837764092583575580) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 8855401027962940342330) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 1153049057351761932) (lf 1958059) (lf 1958059))) (node (node (lf 43433863553039) (lf 95660598853639) (lf 127556101013608) (lf 43433863553039)) (node (lf 11142328842320922066958) (lf 6420241643651337650206) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12396716465226405969936) (lf 1022398488668962828) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419314385) (lf 1044913185855619086) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5838725143) (lf 1135001673023848492) (lf 1153040265016705092) (lf 5838725143)) (node (lf 103916265447573) (lf 9372026940224896368670) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401625) (lf 990888681689284656) (lf 5973401625) (lf 5973401625)) (node (lf 141304358887615) (lf 8560262109091584475156) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214846489) (lf 927853682484691020) (lf 2214846489) (lf 2214846489)) (node (lf 14161584323) (lf 8412634127599762243630) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 855765302456254476) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440941) (lf 7305703374689027883040) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598033) (lf 3539303) (lf 103366442483760) (lf 598033)) (node (lf 11745468587) (lf 1080959575597105180) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 9298086866831360507980) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177957) (lf 6493974567954688507918) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842271574514024582) (lf 131950321729564) (lf 17181376606) (lf 7600842271574514024582)) (node (lf 1450033) (lf 8412499010814847860766) (lf 1450033) (lf 1450033)) (node (lf 680003) (lf 1044959917515800588) (lf 680003) (lf 680003)) (node (lf 2007219) (lf 7674566191972782178324) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 963865986829303854) (lf 1153049061244076102) (lf 10268893333)) (node (lf 170427658059798) (lf 7600896322462261133356) (lf 170427658059798) (lf 170427658059798)) (node (lf 2072797) (lf 124807724630084) (lf 2072797) (lf 2072797)) (node (lf 3514795) (lf 738672808569372694) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 1035941173053407310) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 8855473078959908634670) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 6493974566855176880140) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473719) (lf 1044938478381236256) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646745) (lf 3473779) (lf 140750106263600) (lf 1646745)) (node (lf 11068262641749675245580) (lf 1035930175722176540) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898083468) (lf 8412679181188222074958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 846773496498749454) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 1026907585519583262) (lf 990906279848018000) (lf 10805715085)) (node (lf 132503030849681) (lf 7896044219945569435678) (lf 132503030849681) (lf 132503030849681)) (node (lf 6241689621) (lf 140747421278228) (lf 6241689621) (lf 6241689621)) (node (lf 25233784920) (lf 103366442254356) (lf 25233784920) (lf 25233784920))) (node (node (lf 1532051) (lf 963869285229969460) (lf 140752253075548) (lf 1532051)) (node (lf 12819325099) (lf 9371873825534146887724) (lf 12819325099) (lf 12819325099)) (node (lf 17248788641) (lf 1022431477776384068) (lf 17248788641) (lf 17248788641)) (node (lf 3178773) (lf 972880883672088598) (lf 3178773) (lf 3178773))) (node (node (lf 125906229436579) (lf 1080989262411497479) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 8855355988668131672116) (lf 1646665) (lf 1646665)) (node (lf 7047258153) (lf 103366442188812) (lf 7047258153) (lf 7047258153)) (node (lf 3539267) (lf 891800693458386976) (lf 3539267) (lf 3539267))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 103366442385444) (lf 1335431)) (node (lf 1035923583082487942) (lf 810734797835190300) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638143177) (lf 8486421110491804434490) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 8117459182130410602508) (lf 909411) (lf 909411))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 107764757495876) (lf 81000833945388945089052676)) (node (lf 130304812884109) (lf 1135024762163740700) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781587041621250719886) (lf 9372081014206750490710) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992432) (lf 104463134867470) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3556941843) (lf 918828891043889196) (lf 120959030509660) (lf 3556941843)) (node (lf 837768498751226002) (lf 8486466131094915432478) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 1022424878693253158) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104127525053) (lf 1044939577087557652) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10805829775) (lf 1035930177937129530) (lf 10805829775) (lf 10805829775)) (node (lf 139650795946142) (lf 8855247898978539700270) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731139018789) (lf 5460875833932270125068) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 140747555454998) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1351813) (lf 3342687) (lf 104465954029606) (lf 1351813)) (node (lf 12416589993) (lf 1026915279751708700) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921869) (lf 8855464078357723643962) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986468854513834) (lf 855765302590472206) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 81605370723237347941498886) (lf 102263641554972) (lf 140750643200068) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 7600833264370896437278) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 1022408384273760268) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107210014928) (lf 828744804740546580) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 711652314142883974) (lf 810743599364210734) (lf 140750642462788) (lf 711652314142883974)) (node (lf 134702591025301) (lf 7895990184446622285868) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 140749300523056) (lf 14564384921) (lf 14564384921)) (node (lf 140754603065534) (lf 1153042460818767892) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 10625473221738958618640) (lf 1026932874152804428) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8338874188302428700867) (lf 8412643134799017001006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 8117234002149041668108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 103366442352672) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3391851) (lf 990893084903178288) (lf 1187975)) (node (lf 11745452195) (lf 918833285130780700) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 9298122895628379537484) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 7305631307199385174030) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 138546786828295) (lf 118760008024152) (lf 3288473615)) (node (lf 3288719377) (lf 9371729702649489375262) (lf 3288719377) (lf 3288719377)) (node (lf 14430134419) (lf 103363623280654) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 6493992585651732906004) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 1080959575597105157) (lf 1153040265822011472) (lf 10805780629)) (node (lf 101716906541208) (lf 8855274919476792344620) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232641437727) (lf 118759873077336) (lf 52232641437727) (lf 52232641437727)) (node (lf 3211529) (lf 855780696290361366) (lf 3211529) (lf 3211529))) (node (node (lf 55528894275619) (lf 1135020364855738446) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 9372080992216517935150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 7305631306099873546252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 972881983854805024) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2885787659) (lf 3408249) (lf 104465416568880) (lf 2885787659)) (node (lf 11068532857727317475340) (lf 927853678659469340) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232238784527) (lf 8855464089352839921742) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735087) (lf 8560081961807954444302) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027071633) (lf 1080950780913909790) (lf 118759873036376) (lf 14027071633)) (node (lf 1080961229026328744) (lf 9297996769550045495326) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1531274456344330260) (lf 1022425977131155478) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 1024123) (lf 972878684514615316) (lf 1024123) (lf 1024123))) (node (node (lf 51129505521685) (lf 1080962875541815348) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100906021037) (lf 9298122878036193493036) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248690337) (lf 1044959921273897028) (lf 17248690337) (lf 17248690337)) (node (lf 3326229) (lf 990896381693231126) (lf 3326229) (lf 3326229))) (node (node (lf 125906229502117) (lf 1080990361923141637) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 8855364995867386429492) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 140749837533196) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260741) (lf 936836689732173856) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 1153040262600785952) (lf 155659)) (node (lf 8412526040113757855876) (lf 1135039056419192944) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 8855464075059188760628) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110461640) (lf 103363489021964) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 3539321) (lf 1153029268558086192) (lf 13624254603)) (node (lf 95119232770189) (lf 1135019264605519900) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 9298239990318203011150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 990893082621476878) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 1144001175226662917) (lf 17181409374) (lf 10134659219)) (node (lf 1466419) (lf 8486421095098641645598) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 103364831240224) (lf 52232775720983) (lf 52232775720983)) (node (lf 208915598884972) (lf 882808890990297108) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1279072873654419468) (lf 918836587491065914) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 138551150198956) (lf 9371972904725949218860) (lf 138551150198956) (lf 138551150198956)) (node (lf 140751985574048) (lf 124807858077766) (lf 140751985574048) (lf 140751985574048)) (node (lf 3293463) (lf 7674737329858134196246) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3391829) (lf 1044936279626416164) (lf 1335443)) (node (lf 7046766631) (lf 1026907583170199580) (lf 7046766631) (lf 7046766631)) (node (lf 5167996939) (lf 8412643141396086767674) (lf 5167996939) (lf 5167996939)) (node (lf 109412288176133264657432618) (lf 1153035863212032012) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 774698310208405636) (lf 3539327) (lf 127555966795880) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 1144039658134208540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 9372026978707803340900) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 8117459183229922230286) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810731505810817156) (lf 1026915282100977708) (lf 8560181070686570725444) (lf 810731505810817156)) (node (lf 1387137825643986964) (lf 8855464062964560855070) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076770979996205891734) (lf 124807187660848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139544861982818492) (lf 8117459186528457113620) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10671546511) (lf 1135009369000722437) (lf 10671546511) (lf 10671546511)) (node (lf 21475229728) (lf 7896044228741662457902) (lf 21475229728) (lf 21475229728)) (node (lf 130307766132933) (lf 7674485122781442850828) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 7674584212968361459744) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3457381) (lf 140750106181670) (lf 581639)) (node (lf 3154485291) (lf 810743593928343580) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 9371981919621785370682) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194605) (lf 855766402102116366) (lf 7584194605) (lf 7584194605))) (node (node (lf 113810124955787) (lf 117656804573212) (lf 1044949475108126800) (lf 113810124955787)) (node (lf 131404458746023) (lf 9297933719155262193694) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948557) (lf 124807321583628) (lf 16174948557) (lf 16174948557)) (node (lf 9445818463007429755056) (lf 675621314274443284) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 837765197262700590) (lf 1153035867104346182) (lf 1253401)) (node (lf 9002839869819446395028) (lf 9371729710346070769708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14765670602) (lf 124807724597316) (lf 14765670602) (lf 14765670602)) (node (lf 17249050865) (lf 846764700942467094) (lf 17249050865) (lf 17249050865))) (node (node (lf 2617548835) (lf 1080976068271767559) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 8855401021365870575662) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208364209366475784230) (lf 846759202713157644) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3391797) (lf 140749837697056) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253509) (lf 3441009) (lf 882808892869345328) (lf 1253509)) (node (lf 6862972516324592599178) (lf 1080962874132037660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 9371972922318135263308) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 8560009904213916385294) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 783713205641134110) (lf 990899682778251332) (lf 3288604689)) (node (lf 7583703081) (lf 8412526032412612132894) (lf 7583703081) (lf 7583703081)) (node (lf 5973368853) (lf 675621314609987604) (lf 5973368853) (lf 5973368853)) (node (lf 16980549813) (lf 1153011674492731412) (lf 16980549813) (lf 16980549813))) (node (node (lf 14564139161) (lf 1135002772535476270) (lf 1153049061915164752) (lf 14564139161)) (node (lf 172631513325618) (lf 8855355984270085161004) (lf 172631513325618) (lf 172631513325618)) (node (lf 1576329145188270110) (lf 127555966140515) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 3195149) (lf 882806692101259286) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414891845003001860) (lf 1035945571099918422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 8486340042399976734772) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 846773496364531724) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375425) (lf 7674728328156437577760) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3457357) (lf 140748226543648) (lf 548899)) (node (lf 96218610196643) (lf 1144046255808168048) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564270279) (lf 9371981916323250487348) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110232232) (lf 990896381022142476) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1400971) (lf 3391869) (lf 1153035865627951152) (lf 1400971)) (node (lf 130304007577765) (lf 1035941170838618140) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967751) (lf 9298185951520720978006) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 891816089842401294) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237139) (lf 783720902222528556) (lf 1044942878441013316) (lf 1237139)) (node (lf 417827) (lf 7896134291938117009438) (lf 417827) (lf 417827)) (node (lf 12617996333166656897094) (lf 1022431475360464928) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 208915598770268) (lf 1044938477575929876) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 52229017165839) (lf 927843786880041018) (lf 52229017165839) (lf 52229017165839)) (node (lf 140200551866543) (lf 9298239971626505338924) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 1044959922079203408) (lf 811075) (lf 811075)) (node (lf 3473693) (lf 1153035863883120662) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3424599) (lf 8117450188125295378468) (lf 1089541)) (node (lf 11342766245) (lf 1144001175226662940) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 9371873833230728282170) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 990868890144440332) (lf 1941675) (lf 1941675))) (node (node (lf 918828891648401540) (lf 94567060045852) (lf 118760007991384) (lf 918828891648401540)) (node (lf 11142328842871013457958) (lf 1135039055815114780) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12396576851988690042896) (lf 9372081023002843512934) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303419347153) (lf 972855591146553358) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 98966248267908) (lf 1080958477495304236) (lf 8560226106682844512324) (lf 98966248267908)) (node (lf 101716973740197) (lf 9298194927933650157598) (lf 101716973740197) (lf 101716973740197)) (node (lf 729175) (lf 104465416806448) (lf 729175) (lf 729175)) (node (lf 1720444884832075870) (lf 936830092662407188) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 855771900802154638) (lf 1144016568860000314) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97322144410151951708749891) (lf 9297996778346138517550) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 134706081079461) (lf 5903624713299868942348) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244331) (lf 828759099197227040) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1630343) (lf 3408231) (lf 1153030367398641702) (lf 1630343)) (node (lf 3154468875) (lf 963865983540641820) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947084) (lf 7896134317226884448332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 675618015739559950) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600770206283894702214) (lf 126450682527751) (lf 120958627856476) (lf 7600770206283894702214)) (node (lf 8781505959783715651726) (lf 7527055295275178770462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855378520966094717072) (lf 1022435872064864268) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023669) (lf 846764700808249364) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 927837189676056622) (lf 990900775981645894) (lf 2214797333)) (node (lf 20804157462) (lf 8855247897879028072492) (lf 20804157462) (lf 20804157462)) (node (lf 8389369885) (lf 17181376635) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 8117288050842128351254) (lf 3227907) (lf 3227907))) (node (node (lf 12013838499) (lf 1144026464598868044) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 8855464071760653877294) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 1153003977374351372) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359031) (lf 972880884343177248) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384593) (lf 3359091) (lf 990895283926433840) (lf 1384593)) (node (lf 24741897609229) (lf 927843783054671900) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 9298239989218691383372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 7305658328797149446158) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 963857187447488519) (lf 990900782289879110) (lf 10805715087)) (node (lf 97318524526737) (lf 9371756724247253647390) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241853509) (lf 124807187431444) (lf 6241853509) (lf 6241853509)) (node (lf 17114783959) (lf 8117360107336654782484) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550660235) (lf 1144009971924451374) (lf 140751984640088) (lf 12550660235)) (node (lf 12685107379) (lf 8412643133699505373228) (lf 12685107379) (lf 12685107379)) (node (lf 14832836769) (lf 124807724646468) (lf 14832836769) (lf 14832836769)) (node (lf 3211535) (lf 140749837615126) (lf 3211535) (lf 3211535))) (node (node (lf 125905424130211) (lf 1144031962157006934) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466154191170060422) (lf 7600977391653600460852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 8117360102938608271372) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522881) (lf 1153029267484344352) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 7231916400593078714404) (lf 1335429)) (node (lf 783718705347707014) (lf 1144052852877934716) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 7600977394952135344186) (lf 15638012101) (lf 15638012101)) (node (lf 1007725) (lf 8117450174931155845132) (lf 1007725) (lf 1007725))) (node (node (lf 42333143965709) (lf 3506557) (lf 140749300285488) (lf 42333143965709)) (node (lf 103915460010125) (lf 1026938369496236060) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 9371981935014948159574) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913457) (lf 936853185627815950) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1728659) (lf 837764092583575559) (lf 140751448555600) (lf 1728659)) (node (lf 12148170899) (lf 9298086841542593069086) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1022424878559035428) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653501) (lf 972881983049498644) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1288081172622204942) (lf 1035930175722176517) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 139650796044462) (lf 7527082325669036064814) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859779) (lf 140752723837016) (lf 1859779) (lf 1859779)) (node (lf 3490079) (lf 990874387702579222) (lf 3490079) (lf 3490079)))) (node (node (node (lf 565253) (lf 3244383) (lf 140748494979108) (lf 565253)) (node (lf 11879653541) (lf 918828887084204060) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 9298122885732774887482) (lf 1663171) (lf 1663171)) (node (lf 1859787) (lf 5534689832924518449166) (lf 1859787) (lf 1859787))) (node (node (lf 43433863667727) (lf 95666571690012) (lf 17181425848) (lf 43433863667727)) (node (lf 105015240155307) (lf 6641602572536254922782) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448525) (lf 1022399588180606988) (lf 14027448525) (lf 14027448525)) (node (lf 141303419314353) (lf 140747018584078) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84023517438318590189256710) (lf 1135001673158066220) (lf 990899676470018116) (lf 84023517438318590189256710)) (node (lf 134702859493557) (lf 9372080983420424912926) (lf 134702859493557) (lf 134702859493557)) (node (lf 729161) (lf 1022438073504071728) (lf 729161) (lf 729161)) (node (lf 140754603131118) (lf 1153040261795479572) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 2214846481) (lf 963882476215304197) (lf 2214846481) (lf 2214846481)) (node (lf 13624729795) (lf 8855355985369596788782) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 7305577262904345001996) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 7674638256163890004000) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335897) (lf 3309929) (lf 104465954111536) (lf 335897)) (node (lf 11611234467) (lf 1135002771930857500) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 8412679180088710447180) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 828750301896114190) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 131948911755271) (lf 140753059119208) (lf 1187857)) (node (lf 3288719405) (lf 8486285987109820284958) (lf 3288719405) (lf 3288719405)) (node (lf 679955) (lf 140752723214348) (lf 679955) (lf 679955)) (node (lf 2023651) (lf 7969714097152671875092) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 1026916381478387758) (lf 8117540284307098763344) (lf 10805780631)) (node (lf 101716906541208) (lf 7896044227642150830124) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353229) (lf 108864268427334) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 747680007824130070) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 1080977169192976462) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 9298194936729743179822) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 828750301761896460) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522871) (lf 140750106132512) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646761) (lf 3539315) (lf 891817191635730480) (lf 1646761)) (node (lf 11068532859376786292772) (lf 1080966172666970140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 8486466157483194499150) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 855780695753490446) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 1035914782559158277) (lf 114361826525264) (lf 11879456909)) (node (lf 132503030833321) (lf 8412553054010376405022) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531274456747098180) (lf 140752723279892) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 3080296) (lf 104465953882132) (lf 3080296) (lf 3080296))) (node (node (lf 1532043) (lf 1026919680013271092) (lf 1153049062720471132) (lf 1532043)) (node (lf 855787295844221098) (lf 8412679162496524402732) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17248755921) (lf 1022435875822960708) (lf 17248755921) (lf 17248755921)) (node (lf 3195157) (lf 990895282181603350) (lf 3195157) (lf 3195157))) (node (node (lf 99517413531813) (lf 1135032459349426276) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 9298077846437966217268) (lf 4899528773) (lf 4899528773)) (node (lf 7584161865) (lf 104465953816588) (lf 7584161865) (lf 7584161865)) (node (lf 3178821) (lf 1153030366995988512) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 104465954013220) (lf 1597575)) (node (lf 1035923583015338118) (lf 837756396002066460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262142083443769540) (lf 8855355991966666555450) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909387) (lf 891789698342109196) (lf 909387) (lf 909387))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 114361827262544) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1144031961552699420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656526) (lf 8855473108646722584676) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488510795824) (lf 1044939576684904462) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1946361877) (lf 927836090164428844) (lf 140752253861980) (lf 1946361877)) (node (lf 1482805) (lf 8855401012569777553438) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 140752723427366) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609204256988) (lf 140750240251924) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12819112095) (lf 1080966172666970117) (lf 12819112095) (lf 12819112095)) (node (lf 21475229728) (lf 9297969756748374245422) (lf 21475229728) (lf 21475229728)) (node (lf 13134568226422340206660) (lf 5903597691702104670220) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3277089) (lf 1153049058022850582) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1613957) (lf 3514795) (lf 1044936279760633894) (lf 1613957)) (node (lf 15637815465) (lf 1035922479140667420) (lf 15637815465) (lf 15637815465)) (node (lf 51132458688525) (lf 9298185936127558189114) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941613) (lf 666610816484802574) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044590043142) (lf 112159112134684) (lf 990900782021443654) (lf 81605370723245044590043142)) (node (lf 105015240155279) (lf 7895981169550786134046) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948559) (lf 1022413881831981068) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107210014896) (lf 846759203250028564) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7895918115861830975622) (lf 810743599498428462) (lf 1153049061109858372) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 8412499018511429255212) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311374549144) (lf 12617973859) (lf 119311374549144) (lf 119311374549144)) (node (lf 140204243271870) (lf 140747421237268) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805829785) (lf 1026932871938015239) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 8486430111093989425198) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 666609716973174796) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 104465953980448) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253511) (lf 3457387) (lf 101166881685552) (lf 1253511)) (node (lf 12550791339) (lf 927840484519739420) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323589) (lf 9371909871923351961676) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 7674566188674247294990) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 138547525812252) (lf 120959031279708) (lf 5435957263)) (node (lf 7583703087) (lf 6862999530218191224862) (lf 7583703087) (lf 7583703087)) (node (lf 1728707) (lf 104463134908430) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 828752501322055700) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 1080959577006932014) (lf 990906273539784784) (lf 12416393365)) (node (lf 12416516248) (lf 9297996777246626889772) (lf 12416516248) (lf 12416516248)) (node (lf 69825364418591) (lf 124809066807384) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227913) (lf 792716004097916950) (lf 3227913) (lf 3227913))) (node (node (lf 55528357437477) (lf 1144027564110495822) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 7527109350565335220276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 7674566187574735667212) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 990896382364319776) (lf 3473723) (lf 3473723)))) (node (node (node (lf 5033271307) (lf 3424633) (lf 1044939578966605872) (lf 5033271307)) (node (lf 11068532859376786243596) (lf 963882476215304220) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232104534031) (lf 9298185947122674466894) (lf 52232104534031) (lf 52232104534031)) (node (lf 7449731119) (lf 1153018271159943182) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 1080950781048127518) (lf 140751985410136) (lf 14027202705)) (node (lf 8855234388183685070992) (lf 9371783745845017919518) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531274456746983444) (lf 1022435872735952918) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 1040507) (lf 990893083024130068) (lf 1040507) (lf 1040507))) (node (node (lf 51129505521677) (lf 1135006071070359604) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100905971885) (lf 9371909854331165917228) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752254075088) (lf 140752723673156) (lf 140752254075088) (lf 140752254075088)) (node (lf 3162391) (lf 104463671738390) (lf 3162391) (lf 3162391))) (node (node (lf 6641602578041397330052) (lf 1080990363332509798) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 9298086853637220974644) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659625) (lf 104466222252044) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342661) (lf 8560226086891635212320) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p40233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc412a82a2a5ef1f14191522786120d32159c6790416489c15952e580b64b9405052f58d0a12fc35e47d98246236a1b2c701049a22743ec8364a5e700e401e86bf0c6a0a8a978c6810bad4bbe8db87e6a5db21ac42352eb8cea170a3afc8790ebe016a3d0c823037a1f943d049fb896627ec02d52e9908a220444952e78a3a06ba3bfc8890efd4b560b192d490e3224443886cca5b306f496c87828eef222c3bb52e58ece1d72971c105026d4b860ad813ca5bf0fbc25152dd899a01e296dc34f11421f4e44087d290e7220443986cc8f8f22443e3476d91121db296cc8790f39488628792210b851d9e4458766a5af059496ac0fb00f14b4e07e8078a5a30efc27b52cf80b607943d2875ca59b46643e852cb80b612d44fdc75f10f2207a3d3c8790f4d27e64fc89fb00f14b260798078a58f460c1d052c582ce01e2961c2f10d0e0b3a960c4d907720faa95fc22903c54af634784330e7e4aee36c85468e171944385525d8d22497295cc6ed0d121ce2396c7010e5920be440882ea56f15542a352b581fe01e23f1c7f10fc54ace3ea885390d6214a958c24922f5226e44d9230a55f46dc44652ad8d3a0b5416552ab8e020d928bdc70122f54aa603b8304a54f1c8436a8376a54b492431e4815913a2052911c58d24454a8e07880cea54304d41aa529f87ae170a94ec23d06c14a6e04c83c108a1127625c849ca5330b5c1d25297885211aa94ac41700f11d863b0805aa5270e3c39e52918b9e1832947c6590d79217e33791ca8c4f217c313528d8d061cda934c65b086649a2945c5550e464a263698546a50f04d47ce52858dde1cda941c6fd0e5949de26f802c911f0964332927706ed1d463a8888ea50312a434f527f84be18f293ec0cb093d49ee12f838f0d220ddc93cc6db0e7d1cbe33d872ea4ef1b5439352758d061cf2939c88f11221fa2938c68523e949be0878144a4db0e4439f4301847e0bea17ec30100de0bf2294c20b208d148e29486d90a4549ae33e9230a4d31a1431e5267886a10c401647058dfe1c14932c7bf0e55498e1f486f10bba128c24c82c501e60332395c6ff0cea1caa2e3c58d0b8d49862ca868b07d21bc42ee525f8c9e1c3a92ec38f0e71496e11a822f0b6d216e2ca859904311d663ac885b0c4d49660488175086e00b292bc42f085600b292ac6e3077702441dd81170059494e1be86650541494604982a2a49f0b9434e524d90a22282925c7591136472a924c5970b3200b2923c55b2395203e435880ea48b15643318724a487108c04c844ea4831a7491fc88f1122219291ed18110c548ee33391f4a47319bc918523785ca1a7a91ac65f0c7948ce2c986e50cba16da918c6ff0e5548be7f18f1f02f6384a916c0cb04be0e34167522b84be0b3a914c5930cc247d23dfd21111351d5e3ab87bea44f17143dd885191022142912c24705b20aba1adc35b0c4d488e1eb85c6a443214c4358830a43f129434f521d909a1d64446921b8c86486637e8706a42f134c28752138c6218a49095215894a1a6a909c6e50b6d484644e888c8f7b21ac3de520f8f7a21ac451520d842e1a3410d520b809a085c34691d48ec321843b0520987620fb21a5c03d045e072c101434186821b541a55207809a08c415d8216814f00e414880a68217043408586e2a40b0c4c1bb52038d0e02bc0538659010e098431e50058db61b842904ff9a40640142038ff8a40710242028ffea40300ec0af8078a3ff16542e8863ca3fb072c10081ff0dd20d128fdc1cb040147e602783b708520faa7f6d1f91fda0ffc7ff4fe59fca0fe41fb8fe69fcb3fc41ff8fe4a3f3101c2018fe6a3ef102c206846aa3eb096431e51f3885218f27d6c225045a3eb28f3c04d23cd3e86116822b1f4147c6026823300f147be1ca86910731049e084815f024d47b68eb80a923d7095433391e9885a18f28f3c21b00560fba8f2c1630385478e027841100f140468088699200147862ca86ed0dc5477e14b91d6a3bb475c05486670541476e1b68178a3b303d40e151d78072029a3d2c88b0f494756117804d0396086a8e9c2bb00070134118821c8003002c001800100b60f643ad8801911220028e8c4c500f1473e0f08752a39b19743728720a3971bfc39851c9883601e28e3c6150e1a471644687590fb221bc1b286230d99185630a861b23871b341b2887311021f728e0c10702591d4e2a683c10132162c2d188450ea61ed63da880d237f46543128450a37b1a4c25151bb82da05c401651b9886e0fb28dbc89d0fb10dae37f830d06d6466c39551b58846113a8d9c3e3005946c686c8dff0886436a8cac653232946462c5864d232146be18983488b6b164c2da51ad8c5e1c9a8d5c78310f21dc28d4c1d905aa09da1b4c6ff04920da28d3c8a7074a1fbe3ab87eea34b04d40ca51a3878e00b28d0c4d9233f10cc2a3519d8ca21c1a8cbc6ff0e591f6e37f91970eb222348c787db0ea2227c396519b913e466644887daa32f1bfc44d872ca32b026413e519386160d928c8c1e10b45463e1b4861b0e0d463620b860e90371db4444881aa3171bfc33e824723131cac42ec627113e0d6e448885c86b30d6c0398358a30f193c383518585ae19f41d0872b23071f9c8c0c89d11351d563aa88a4a2ff02640c2517d89b2151a8bdc30d06c9182603680730609181e30380770c11) (ReplayFast.packedGroup 6 0x4a7c9c4c6f5270f20b443d4ff7a00e3fdc2848f52a70b214c94f53598cba4d629c1c08901994e063a8887ca6ff08e41af537d821e4dee0ac813ca6f313042c353778482182a9bac33306b14dce2f186f6a6e30904307536f859e0b4412e821aa6db057c095536b84be0dda9b4c08901a94d9e2aa91a0a6cb178c9b1c64b24c54d862ac8584a6bf07f41a1535d878244ea9adc74d0edd4d6637285b4a6af1b9432e93558aaa1c7a9a9c6630e3d4d4604492a2a69f0224067534d821e05e29a5c4b7085212629a4c69125094d1e348873ca68b167c9a1c4f7105621229a0c1b3200d4ade21992b6a67f4abc8bd533981e6034a99bc68f25094bae2b58546a5cb18cc39b52e3846e081a96ac23f0c154afe087813c89bb148c29084dd0279498e1e0859ea44b09349555221847e183a747c3d7016e3a3a901c0f101a547f61238626893718cc24d51ed87620fba8eec68f0e6d471e3a5874ea32714bc37a518f8d16498a8c2c0472671227601892e491231bf48e3488b80924cda21ac019086922262c69220910300e4901487f807a47f243cc03923d9185e01c91dc8c2b185c30a48778dfa463a43ac6ff23090ace2c682b28ea7194c3a947318b1a1cc2437c701232521ae02192e290d316349754861847a4b5242cc035257d1c2e37e870a90af05641ab484d8ce64892421c08323b5167e2c5859e824b00cc09245c38b1a170a0f2c03503c9079e01a81e683c700d40f143c3806e0f0a04fc031013d026e018809a813b00c404e40a18062028209bc043026d02e602080b8817b010405e40bb808202ea05fc041017d0836022820c83d300d40f443db808e0f6a1eec04707b90f6602383d887bf011c1ef45c58b1a17123d9c8910f651e36448878c904f2244413483f9122210a3b2c89d0ec920b644e884c9043227441647cf913a1f3a3c9c89d0f251ff643087fc8ed721843b5477390c21dca403c861104120164308806802321e400847fb90f21fea3c1c8790f051de643c87788fe321e440247d78fe21f5a3e6c7f10f9920ce41f8832905720fc4154811907e20423cbc83f0f2d1e4641f87908c4f21ac313476390d61d8a422c86b10d120f6440887e8f9322043e44829910220a241dc88110891f963f2883c8fff1f943ff48358fca2162411c7e5104520263f288088ff320ec42b47c390761f0a3d4c83b0f511d36445874c8feb222c3fc474b91121d2a3f9c88910691eae44487aa8d9b21dc36647af90ea1b323b2c86f0d990ebe3fa83ae8ec71fcc1d742538f5e094a02dc76500b51d763b1805a8eb71d7402d474f8eb6016a008c74f00211d363a68010a67b0f04325845101260a9c0ec85a28e5f1bfc39743678e020d9a386c6fd0e19461e37e91868b43162c2d045a38b16168a8e7c653239d46e602791b88917013c245532b80924caa261c65b09854c862cb9320a5c3012c97052a380924a8a978c59525e14c7625c931ca633196498c530f8cb24c3a960c04f25814b0e12a92c2a5271a44949520b845e482a906c04d2419029e07b80a6a4b7164c92d5209809e4822929c25924a548b6349922ca4df012c93752478cf6491a8fdc22f23f5049e01d8126a3bf020c8ef4217809a085a10cc04d0431086e026821a843f013410f43ef809e0fba1f9c04f07e50fb602783ec87d7013c1f543f1809e0fc210ec04d0439080601e8200815b00e405640a9807202a20ebc59903ad0ef62cb83bc825b00ec0964129807604a2068c04901a1035602480d48bbb16542ee51c18076470209fc04b027d05060258140828b012c0a241438096050a069c04901a5033602480cc819f012406740ab807202aa057c039015d04ae01d812a827b012c09e412f807604ba2dbc5930b6d16ee2c985ba8bb716542ed45d98b2a17622ebc5950bad17562ca85d483ff00f40ff4207807a081a101c03d0405081601e8204879b00fc1e643cb807e0f2a1e8c03f07a10f3e01f83ce87a700fc1e9519d8dfa46722dcc5930b7116f62c985bca65b012499652f98cb64be242dc04d10b54cee2a985468e971d2c008533981d60fe44fd5337819a022c99ac08d0c794cce02d81250eee1d72998c1351f3d4cbe99782df05ca2d12997cbd905ae2e3a1dcc3ef0b2e0ee437148198c72099413186e30eab136c26e802c8e6319d42e244878dfe19ec24387310eaa2062996c0f3091a4caa245c48b23714cae04680cea653012402682cca64f4c9c2ad856116414c9e58b93258abe31ea96fc04f0a4545ce2c5858d1941130e17c84c2a0973a84156904aa06745cc819859d226d10d6012843525bd4c8e7078f1902f63f7a990c40f082a0ef298fc16706ad4c763428429093d36fe98e817d02fe36fa98ecf3902f638ba98dcddb1da206047ef4f299e5e38fc23d8f28a22b3a7488a847b22254c6634284b90d85130e34284c30d854c5e8c08840a62b163433c820b0b891c1e37e8706a627192490c531184b20a8a3dbc86b0f6d4c3e01c803f098e11d2986c685097e1282985d18307454c26126917a8e131bf43845193849a464a140c2810c794c1e34284bf0d85484634086be8e0f1c1c44dd2111135205e4358816a60b22643f783a0a4cb1bf493287068a2f145c37152fd83c24bf2981c30b06454c060ce91e4a5ff4acc91352fd8c9a162c18485a125f70c8c423c84710d61f2a97cc039007a)) (q (ReplayFast.packedGroup 6 0x17b42c58a310c8a1a5417e909905ca181c84995630d3a21943d9835b087e09ea84cca310d2a0bf41729098aacf189c3d75565a90e48c2ab1c66f27822962ab0c2690d2a0dec17e82e52abf0d64831537983824de29fed4b706124ff2aaec45110222122aadc23b040d556620b83d2aaaf0c243b255558e8e4e72aa9c74726a955463379188aa9f0f5c923855b1146205c241554da5624bbe97783a0aa970b941d0554984924aaaaa3c24914615516120835eaa8719bc2f69521aa4248c294bc4b7252d55062a7870ea34f06cc8d39230aa7f153ca9d553d862646bc1a1815f025154ee321870eaa7307f433082a0aa6f20fc4325535a95a2282a99c42d0a8d54c62f6952f8b4254ac37b552d8bda167aa95c83f10f94ed69da8882a89f4bb4a27552982e60e72a93d23d23955496189952389b21b8aa0bc661282d548691e869aa9cf539c1e5551f87de0fac8fc946e8227044c08886e2aa3b020407691d701525314066951b88521a4ca7e551981de06740e1447588ea18b4236551788d2116c31e47a181d21e84257551582ba04a2a89c5c10419544633085b6aa1f0564119835ca3e70f3c1e5865f23e5543601880e50e9d542e2e5851b07dd54260b180ef2529541e30795058caa1832a81c56d0ad61b0a7c5c6e90b79128640487888937126c25047c3808e010c7c547a38d121cfa2f7c75d0f860baa2f0c045006a071c2f0820d0f561e8c3a785ef03c9515e0399456aa031a441c9873ca9ff18a43198470a9fb199ca1e52cfa36e1f9c1d145e78d3245e22f0c0350bce178496754fb82ce0d7aa7cc4d90a4153de08792e0a9eb041c09452418c864902a79c3fd0ebd53c603b83029f2b04d4a3b8f94a9df18b431d82a0a9db19943738726a9d7115c232863ca8970904a2554e9885a11c2a73c4b707d5539608a86e2a9c708bc10b54e1824a001c04d54df8a3a0502a6ec1090251536e2e7860e8b5b16b41e754d988ba0f2aa6bc56501761dcc41c54d5810602a2a69c3eb29a30fb4a67c6f10a4953363d587a28edf01ec05d809d0ece1dbaa65c6610c7a0a1c2db5473824a51cc09b54c980f602f2a63c5ab079d531604080ed019d530e8c09230a3131c043649188a983228c91846c98d9252fe918919b255552f604280f9015152ee11b8202a483490438654b984720802a5bc30906454a5601f9294a96b101407489faa9670e5c0658398a96313dc413887ca95f4abc95854ad907a1bdaa55c6f7110621ec97691810b3e52a63099230a94f1d9443d54a5861a2242a51c0dd01b63edaa50c15f066a0d82771c0e901be3952258c033006e00d477144ad895a0154258549f8d0a127aa4ec07500ee0d7aa47c06f291d526e26c8524a9331bdc441887d10a61d442e186132431525e0ac835ea92b1f943c454938e56493443454918db61b84292548f80da0d7aa46c07506bd47b620591eca917095c31e54898e564dcca43c83d1141521615f80f105f5520e324865116ed52062698870a8ff0584097547d9826329c8e78b90833304d40cc847b0a2951ee3df8708a8f303d4057547782ae050aa3ac0ef01a551ce3bb8780a8e30e940c282d501260a92a37c68b0c7951b63e787c4a8d703b405754698246519e3e48324a8cb1ecc3f45463861251860918324a8bf2a6c0918c00a8bb08ac3b0541f89a6507aa2dc64b286d51661858366a8af01b418154558cca0df4390545386120d3aa28c8a5232d513e0ec85a0a89b1a2c37883e90ba9512e20e8610a89307842d054478cfa472aa22c6e70e41510e30d870ca8830954152543f84aa0b3aa1ec2550c7950ee0f08322a827193ca0954398d220e3c39f54378782168aa1ac1fd069120661898819240950ce1b786e2a86308241a9542f86da3f8aa16d2670c794d7e374935ea8571c343df9196a7ef1cec39e86db27ed50a637886e2a84f12dc21493c58d164f12a12c65f28471ba42da5421816e0acaa0fc1350a5e1442a02c30d2809507629784f6a83704d41eb8514a833055409e541783fa16daa0ac20b055d504e3288b66a823493498a540f84164c54959d2b3069950362c68872a3fb19fc8fe540b8bbe175aa04c0b70cfe0ac2a03c765111950161848be8a80718ec1525401861a0d9a9ffc15b02854ff63e686cca7f708cc10e53f98bbe16da9fbc63506ed4a960bb817506ea4a9292ac7350e6649548fa53f585ae0e829f9c16306bd4fc61898344a7df1bbc39f53ed8ac21cba9f5c6e3063249627c9cf9303163aba9f4c15702794e3e269938ea7cf07f433085bca7cb0dec39353e38d2618f29f0c83d0fb94f7e26984f6a7bb0db41cc53db84b20dda9ecc3130dc54f5e41e86f8a7ab227c3a8870ca7a7192438653d184b248129e7c08523ad4f36290856b09314f2e0f882a0a67710b499d53c98aa616129e3c79103094f161f48498a7870ed41e553c18dda4efe3448736a77b466c8cb53bb848a4aaa9dcc7f1103d4ede30991caa76b4bb42cf53b3836645fa9d8c5df07aa17529d1c5d50bb618a4346925b2746085a9d7c5df275b14b437a53ab8f7e48629d4c68d0ba94e9e09184fd0e1a4e964158896a747072c2db53a187620faa9cfd2af06cd4e762ac9352a73708d43085399846a085a9cbc15f06ad4e5603a83e10a764afc29153938386161a9c8c3d509314e3e297850ea71b1974372871ea717) (q (ReplayFast.packedGroup 6 0xbe436155d18b26165c1e755cf855a17ba97fd31504164bfaae6c8b3116e01e2ae5c2f704821afaadfc03b2b7d57268cc8366ab8f1c64ade47ab8f561d3aae1c1712b85571611c8202ab8705b49244d939b0e364c2848d00ab830bc435f55bf8212020c92455bd8c6e1b742a355bb8fbe1ef4a0a47418e824a32adcc6e50e4d505e3749416a523104494853b9880a11e41ec93b9095d56de314862f059d56d60e9831cab6719842da54df82b6537aad8c15b0a3a55ea948c2352521564e1d883ceaaf7103c29f55778ba6086aaa7c433093d54ce119821a94b3072c0ff4a518632098c1bb4a4d8bba4e642ea4a478b7a08ec2da4a1b82e604f245ac0ef27051a9e35986a70c7922c631d826324ee151a13bd57704ee29640b98a1b2a66293c2af9197113e1d448ce8a31114e1fbc450882f1146214c40b8a4714aa22d445893ab0c261864324864f14a2292c2c9842d24761a043428a53149a553c1eb91130b8e1224203822701be134c28785150a62062c2f783a6a7af465c289d3d7114109de5238a550d0654cc52782770e8a295c94693c124ea1b3c36d86d90dae294c1c8957b143628c432d91f50a5e04d437c887b0f9e20841a786cb0a260f5c2198a4caa67291c52a9533149a12fcad88a5904ee295c26c933b0866292c9e2864f14a619d4ac9553389b254ccad88a590cf609dc52b8709111a4604ad8923114b1492e925887aab63291c52a95af8e8a1c72ad6c239040d56a632b959786f65112363c1e127f91b1636386290d894a7e32c84c70d79444e2c6929e948f565c52c8a4709b2293c889839109c2051450d81352b5222cc45b8545254a18fc13b8a572b5714bcac69218ab531a3c39a8a4d0aba3e72889ca4709b2293c26f86d92b2e296439f87a30d1e294c1f98a4d07ae05cc50d855d2225569e8ce923f249d568e386938ba7021bd29c2c5c30dea0f5429685208bc308ac2f050db8ce216342f2938a948f291c527959714b209dc99d8a571496190c9c28391143604d4ad18a4d0ce212a4211855d21b61cccad2cf9d21aa498e0ac8142a1b7565c52c8a4f2676292c1c88a1b026a09dc52b90db2b4a18b431d9262ab4b151c2b8926f1f19568e13b8a570866151c2a4959f8a5e1c34ac6d3810df1436e39b91dd0cd6436c5265385ab2e29649c2866b0cda1cfc3768a52a70b291c527959714b209dc52b93852b1a29343478433257a1cfc2b886ed0932294c1ea85e52931563686d873f0dda294c2c685e50dee4e1c94f50db84ee295c32186330d12151c52985490b1a179486d870ca70b190cacb8a5927821cf4529868f0b1a179452690db2431463e416888ca1b74e1444a4a47948e565c52c86ef116e19ac33686710e7e49b45298a4d0b2a10cc0bb918e948f436cacb8a590dde22cc45b817502ee492437182772676295c525959f2b1a29342118a470a8e18b431d86330e7e498e1b6953324c5568644a88450d35498e321870d112a203c422844f0d3e024c16a82e5054a28c2523d59714b209dc52b86430dde1524386889511264bb442287d324c61a6c52385df0bca294c34485d72b370824913558d8c864684ac685492b35567eacb8a592676292c0ba81730dde12942548a4d0d1e477421991a1093e15b49c185252b3b01b409e559b8d3648fc38655998a5a149286dd59714b25664526933b21b612a452550db86321bbc45988b706de0dcc92c873b0a8e15c486d55998dde1a3c1b9873eab2f19bc13b8a570c8609dc3838a56ab2b07c4a9e559384ee295c26c95332b23226c386558f87d21bc4290558d8bbe51342f28a52a4c71ba452885ed24c5562e9d591caab131d4490c55878bda1bd2a99c54904ee295c2a595331495561633195838aae1c9aac0c3bf0b3d55fe2198498aa5f0784a97557b8ca255ec52c919d24ca224c529883d0dc61bc4527957d8a5e1be2abdc65104d247845299219112620f437b93730bbe17945288a550caa1d1434186bd0b6e1afc266823705f555e61ce8376aaef09dc52b5569aa561bd2ab1c6f51b334e1c2e1471b862e042c1a4427784ee1b94528871b1b321d0c3a387130e22296452a866f0bda190437b888325da21142cf85a10d3a1a6c92783bf0782076416a84a51462292ca77846a9b331c6c2aa87250cca195c52a8a3105fa0b9483a471b84ee1c5438d86e514a21b9c52386cf2ac629241be8a511462078432683090b160c8c3e587c50f9a4bb444385a30df213bc2728d990ec9558e18595630fba2284ab48a55251a2964abad2310c424aaaab4c30b0e02162c2f686410dee220c43e92ed0f8e21c42cf84ed0649558e18587010b16551e3e4883d10e60c9421fc4e70df109de21f87430e8e296452a866f0aaa55a4393827714920dec1be8a471462551cab195738bbe55c6927956f8dee55b641e8866aa8f0b94aa387eb0741551e3e494b684ef19bc91888a31142227c3db87c9233254d42ef85ed14a216dc0ec9303148e0dfcaa38a310c4a18641728276aad71bc42ea524f8c8e493aab4c66f0c7e199432e8a3114a20b94aa8c5ed0d3a530c4315547aaa20dfcaa35551aaa24aac323830b14620dfc523556383b207842db8a50887f10fc52a865726a955862fe86810d7942660df853d0b0d1c763419284887f10fc2aa8722887f4e7452593550cca197438e8a312ac22924380824914a2) (ReplayFast.packedGroup 6 0x419c83784172c8d01fe6f3903b03ce5a2480a8eeb0066014c08180291a5234942d5906d02a213cc27884e720ce41bc20b83cb0876117483580e5080a1d843ad875f113a1dec3b3881f04e609bc092809d064201fcab384b50ce212ba2d5c1e71dd600a420e85ab20de13d483394c72ca2349c20e802100360054013853f0eaa5394b4486db06924c7e98f9054a41b147c29f45abacea052408185ab024a0c7c82a876b82ce594a2d5c41d02061dd43bf96510ade3ec429f85010553590c83841e7ad124054775811f024652f4b4e8de7030241bc0878117022a3d6c154920d008600cc02980270052349c279967320ce11741e7906b0b3616ac07284050dc61d6c3d281e70ed55a76010801b01ea02a4b4b906d09e613c4833846720dd5a5e20e833ca97b047c0198053020600840148fb102f605f46f3906f021e5a5c7ad8043241a597cb4d906d2c8e419ca5e906b07fe1d843c295dd0a025a042b690a8a97b03e423194bd0c2d5a6e279967308ce419ab4cc35920a95a5e06b80e929aa118c83542a98ade41b214fc29f0c5e0aa2906c41d241a41b2b4ac56f20dd40ee0138047008a41a4948903aad2713cc27a906d0ad641bab47c16501fa5932b3dd67b1dd55a2677580292d125a3c83656918036005406b965100f15a26b28835f20a959460b39054ac9f143483844a189420f72906c4172d19014e0299054867b0594249410d8b920864343860e80af0c7c1ac4053844200a41ac831700a60434775833d069216b402b433d821a3bac0298359044200a4374968700ad04360298359062e08840138d27021a0cf4b2786e30ed740ec2e6821a80a70d641108027005241cc115901506723bac02982012d1241b490686670ed548361ac802720e608ac80a8221044e40ec10b920d06723bac02982012d1241b412a82a50052349c278906f2a2e1dae27983d120cd042e0ce951c80a7088483983590456405419c8eeb00a6015e83384f329f641b2029d073045640541ac81fd04420d7c013810b044241cc113903b043616fc1ac810f0456405419c8eeb063e41a47ad805900ae014c081802900ea01b40b38163079641b47d8843b0a125a446f3817b024a1dd43bd88010ed659441ee56918042475a948c5cf0435042e11080271a4e5a24836929102163bac1ac831706925a4483982272076086c2e981170dc55a46014968f8b5a5a362799066aaef141c838410b8442009c693815f02160d74b27957720754a469488358ad17085c81d52918da61b3c693832f0dd24054111822b20764a448395689844253eab43c417079d5a1620883eead07119c054568182ce107429f567f8036005420992d2acfb03d4054567b89e641b2b3cc21b207559de0c59675821e3d6ab39c4f30796419ab38c3b108160f2ab37c0e508860272b36c6ef2c6559ae1fc83d8acd3090403c56678336050ab32c07b01b202eab31c6550d7d598620783eaacbf349c0c4818b2a3a39d2b2ec10f0281596e04080ed0151596628683d8921715dc83a49099216242403c56578d1e1cf2b2ac57b20e9594e1208360aca3002c04e564f8446415419c9014ac4f0424b1354f3808e53cab26c015003601e20e7c1cf0639592e009801900f10cee0858128865f0cec19786e2ac930fe423c84aea9c31d9ca70564788ce0f2ab22c2410c190cc60958331067a1b8ab21c18d2bb9590634585d6a6db0cd49b6563f866a049a042c085010e18f2b1ec47d031e02ea2d6c4170b5929661178a58ac7711ec05d5639875a17041ed563783564e0a04fc07b0886027aae9c65b2ba558d607691d6892700e407a8078891b1234249863cac671a3c39f5613893610a424c94ff0d26584ab18d2c7246153b61bf94ecac5f0ed41e844958caa4bd2160c495092e18f215cc2b9058218f2b16c509026d536e138809e84ff01cc03a94da84eb09d430d827eac5701cc03b83cf005204aab14c02b004e0f3c03a812a840700ac101545d806a0534021840928b9589e0b0812883cf088c0e381e6ac4b090411c85b6ac47022c15c80d0a39303fc8e454d988265362b10c33d024d587e37386e50405587615082a701ee02a2a5dc6390b261664a5d80a900de03dc10182a0907f20fc427561b81124922a5dc6392975338e06d8ce2a9770a9ca5d82a4ac33110c07280a0ac0b58146be83ff1b1d585e35b8606ac2b03b4b09c0810199584601e8039054d582e31c86df0b26166436882a5054256fcb0554bb8b261664a5d560f82520d12b06c415079d582e1a28202a9eb0554a7a560987261cfaa46c5950b260904a46860ca7730eb49dc560788c602a2b02c407080635d2b01c15f29b95806a43872a999b03840748ccca9c31ddca7055ff998a05ec67755fd803201740544ce99a2233a2afdc3392b8957e611e835eabef020406855c78cca1b44ae385550e4d57d6ab6869cabe71e1409b53778d724ddaaf8d5d91b3557be037806d06c157b603a807706c1550e3209542abb3164c2ca95d8ab8f1b4433295c726a957ae0d181c2abd3057409753b98a0a4ee2af3c10902595766aec95e58bca17b455055e387f21d6aae2c5930b325712af0d1b70f89577e01080a8abbb052c09b55db8dae1b7429255d98b261654aebcaa90bc62a8a061c0c3093d575611d82a2a68b192c1e093449b2f35fc2798d969a2334342798d10aba7)))) (q (q (ReplayFast.packedGroup 6 0x5a36048808f0c79581e07c9606ad170c5401654e38396538ab44c6850852196431e55e1861621bcaf08324acff05d401652d382ae4b4ab3dc30d06aa4b349555679a6264e049b95677857203c444553df8a964f7ab3ac423089559ce172919d247e1a7ab35c2df0d39597e38694078612501ab2ac40d07d90b4634887370dae18f20aec15d03850b26168863505910ac633982b0aca710b433185472ca31b4c39355b98cba56e28d6d2050dce46b2b27c89f2c9b4664a0054c9a99211aaab3c55f2acd59062708546ac7707cc0eb446d88da11c432f9592aa1b54340cb557781de4d3aab3d197234a54363cb88a4aa170574a6e54f3804a00a40bc54eb81ea539604191d6a2b314bc86d514b849a0daa757ceaf22b211ec8a554c98cce475c23a54c78d021752444c3d70bc62222999c3ff075a11e4b2c51f9893647b4b3891f90d16127a98fc3cb2ce20ecc24c409da7420ec48f940538caa16da000d67500a6000403b850100e6027429f906ca41b0facb2083ee83cf045ca72409daaee014a03fc07b00fd014e02981e71f6215f483a407f81b20272029c1e71f6241ac029814d00fd41ce32f85b680a7014c0848eea9eb70a1c31e490b875a59aa154c4792cd5014e01980430002014c154890b0ec2101c839824120a9242e0f38fb11a4e039406f8de7021639d2154c78510d606240f38fb1000209ce039806f0385079e0218053020600a40a58117022a0424775803304e641ac07481e70ec21e14154427382123bac0a58103004209cc90695dd0efe1e64b499067000201dc01483cb08c2379c07081bc913b53ac0544809806e0ffc3b045ab881e01e20f3c3f5080e0fe483990691a4e0ffc202906720da531ca8586e280ff595483640018212043c0004057881a12441f54001800241b4775968d113a3d6c03f9073000241b40f38eeb2aee16ac7d88409121655dc021880900ad242e021803300a6040c209906b01d21d843bd8125063e57b482a480989e241bc204803300a600a4b39969b087611746f3906b01c25434a7988010ed2207c04e84b5001617941ee405789e241bc20480430066014c081802920d2102cb4d8de701c21d8482a877b00ae04923bac43b095d16ae000906d1dd600842d58de701ea4c7a2d5c5ab20d2102c44e8f5b008601fc839800120da10240f38eeb0066014c014905502c6593406b80ef0eb639d43b3890a8b573bac03f907303ce00048368f5b00862274a6484090066014c01395672666379c2d58e750eea41ac23d80df07be202402d47758042581a2d5c02700fe41ccab3889d000241b420481e71dd6040c82a85ab20ca0d5c0d2831f298a049423b877510020f7a999c89d1eb6010c03f9073000241b420481e71dd600cc029810320aa16acb3f835720d60c7c0729332aacf16fc2e09678a99300cc029802900e2035c07a80ef29e6379c73a8769121759cc03d843b013922767ad804300fe41cc000906d0812079c775803300a6009c44e90690a12242c7d8963b20ce559c06b80f501de03f4a79874f1bce39d48358771100211eca6483df05561704b45563b800259eaab3ceeb0042559c83596071bce06042b9906eac0f1184054556780fe41cc000906d03ce3bac2d59566a63f5a0c98f556780861024029802109e241bcb418de72a1a1dfc43594bd8312070a485d06d004205ec0be920d1216379c837841f00e25a0a44ec00120da3bac44e840b2d1922767ad804300fe41cc000906d0812079c775803300a6006c00a889d0a02242c7d890712ace1e143b080d72979559e0f38eeb2ace21aa485c02902f605f46f3969b20dd22767ad890b113a41c4ab3c01b002a06340c88fb11cea03bca5ec5ab00f1242e01483eb008601fc839800120da10240f38eeb0066014c010801b002a1e143b080d700f2242c83584911cea03646f380a908c64c7e278906e921703a42d58fb0913b3d6c000906d03ce040cabb81368003079c03f90731dd600cc029810300023ec444e9069081e242c83580e9080e4c7c087817b1eb6379c021965f0e9e1dfc09b850120aa059c29f531f80fe41cc485906b080e00047d881e71dd659d4019805320e203a4021818d25b31d84694c79f0379227644e906b08325a440008fb1113a41ac0108eeb1a5248360bd817d1bce41bc81dc0f92c0d34a6023805300fe41cc1fe81e71dd600cc3b0877b0206049418f931e913b011c029807f20e60ff40f38eeb006600047d880e90e9e1dfca79879d021e3d6c44e81b32c9e21aa44ecfb1037a09ce0c69070800341c41399069021e3d6c021807f20e62274835840702ca079c775803300a6349c28684790002105483383ad07b22004404874f2a1a1e2406f8de710d639d40c4951c800311e4286804300a6006c00a849300f2379c06b80ef2a1a000473a876d032258ea139c10f1eb6010c03f9073113a41ac203816503ce014c00d8015081e124c03c8de701ae03bca868e750eda01ec838819108fa02ea0f3ceeb028e053c0a481511f623d6c836905504e6079c833489d88325a3a139c0291a4e10549068113079e1ba41ae41e789ea5a5203fceeb003601fc0f3814f02a23ec4b4b906c83cf01fc0f38eeb00360054139906d083a5a5c7d8965100f214fc06b80ed0a0239d4b3b92d910d659d2139c07f1dd600a413945ab82c64152139c4f309e2) (q (ReplayFast.packedGroup 6 0x5c92991cfb30aea542c991410d821a0dec3a4482380b6208c25757878a9a02646f7410d82e604341c557858b6e16ec20583b10cbe0f2abc1c07100ea070a991d07b1dda3ecc278857b20f14c6e991931b02fa05fc6da5781aafa2a7abbfc5df03b216da086c36d02195af609181b3064a0e8c3e387e8821b0d64b5e825f0e321974372810cad7b0e7417e905717b72f6cb5e8b90aefb013c1f3802caef701dc29f5779a2b22f02b98c5e52e615dde07c94e4ae8347ec16582d3046e5d02bbad159191d36666cc86f6aee7129423a508985960b24349934e9cfb39f42409088aee35dbc18280ff0b015dbe304976d81f6070a954c609255214fa5edc2e505ae2f6ab80d7010a8d5dae2f28ca2aed31a3410a81d72ab6175abb3c091010611c2954c0712551432e8658eff09e642eabb2c04b009206babb1d6710b6a1044523575f8bfe08dc2db574b893610540ce8580ad7b0b7c5a352138aaa56e2086c10d0db24adc0bb920b2ec65d8403880772ebe0c14067936ea4171b643198546821b097c1be837b0cba1b942c9810d00e201dcbaa830500460c6437185450c7a1a4c34680cf0592482cba59212821b097c1be837b0cba1b942c997630d261a341b786e309be5d5c086975903ae07bcbad82c92d7a0c1407f94feaeb758d49a780f329fd5d6632e86e52416496cbac410d8d1a197437285932e7e0434bad803f0592012437181e702ee49dabb1c5930c7a10cc2168439086e5d841e58a590b795d8616592a305a55d7e52c85cd0b6d5d7680292e10a555d6e372865d2eaa4884b5d9212aeb3183c90957578796291e523860f0b69043652c810d24255d56b9f8077082e07fc2db57538cda17942e293870ded5d46323827aae9f19b42f29570ae93096433087a30d2250e4367974905964754ba6d25b0b6e5d2e8c685bcae93198414585b70b7a5d1e20b9220ae8b0d7c1a3574380e608cc094834683f707ec8ea82cb05a65d060788304a34707d48d1573f8b7a291c0ff573d90a6171ab9dc55f250540b683e8e1104e240b293ec69324f95ce62148659263a58d42385737810602b2b9ad6e12e674f84a005731a49e1d64431544f8bda1904aa8923905aa228ca2782a0ac1f0c4cb07572f8dce294418993d12c1f583c08491af29720d12b07c3132a7a080403982392c1d5cb634686f10bae177412084110c215cae32d86c2ae530d3415797278f7a1f529e5c25727955c9612f9204ae470b7caa85721820e04fab8fd263028605541a2571dae3655b4b70571b8bda52eab8cc42d0cb24a92b8bd313111a5c568db918122f65c4e3109230ae2310cc952570f8fd21f9c3a8918129524862a5dc67329755c3621c802cae17137c21b8546ae1310b491d5707807a01a401d806706be0d02526c02d009e2932b82c25f062608540f881d6ae071964216933b2e031b7431e56ff899a5352b7ec6f9074614b4b7dc1b10b01474626491d0adf319042f692ed108a54b4220869aadef4cfc90c56f58cb65bce12c82a0ade317b4b6c56efabda090430855518cde1904aa856ed8cde0b94b1856eb84164accb74c5e326295b9e90c888d236e45ec3108706adcb095432d863cadc710441f556e18bda1bda938c65b086649c2a86c67d0ac202dca8691caadbf136499d528b8aaa1c94316928aadbb55bc34e56db8046095cb0e552f8c9a17b4a9752a78cca096495356d98dee521ea439238a5bb132c96e56a1a4324abc4375549861655220ccc55d03313e560c48f9490bb1bfc42e55918c865642458c6430e0d0276205809c8663057c198426584ca22c2b05c62b2c15539e20694e6a997164ca6554b582a652d21dcc04f077159ce20296a0acd7190cb3954bb8c8659aaa0cc62b29751b2608394188c3b1874364487f845e21fa526c68914994b4e02592d2aca7155cb2954db81c6536ab1ec0df2c7958e62019638821b08d4086562d829a58b204fc0df013d572e32d95ca8edf03643b7550984825422a89c2272a25541e20e9506875f163c1d747638b1e1d8ab5ec0f72d795ae60ad96b8a35b0dec8d65291846a4a42b23c4152c8d5b5e3779438aa5b1904a9651138cee444aab0c6552ac15b562a7870aa947037ca514ee381d63b8aa09c643282521ae0a4886a949309dc52456af81da5abab1ac0812c69564e2059592abef03b4afb47a38dda1e8a9f3c6e927cd4e8620593a089171034245520b8396482a904c40b241147ee01e91faada71a4c06582d2949b1bb4526485d8b1a217439556cb85be5b2ab68c7d70fde0d3c1d38e898316063474456cf85be4c1490d568b862e5a2ab66c17b1de91166a7e845905455b2e977886ead930bc4a2056c78fc6226438456c583660e8aa22c37f28895b0e0d98fbcad83184c30d94bead7f10b48be52c5847a4b12b5ec237051a0c12b5dc23703fd5ae628f8140ad6f21c43e8834cac43057cb1056b5880a03ac3a756b381f202bab58c4190a7d5886b10833aad5f0204a6296ad8d260332b55c6932705176e37885daad53010c0a6875ead4f07fca118200ac47089c2ce81c703c94cd607880d12c464cd2b52c62d093d5a8e11e945706bd5a8623e84aead3f196c360569d81ee5392b4dc0f12705206e06c807b08fa58f440d84aead2f18d431d84a2ad2b03e423194d4ad270b0c31e56918c5218d4150568f81e603428e4c23f2391) (ReplayFast.packedGroup 6 0x54e47de85752c19398e7498e6306125af472b4f4fa0ca1eea77ed0a5031a063c7b192811d0139ce86584f109ea42e26a2c0d520be39ccaf3800305aa1a44a1f82590e860d646a2927b0f465d2430395d9216a596ca8b944b27a13a4e59982df15b539ce3a180d520be0d640018e631cae579c0918ef69cc7304416f8b9e9caf2abc16f8a569c8b456455540038e860354001838f20be0d6472295e724f61e8c14897490c0e5762722c0d500060e3c82f8e729c87398c7a781912011370e6e18f79031e39126e1c18d03163a4a3ddc7bb1b85390677c84ef1df9370e7e28f450322395a3ddce891eda063c72142af9f7a15ec2ba90a109e2428a147cb3316422c5c8ac8b2e8007000c39a80d506da0dcc15797070f765a8ca2b94dd06820d140fb81f1051e1b4418191f500ba4962693cebb1db2064471c48dd9bc2367c0c88dc28f770db41c8873504b21d0c82a948f23ca580c7d8836d1dd60db43dd8a2d000239023ddc17d02f6349c8378de7075f545ca6a42af80060db41c887350e6603543a183592bce3d64a2b969b2eda3ef41ac8ef506b200cc0a7952511ba2abc52b8a69145a502c339811d036e0c243dd96d1110e5b8437b86f9154a177c9e885f90bee139c27992290baa175c3a7842107aa082490383af055e0714127874a9eb3579c3a1835920b6579c1ac8ee92a4a28b4720810f1eb1549609181b315d9502e41e87d314d2489c37b82092816549282dcfaf0af615d482d52ff8bca4bfa001c00301a957666fb90b528ca4f42001d05f0e86579c73983591dee1e8c001903d2a4a048c5cf820b1819549652b820b1555519677b944b02f615d47df53d1955e1794555505f86f24f42739c35920ad3906720937b027a417c036818f270639ca720cf591c82523cb1b5281827a419603696369cf719c49404e419cf606340c78e40909b082cba9447f8bca1a7206ac74301aa11fc93d932e88ff03543a190650e661cd41c7839106ea0bf423f8a43155e295cb4c884d11061be4b7086f70a5e2a94aec8a9d0dd25492426c6730f7a21144269795249d48d625b849e9cf7417c73d937b03163d7a7acd05f031a3d6223fc2fd02ee05d423f906d8366240e7d8857520de3ec42bd950b2eaa41b223fcb331206241423f924920fe10b491a8b28a347479403793f2a0cb035493d80d505fa41927d2c5e5056511fea328b3283f71ba48d140d58e860e2c1b6837108fe15b42ba87a303f605cc0bb81750aa602b406a932f0d2250e416586ef028a475483c92a903663f847ee8fa51bb63d24138850716f94aa652182e5155d41e659982e5158d035623f855302ea05dc0b9874307160db41b881fb0ada4c8c83e907901aa50e437781451eba06342838b2081ab41f43d180d52cda49bc7ae818d1666519451641fb8f460c4c17e86090d2250e4a6e86cf03f534ae65285e3195511fe1b8836d0e8605cc0bb92bd1a5611fc997869128720b3c377934f00e201b407780f31a5f14fc2c04d2b85fa1a44a1c97610dde08c4954977088ff0db43d192bd02ee05cc1b88743264641f406a86912f4103566978d2b01aa39dc0c78b33158e2b6c58b8b2f08fe5cc20fdd5f9068e07ecba057a1a6460b3c165907b2c6a08246f4817f155e5d4c5555731848e191c3399730a8cb2c2c5638adb0132091c1d094652ea15e56104820b0bbe175c555410d821a5e543a4579f8b1a082cb5b579d995231cc1e9854d2f370f048735799a8ae5db2bcad7952f2f1554a7655318c8254c282dd05d20b613c477457958aaa579c1be83592b725836b85960caf2702140545791a94e5b82b97d61d01060a9aad6c6410bda56b4a96560dac1a428aad6d5370d3904360868748a03f10a493e4fc1876618f27b3c0f7015d3b860b98b369d0b18a4319846a821b15540864b7587660f42086c10d203e182477082fd2bf20b545ba9791194e5e4c189972f0dce5c9415f9585166a31c41e095ad068a3a14a8581091f8204f40c58f66af27329c3048c13253a0784971901caf23407c77086092f220c4c37381752a7a04a411b835f06895e4616a979116e9583677a84f509e24274b0690a0af23182494e82d502e604bcbb790a31dea0e847de817d0fda4bb4bc84b75970e2e4432085ed2dc2220c97688452a5a1a741df83c10ce22dac5ba96ef8cc64a5a80fc5551dc2407aad6c31307a20f4c015807500ee08041af8342a0ff5b84833c3a10fde221a80fd01f0dce583cac287270056009c31f83d12a7a076483f90671562329c3a98c70a0cf0b94ad6906720de04a4277816120d941fe5c38b9116d617b41e0859f25da220c83f501fabce407cad682e518262ac41ac81231de956b68378eeb09ea13c4833906d082a5c2c1e7501f970e2e445a88a450bda048c78796ef1de93c7620b86109dc31c641bd8ee10c124a74097836d1e3a56b45538a6b03c24b8c80f55ad8c1204bc94e944ba1623bdc0be84f11f7e15ec857507f970e5b845c84ee186da579c78e907f18262ac4653812303c23b84ad68ef6a0ff579c172932320f63bb40be84f1154e41e42f69057289641fa78ecb8717222d4452285ed02463c74b778ef6af23191c5538a6b0bda5122bc7d6e106125e3643e87c70649043608692130e91468e32f85b5234616dabc5c1f500595d562788eeaae7f5cfcbaa83caaf130ecc1e55725871a))) (q (ReplayFast.packedGroup 6 0x502e3448e578dda175a717c7450e86312472b869104aa0e4c717873f0f461b5c3778c4529fa30dc21491591859395e3a1874524a231248338e56a64714bc27c52cf848a189a72bc6f72dc2177ca0b8c3e855f1a3c91a40018e8a1d0c00180012646395c3a1932307064b3c1578701061651643ee83591a7e551a991c2690e8a1d0c9918afd16662bb49fed6cb06164a94a0083a10fba0ba43e487d3107a4c0c19281210bc14c8e3a28743259e0abc18596bd155e5164b65830b04d21f748db87c90fa620f43f39303064a0e8409082e90bc10abe3a18a7903660e1415752cf8e860e1453481b3055f0d6415792a9abce3bd2952c30b0e021fac3f4954723324a8e311917a8bc31bdc2f09226a0f310541e55071887e21ca000c003000241e43a286090e8657e472b976f20e20e1cb618a789caf395c57e50798006000483c82d521974bbca004e7399425dd463f4e419ce6390486550dba5de45ea7a8d00d1cce06447a850798e8a1d0c62490790d22095486d8e2ea0f31d0c57e874528ae29e4bb681b320f148d62149234a1b75b7c9fe8c370d121a3c2978c4521b630b283cc3952bf23efa22cc2551f82199c12a859327ce07f422c4e2f9c5e3f062c9866127ce3f049e8419785ca5532000c0010d221d143a18003032e2bf45998e5729e64ff4b9a93d11651395e83c954d158d065e00087450e86000c72b819720e350048db87e707460e840d992a8832f1d143a18b5f18920b940cb4e57a9e61a449fe93d11c5e395c8368aae9caf395c836c1b31cef4b3ca004e57950e240c5524e2f989230844818c3e92d3097410a81d692cb00f401c829e92070f04b70952b2a590d9e2c58701061a5e42173c2090bad0a3e24f84210c4d094621e869e817b3e2c95285b68003000c05e87450e864cbc1c38001120641c40bc80830112379c73a818f158e28b404c817f1616154c8374197870e2bf48368a78817b000c3a18745017a31245998bd9155e09340d992cf22f502f600194f30e86395c1478adb14ae06cc0cb8bb90c8a02f41d287ed0fd221148cc917b0c421a742ef85ed282e2f4205ec1b305d20b9c05e4197adbe4ff45e486890d1e5de45eb40bd92ca25a45dc80bd27a22f4205ec6450a9a17b41e0859f1082212441d91b70f261e44415886722f60d9c0c1862104a21b2c08f869b09ee5ad4254852f0eda1fcc05e8563032d0a3e72b94f30e860b7c14793d11c5d0a3e3a287432dbe4ff4344868f0e6a0a3c9b4932320fa063c73b4e2f849a19cc16f92a31c5e45ec3ef91b7108a1f9c34e887f0bda2ca2717ca871c5e2a9272bc7450e862bf49288a79072a395a1dac3b525494ff63338553085a4cecb80811704b605e2262c4c5079d4f469f39417254b105c1e552a38c8a1904632525198920b7c5d75207896e42d62148470a0cb1ba4a1a4e2f878256b26d5cca505be2f42001c1730005035610a8f4e8007000c3a3874501aa41941788b9305ea1aec358868704be285c5098ab329ca05dc0ba924923d218f463984330a86153404c8c8b254636ac711847d1c5d419600187450e8e2cdc5599065182a0c24b5e506580061d143a38ab301aa285c509817702ea492412f868723d231cc2a68b37036642d45c9809920c947a632c91e8a16b42d4b84854d18e542e685185751f7942d659b81b30cb60de4152809320cb0e8c0c2878d0fd1416e0c78fbe81ab000c3a2874701aa30545ee8ab302460c2419287c50f9a1f3c44392270dee1be4104820b0bbe14bc6578c9d1e9f1bc49784ee1abde4792195c32b030e07649284de98f22061a685cd3f27f921fe0d983a4854f0264329827a81ab000c3a2874701aa2f7477086b10d4a0a9c5c9969d1dda21fc1b6817315662f7459b969b2eda342a43fc0030e8a1d1c5ee80d51dc20a9c77694dd0d6e1a941898341068a37a443f81f50d9e175c6548caf0bc6429a776c07300da0bea153c0030e8a1d1c5ee80d51dc21aec35286b1142e284c12c837920be3bb47a7819f02de05ac92491f524ae07c41a082a729ba545c0b085809e9f1d141ce4eeda0be0de412c8a1714263baeb9781f124b24a92770c0030e8a1d1c5598eeb06f20db45c982d71cae3b82775c0030e8a1d1c7758b9305ae4152775c313142e096432d935f2dea0a9465481f72c163bacb448c8b0cfe05ccb8496df166e1a0464e8caf09a614bc2ae88889dd7024c0ec8ca9156631ccb2d94d50a9a192c1e08071099a168cbce88490a86527c4088c8b1cc7108c22840ab81ee02aa6f4c341068a08dc374820081ab000c3a3874501aa417c5ee8de9047a523c17d4e619e1638140bd8fd09a1706cc6858fc91bb6396c1b88099016e18f46398429191537a6001905f2c061d143a38ab317260b5ca4794e526463bb40bd8de89caf06cc9914e398a5e32726a2cde71f6205ec775432f8ca6189a086c23d05f5035600187452a51000e086874301aa000c6a287330e6a0e3c1c8832f1cc534467a681911cc1185e72c8f4703223f4a197c3791d260b5412c8e5703663d3ca47960323ca4e0c1978ed91c7206449be8eba865f185c2b6832f01065354b418d112a2d0cbe14f82a50c56150419746179eb2416c010810f022e237430b8d09065d416e9bd88dd0106185c14d94d51f8b5c042a2933a9eb306047e84f4f9eb253d4a858f4f29b93d6612c837905aa) (q (ReplayFast.packedGroup 6 0x32a41e0864b20ae4ed437b505784d21a1c15582d50bbe17d42f9969f0afa132c1e98fe9037206ec2f74d71861a1c041cb8bdd1ae2437c858824d066a45ec78c87dd107a41c2739c6770eb1122e378848a9c5f30543a38c129b570904a0b4d21989a1d1c62545678366159a685c1232f1a55f2606c3bf1743134ca0e4b478ce20d9a4c1c693127710cc31e4827878254b23f6c19f03851c4e25b86978d261262275c42d08e65ddc235443f8f6e09ea1d9d70b23750d9e254869a867f19c42f68641078212a4a9695370d35049e85181271e1509d612492b105ca1f7c8db87b70fce5d440bf83a4824304840018275070209d41ac812100021a543a48003087e1c4c372833f032e2d445c383672f1e13ac851433f96c22fb4a978c4084eb048400086950e92000c373843f0e2e1c6413a8701061a065c1d9833f2dbe2dfc269852f0df221f420bd199254621c219fca4516d61a5c2a690b107325c2c05e833f1dfe105c6fd81710159105e0bd819f1f850ece373843f032e0c349778b47127224ec34a948f065a0ccc19a83b3174229141cc91e529ca4c6a1d9c197061a4bbc5a386950d2e164cb1285b71f16177c8c684170dee1a341e5887d0766466431e824522f509d600086950e92000c09086e7087e1c6438b8b6114f60b946068d0b104e2d84172905d0d2a0e844c187ed03b208dc19f87b704ea0c1477f817b01f63f0a413c2e50c8e10b4b6f8c3909a614bc37c888310fa221c3db8845104e1fbc1d4817d02fe13ec13d83bf0c42487c2354d0b94f62d8461180990a9a37ec7b3905c981b0484000800316c20b9434a87490dce10fc38b833313052e8621685472e1613840b894e5005a11cc238825d03ae104cb8082152eb20f3a4c1d07f074231043f585b7107a348a21fd585087e065c909869796d6240c5c3443fab0a1a545b08c2305ca240c620865d14f6026421f90551ece37d221fd48f2c4a02bc1828de6858f579c77f41218d2e0d6400081210d2a1d24ae382690006303438c8ba11a1610fc9fe82c6887f579ca2542c786b209a46858983130209541cc970b087e15345fc933b085a134437084e129fa05c41b3802d058e58ec604443f9a920c3438094010fba579c41e8873087e3bfa685d3fd14d52e8618692ef27fa2e82606c1210d2e0d6400086950e92000c60682550aaa1994adc8d0b03b20a8416a907f07424a946044d0b8e0254c460493031a16428c3e684e3110e1be2606c3590f970e5c84d469780021a54bcb8748870707f49e880252c39048600086950e92199400183832f2e2fb41ac83090242095460686970f96348438a828b14f6048cbc7832518821f342db88871a47177c37b4d21af2e2fb453d812325511f2e00180010d2a1d24bcb8bed0612348c6908dab2a8e1c643f5905d14f60ea40be95e71dd11a5e12a979717da0c24ae3866505aa29ec09183250f961f3440b88870dee1be42ef85e50d321a5c2978c4718721a34378944d0c7a0b3c2ea8c2f084202c41ea8484981b5e5c5f68309181a0b541d08a7b28d21faa606d79717da0c246068c470d1a29ec09183250f8a1f343e78887069a1bdc37c82090bbe175c29786f1187136ae33282a103b254c49098c40981b0954ba982090aaa36ac319869322fa30346174dab83560b32606d15918710486001800106b22fb434a8749072e2ec416f867325fe415c7178c4718821b94baf830301ae03dc07f80fb01e237dc8568e8300f63efc0c490b3035e58f48e0876d1dee51943cc812103790e0e00180010d2a1d2457f855529da2fb418496bd14f5000600187430e8a00046068dab07060d647398393213539ce17e932f20a936ae6d58c49171e5534958932f0fba1a441c9883d0e7e1be4377852f193136ae6d58e730d220e4c3d1873f0dde419c5c582e524a1419e2f2866d0b1a1c0418695710dee2df4a40887c9ce74cbc8338e72a4a355345c54e73aa9a2d126d5cb5f1b560e4c3d1974f188936ae5d78673109a311434486ed2ae2177c2f685d70baa30fca7186e92f09303600187430e8a00046d58e73181a3044185870103120d6495283a105aa45cc5ec869104aa0e4c165873f1a86082437796b709a632628b9d2a507460e84073830b10de57843ee812102461f243e9883d037a4c0c1a786f70df251743cf4c0d80061d0c3a280011b5639cc3808269061a45cc348825507261e8c39f86d90dde49449fe8c0ca4a3163433685e52ea61bdc104888310fa0b2c422887105aa1a74269933b0c8a31728b9c743000600046d587451ce609a483393fd173d419e18692ee9ce731245f58e730d2209541c987a30e7e31143779753186e08248ac96d3185939ce6248baf24a219cc97f8c450d121bb47178c3f0cc239cc2ef90670ded39ce2ca8baf0612175c2ea820929c65ca42dc8245013a5b7cb384e2f8c8217b4afa96e09b5738bc38087450e8636ac348825507261e8c39f86ef255a45cc7398ca5195632642f1830d09a6529c37b52ada7ce505cba384589ce74ab46508e732ea60824b6952ad86ce4ab42698c94a55b19b42f6864126e65d4c4418209108a4ab2977c24d05be4bbc9554dab8e861d146d58bd926120c34a1a543f8bbe505a93bd33b02e205b493b4daba8025cd43ee91b7107a1f9c37b83a10bbe505c6d554358fba1f4c41e834d0dee082410585df1956) (ReplayFast.packedGroup 6 0x3b9654296df153539ae38492190a92153c31f8fc5150923ee16d82dd0722152c327870d112622643e487d3107a1fbcabe86f70df2177c29b8539074639ac1d1852d08760e441c7825906f23f040ba8ee5036623ec5938b1f0ace0f04174967121d13b965158a9b1dfa13649bd85249d135b1493987089cd739ac1849227064a082410581230bae2aa2735ca6703662baa72bc3092a8d2de60e58218968319b42f285c492932f84a0b8c268bf34bb441342e98dde53e2099c00102660ba42fc96df2436224c41e957d0bc22d5a2fcc2e90c862524abe92130df214b490d85532dbe3bbc61985f90f451deeb6f8a708bf34cec36e842d0cce1cd4b8094fd04ae251c4a19277072917868ce92732a950ba6174864316821eac90c8893113220f43f7957d2a961decb6f8a3a85d3096433382691682486c44988990f921f4c41e87ef2afa1be429c83a105d217842a9842d2dbe17e4b8083790d222e623d5c6430f56484a5a0c64305be19cc90c889511262264422883d0fde1a7c37c83a7094a14b40d885530b0117e612c8667085a4cecb8086e10e6a0dda0f4c6610b7104ce09980010c8607a42fc889311321f4c41e87ef2afa484c37b86f90bbe14b4aa58b5716b61bbc26c86890bae28c6292820902620d4a2fcc70d233a152c5a941e98002190c4a4957d24265b8437b85df136e1c3444987d303d2306460e8c1b0dde1a242eb94170412489c5ef41e98002190c38688930fa61bdc2ef957d2dc2484c37c8a3120e222643f787c9112a203c29c85f90bee09a438181e907420e8c174869903661784a1a92510ace1e8c87b8393070a505c57b41e98002190c38688930fa61bdc2ef957d2dc2484c37c8a3120e21a4444c87ef0f92225440785390bf217dc13483a107460ba434c9435041a5aa4021879d0eba06f43d4818d21ee178492881e916821bb43d182c50bad2d060c5818d1d124dd473545e1861217841914a3191321fbc86f49b78a96153c53649498c861eaeac4887c82674f840008643129226dc3868893113220f43f7957d24265b8437b86f90bee17e429c81332a961dec51b41338c861c3444c87ef02661deeaa583a303662d041c794390f461bbc5bc41338c861c3444c87ef11261f4c44a880f0c86552c51883a307420ba434c9435041a010cb5487610eba1e743bd87a9037a063409987ab06b20ccc18f833503d2049477247ab86da42ca106c34f06a60c3c02287ab041928c693d8a30936f152c2a793fd11321fbcaa58a3692934f840008643284a1c3444988990fa620f43f7957d24265b8437b86f90bee17e429c8e57283a25241d082e90d3243124a4c9b72dae2522a0ed41d04ee2a041c797489caf0004321870d11321fbc1d085df0002190c38688990fde224c3e98895101e0ba434c94351cae43168628567a5fe159c1d150c5a1ee0de41ac90cf0ae2431272bc0010e1a2254407943505aa224c3e992ff2896158c2119675089e13cc0498e5706f20d6413b838f2bce3bda72bc25924f60a7c15294e30c52198472b8bcca89743dc1bc835904ee0e3c85950f7a20215c487b5435806e00c422952ff907220dc97f8760a84b1bf42a4854b0a9e50741bc921906b229744498d4986123522a0ed27b14954ff68ce8a36a7c35b3c000424f8c4a093c2288031238d4bfeb54804506a54ab661d942517cd4aa60d883a8a54b197c2da52519876505c5f3521f806600dc27e52138bca1bda838cba717562ea437786890bae505c83850df85be0e8283fd41714e541c610492271729419e5d28ba7289a2eaa5a0cb41156a0e443d14eef91321fbc44a884505be19cc34f83a7094a5bea717c5e529753486338869c91030e5c83d47df86b20b1a090d1b72801000e219927c8003000400181211a421f7c440874715623bbc8338e2e9ddf0c2c09183250f9a221c77750678242000444087470fbe15640018d2129da419c5c84713885a1c4a833d2b10fba20f4777d57d2dbe326a440c0010006048469090cb0fbe00043a480030242220469040c1818204026b8c64d0b3d34d695893e10ded220616a8659098e34d46b847df910215543ef4d7197ba1a1c6b886c08fbf000400181211a42432c4408003000204846908ab318e61d242b885490fbe35c62ef97330ded1f7e69a8bdd0d0e0b545088a152d3e1b045c9863f0caa0b8404c92b119521f7c3ee91b70782203c41e87e708a6114437c83a3084652d269ac30d05aa093416b917b17261f743e9883d069a1bdc10585df195e1a04b4f4881800600040908d21110234d47778d711c5d3bbe3a394ed2a9a2e4269ac003000204846398d3520ce38ba6b8d2a5074134d60008c73110200043a4800302423484380830d2a9a2e4c559854d074235c43f582f1107a41bc69a905d0df221cc19a84e71ddd22060018001024234844408e2f06161c041ac8d490fba50026a4c7c9107a551c19286f909e23522833c3851566153482bc123024d2206001800102423484440874729da2ac46388b9105c60264124854d061a4ac43ef87dd0fc246dc3db87d3107a1e443f39195069e1bdcabe86f9074651740d9878510d6061a440c00118e62acc2a68003024234843a48d7120ae2e4c1c380991ac6428c702948f1101415e0008749000604846908ab318e615346b8868705aa11640008c730a9a1d245088a150242))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc3a28a890c9e239447088e3290222643f78893107a225440795170146097c343978122fa5c2c0b9862d084249641d181b10df214b42c084a50d761ad4265932d089603541e582cd059e13cc1e091d506da2a9c7c5812691c704cc05186870cb60bc447184c70aa610b48f5969f08d648a42cb968691c704cc05182f10cb61a1c3a280012a2e51c4a928893107a2f2c47185711a465a7a471d57d11c654da5e5c00102661d1432d94712a4a224c41e95170146097c34382f126524be4bc088e302ee05d42a192492dc9238e12f868705e24ca497c865b234245f4a95817302ee49641b692c32ec2596c0dac1cb0545028e09987450002028c5d88a7b0a9e1c2444a87b7036a2d84a5382a70126308c410c4c70ec71964127c55329d106d600081330e8a028c53d854f0e12224c414865b036a131c125c553085a5b7c2358c0d187106d600081330e8a028c611864f0cb629ec2a7870911321fbc44b8791112620f43e4889510a6203c381957d2d8a30e457f81b50ae250d4a318bec836b29ec4d989af2e1645f40b8816d0c7600b40da824b070a415c5f6424b8c7610846118a7b284a4f440f8845116ea5cbc0bd90bb066a3c820dac3a9030a060c16a809302460a8c0f88bec814704cc3a28001014606d426386590aa610b4b6f84eb08e20efc049824b0a9e1c24449882917422dfca538bca84972924a538a44836b000409987450146520444c87ef112a1edc0da817307465b148748b0d054e2b720daca4927ea291208ec893105213da051c00102661d1412581730146153c384889311321f243f7901e814704742a981330cb6131c216846b2dbe11c40518173014a0334a4f93a1261e1d1454f8a2f152a06d42ae9114849704742168133098e154c32d8471014605cc05280cd293e4c3cb6f874520be06d41bc85530266196c263842d08d65b7ca4f93a102e61d14000854f0e1243d47488d6321de225c23d8791286106d64729781153e28bc54a971910f6134c297855d0d02208428783d71559047600081330e8a196ca38952511321fbc44987c902e6407ca988543000204cc3a2865b28e25494a8b905506da579c0ba817702e615c42b688990fde225440786fd11c223944718a8914d628bc52492490c9e0e841d1927123ea0b7416d81b526d22a5433586810d42108c05b8aad19be3a6471e8e9f1d2e3a742f4862709ce13cc08e847904961d8c127505582ee506493885710ada096432d869502e6579c9b4854323ea1a8435282a5015257bc85390b92142427c8528e811dea4154116804108fa00cca5a553182661d14000865b28e2545ca95951728e2549444c87ef112620f43e49530aa6f301409187deaa6305cc1b6901f145e5e048d083a3223a4da40c78e9aaa570d6485155178a96545aa92c709230e545e2a78a88a8e309641bc81732e5e0e0c0ec95170a9e1c2444a889711324bb43c887ef2a4a06cca385525961a2cac3279436aa2f2a24553854b0c9e4f4c9749436a9fb224ca5dc83d2af9529e328919d05ae091c21fc43f112952068ce918716d5167e37a84ef0b3d46a632a86c1235216daa34c52f232641c427b54658bbe1b02a2fc7cd1131512e343839ca86b4ff434386810d422ec462394172dd2310280fd6c5203d50c612c865923ea5a243528b19152a0a940d9809303090a9e12382d7054d50961df83c127ce3102a11c5370a724b62a0ec65528455036b3885b4a7fb1bdc1d085df05aa1b028e2d6712ad5131623884c508e5185637e830d0c2a471490c5375861a4dd29f0d68b0dc54dd62698890a4f75df42ea501fa03e28ba8d2c59d078543de04e8498a1d32b240d98a449fbf06cc8d24fd19fbe0db47e850df878259d2862c693093d41c62ef83bf0b69407ea318aee9f8b101c2574efd896e407a099c00102661c0c3a44133800239ac0994eef8846189a735c95d133f0484384495d92ba048430d921892bb0c348bd81210fba486441e861509c61be223fc04d009e1772192c63b05450c46336847e82430484446413382660004192831116ba467444c87ef112620f4abe8c350dde0e8416b8bad0d221cfc1c98a772d8a2bea188ca770a9e1c2444c87ef112620f444a88532afa1be461a852d0a6e14e437784d905d214941ea813106221e8c39f8c430cd61a442e3820b17590c463e9831111f71b2c1a747f980ee0862188cc350dde20f437b85df04d2267c4d186fd0e6a0e841d196c5045a039c2f7875d0ec21fe43c28311187a17eca0b940528190c463e9858b2dd221cc62183110bae5774a18432582660004192895d1126226441e87ef11f65b5c0b9957d15365b1458f48fb82e623ea675cac505ae2b6247dc8fb12bb4674384854f148123ee44c87ef07420e8c47d82d714aa06cc56c48fb948206cc56243258266000412c88fb20be1e8c37e835919d6225444988530f9220f44ae957d0df21cfca1c852d0cd639ac1848e57064a16340918aa89cd7302c6008b9d0416171c1ea82e899d7461c3848e6b0a9e1a3c3488173152229245159369016e3a0a195c1230655257641e957d0dde3004a2f95e7061233acaa348fb84d204cc00087330e6a0e3c1c88eef0a96193c3868893113220f43f786f70df214dc29c83a1045a23ec1d1895d12c2039c2f74eef84b239ac4498899107a1fbcabe83a31dca06cc58496df163d) (ReplayFast.packedGroup 6 0x5f0e26892b6af831b9caa9c6572aa55efe37c84e321a55ef62529674af5f19f4bd75425861a5092bddc25505995ee6b5881670b055ede31686330d7d4f1e9e387e0af6b1bc434685d6af673254b198b2ead63160cb588584af632df4b198ac6af5f19ec5e057ad8ac244f22ecc6810bb15eae2a7854b15095ea62a491a11526153462a52578cfa452a187c591061e1d921e3c65f24ae0f1c016553984b254e2bd3c7c928c55e963d485390eb95e8ea31945f0e115d6626c86f128525d6429057a18bca21a21e3c3c708d54cfe99f930eaf3b1ba42b357958db21cda700c0991c0151b6a36834caf231a4c4834279848e0b6413c54298b2a50a29d1c6f127455e3e3678524af1b155c944d2890e3d5e2eb74883f26c904460888144af030f04a965633a762157c4179632aef3152cb9c42e78d121bb417357758d025a62bb8c31306920424a9e576187c60ef2bafc03f007211caa06c6550bfa5032a33d46711254e8e2da967127455d6618a83e7237550a626c9428ac7b4f9c9e8941703fa4634012806f047e58f2baac24906d55d4e10587dd0fa60d32a06d40d0bb15d3e0138178a763157ca0f448388461a6c9d88482ae7b048c6da572189b25c82418d73d10615d2692f87bf248d5d1e2a79738ae83596c1515443a3321d44a2192aaa6eb153c9ba57398cde5642ab4c2552a7154b62f695692a595cc61bd92050c5e565ab94c42d0aae45f2197c423065d5c8637883e92b1e53dc295570d84162d02b7fc5e50b852066373837b103151a62699468adfb020cb3e54bf88464b3a838c52f09a620a441e907109f54ef633e824d297d41c6838919286d30da42af93bcadf75a340bc56e78bda54d2b72c0b105a55b468db8840ad8f19fc2118758a95f52bc38556c38c6a0a92b5bc6550b6952a6a54870cad6b5c2cb868546a75f51349d7958ead47196c1524e738b1a39cab4cc52f09a620bc41e850f2762464ab43c23105fd58f6054829eac6722848cb5625a2fa18cc942561d8c7610dc21c961100595836b598f670d855256a4a8564ac173f748f792848f63530c3d856098a5e157c8b755598492194caac4f698a5e3da22b3c6b50acd57d62098498a82b091c16b9414abc30d6485455d9a3021ec2ac1c0990a5e380aabac4d903521492ab8d6b32a9d55ae01e803b0691556633d84232311552e316917caa6f0e5c8715531a4e64fd2a95d671213905560aa9720aa4b52bc8ce4dbd8132579cb9b8dbca67b1d4492f52cf901e4bb42c5864b259e4cf2a78c52f1ac552c691c9317104d529eaac83d308261af2a40c52f22d951c679e916d09e644eaa1ec3d50416171aa1bc6630dce0decac154358a5e4f5aa18c68509721b02366c6ff0d995096b6096e6a833134c80fd01f082f1c0420b5343a30248e2458c66f11614c8e2f6952d09de1bd2987c54f0e114aa634391ea8c3b1bfc185861d2a8e188e3ee86228d9b187436688730fc6188e45095748c3b188c30e527f835e0224068527bad8e21ba8e2c67d222b51ec91850e98d0e49fa85dd0ff21d613cc78850b98ca21c1a853c6872dc9415e292852309b60fb282ac23105f540b6348927e90ff1fbc43f501f90fa55f27eec6ef0e753f3603894f09f97402c79e817b1c613f06aa388929e2f153c7444e9fa20e3a540c88f7a9d331fbcb624e9786e218f271ec4b92e7138362fe86c09ac752c437c4cdf897210a42374cd1872658ca667cb830bc62e22633c6f91797555c43d4b8d8d121752483c6652b8e50f2471c41507a52386377812091230b7c339869e8d6b00fc01e85bc8acf5e2c05e424b87824d0c41341218d225822051c88d236e4c22000c00101460484186895d1122134499d413389a64c8a093cdd91f9a110c7e54121800204cc3a280a302425492051c1330e8a00040938a7b0a9e1c2444988290146131c32c824a86571a1c9fe40a3800204cc3a281271846193c53d854f0e12225c3c88893107a1f2444a880f25da028c34387030df2159c195838716c25cdc04c8e05030a061c2b881b309e62bfc2288003084630ba195cc2314f61a1c12a82f106562fb47e08c41286e4d8c0ec85df05465bfcb4f4567aafa30e46118a7b0cb61aa432a838716c25cdc620809926e60f0470091c5188d049e09980a30d0e097c4718127098e19642a9842d09d647a423885970b265a1cb4e86c0837738347ee817b1e2d049e35a81270ada0004099874511c6520444b8791112620f4a8b80a304be1a1cb9b8543037618f42cb85950b260f442b388e10132333c0c384f3199106ee0b986b5000204cc3a288e301461a1c358865503752386633937318d9159e5c39373171906eeb9b9481112620f4abe88990fde1f4c12f86f70df214dc29c88e1059647ec1d083a32d8a08b40dd90e9120e159c81648e1ae6e0db41d083a32d8a08b40dd90e9120e2c3404c85671c0d1ad6093800102661d144719481112620f4051978111ca238412f868702ee05d42a192490c7a1aa432a8aa726e62ab437880d524f5049e47181330e8a028c343825f0002545c0939481112620f4abe86b5179610e4056817319a2097c343857d0d764cb4167836d2146580c7304cd191321fbc449883d0dee1be42ef852d0d82160416a92a8979745f431e8c5f16fe0264b9b8cd08d6b000409987452902224c41e88990fde1abcb7e41278002)) (q (ReplayFast.packedGroup 6 0x16dc3e38bed06fa08142ef85d90dee220c97680ad0002156486940ad94d62d445fc809926c6302432e86e50b6a02b401280232e7d16d66fe87191bf508163e385b72fea09845f68359040a16d22ecd4430002581a2dac00121ad0816535837d16a2221c68582050cba1b942ec8c130bca303c6a785b5077e29ac5fc944327461ed4a5d8c048bb30814372865d0b6a29642ec8c0f1b2a59c400090410b8243023dac0990ca61ed26cac6e51a9f00049ce45d98b2629643408f4f0bb2503404e93a104c612e4b5d8e0c840b29645a88c090bda178c3a98c13181e2fe432b8595040e081403b8f4f0bb200ac131951e9a170004814488783b248cc60485ed0bc616746098c0f0cae1a0400090bd253e529a3e3c5b72fea0d6413083090f8e177c685837d110e5184a5b8a4503b207849198aa6910f0c243e287cd110e1be40008d4f1a961d94271855521a5342e53d81230002579c78147c78dee21f43e3830928c2098453d837d148a4bf4553800126ad16de00085b729b20c246ca8d0b1565365628086fd1b29536660a8a6b1caf153c3efd57d27021c222dbd7f5071600041ac87df182a3014535854f0e12434c44a889325da20f437b86f90a5a177c26c95e70aa63c0c5fc84f3217a59c486085210d9e1bc460793650b823024820866123aa16da3efc30900020d6472b8ab3193a048ca3096df0f8a1f3463988870a9a1f7c6a78d4b1e061be4aab947f2bd204b427285870052536485e4e578dfa352c72b88930e12153ca8b96df153d5fd61ac800121515fce1ce92048de70f9437957f189721a1494753e384be4f8aac0c4712d3a5602ba0c68704aa0bc4ba082ccab931964ae457ef8df221f4be5d1990ea221da7acc17b1eb15efe25f949eace7037cb394e0d8caa383266fc65919bd51263269448a54f0df4953550980925422972c74325c95e362ef85e30baa32baba9c06f0c214bee326944903c24bea76ccb29165e5e2c56d4e15878238526dfcdbf20123b640c08de0ae670c34ba99308a5cb1554b75871f25121b3c97256eb8c5218b4b26d2bb0e6d02f6374970b017a07d48dd4b8d8dda2e32b03c42d0cc65e32ae4c4c70d8555a620a853ea94b12e424c547384760d025fbcbf70a9a152c5344bf794ba153c5fb544394d615345fc4d958a5e134c6ca5419a832153c2a58a7ea8332a742a68c5c9b2b55f443e88711a9636540b3977b06b94d4e3739352a73f1cdc8f7873aa5df04d47c04d3580ea34d28c7c0991c5945ce0e8821ea1971b9c9ce50c98cc20e1a35ac65d0d690b2e10a82caa0af13bc792501f89b210cc8d0958f0ad64f12735c0cb237934d603684ce98075cdc04c8e0e92bb4f4c8c796e890f30efc3f3c5df26b1158e9f38ac488b32cbc2f28b3284c339ac22c872d00024f041309275061a506438e895d153a3254865906d16420e4c5e491732dd6503c16b8c03191e177ca0b8b7c8a6f0414a3944599cd6257418694190e5a00041308363193a5b7c6398ab321960b5422c82691a6a02641c385df1c125acc362445992ba1cb4865830d28323274130964d1422285434a87d10fd221f41a7834d07461bdc37c814b0412089407385df0a6e3d3c2f7820b195d098639680010ac615244cf872d00021164186895d04c259349e0887d10f21f9a73dc6451cf5116680f854920ae267c0cb939f06c6257480f8387070a1cb4186905725de154c3a48261191631cc5ee90cb067e12a412a82d51952116433093d127ce505c0fe868d004a0f1415193712c0e43229cfd01f0a92267c1b1872d12ba407c3a490e3072e415c85483590aa609846458c731726432c19f82d52ad232a282bc72d12ba407c2a4899f1961407e4ae87490ac759342b1495d8e5a0c3400085552b92158a43cd3c10fa21fa443e834f07461be409881b10a5a161c3778523081a415a2b1c7e910fa0e8c37c841783625f72130c4170e5a0c34000895d0a92098499b93c10ac65ccc3f34563a73e1c22130d64d0e5a105c4ae854900020c341b187d10fd221f41a6957d0dee1be410485df044e14b429b853907460e840d880e705aa161c2608261070a0e1ca0b94010fc622643848cb12dc232a2130c477220e35ac871856307320e5c97f97cb0d26098443c80311c112576219872d00020c344ae91a10a8e134436c91dd203e32724aec30d12ba5294a2190d3220a21f4bdf83588fcf55f437b8c990bca325220bc72d061a00042198555256e45f49c6928909a21b6431484170e6e506443e8c912dc2326a396d64f246219ec396830d0c465c5436687d30fce135c269834f07460634a4a9642afdb195c3a38724af1f155426c978f0e4d5fae2199790afd30824bda57e78bbe3d3abf2c257042d0f361d883ccab83196c34395c0afc719bc34d432f8cf60cbabf0c5950d1a47aa706c6811c195606360846b0bbe5602a54c87d10f61d448c094a8a85b1a14a1657dfacb6127a777c64f1ddd1c8e3738722afbb14b42c157db84125ed45bd57d98cb610cc34284bf260e4bd424c82f723c55f5e025813925b9541e1209506afab177c97a54458cca5112be5c6932f95320e918872b0cf6320abe9c2550d0e0bc416557d187aa21a28dac0990ca646d2be7c68705995f362f29112af97032c16657c98cae1d1c98357c78e8e1afabe2c6570e8e1c7abdfc6f909c6139cbdf83351e79) (q (ReplayFast.packedGroup 6 0x49745e893c1251a328465282df1f49311e1c8873a9887098461f4c3391462284976883d264529d632085ed14e930a649b8b69126a5b7c1d997b0983b15848864c13952e58cc5134be784c2306a5add53510bd2be61308c4094eb1a74ad6886709de20f4ac347e78e52000220bc5e50cda5b72137c26f08a1047608f8c45023a1d1c5d58c4716b6465c450883d0fce1be420b93548fcf047c2aa8c44823b29d408f8c450aaa5c2c62187e7183a2f9c5d58c4716b6047457c885f11464bb44138c3b0cba1b94bab807100ea070c0d990088fcf2f9c5d58c4716b6047c622885f11425b7c61984d30a5e1f9a5f3cbab188e2d6c08f8c45023a2be42a68c1d0cc65b7c619852f10be228c45092ed107a1bd499185df18761b94838812324a24d725d5c11f18252d6e08f8c45023a2be49728c470abe15846199367185105163478498823f047457c899b1866047c0008a750a9e51ecb9d411f823e30744cd8c33023a2be40a28c470abe154c8ba854f14e905164cd8c33023e307408e8af9028a1574614933b0db247720a2c99b1866047c60e811d15f24cec2708145250d266e08f8d94932f02249a643a58abe472a0c2c40f07dd047e8c3888d0f264604449882f112a21142a5811d15f229d40d9811f18524fb40c28c47000256bc9a48c431756066616f8e7a830b047457c8c3309a615740009175201e15cc0cc411fa30e22643f788970f22224c41e889525da152c08f957d1865047e23b811d15f229d40d9843b1336265c8d0939529b253cc1e58183030a048c08f8099012e2f9c5ad93d118760f049b1945b04563fb47f791350ae610241d291309fdb177c2ba85711fda3f9c1d2c3a50d3227ea9ead3d52e75510e0448178a6bb41f45ad5355a616465a956c0fb0609473e91f8890a0fb19bc17291a6833330cc0d8811d15f251dc09a81991f1d3d7620d9668858f3adc0c58f9c823b04741638c330a5e4b946238f5d185241de28992469ebb04748e78c1d2c0e1d1c62181712ca6156433182c7186612dc94b92071dfa47b40538bab09360b7c0d581a71eba41f42869076a39f0b1c619852f087604748e7874718865e0461d865d0dca5d8c956854d14e94ab608e92e5188e0b1c619852f09a61f9cae988a11756491c6148e6b886639aa8e7c11d0aaa5c2c21d938d14ea30ec8c6c3d1218315349ae4d0b8246153479e4c0f85ca39ea08ecc45023a000408e8c472a022eac60796cf1885303e08e8c47058e30cc4cc8c1d14ea26762a894fd24bd2666946886d8db24cea08ec11d183a461c4469181058e30cc9238c29086621b45d580cb2f7e48e4621486da76a461a3acc0cb24fa46f425e83ee823b154c2168a750a9e0b1c61984d30a5e1d6462184c70cb211ac1df811d0e111d66297854f09a6190c3868893105220f427c84f72326561c09183bf0bbe4ab2163cd0b188e0b1c2aa8c452dbe3074607969c8957496c8c642c789b205b42a3862d2dbe307453a84ab187626644ce80bd025a15345f381231e7a136453a84ab1876151c31689992dbe267405e8be7024630742a6816d025a21b4b858759188a1d1cbab95ed058d1d66381875890db29d42558c3b0dca1ba462295e717ce4304408c1230eb30e1478544ab8b16342c62386ff2e7e303c8e784ab0dce5ca49ce9445183a29d45ad84230c960f042a6809908a22034405881110761d64436945b04d639ec2aa8c43259f195c38f44ab988a430432491cf063e162c6858c470dfe5cfc607899b132e4f4c44a88992dbe4bb440787ef14ea30749b1945b08463bbc1e0822b0392112c22884ab094e02640f187a50eb606e41d151cfa6aa3114860944317ce342c62386ff2e7e303c9e988952dbe29d460e91cf08462d6c32d8385259d4d569aa86cf2fb14d56b94973f273a4d5460e8657067e310ab94d73f0e8e310c19f9728afb35cfcbec87470e2a310c19f965318395f662aa86d317ce29d4091973f08ee5f64b94d72918395f661e0854d22763cf4904947f0a415cfe61484d9256e5cfabbfc25d13055cfe6228c0f1a165b7c623969d18395aee18488709a1756bc68554439886510c62247e7905220f427b95870dea0efc3f38c3aaba75c8c9358c3b114220a441e84f710f21bd2a21c643288553666ca94d92b5e311cae98af9181e1554622969d8c9e1c1aae9d4d92b5e311c2b6856b0ade14f44cc8555188a29d432781b31fae1c1c1c3866b0cf6574cbec8c28a9b3310c2b696df183a19142b594d90aaa510aa6cd6df183a310c2a485550c8a3114386888d2302536491c8c46a9b32be437791dd269230a45d580b709524da475654a7878244faa21cc452182310c6858c47281b4f5491c53b5911a4e8e8c0926aa183152c6cad6df1839342e4708bab18865b3c609d2e51889303e6078c430cde19cc62388e11755303e6078bab0cfa56bc6234c0f8cd6187c3098999133a2384623867b1852032c98e8c1d086645f400195c3181e429c2a484a514ea09745ad80990c7a113c32b880f188a22543854c0f819610cc8dd83e32379302640b8488817301ec05c4c0585225a725fcc43b2ce12d468488ef309e6421a443d3730bc64ed23e3c7c9107a52dcbbf86f68f6b146c24d45d981ee0c122dbc659098e1b022dac60905fa03ecb4e976d060a53fc0ce823105a508166eb81811d9902b61ac82612fea) (ReplayFast.packedGroup 6 0x4bb49b29363188a177c34085d52b260e6488641db8aa6167a008c427084a076c008488984f6065437388890cfa228441e88a3102e4bb413d81950dce1b3c5ad882711b62ccc643957d0df2108c05b8c990a5a12241ea97d896b75ec42f68b5a91b7228c97688a1104e4d94655901f0d165a6464c4889914220f445192ed17b217b4413919317725b7c5e4459f84f61cb43738afd032a1b4c367919f2dbe30b461b867b27da14bc269888911425dd462240d584f61cb4373859f0a9a29e4373827b032a30a42cf854d155e0f0421d85490e521ba446d8a2d11be465cb1988a328324bb48be936526c62dd492c8aab0bbe443406a839c8b3f0654614827b0e5a1b9cbd8859f15fa3084b6f9633186d30a6619885e8b3f152413d81950b161b9c614864d2f662c2c4e589c9232e58cc45188a118ba4bb441e917d0b3e108492c85df0bc6462c63580d517715ece2a484c70cb20654326826904f61b9c36986d1233e5b7c21690e908d65ebc1df91cb11464bb4ac08d710d02178cbd957b1966631bcb1996df193130a62a4827b0dce30a41bc8b692dbe5ec2614c7290dce1b44b838c29073a0dd434391e913965fec5b44c29a0be294461457ffadbe2882bfec3e309315fee32d8b2aaff3307cb6f8c34afef19ec33e8ba4afb31b4c3678520aabb10ccbdf4bc38782192c32d86d1214e0bc412a842129de0a940ec80932aba516a13dc1951786465a08dd181232d0046229827b080e03ac25989fb103e004426b811b09f909be407842304de0cbababc62504dd5cfe07b94d4ae531cac08e56698132385aaf6c70502392f0e5e1889eaba70964acc55ad89e63c12167c2d5059d566632d83792e5d54c636794d98e8a4a32a1ec60d0d894ec61e08e00a75f1b4c367852aa70310cc0d397bea6d74664984535d8aa611aa9a6c4bf00054d0e37f867b0846189c45191ca8f1f203c3c74831906214528e1c6ff061a470a991d3431119473e04c8e1a994748f49354c7f80024772609d1cf24bd2f9e07f84ce97a7152c9b192e90e192f0e3a89312977b54c48ce49c1a61216de9579218882f1a1c8f44195832a22348c085b724d61ba45e98195111a4604449883d0b6e105c918867b13822ef4abe8bc2977b1b4c9d749c1a4d62ef20cac19513820de45f34195832a461c3748c4316ca5b5454049c1832a461c20b86e917ce417c60989c1137a2a042a7870d0c7e190c595868118c5304e37481950b6e2f9c0b984170da25c24b6f86811826153c3868643191a58cc5934c438da64cea5e9c195082e1ba43468bd318fe461c3688c43261e5c245404c7f8dd2105c2db8bd3112620f463f88990fde1a34367901f2646328c2af9698a64755f40b98b1a98ff16dc5e988990fde22348c08c7f195319ec9184c7f8dd205cc58896c515192f4e2db86e917a632a433d889b17cf065437486d3230e4cec5f34bd3832a16dc374932317a652ec44988a1230e5cec5f38efd18fd4c8e0ca84170dd21b4ca13958f289a2f9c29685df2716461a954c0030ae2467a2dbc4170b6e402600093c09dd7104411d861099475b1454b4bd384c230c2595c3751dd516de0ca86e916561ba40b98af8882f16dc0ca86e90da6105c651926b113e1d448c38bd2994716dc20b8195192319f45d5c89b261d105e20b86e9032a402420b86e90b6e328c0ca8709112a214c5d5852d0a5e324433c86d30d9e50f42905287806600dc27f4bd3a6762a025d5c73903292b569c09186882f1ca400084168e7356343844417882e065437487391e2e2a8239cc4170d9e16dc94681950dd21ce2452d3691d711ce64268f171545105e36785b70dd21ce420b884d251a2c9a20bc5b70d9e1ba40ca8739188e4a3445282df0c86105a39ccb2504c2311c5d545b78dd216dc39c8bd300021ba4367819504c22ea46238ad51e2e2922804c54f154d30ee32c90e88e7330ec2db86e90daa1ce457c936b066e000485b47398b6e1b3c34880010e7130ee37481950b6e30ec3678af90d223656000873698770e3c1c68b2b96563c5c5534bb5a4e65b122dbcbb51876065437485b720124a1c08f930f111a46046ca52878a9e4942804c26114e516de0ca86e9071a402455086750e5642e4450889f147a20f43a886f72426461c2ef8aa315021a1c17885b6a013153c8049251a8f61caa804cb251fdb06cc7d2d70f074530ee5da81950dd23e9461d905f1886223444b91810f2248e43959231193e2a845c0866b0a9e097c0b98b252e0606cc8bf8c6098871c248ce854f147930ee3688c3b14e6153c38286430c9e194461e8c1b0d0e310a7d2c1950dd2365444f8751233a4c3c8c386d11f4a2a0451e96df2552546c54b8aa322b22a327d2c6e91541365639592310c424cfc5504ca984c2309a63fc26115ed2ed63748bcd0da61ba40ca933b176a3196327854b0e09310e8f58b5897a3190c2f295a2914b098461e41958dd21b9c6218c650dce1ba45e88ca91b2a2a947d288a50f2e228441e882f03661b4c367819502624ec437c9599191d319637386e917a232a46ca8aa51f4a227c3c681b30da64cec632854d0da2157c2b08c8f18fe407c650917f170a0de49388749194a181c2f291089f4b465c9f6872b0abe31fc650901f191d365637486e702e62ca25e8c6e70dd21b3c394800123ba31fc1308c3f24ba2f446238b29016e)))) (q (q (ReplayFast.packedGroup 6 0x76c21281c90ac2157c0ca86e707aa013c121954f094a0a7caa18eee853f4d9441f921484871b9c0ed86d303924cec374864d0cd21e3480f860703124e5400894f307a2065421283c10da21b3ca8e8089018a05e400a810f0a4a14f403c82ed03ee0a7c19b8243058a4b442f1910e8c9b1b4c3c6901f0d2607240c48011032a1b44367968d02f2043c292852b0a5a0f5432692d086cb1b4c2a385490f1a10940ca9365105a2104365836483b71e340088195084a0f0406a86d303924cec2b081890e521ba437382530f1e269c219901f272a5efc55583d30366076a4d3cc2d2f5e452c5e0478f8392004406a85610dce09ec0ca81c9084a094c3c6801107821b4c99d81890dd21b9c3688433203e4e54bdf90a715560f4ca8e83871c022e2a3c6c01101aa07242af86e70c4f1cb461b41db87364e0c0778fd88023035421286d303924cec2b0855f0312065437394b104a63bbc008926b2462187c313932715262f04bd4878d03b62dca3c6c64b0f19189e0e480112462187c36986e701aa15840ca842504a6157ca588eef0c961b448cf92710a92269c80f8aab1716189c3c7929a934f192c54e8b7d0f1b06cc94d878f22fd004636986e701aa07242b08195084a094c2af94b11dde4cec0c488a31142227c976880f0f6e20a43c6936328b617d40ec95d30022467c2a48627203e2a749d98b7c8c4f2aac9d98b8a802300d41e0864b264e2a4c4ed8b732f52026494d97570021109606a86d303924cec2b0855f0dce4c5a0e4c9a70392109437381950da6189c219901f0a8e2c842a4852f09a64cec58589ab8782358a313c4250dce07243968afd145a1bfc0ca86d3162e19ec99d8b0b067e108c59994c116161534325858b25da203c313945b253609140ec9599158d269e21281c9032a1b9c3698b2f0b3e40ca212c6d32676065436980d50392109438393d3111a46049358893107a225442992ed178619244d383c11461269e0e48195159e2c045848693086612fc24c83d5242a2c1c9e2957d16051c1e2a4854b0a8e10b42198b00884b072406a86d30ab64cec212854f0a965ffc58144258cf6065444d93d283930654212867b0392192438341c98da64cec33d81950dce0c7c0b9872d184229e4211854d0782192c4d589a70dfe162c91888a3114252ac976880f0c4e20f42f985f528b64a6c22881c90df2078c04b97a4884b1b9c212910b25fe310c98bcc5d18aa407c2cf8c6aa5ff05cc0ca8bc3084a1cb4369933b25fe5fe2885c0d5032a192c1e094b12216461c44a92ed14634d8ca2d85f30bea00d4518510b884a1cb40ca86e704a63bbc88581731859442e0ca83c10dd21b9c36986cf2702442c0b9852d0a4a30da885c433233e1a14bdf84bf03561264ac991110ada442a777cc99190e407c6554425832a14bc2128ea31ddd10960ca852f192a1094369933b0dce31bc98b971703294c5e21286d326760654373931702e630845e18c1ea62f14bc751978102e63122212c6d32676134c29781950dce1cb498b83c11d4610946b15317a5fe05cc61052ffa5fe05cc60b52ff8da6467c25f81730a92000c8e28ba29ddf1b4c269852f032a1b9c1e0842509ee20ac442957c884b15242a6919f1525094e212872a80fb203c97686490b160f042118eef26c6516c22881c92eae17d403e81e30f4e094a968c72d023948562f18868a317485493e5033a066178c39588a311424bb441e936523264cec5815033965e2c742978ea326762c1a2cfc1950bc61b4c367859e9fd714bc751c3c1230e4e949ef4c95a90e561a622c5e32ac530ceb0086f6905b06542f186d30d9e4d949a288410a5a20b4be8852097874c8c9894827904e2d6e97491869463461c4469181112620f43e98895101e152c37c92312afa14e430f867b089611442b280e525fd236e33593fc91131b4c36794f50252221e29e85248c9b178c9c4886886cf17b41b3459fa9261cac1ea88a10a4220f49d640d598860352212d31726c90356212872d032a1b9c36986cf01aa30849eb91970c960f0448188870a5a14bc45094ab1892047461b87d30bbe28c497840d582e60352212c0d5032a19240b9872d136e50aa13dc72d185909be3968c4881ab09ec39481950dd21b9c36780d504de465c45088890d1a1d24b4c96e70849109e41e96e0884b2ccc5578c990366403c86a972d04664fca137c0d504f606543739197114220f49b996e11955035606a919683b70de45e140d581aa09ec0ca86e7114622849768829107a076c137842526e631ac64a8659098e154c216852f09a64b44235442587824d945d08c9484df076c45387ef114220f445192ed04f6065437396df04de0654373842526e631aa212d3652d8a2aaa137cb0b26ca2cba0edc8a325da22840ed80d504f61bfc0ca858b0dce1b3c3409775084e10945858b210c960f04a2d901f03b22c5cae9826f158d109e0ca86e70da2196426385532dbe10b4b8495810c9a2df2212c6cf11425dd4340883d0fa61b4c13d86e90dce1b4421293d70dee14b42ef92f10baa0824ac983530262109c2928c5c884f19642a9970909d5109636788a10d021f4c45192ed01aa065437483c126c6516c2ef81d925e21754ac982090bbe1ca48869033227a0e742ba82c51fd63a8c0c5835283b709ec3968729032a1ba437386cf03b630848cb83c11146) (q (ReplayFast.packedGroup 6 0x354751878f03921b4c99d882c8dd33c2427a90e481ab02d4a988195023e14bc3c78477016a001437386d30d9e1ba419f933b01a91ba629788870b3d035637380d518d507260b981c88b3f32ac3c78c86839302d436981c90c66151c2a486890d1e167c08f852f032a1b9c369933b0dd25e047f588c08dd314bcabe887d0ea24f4c62a878f18d507260e480b48b3f54c405a41db8852529208fc0b5119e076c00281950d9e167c2f986e90f4e3654335811f0bda29d492047a7919e02d4ad7859f03b6065437387a711811ba62cf88cf016a56bc0ed86e70dd20b7c46046e98be6167c46780b503b6065416f811e8be7090c05a459f9372167c0ca93d311321fbc449883d112a211437e80b5119e56bc0ed80050dd21b3c0008d952e364f0499b8c470c5219ac37b895d177a32045968ccf2d8a0de4a5f8ee48b3f02d446795af03b6065437486e70d9e23149e08c470be632ac695859f0ded17ce37380b5119e4f0437495af0c0e4cdc0ed82ab032a1b4c2f685f3067e4cec42049b9800a00042a480b52c4a233e36780b529b226e446789a6937326e4467c195119e5c740ed49b9816a26e41c888cf163e3c5c54d49b9919e076c0ca905f2626225444c88450fde5c6c9fa8b7a919f001400086e703b606543d38c990d9e4a3405a47a78c8217b43d341db816a2314367928d118a076c05a86cf119e2f1c92e89a784c230d2467c0b5032a1b9c369934917b24f045ea85e3053e4cec5db48c5800a0002460c261189122961308c3683b71b9c002800103b602d40ca86d30d9e22943488736914b240c99d8bb883b702d400281950da61b3c413800126761cdc3488a4b03b64c3a08fd5af0c922704bfc811f0bc60a7a443c6891b2921065858bb9016e22922f9c0b50d9e47740ca86e90dce1b4c63d95af267617cc30394a718a920fe341928e905b035458348158bc6444a406c549233d1e9e16f86732db91e3e1eb867718891e36a56889286cf19c41b3464d8cb65b22275c55309d517ce374959311c65f620e6c1cd04cd167e44188532dd1109632c84c7066f10b49ae429f96b64d8a05ac0b5000a065437386d3066e220c43e92ed0ea24d8c99d829e866f02d437b429f853e31ca05ac1950bda001419b80b5188631c42f18cad0bbe3fac64d944d084a322219bc1950bc60014621859f18da1ba42f98c850d0a10cc25f84992b260cda2f9c0b5032a178c0028c430b3e109463645d584c230ba2cfc6e90d9e1a042ef85d52b26310c19b80d48a732cac82f44858da61b3c29e81390a490d461308c38848f098462640b5800a1b9c0ca85ed1962178c65786810bbe000494f8c730d9e02d435e862d25e219343628247093e322c37485392b26167a123c0f1057a415205ac195000a1b9c2f68cb1098e31cc32584bf1916129437486cf0a72564c2ef85e3195e162c05a848521be202c2f9835117ba091cb634351832a001437384c718e6192c25f8c8b094a437c406883d0fa620a41e086cf25e208245098a170da6084c96e835109ee55f485e852d193a05642924351800a1b9c36986cf0d96134c1a88c9d0262221a2f9c3c11b0102d600286e7032a17b465884c718e612fc645864b094a1b3c2ef85e3195e4bc43408a13142e2e4c32d95c10d7e08c496e80b521be12162a68ab2816b051c373800517ba19fc21186cf032a17b465885df0bc632bc978853907aa284450a85f50be60c7c406880b10762054a2d8485016a1d743d481e3038a085a326c65b00021af22cfc1950bc617b42ef83c108760014373842519622acc65786c50d021af432d8b931ece473a29cc5e30bda32c465786812f19109e0ce9576884b152c0ca843b000a1ba436993d3067e3fac44a92ed26c64d942ef83372b262dd41e883d32642109219bc195000a00041e090eb066e42f2212c6cf2fb2326ca638c9681ab001412180d506cb0984611429faa2e4f4a0e4c0050391090e3678689000a36520edc4271125035637380d50d9e001463986891b2a31ca06ac00501aa545c34480052a2e07263678d9481ab076c00280d5161a3c5c54440d581aa00140ed89cd139e06541c68bbb2e3a31c45de868103922daa06ac00503b6417c5b580d515122ed4b6a41db8d9e1a2423f81950f460e3c0ed82430a5e0654ac693d2848726e45d9971d177a316c0e48b6283b71a240028001250907261bc97fa81ab05cc58640118a92153c8cf8a7c800b001400881950c921b4c0e4933b03b603548cf854927a61c1444c8e99150503560ed800501aa1b4c0e4933b0ac2157c627859f18a1076e00280d50da6072499d8561048629f400881c9032a153c0ed4243800a004406a86d303924cec2af81950dce407ca0c8a7f03b72ed49e940058022065432480d5039215842af831f0782152c8c38827112a224c44692ed101e20f48c0936328b64d942f985f5006a090c0ed92310c3e114422580e5096627ec40f80050f4e078c94d88cf203e23120edc011032a0f042a59187112620f4121889525da516c9b185f50be622348c0880f104e192406a81c90ac20c7c0ed803508a2112c07284b3103e1e9c4fd800503c6026446042438a721be20edc61f246100460ca842529621b9c0ca81c901aa1584212801103b60a7c21982430abe3124777836517b10a7ea588c8684871b4c2a3878d0d9e1a4c9e6869301aa) (ReplayFast.packedGroup 6 0x224c3e48be9280a518204ac1230dce225c3c88187012a025c0c1889310522254976864f07822f4ca2d93a709fe08ac20481dd09aa135c0a991c6813b121462489a5134214a4625809d185615842ad8afb186a5fe48be96df14ee18b42a884ab017a0baa255d6df22fa5c2c61e84d9134a26845ba83c10956276c378811d0c0e178c89c44ab94ee2fa4af38ab4813b121462485291896468461a855f15f629dc2a7809d05d72fa4af388108187199c94b409d989226944d0970b237605c48cf86dd0db21b8404e81f5032a43240fa91a1233e138436e86d32e162694061856717863e2a04ecc4914ee153c4d289a12e1646ec0b891a1233e1b742198c3d013a030c5ae8c9d252e307cb9b8cac818729dc2a78257130647145d6409d989230f4324831f14ee153c0e286dd0db21b8404e8c1f2c5e19a41e0826903e240bc0ca8293053a2f4c8428e17045a216404b87a5238a1f04175409d8c5e18a425b80c309320274a644485934a14a462585552e16121461a855f0ab62bec6158433256e1b4c0b884ab29da13ac61e8d4907a2198c64e4d4996ba29dcb778c1f2e6e1534656c3c12cd132761e89593096e481cb1a849a89d71554a7692b709c21b4cb85865d0ace13ac5e1c4b7240e0f24b1a91f8895729dc5f495e7024612acadc865d070241c4bc888a124d62eb2255cc3d09560f44ac983cf096e5d2a255d6ef183e15341e08f20890b1554b858529189614048d096df22fa5fe4615856115f629dc2558005090a1b945f494dd187a2dd41e0854d156912ae57d89a5134215548dd8c4b234230ac33d917d0c7618b426c86ff246222845e1883d0db61bc408e9373187a1f1c5f481f51f16075c2559232978726944d089db17d20d646a445298e52000464e852907220e4c5d693c1023a082c9728c49195a30ac33f8bc3109e215442987510fae220c74086f90a0e0d4a740d1872ff12f0e42085c7186a0f545e14cad993a14a41c8868f195a30d49728c490fce5e54736d33b0a5e26dc39c4cad8d1e4cdc3c9d1a1035615c4aa745298a522bec39492e5189232b4615855d186a5fe432780010dde136461592e518922bec9e09625269215245d68a7729e602dc0d9870d111a1e4c0c981310a4a14ac29d83ec995b4b946248afb0d1e1f9c9429795233e4cec2a48c1f0e0f193c7364529993a14a423b868f08663a0447f88fd06ea3b9431e863f25ca32b45998b1f0fce5e54383959e9dcb18acb884e81a5ca32b4219868f071e0dd470086d90dae1bb48cf933b0c7a152431f8e6d17b232645578c6f195604d4105978b06a632943ea92290f6e0a9c5c74e6d8e1a224c44c883d0fde5b14abe8a9a9c031ca463f4d81ab121fa2656c68f071e136499b86ef234215b42b881750a4a4a04aa74529993a32b42948d810aba38049728c989c030e3c9b4817702ea0dcc1b686ef1786380400292e517b202dc1ac8e809c03013c26c86e32852165c924806b07d936069728b328a5332746c0838f15b223f447f86fd06da0dcc0ba81771c0249bc58f8bbd158a39b472c87330dda42a459693fb0a5139b657583591a7e3d8c283850b18cd396692480050dc6137caca802c9c0323fc0bb88fd02ea49241b986ef2a4600141b687292fe9360664e8cad0aba0e3c1b693691b022f1c54d80b71c0136061b9836d0e5200046c04e01836639648d18e809b031bbc94286312a460014af04cad95222c549728f17190d32766568c9d0f46360423b8e010aba324c3f393470e761cf49b48bc70d9e1b64314820b016e4cec7368c5b043a5e2c92d8c8c9c03360458f92e5166628ac3d18b2d0a9e1f9c9a3873b15b21b64105933b10822c246ffd33d109d36066b18c79162a1f9c93792ee9ac71ca434780010e7932763778c9c995b05cc64e86ef186a05cc656933b183e4b946248ccfa9fa461a64ec729193932b639486d9193b000439d4c9782e62cd2642c5050a123e7263dc0a9015e196c042476f888a11f43b745ab809e16aa636c20b10824dac4274c518c7618bcbaf4c478cca1c9a622c099278e4ac2621d2a12e4e0ad25e1c6ef09b20ba42958bbb835253da5dcd0e71e1613cc87d411f83e2047a42ec6750492194c42e4b8d85ae4202595c359216d2ad60918f2094eb05ec6ff4a318d1e128a398c72b249a1cc2311c7c90c45285620683ee938319e44e04a1181461c3a4edc0050c6e10e49f0445381e20c0a226c4530c3211324e6c5950b2618324e0d5bb261126e604c8dda919f00141a4834504724fca462cf7b03163a5243fce8103163d8a420c677244520b638b93f90d391e9e16f887f11311b9e2a8925e8be71a3c1b6873c8b3f0de418990652c064d7a29cc083005902d61bc80b48a1f0764a2d44bb800a00f401d8346818712ec0614243800a01a401e803b00ce5d120e4c26115e9065600283432c420d2208fc1f501ab47ec2ee8eeb0bad02d600283132ad614e2008c2e51569001606a86d3267617cc002811f0a5e02d40ca86e70d9e536400897811d46167a008c0b50d9e536408f852f0dce1b4c6288c5518a600445e84005816a00143678c7e81ab047c29784d3016a065436986cf01aa1e3c75181c90aba090c417883d0a1e1bd4ac383d50bbe2e34a6c933b18d1090e0ca811f0a5e0354751878f0c9202d436988930e1a153c99d8243150507260ca811f0a5e))) (q (ReplayFast.packedGroup 6 0x13642b142cb886628c2132c68f0852128a10cc685009e0124214849c83071a24376847e8233103ca6f851d00520faa04bc529012e04640c1821904ca32642af848484cb0994b29817309fe0c9c16592b70aaa1b4c26f95b90e4e0f44332973706ee157c56293b1164d0dde2a6979b191909961be855504ca1c5c0b9817502ee0dc426b84eb09fe49244c183770abe2b1443a8ad886ef2dec43a8bc684cb0decb0381732bce09941658d0b064f28ac2af8a9a85972c242af8c5a84cb2bac2af8c008433060c6588c9b156205cc59a855d1912155495b86d31a9e31c4000928b271a51541bd947c8307060c6588219000a02b210cc2191416283c26c855522fa18dc9f542198d9e15548be862d00021c7a0c1d6df09b20b2c0c48561030613545578c870866407c9ca8cab04ca0db41ba821906ee0f4c91486610d265cbc1c18bd903b230440918309041651b4193437786da05dc21996df18de2abc50484d92ec259fc1bb95e71822048c2b38ca507823c1a2b3c66103e65b6a1bbc00503e25dc210cc2cb0ac21354643836d141213640c18177203e10ccb6f8c6f155e2e3cb9b809904320ddc00297712ec259fc0fa8ca50c0e34ac1e08e1886ef2abcaf38c11024636ca10cd6df18de2abc5c780992e6e0db40ba901f195606249ca91a1086659c41e5802b06ee15ac2b7849909361a4c5ec938300de08640c492e10416374c0c68dc486ef5b7cb388c6f171e0264291937b1be909960bb81750596062450484d90ace16d412c826506ed159e1658189272a468480f8433155e5b7c26c856707c60ef41e985b520be48a4af38c110d26048c0d98ed10ae622d424d45b5adbe31bc5578b8f2e6e02642da456786de0dc40bb81752dbe31bc5578a092cfe0f2c3858b8f2e6e1c1c04c86690ace00140fa81d70b765d0c30745678ace2aba385cc6f155e417caf38c11024606cc7898ed10ae659f478a84431b691c1e0bb817518de2abc5048b8f2e6e026470583c1194a5e742b3d5e72e7a304226ad6df09b24adc2aa8a9118a65c2c8be854d02ea18b426a836d06fa300c5b844d598a62a4439395b9000a222463e83d109aa2ff2165d6df090a155416581732e1645f41b68a2b161205d431687272b7200144448b2707a22bac26ac3c102463c1a242c17316650b2eb6f8555235a05cc8be8aeb11fe23f45158b0924b2048c2a68a5106fa36f45624183940e4adc4eb4119812e14a40c184850232135416545638096013c29544f993b2275c01644d58ac25b7c27c856722fa1524383856309aa1f0480f870a8f835e8c5fa470b8c9e497c38288932f4e302a26acc5309aa2ff2383d17d0a920c4ca1496df0ac6168463487050c92504c63183792c7916865da925e8acf13e42b096df08662a4462997ab0c9e13545fe831328521c1464044f9800a1584b6f87030ac613e45fa8bf717fa193c80f87051815158e2b096df15222a1480f97ab0c9e1c1455444f9adbe5eacbd142cb823214a404b81832dbe12145158b090596001457584d58dce5e9c44942cb859628acb6f8b090aa2193c378870516590b2e47f817511fa05dc9248a2b09b2548c9ec837306de2bacaf381231e09099618c91b3095504660c18529012e121427f843309d6135c0ba817724920b2c26a831302325c2c13285470db213e425b85670ac60de472c456788ea53fc87b4563896e5474a729235093601c434583ee89f313fc0ba84eb09ae05dcb85802d000a157c515854f24922c2427c93d103ea2b14b9b977101320db470744f98abe2c245ad85668233121426a8553090a157c584864f1456153c26984d702ee13ac0ba924909fe1c3444a8893112e4bb4414879109f2159c08c85628acf157c58480051456153c3818b2728b60764bb8837106f2159c33489828ac728ac2a78b090c9e1c344469181112a1edc0ba87030ac62b14b9b80990b420db42dac7491c251686002953d03b25c4c8ca456386260de483244f989fa061c1df83c10132158c59344d58abe28ac2a784d302ea1bf40968aeb024616842a98b090c9e1b9c449882909f2141c93784d48b43157c5158aeb024605d4096854f09a61bf467994070e110b2e04b81751536153c38382cb025a30040918f0b06da3c62165c1830a52025c24284ff08661c1c2a386d90dc21b4c0ba84eb09ae05dcb85802d04ca2a6c2a78b1f08ee1f0462d84b70b420db41bc8b7b0366471485c86510e0a3f445e3866b192616d416545a198b600b454d854f2a7a396487a81d9039607d45bd84ad208a520c646870b103e22543f892ed0b42168c2ef83bf2c725324877807124191f0604b81830a52121426b84eb0e0e05d40bb970b005a2c7c54d854f0c9e1c3444b8791111a46040d9926524d645fc6498bc72e0a2dea383c1831536153c58f85530e0e316a2b3c55f238a2b6227fc4ff0abe156c58a44ff963e158463c44eb91fa157c4f444d791fe157c4f544d599ce597a255c6db2eb912165588f1716690bae11b92ac83bb5184a2f930e830705cc04b409da6b602ea04bc485189214a4625809d0aa6025c57d855f0ac230d4615901f023a319460f4097890a312404e8553183e025c6678c34812f025c0028485189202742a98c1f0c9e15242948c4b134a26840c1852d2eb257b20c1cc490aa6307c05ed58d230d025e2428c49013a154c60f8a770dce) (q (ReplayFast.packedGroup 6 0x4946868ce1020604140b1819d011233ec067813f0af212442904143816603fc0a180e101b234349808ce082870c7cae28d17016631bc6be822b1af64a740a1803302ce05640b18d7719f634340c6942288d709a411e80ff060a1aec6bf4143808a050a111c0b30af215cc6bb84f11af1050e6528d1c8167088c6988ca51a3a00cc0228143044a1374686814f1aea02cc6b7846b055a33841558e810ebe207c0d5936908ee12ca235cd751d0202cc31b862b0bde09a41dc8d7f1aaa3324b9b836d08d61c641c344dd8c6e1b742a383df8aea35fa1dcc5930b3209a413894b91a2d088e11183b887bb058c3f64223834633246528d1d028601140598033029e362c0bd8d1704461d7c3ce81bd1ade06246e9937d19f5068e6028d54828735d407580df01ca36d469840b387ea1372007cca50f0200cc68e8045028633ec0a48dc514161d6c00783dd1ae9003e0078d1d028633ec0a48dc5006601143c08a0b0eb6035c08281a30556035c3c088030832103420d8d771ae635f4b1685090b82062405983df16b63382007cd1d028633ec0a48dc5006601143c08a0b0eb6035c1ee800f1ae90f7607580e91a620ee6686823d27e5003e3c08143141633ec68e87ad1006068c20c840d083635dc6b98d7d0a12544c2e0800f07b9068e68e814319f605246e28033008a1e04505875b020a1b5c36f85950da2068c6bb95db077235ccb1681891ade374c69880e71bc5068e68e814319f605246e28033008a1e04505875b034621ac6b78dd31a62039c2bc8d0c941733ec2ca859707ea13745058d7d07fa35cc1f683ef092214046bd8ce1032221aa26ec5930b2a3b6a0d1ce0f1af5050e0a18ed11a61050e6b781591a3a011401986310c7216542cb82d5044a068c16681ad028604f40108ee509ba01c406280ef01e60fb46868d751ae6053caf144dd82b235bc31c863105aa068c16681ad028604f40108ee51a3a089402280330b26165426e8d0d029e2ff226ec1591ade18e431882d503460b340d6813d0042033c0a18ee51a3a089402280330dae28c46bb84dd02a212443ad84051ae928c631886370af228c2772c6d701ae03ac07380cf1aea3434248857909b9068e6b78ee501ae038c07380dd19923434670808103460332772cd1d044a3b946b78d1d008a00cc2c985951dd62ff63ad83f517fa59146be4eeb82b2053caf58d0c9dcb0564037835e9db75914b024ed1847a525a740c5930b2a1a5434c86071af9396607481bc9b8b08941138d311b8a35f2707c5010b2a165c283850d1aee06146b94dd39ba63384705c0f1057e58da6f1d1e51a19374e0c88d7a995b33ec6b781a90d912ff61fa8cad07fa2ff46b94dc58b261654b0b8d7e9b7b15f46bf4db59aaa338466480a78102029a6cbd5fb2b8a33c418f817b029e04926c5cb8f1aa9336e06d80e719b53526024804d05a51a7634e923f24352f4e0008bd29a3f00ec2cc8597011204240164d0b86da0e125e9cbd31a9933ce1308b6099cf098453d4bd397a65274ae84cab9956366a656c403081235da652c5950b3254ca5e9c001194a2f4ca4686310c561afcafc815f182132965e9948d0c6218dc36e862b194a4bac35e4ca582ce18c43158ca49957347c2e08d8a994b57e42bb86c099132814105896e97a72f4c11c95c506720004a7d8c1097a700045e94c7f9b3635fc2ce8d1897a752342c98d9b1afe34642ce8bd3194d05ae0b5816f249131f6166839c98df164c2ca841b26ed3196a2496d12a91314eb2591d6982b107460a4a0b8482282a60ac23f139930466cb8cf685f701a403282fa9807066c0e14bfd8b2a165c28e83ee97ef055c0e14be9a60a4c4a063c0c7093d2f6633695a697a7164c2ca976a97871a6469d4b8f8b261664145823704012d6e23b80d294a3043cb0d4a318a3a1262507c5e327121712505c41b1399282660a8123156527a631786350d7d1ee63dc8edb02fe37023dcc17d0f71276620c92c88f7306046f147b38f661ee24d2c12303c23b9a4cac6292d49251e66b8cf702f6344a474c2d705ca257a444d3a310f52046a33870c8fe3193c2f295a124bd1f0655c87f116aa158400087c08fe3467c8d086d916ae157c63f8b608f8315742b08b572c4a2d82383c6cf0da6158a2ddc4cf0ad64b3a1bbc05f00c614fc1bb804f00961c1c4c785bb1366155426c917d0a5618b436786f10e3e04743a389a50e171794619470786ee013c024852d09364c341c185770ad626944c5938d2f0226522ddc04f009201840318743030656bc08e860f134a17948bc8eb9090245521bbc3770b6b5b7c2754529a2be3ac423d914e89d7017c031853e893b0f5c8a84383896e126a1bbc9ad06ee26cc1c189a52ef2262a1bbc9ad070626944c5805d00c61ca41bb849d131e133c2548001009e012426bcead0902451a24ec04f00920b2a1bbc183023a0e0c4d2898b00ba013c026804900c2018c1bb82cb131d0dde23b84a9099e451482885c106ed0e0e24e89b30e8a0e0a24ec98b0092013c986898f003e012c031852d093a156c4c893af09b20f2c29591870de22254449811d25da20f49b286f5132a13562ef96b6893b0124027930d131e19ec327958a890b45948a9847b1d6d0e0e024804f261a263c026818324ea1c7408e899107ae454c827855d041623a41c9894686ef183c8b143278dde) (ReplayFast.packedGroup 6 0x1ad643d84ed0ec91ace35d83048d571aac05646ad84c226ba355c24304c20c4c4d7460b87da14aa2e9cad5232517461e091908b83190c38244978dca1ad2235c2550cca584222fc04d009218ec31982d288a70f34478855b11d90f362af856113a1022e02280410f863d5c727808b0ef617046e6846b079a196432f91fb0c163d547cd84971ebe09c4498892508a616747c6845f1f05125e0789686879b022c3e185d10caa125c1e68f8d008a3d5c235808b0ba219548fd8f550b823734221891b137e09c42ce8f5f0d5a3e6a1e6c0451eae11ac04585d10caa47ec7aa85c11b9a1f0c20686b30d560f347af8f9b1f0609c42ce89248ba3010472787c30ba23e342d9c0f30b6517462e88f9b08a6174a2e8c5d108d617046e6877b0116010472780451eae08d42d385a91f063d54221891b04e23d7c07882fe8ba711ac2e08dcd1262271c04c88d68ba311ac2e08dcd008a3d5c3e191fb0c163d547cd845313ea271c2ce85d1079a3e0a235c5c11b9a022c0228f570f86199c32d86610c163e6c235840d0ba23e3422989c688d7022c330865b0cce010472787c3079a3e0c2e98f8d01e611aa2e9c7c3008a3d5c045865b0cc2182c7cd86670b8237342298443138d17063bd808b0082393c0228f570f8657dc2488f8d0ba6199c14d865b0cc23d543058f9b08a617044fa460b846a10442e7860a8ba70104b1a8e4e8ba310342058f8d08863e0a2e0c59d092f3e0c15ac40b0799022e0208e4f008a3d5c2e080411c9e022c0798f8d01da37340788f5f00de01147ab87c3042e0874a7181d10ba2173c7aa82a31f361b0413884531261022e0208e4f008a3d5c3e18d010ef6022c16081d1056a085a229c4530d323d7a15ac7c3008a3d5c3fc85cf1f360104727877b0116174c68082c1048a125c44584911f1a08c47af86c10d32258415a8a0d24da59ec4d142b58082011433e82b5241e472a3fcc7c3008a3d5c3bd80411c9e022c68091730581022e06880250046022c04691ff0ff20fb23bdc0411c9e01147ab85c1858a3dfa229c695008a3d5c0208e4f057a08c422945b3881a11ae24884ce8227498c9bd83990dde044c0028358867751fc002833a835b513408e40a78b82206c53c81ad112620f437b85df014d06b6384877b136d029e053881b14f211ac53981ad14ee001452d83850b8229c437f86d30d9e1be429685210a4a470442c899b0b1a0d6477a84f109e61c2484e88930b66551c190901c90b347047a7950f1dea13ccb6f952a835b00141c281ac88d711ac4588a769037170453880a7000a296c36986cf0dca1554539881b0df24dcc37b852d023a177c2f685210a4a29dcac991c11e9e543c720481b917a22ec441887b25da21148c0926b14924adcb6f854714de29b431693ed0c960f04a2d936506ce287c8c881d9023a29dc1d98a35042a5d022e0c0a70dfe001452d85c114f21b9453984d30a5e162c63345c18da639b2235c00514b61b3cb3c9313023a224c3e9883d0dee177cacd92f0835b1ca434a87492bc1029e53d86cf29b229ec3678a77014e29cc3728a792436224c41e9213110e0472053c0050b3629ec97286ea80ab52a437b400d80aa038406d8859014e3334659846b001a335465e8a31199617040d68cb7000e28c466583ad018e32d4669818d0a1a1286250886a835b029c0708cc5014e038442c80db1966003465e8ccd08d633545188ccb0b82001c2c98595171e32ec2ce8cc7035a06dc59240a790b203a45ad881b014e356a518c49114612d6eb4a95bc946316542cb965488d7106c235485981ce03a466d88591a660204518903b1a6d28c62a480e719b6216436e8a31233e5312518c1ab1a59282e34a8304800f56f400385930b2e154c1e8485b84824a5242cc0e701c232fa40dc0e919c5200e3968a708f5b0904900479d9b1e11ec6c447218e5a296a29cc72d117914de0a485368a4f32ac4f344dd8c6218dc24f446b8b26165435c92d488c7366c5e18d9080a301446c6847b1b0d0f7e6c983df0a0a141c67e43df9b0a143467f43b982ae599a059c04b021e003a028c47d0902360a003c6370dba151c028800719e2164c2ca85972c4e35dc05983f5080a10241fd8d751afa35cc1f684bf0c0d02ce05983b91ae902ce0038cf12c4e35fc656800719e2031c6708d7b08fa18c42528637093e35dc08480b30dae1b742c985950262149463a89d118ee56fc664800104a6206a1dcc5711afd088e36b86dd0096013c29341a385460e2a0a1d63f0e41040e23196b2818f012468f40b39af6001c678803b0c6218dc2ca85970a02383c2828cfb1ae6012c0aa83f3018e4922003c0071a8d01461ef8d0c801f16642cb80390a71003611882bd10b5001e00787670166014469882231a1a040c0738143029e1e943bb8d6f1aaa0db400394e523be09a4ae38d17070a0c7c42c800d0249001e0288d31044634346aa8d6f06da039c081814f001e1ddc3b386390c5633241dc809b29c2001c18f8d9705460e020a1c0f901e6332467083b900f6026a028c0b300a2040c6de8d0c820702cc0bd817d19925a546bc405180a2068c66440518166003c3b380510206338403d846b0135040e0a1800f0eee012404484dd1a1a053c0928103020a492467d8067034e04f226ec163033a5db2028c143016603fc00787770dae1b7402880e101b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc2cd92b1124511ce935801286d7099c00989a108e625f217fc05504ce281c00982df06d6015417f86b3126a21d400946b380aa019c03489650d6626a41bc836120c50bfe02a8267140e23240328267002a01a417f8055140e00f401f86610b72177cb6c47f9888a420a1b5c2670e521d22133c01310ea015413389350cb6004c02a8039007a1acc4d482590ff20a8a133c2670e8e004c1b587f985aa1c66963926a8d67495c009436b8cae4bcc2ef836a88e70c2c9de436b8026222437b42678026005417d805508e6195c93588a1107a1bdc9b985df12561a04be3401380aa00544b3836b2e0e0dfc4868055002a259c1b586b304d2004c00b837b1286099cbaa8055002a259c32b866b0cf619d44a7895b0b2a24ea359c36b002a01544b3895f0cde166c486871906f61aca38cc01500aa259c1b5859b121a257c3378005007600f48d786b3aeaa250a2cdc01500ca01a41bf830312c90dae00a836b12be24f402a89670076166c3a386b31e21166e00a836b12be24f402a896700ce0194034806b0b362434ae68015092e255c01d803d0e8e26922cdc01500aa259c1be859a86d71a5400a893d00aa259c24b895700ca00ec01e803f00d20c0c1b5890d03c20b9480d9017202a3b7438c84f520310dae00a806500d21a54181805512ce19bc01c803d0cca494c1518943048a0daa359c1231165015602a80150d665d1c45946b380aa0b7c35980550c8619bc01c803f24d6228cb9c88450a925dcc34f46b5802a019401c803d00d2199c12c830305451ace02a866f2e8e56442a588be8bf75044395459b802a250c30e893c80ab005402a895f24d6227c3a8930f11a901560348015002e085c01e803f0b3617ec212894b0a96193c02a87052952177c4ad957d0b723d3c4f080151fd60a7cbf389528bf7005432c86551296255c7f5829f12a6177c2f18f4f12b5166ea12859b24d6227c3a891870cfa42e42fd8911134624522fdd4250bf625c44c383792e0d17ee01f84248b3749ac44f8751230e22843e4803f28c6109445f44bb86122582239c935092e248a1aed2c7239501f6337924e805f194c94d4015805e0d7400a9313112620f437f807d0b1611cc2cd870326e61be4abe84ed10e60c1c2fd84bb0dd625eca1489748bf7019c034835e89db019c01d803f00d2139c272835f1df111ce8ce83091f8111ae1308992864319542dc402f802a0d7403e919d11321fbc449883d0fa61944155802f08e61bdc37c83a124ca0e8c2048153045a0b8c2fd820d106a010c02d407d86ba00544588321002a00f401f892f00fa11ac49185b90bbe17f4619892a88d70d74324858b0642005437f8261122a268c48883091f82486203ec321125e00541ae86ff0556195432c846b1232152c8c38feb053e225444989210bbe178c3e9892b289a5ed448f820904c219ec913807c864300541ae87030e52019c01f806925f21d2423983210cce19844e2846b07820d7c85e4321a5f211cc00a872906ba1c0c3a482550dfe00e401e82a305aa0c845f4846a8643019c01d803d007e01a42dc93e70bbe0d844be8f030dee352c85e902906421ad2239c01511620d72235c92512450d761ae84ed0d661fe4235891908e61aca3fcc6b3092e0d74276890312e61fe4034806706c200ec0358993122a4be44d08611117617b40918f0092e7125c00a8039007a25dc488897104aa4be433382a312fa0b54aa849038d6613b400a970706f60dfc3968914919355444fb46b3802a13b449a92f9007209541ae89c90cce00f41518a070cde0b54b1844ed802a1acc13484ed13521874498897e89db1acc27689a312fd13b6359826900ce01a418f83610716005437f803b007e13b2359c35d0d6601a403388c9063e0d840f0803d203a00ec01e803f2052408476f871909ea4092239c663007200fc23948c991925c1c4b886631205232600a88c912e20dec39689869193198c3fc88c91207005401c803f2de225f43438cdf12e619ec91888a1114e20f43f784c727f9232600a800506f65bc4aaa89a08ff31cb400a46b3892e0d744de86b312ee5c1c1bd87f88d67005437f8067007600fc034831f06c21acc276cd3f213a13b477a46b3892e09a4032803b007200f401f80691192048c6d88edf1e0609c438c8ee90d6611d2239c42d0aae11ca1aec35d092e019c034835f12061fe44d1897708d6248c464803b007202640918db092070f04034806706be01944e3890304d20c1401c803d007e40846fc827120b1240e1308903134211ac49749c7878201a4033835f007e1d1c85e47d989e644da1aec0150dfe019c01d8039007e01a440d89a312fe0d743ec8df91b623304276c4ed09e6319a3ecc81b134601a4033835d12fe00ec01f87d9138e00ec01f8e410892110c861857721a51f6640d89a300d2019c1ae897f13ae110c01d87d91df615c478149d7807600fc4e3c7d91df126fe13883a0936f38d489f844322cd268e1898242923f275c97c891e933719542de49618b1621ca498c3872e0d249697c89f2923715b439b477b9f7a42940c68f628b3b3e9c7ff859d1fcd1ab604c83c11c3500563bd80150d59235e06596972da500563bd80010029221e377949a802b0054009950102f121661eb9216903709844d447f984c21f0e4c9849713511dee355838f00024d1a235c37d08d5) (ReplayFast.packedGroup 6 0x5b7c4f28279140623340c3811d02e623dc13ec1b32acd061e49480a314022334018803306c60e04002955513fa09d40c3427981464b9450040a38146270c46696df13ca4c3c2a784d3274a487a051c0a313a6193c90c8895101e09e413e444da5d2268a194c667085a154ca4583b284fb00c401b8e6284f3154446640a3886626944e1864f014627f43428031006a00dc01982790e1a225444992ed101e1edc41487c90b46113422884fd13e2129431286cb04fa0ca44948979093259c49f349a5806200cc13c88cd134a37a43f049a5814627f43428037000e2694328892923d6256493893090239269613c80a313fa1a1401b800723d20914018803500661c3444a8893111a1edc41491b704fa13f449486cb24e24aac08e49a3806a00dc2d142798a9e2332051c8cd0146270c3218031006615443878de9112d028e01b800704f2047432189a31252546c4ac80a32435268e0188035049209f43db8895233909e613c8895243509e63db92ed0852190c01b8007006a168c4f8865f27c6256413c892923ea1a3c4588a0284f300c401a82789343087410f807700560fb2009c01313b1264e0098a5082d7004c0b549878026276a2d5c0130b552606009942c92ff004cbeb497d80265d621e3c013078d25ee00991ba92ef004cb5a4819802620624bac0132ef907ee00981fa92e7004c93b43b380260eca4b8c01323a125b6009971892cf004c526496580264b724afc01325a5256e009968a92af004cb3f495380264b124a7c0132391252e00995c28eab004c3aa4943802649521ddc013077524f600992d690c3004c430493b8026499a49cc01324b124d600992489263004c8f8492f8026478a016c013005901e600980788ff324bc3fc908d088642123fcc4490ff124be6f78ded088237aa495d06b20d211ec73a4925854a096c12c817892471a0ca25492197961bda48fc6490e0924663eb8352922b004c20c92b49223193c609400984520022255c6e10955190632590de86cf19041b3490d8e523652481c65b2e81098e2798006811f023c13148fd8e5240223e1c1490f85136e26d976091d31564b7740b981b202e246ac00527e1232600293d8917f0014b154343800a0d0a1a4c00506910d1600283448dd70014375408b8086022a45ac19d116922ee002960e91730974bb448b3800a5c7a444c5011f2921ceae891f2865f1bfc197486f800a5dc241ac62d2c391c6e002871a90370ec4a7348058026107411f92d68fc7066c36447c3820a04923d1c1910292041428680bb2be51e367f19121031e3a8235ad3b524bd1ace1be95b888ff1bc423f46ab86f656e2300c1530df1166e02780491ffa399423d8ff489db4cec21696df27424b04206840f23ee11d42c0866729d5120e25b934b09365abca7f42638026098cb3f4299821e56749c1428585320a14160446b870e0e2c1b78347800a0d1a1ecc60124210eae0098f5c801309c4a6d800903c902ee3b988050176002c1ec433b806203943ae432188760eac1e54307ad6602a414a808485ff01c4037860e85f70ffc203912685cf00cc0188dae8487058419d42178ce2211440b84a9090501ae41e87d30dee0d342ef82e680d3022421a406781fa0572032c2ad209100fe184943a807b3c440bd8e08807706a49be4039829a04da00bd0931ece38c200ad309255e461a009c01500d6005c0098956802f00e400a806b00d2005c10b806512861f0cbe5887d0ded004e01c8013007a00fc7c593e70c7e195401d806680d70bec032803f002601ac48a93e7132600e49898893107a22342c586fd04860c1c37c84ed0ec90bee0328039002600fc17d93e704860c1c91287e311324c4c23542fb80ca004c17f893080d70b5c01c865100cf4c1490c40659346004a01dc01511d21acc49740398026268c17f881a802700e400986aa807300e403282ff002a005c03482df12ce486c449883d2426256c10b8d23281500e603282d500760bfc00a8a0711d224bc03388fd0072268435a89c511aa2ed48c3403980d600ec17f8a07002a257c01c803d2d4249ec31f864f0a920a8c62889c480cf00ec034806706c20bec1c8826113410bee0348015002e085c4af903d0f46082c4ff4065802a0194034803b0606004c03383610002418a035c03b05fe005401e803f12fe24f44be86430ce60b7cb8e85e12dba25dc48885df03d100ee035878d00760bfc4bf87090a9e22e2035c03b0bbe0c844bb80131302005400b80690bc6166c4bd403b85fe004c00a806700ca01a40358361106a25b4509803b0bbe0c844fc82fb262624e4446865b236e21bc4d7887305aa2fa201dc01305fe284c01d803f0dee000443e90bd1e061d4427a870890e700e401e9310864300f401f8320906b01a403383610e8a56bc01d8f03007e42f4033806b0a7e13cc86642fb802a00f413482d703c20bec80947c3802600544b685df0bc6502c4ad46b3802a23a416f890c8b37085ca0544978e3e19941c04473849a27021b5c20b10810bfe00992e50d55099e34284bf2afd01561e08ab480270bfc1338473113e466402a801306d626842cd92b1125d004e02a801500ca01a4133830305fe004c01e925310ea24ba02ac01500ca01a4133830305fe125c0098055007a5c8c35987c324a621d449146b380265c8c239889f23320bfc24b82672d96)) (q (ReplayFast.packedGroup 6 0x32dc76649f18442087459f408d81e227c417680cd01a60094046814587de05125fec0e717f9038e5fe80eb01c6377a662c49b081e3312663c5ed0bca2c9217dc3f905f52026074804302962024694401185be0042662c68f1983127c24d843107dd304e0738c1281bb03746094c6f829e31ba65fc2291f45037607580dc846301341188078997b097c1c782d299773eec73f818b1ec1310e0748c42996f053c0a48f44996b34ec37149f1809227c2659d1ef2d260e52656ccad22ce0ff48a34cad880e0fe48aa4cab846e08f41a04bfd97fa03840748dec97fb37540728fb681b32ff472a80d91ba932966528cab01ca037c6cf4cab9bbe036472f4ca581c203a406d8da698ef07b41a34c759d5a062c7c74c6f82963af2633c393035d314602480ed00f1310e06d8eac9827528c7718e78981308dc11e834697fb038406d8da08d3b190c34e4be98cde54824bac315062e256c4ba83bc979700144e291e10c1d2dbe0a78b6e81bb037472f4bc38c1e060c03c4bbf809e102c03c4bb7808239225c3c0dd01c6367a5c2c1592cb92e0e7cf818b1d712e060c7818b1f352de60c7818b1d8d2dde0c58dcc96df05440a48f4c96cb052c0a98ec296b70b9416f890e96b337046dc85771b752d360d4926e88df18ac31b846e81570a340554b3f967e08b4112903e967f40e4113906089571cb453c431b863612aa3d1c4810f452b561fd8a0c958336946ce84f31b512ad61fc84790f4528362408a0c88832ad45608e310882386a560c443088a44ea55ad1311c4e11248b04a75890a11f423c8ea894a31cb45584a4da7820472312c20b0aba0f5c3124a3d8c0e10449048a4694634adc2aa965090f317949c2444b8c8a2114407844b10f21a6a1d5c16301fa0eaa509c2551423164c330863c920f1a3448347d58c7618d4b264625816e19fc9508c430faa189460440138092004a506c0d90f45281e1fc96589407119ca6a46b981fe1ae420d84ce94030414b2149ff8a7a253a4fec00527c927e61308b5c93ef27dc5ae45118746052c0a9851093ef2d0cb998b8893e7134ca0d41d383a6086a4f8c0f100f108d6026823500f1279615a95f507a52786337867d1685276e33986710cda2efa4ecc4c1097a01e24ebc62d0c52012402784a2926b02dc24345f38be63f22493ce071e1a05ec7e94847a876211c8c849198c5e18a46a445db84162ea213ec30917bd028e13e8b850bb609845ac836d06ea028c5c3892702e605d40bb8ac1126a275c5b2842d2dbe154c5bb855f1232227c3a8921b170625b4212968918761a04bad91ed16de2cfc7478b8093af09f45c2826116b205cc5608a3d01462e1c32786e70aa2275c446870516ee46045c093ed2e422dba4ebc26116b205cc5608a3d04fa2e140518b870aa2193c9ea427d8bb609845ac836d01462e1c4eb8b4d000a1554393862d02e645f451e8ac104fa2dda4ebc555147a048c18f826116b2176c1b695e71e161534b298b649233028c8cb8b8690e35e9c45048198d0a553a385c89f0ea24c3a2f9ca751e09080618a82008bb7028c5c385f30bb62e0c3858b4d061228f4b5e89188e1728f44eb87b1170a153c0518b8717563c5c8e2970f074219ec5608b3f05aa48b45b745f38e5a2d622edc5db01462e1c4588b848bb7028c5c39239114220f43968b590dee177c37c85f317021f4c44f86ff124e55f45bb86f110322d341ac92270612350c10488710bb61394ac990aa8be7028c3858b86822720f490940a38fce028c5ac93c11702044c93a85f315820e4cb998b3e8be741b451e411381462d6418693c117022e0c30385e51b36448c86b940f167e4d24a808b771582044c99840a381462dbc34793370e7a2ddc1c88ac10be604d49378f7a81474a4c59f80a3123305cc56040a3a7822e0410580a317061c745bb8841026a246442a40a38bca028a21bc437130d275e1308b5890c7593c91c47b18e8e56a2128c66f04920b94a6187b12312218c12849d3861a5c54b60888d0e1d270e8fd89c323a927267c784431b9d271e6e084431e61271611d8241068d2586329923686170c2c4b049c38bfa5ada4e0d231233651620ffc33303fd26f612b963a913b0954bf2428781f20a1c042889c935f48f41b349a9adf2228a4d2c2e505ae2eda4d1c47d017d25e61c893f692b310cc8d096952fbd24a611b83428f63092433782e50f625d4247bc2b52c5e238c29048cdab26120a45fc22f16f121268d596648b9b17348ea483b8c8628423c5c6530f6e203c04c91be8e27020c0bc46238826133a2d1cd350b0113f63a88708889b192422693d284f30e4493a4187837e070403c40a385be508201ac0351386061c3c591812dbe279413c8a0301462804935924712b2274c38991ed11d100d613c8a030146280401a84fd0b4627f43378623023a48c4450889f0f924664958930312520dfc4bc462384f2280c0518a0106fa5bb449445a3814628042aa88cd006a00dc01986570e8e1c7c9c680050a9a44ec79e9035117e58a4b0f44fd814628042aa95b913e200dc01a864b0b4620ec43384fd13ca468494589d30e8e0d9c4fe44fd806e00d432585a3109220ac466854d0a5e4a1a0c3c0a31402155401b86632dbe27940c395b90e4a27c43a3852f2a5a27f20c3c2791406028c5008035030e0dfc1be8979023a0c2c3119302830f) (q (ReplayFast.packedGroup 6 0x1b5c34785bd08320094242803100524f04a8e8a0c855f16f420c87e7004a121401880d100521a54a6284cf08ae1e34462836d09ad099625b858481a300a401287e72782099406891dd0dae547465640d1804a09942b58029298a1f9c9e08cd50a9214b40688559060a35d2132c485004a1f9c9e080310b7a10641328cd5091e124421a82af015109963f38025090a00c401493c10b7a106426291dd0d1e1b5ca8e8265141b10d405444c58b7a10643f38025090a00c401493c10d2a53142678d1f08c2115c26b84c5141a0db495d873a941b13246a545bd890a1f9c2c244d7810659040bc4485804a03d40b2802903850c1653a84d7090900a665b87e72152009406885bd0fce0c1401496070f1f0e1c1c28297068d16f6370933a805354041c8802919b513162628f3c89933c440be8fd6898b45dc80590931d663e648ba91511b22039c3d1442f83e616f2182c56f0fce059406885790a7e10547428a0c81b3037c0758e7e81a3009469194d4806303e42c24029acae57da012cccb0052154c01280d100621a543f393c10052347c2968ce51a460a4c2c2830525264d1c15b8667273e0afc16886cf08aa4a942c284b727823314af287d50f1d009601485530fce00a434a93c11a3e00c40688d3b0b0a132425b93c12f7210bc99c932d019e4a4c9a382c305a2009433180d9215110be3dd8d4a81a300a40b285790ade55a423a40318fce540434a829300622e043f38695278200a468f85532a02161425b84c901a249fc012842f07225ee485480d90cc64e3426240d9870e0e143339417098900c65c087e72a02062434a93c10052347c1578cd51a7600c42b58ce529f6310a018cb810fce16142528695278200a468f8d3b055e33545db80d92a0206242968ce52d625ee410e8147167e3f1c01892d90bef17dc86b4031806600c45ac4d3b98ea15ac662c7b91f952e062bc87e7005215bca7f8a0d833e1cf23eacb811ea102367a9900f032239a2014c7d527fe1a543f393c10faa00a450696571b52331415f82fd1f9a515c0464be788322f9a506d2e50d2a1f9c9e08d1f00523394691830505261a449a382b725261f549cf86cf1a76283436d8d791afe185c66391089a7734ecad94d799af64d1c9014029805235e43f38da98ad634a26d3c36d215135e634a80290832348c26740298fce1f546bc8da72782348c6d48185004a00a4066929302f136a6347957e9b4f1f546bc8da59a464d3a6bcc7d527fe1f9c9e086951a3e1f9c9e08cc5141a1f5463a8b831a9535d658b8bd1162528362b7857902ca1f543f393c10d2a070cbb680ef05fe35e46bb8d7503021f9c9e08cc519aa1f546d293ff1419369653a844514f91f563ea87e719ca53ec85447d58fce1a5469187d5083215ac2678d29a3ba1b648cf47d58fce4f04a8086951a3e0a4c3ea81891af235dc0718d5b18ea053c0de879b25ca05cc1c28387063e09a4a7047d58d2a1f9ca8082932782347c6918ce509d605942bc856f27e601e46bc8d771aea10540c084f5227e57949c68d292dd61f542209087054a269451b4d299a5236860b98386807b00f47eb4d9f8e76482c39e4d9d9b3a059c1a24d9d868a4dfc1a44cad8ad6331263acc751ab5125e24b8384941b32b47c78e271e62451c8b28a0d1d59365e02e89729b2b373c0bd8ec89b27190c3228a86940f11e45034d1d9fca364a5c3c1ab26d103665c380d88c2f370c30b48dd9b7e2374721818d1a39237646e818f031a05f471b48dd91ba06046934c43843a310a6c9cfb91f6a395476587a31e85364620183fd2251363e2408eaa9977575403c48c5918a3f5a621cd5b1af22cfc0188c4298eb35e40bd8d769707356c5c18cbb0d3231d26c6c17b1be5362e18c802c98eb31d48004d7da002389c0bd8f3098872edc6568d7d18864b626c4c261143d361e34c91309b0b19b43398ad6970f039c5c34d838cce0a926bfc387070a0a2ca7d83469afb052c7b74c139f3e3d8434c8f8e913b1a6489140dd98260372146c89d29c60a8a0f4c28d03d135ee15f92029af337cc71a86991c4d35de7798f410d323cc26bad16121261a648bb4d73a1263bcc27a90869adf0a447b3406580ca41ea6add0111f7535560448179022e467a696d06f1f6205fc6f34b81970234b47284d4b945228948ac8a229a9319b43388a8e868308d4162810083a747540e9834684030d1410083409a8f0db41c34d3b9a62284269bd4ef093d34ce1a283410dbe0a6a5dbc043176d34c620a97889a5b063475a4ce580ee3392694c173076634a41c28315068d34a60b983b303e20e12691c07100da14fa68fc41d0c1e3396039853e996f059cbbd94fa85273f34a2b853e810b021465b428185260a023cec79d19c934766e5817b1d89345e6ef81811ff501960328e9a9a1b36e40bf8f2c9a0305ec0be8e1c99f733ec3c74cff85060a5431e478f9452289c512878f144533f60d98cc699f73f54881817d1e1d33c6316940299c718a4b614ce199c239840be817f1b6533866ec8f591d9d336e1c881ae98c317b42f28c60996f10b40544c6f98de32da66ac40f07e12feeb2e81ae97e72fcc2548bfa85370a6c7ad43258c5a0c92669c40307fa4492666ce7d2129332e0ad965c99933ff472f84811fe12ff62f285ed194101160238045008239ba071cbfd01c52ede0238bb6996f) (ReplayFast.packedGroup 6 0x486444992652e1e50aca5487d307420e8c37b86f901ce08b40dc8df8861f305c4c489850cf6156c6d7835d26aa4f5c85c80e7045a06e429985ee854f156c39741e384c2078c212933b077e13441538c390a9e53c2153cbc50a9e365a0f1c2610dfa26845d88c39185e26c4611854f09a6193c3868895112622343db88290f920c3c153946316c22fb40f18c41181a4f9a0f1c64f0e1a224c4148895101e4bb4269842307820a7c320945b09ee1144253822b03c614c43d4833a934329342a889a11b2f47145d34bc58cb210b42a984ed098e11c4afb854f178a156c2944bc5a38a2e92526cc911745268692f888d2302491c9358ba48f571a1c32c933b085a154c26397030dba429c238825d1b2e4f3a397d47b0e5d0d461a887ab04c230dc6248c2d0e5200048ac8a4c8f570d443d58729134230d43219219112a214c000950127822e9cb86811c93431f9ca8093c113422f1cb998c929343190c90c8893111a20f48db921326122f123d5c35126ea1f9ca8093c1023a1eac6158097175a0f5c8a9820b1342414a3e8c30d0fa25fba4a4d0f121da141c7b946cd8bbe2522313c55113a50d4636683510c4e5d1c3968c348d9b1b3412393751896190cad546cd9c661b34721cc2d1c7f491c71bd4bb114138d634682150bb91b36269830d0d9938ce396974718561c2c92347d18c2a5f2c28187d1069d38c617892c32fa6429cb2d91d50649389e28385051f11388e66f91ed03b501ae184806a9c43082c9598840802f0b9400b4e1da1fe3dec28391068f670a9c3d994149c3721c491c4e0f8ab64d0a10bc645042d37e6299850704191a762f2869c9be30adc7f94defa7161c226f6c3092f3d37ae34382f12e5537a61be8c469bcf511caec82a69b8738246e191049bc70e141c3831503e20d1a6efce251e5e05ec7fe44c9899244126eac62d0c661af25b2cb65204e08a4830489d913a4202042c62d0c6602126e9c5070a0a3d2a6e7c23916de3b5a13fc41104fe08d25b2c22d16c911be00383bf08dd24c603b80731261180e302860300f137362099788926324c49064dcb8c5a18cc3604dc589325aac24d41518c5e18d4360412582a20492020c047008239725bccb791c7d2dde6f08b771b592ee674e8f7f03163f82374c6e9177110be330842e9b8705fc7eb46e98dd213bc2788f0684070f4c1e880770405370627a8f369b7b33fcb1a4dbb8d26284a6dcc0f929a936de038975283cf1bac0f34db58e5a30823dac7b514f1345e12e8d169b6718bc1664dafa4961bda185c701061536a657b83c115e1365612e841682ab055430b4d91944e178c5144d8f84c22bfa4bac00509b225d26c6c2611599361e31686330d8535fe3968afc9af758d4ab84d7984c2312a6bacf3f1c6605ec8074c77862a31da6a5cef102f637c2528ca5114ed1ed63968ab2890b1ed42424d1f9a3e50f269dc6850945083e1648687042a083c9b74d1f883a10643624d17841e0b32686c049009e126a17ac2f907150bce17982f500f10be617b82f900f134061c88fdc99fb0db40d74cfb8cb250c2669c0232e9d32fea3c8e30997736547a94b8397063c0a656d32b0571182e1f1802c8baf175c3054c4388fa11e472e49879c86261c7cb818b1d610b1e7c082c7224112861fc84a092eb25d4a144be7952a1cb45374b8382f637f25c0cd8d1de52d961158b3f0696404a5acce1b02f63c9253acf2b02f638822f8c5f107850346973849a811b034404642c783223a82068c0d1058d291e517872d143d00be2a6802e83ab4fec0ea49a381be268a128c64504a113b62a984ec810f03d40434a0d880e334a11cc14f16c9076e34281da83ff08e40ff4299834e0a624c9c6d90485136e0248992886310c426d494386e6250a416c6e51059025622680948b774e742dd47f18cda1fc24bec00512f909c67198271206d261e0c6818f1c99227644e9116909301e44ad89c48bcf0dfcb1a45bd8476075a29cd3c32ce214aa26bc04f0a36261a262ce311e7a3acc7cc884910d5123e2e789a0890b126c26e851688d3147c0d74461a27e361c84343fd9ed63a1c77f90d1217e433c1fe87a288b745942f39096886b153c2a68b0a875f32fc7d742b79a020ada18ec53911c9030eb2d80c32c690c1e8068fb90d323ff2177c10119750bb617782ed00f10756a71821f062a0d0a0e7c1cf063a075415042d186e60e6215bcdb702fe3c9a157c2af1a2e3b52157cd0d02f605f47114293aa4e1a7a132c0f3270507a6ac6921a804b589c0124087abbe5452018c41d148e181a014cd8f2285009666580250fce1a540188029010e11a422d82b70525021e01280310d2a1f9c07b80af01520a54141808705a20a4a014c4850fce0abc13286950fce4f041578d1f075e00940188485005235e42de84610faa03dc9e094e503d2579467e808c855f009401880f7090a1f9c15791dd0d1e1b5c18342af8fce0aba1d7c4850fce0ebc1328025006203dc3f383af23ba1b5c3478485060f0c1c2c243af804a00c424280290fce4f042968695075e347c2c28461180a03dca7281e9198e33ea15bd347056e0b421d7c7e700621214157c69517ce1612068c18f031a394a018c4850052009406880310ad61f9c15794c52d5e03b4b0a91dd2cae0b0c36b83ae855f1f9c9e086951a3e2e0a018c5bd055e12dc15787e723ba)))) (q (q (ReplayFast.packedGroup 6 0x5b347de444babce33821dac36d263509d63429635263a35ea0fdc09721a907ce33c9414837319ec5d5418785e21a1cae4413382e60152096c613175501560dc92e503f606e401381f3026609d42aa8433233e5c2c08f8171271a4a2436c83b52c5e5cdc314865713ae01541d9844b025a110466284bd037e06740c38849094624c463b444b85fa2d4c4d28d7280ab1a4c06585550866467cb85811f2aba0ecc37086d900aa1d620fdc0010372009c0f981fb08961d1c2aa919f0dc21b642f3444b8372009c0f981fb09da1d1c099973708962eb460f8b5d012e379a225c55502e2467c270970b0e8e0bf4276844b09f60b94bc344fb8aaa1d1c17e8b390a9a0b7c440444b93162d4c4d295510cfe306a0fdc1330aaa07ec8cf4133826630e422584fb2fd62e9a27dc747186a0b7c38c41338266112ea22811e82675fac00087470266025ca1a4133a4725e5c33284fb0896228441e88290a9a15548cf86d302662e54b91946917c904ce45088290a9a048c09944fb896e23a468683bf0e8e48e4450882909f62e54b9185c917c913ee26981230a5e13ea225c5db17450d46289926a83e706e497281f286031d0ca8086572f924bd4096830083e7009c0f981b884eb432c1c0924483e707cc2aa919f0da65f1413a80011a9e4e34638962f2182329a13ac555233e1b4cbe2843324ae09d41a881fb023d0d462aa8433233e1b4cbe2925704ea1b6437085e70c0a2f1c8bd94bb0fb909d6a7697910c3a2e720f9c1f30d2a15548cf94ed0dc21b64276844b0bce1a5417e835116fe2f6c000827521250d4692b8350889715542768171233e1b6437086950bce1a542aa94ed05fa1384b85844b17b600049c683b507a235ca225d4ed24ae112a2f3d70b08661a4c7358759009e01541d944ed8aaa53b4b858663096e23a49039653193a0f242f391f88897112c276867f8cba5e72276c90f04a22532225d2390a5e227c64a91992562028a1dac6dd2a16264c2c141f383e61554219919f023e07ecbc8800124ae18745cc41f38aaa467c36981f3092e4a2a0f9c555233e579c0fd81f3000107eeaf385550702594cadc97372c5e33842bd86e883e719bc2aa919f24ae10cc26986952f2214bc0f984b711d234341df85c92a5a112a0f9c66f0da607ec2a6824b089613b47998123127e0ecc21781f3076a48ca276d70b09d641e421783b2889727045cd41fb93822e5a096cd2326f1047e2aa919f25161b4c24b4055823e25a2013c1b925ca09840dc802703f6312c00085552e16581cbe2938d07a2308c0b6800518821534096805517d907ee0138261037207ec61a87470aaa5c2cb0397c5271a0f4460c816d000a30c42a6812d00aa2f8a0fdce3f18561d1c2aa970b2c0e5f149c683d102da305c0028c27025a153402a8be0804f09840dc8027185e15540009607271a308c19f8c40804f09840dc866f0d2a112c33f899112e6594c2768023004e1c2c2e4838116ae55cc0fd470ba6761b644c88973186217b4b918ba71c6a1bee619811c8cff38fc3378695184a263c4b9852f2c0e594c0118027192a309c2e4838116aa07d40fd864705ca177c416956d2325172699d86e12c0e594c38a89730b32198c19481f3137a48cc2e4974c889706e4130866f0cfe38fc60c854d08460cfc618844b0d9b228c91c467f984a263c60b84d30a5e15342aa970b04960ecc6138023004e197437295b92f3a04b41c08be1085e048c83c8f328c4f1f1c4504605849209345a145c5a70e484a225c4a908950d465d98251167906e60dc835104c218140908baf11fa047442685c5189118161a882610372313430280cb0c4e557462446279dfa308433786452472228c45088450f9239ac00194632ce212945f597e312c200142ef8b5f2b6652c461f460586a2098461b8c4d175e176e71b926a8b8f384c88f81811e3d129e5fe8d2a86a306e41a884a70b8b1d14298d27503565572253c12104c2129c72b8c34894f54fc449883d2afa2e9c47e8425909a0472090c1212a021b649544351884a06e41a884bf0a62000c25345c396ea2792253c4a70a9e293492f8893107a55f46cb453183720d4425f8003094e4dd464886271765129e25f8d0d0d0a154cb81897304ae38f21a8c351084b098472b8c3886ab0c34a0092cd06a90d46ba3833ba84a025c159c70b250509f633685e51682170c10483d511ad06e61a881b90e8a5364a8093c10db209f41308c37185a2ebc08e867707ae082c2e38e2110aa214c18487570fae220c5f5941506a62d7c1598c3f26765e2c61042b3a7ce505c9d085df0c0a1bec10e8507209909f63a2927529b24f04a80868304fa09845d3811d184a19fc1058bbd16ae196c19d8c192b924a7c16a91d30bbe0acc829848129310cee5de8b5704161b3c2a8918712ba22544498c3110a61f1c2e2943f17c509f63a294d90db21b3c9e095010d064cec9ba811d067609f43278551230e22544078853102a444c42085df0bb61954b5b86bd077e5ef213ec3d717462ef4710949916a609f42ef85e3282e306a19dcba5182e19e43d98551230e2d544ae88951126196c61388530f8e1b3498a41b986a206e419d8c4d1c8630da19dc1b90e5a091a0f1c3d7271d06e613081e30f5606e461c899d184506e63d582ab0d2a06e46128c19061f19ecb4e41b9861e193c2a89749131a) (q (ReplayFast.packedGroup 6 0x1463c785870a921b5c2ca85971296264c02884db09ba49bca7c83ed00ea4afa028c6d70c6205a41c380511c165a6c39f82f10e91014636e86d70a4a11bc00383bf0b2616542cb84dd07e633a41ef8051134905a636e86d70a4a18c431c862b070e0e1415181f7066605a420f86c113171f9c3a4441f8c6218dc2c985950b2e5a14306849900e24d3a0b4c1690dba1b5c2928007077e164c2ca85970202137403c83f319d20f7c20f86070e8a2f4c4d080518b2e165426e83f3131601444c6478fab7e271c36f89930f1d271e2a9948f29a9270611e94a083470cd40d149b195460f0454241a38c7218acae281a2801b003468780eb1a05269653f83c1152d268636b86dd0a4259741ef8a7113a62a72131cd5f04c633ba4cec23b0685050e31586d10285264e2cc859702ee255a4c8c333054526360d98b0e9317001c1df8ac102f633620ffc29703fd26260878712930b006c02f81288bb330242ec498198fe2c9a4b9c06300c227324a6cd1319ee05ec6028cd69263172c303490f8db60d1a480c01119d523cea4790b690ff2bcc3968b188de7591485b43bd8de60ef241ad5ff1a111f2eaf38cc48f4b1a843548e968047008c00c802104b626023aec87f1f791d6e36295050d850f3e1e7869904211ba66da8c728dc31a0430642b79be20adc76981811bb90d2e706834a889b23cc22689008c231654219946e8bb72ae43968ac88b3b2c343968af08acf559437c4513939221ac4e343e19e3605ec7f0428d851a4572007c359001d047e5ac8fee801f0f84007811f02e60e0494544fbaeee4d84b9b41eb86da0e0208fc3e1001e144c953811f09f607040df800f07c21994099819b0aaa1c7c944970b0daa1c1c9d787d90c7625ec20785ab03d60fb2289c19f09f70f8400796070aaa579c2c28db9198912c6b9f803c891710bc60290a888ff434c78181811bf910e68828e0903023c42217cb831f8d0f861f08d0b001e42da1fecd0b216d0f8600790a885eb5a5401e428d8d3245c20f7cef31f7605f484941d19aee21ac60941cfa09642020dad2690862095c4bd416b8d0a265436140318cb606d414683d9043d003e1ac80310266003c2bd819b2bd2148c0b596bf02e659c43a383850dd105ae2ba800f82d600c400786bb0266073c22587470b02342c29d853d2eca0bd20e7c16b001e04cc07b96bf29a905ae01881cf0e8e05ac8e08173070a13b20b5c56d0266148c0188747039e003c35886a52bce05a4276804f070a0bd41c58cfd02d60f841789334839f003c07b855329a906d60e881b4801f00c43a3800e810b3bdc0c08df6801f003c0188133234245f40b9843902da0e14042844b2bd2066c2bd857d037e070429187d903de1ba2042c3850c6e18b4b5f9737010a57f46dc8835039e01c40378dcb0ace18341a5c6eb28510c1e77a8df50302428a17dc6e117b9003e2aa87e72bce00c4177817302da003c1c283590aea13b2007c3850a865cdcafe94d5001e429caf787ca85df5b7c0994239a9a2148a0a6c2390299010631b8084806304ccb6f875b2bce00c42bd819b0a460d64b388e40806304cc3ad95e700820bec29e8031253a0812018c75b2bce010401881c583564c6a018c04102661d6c0b987e72bce07141c0917d064a0e14b6f82fb0aee5c2c83c853d0a761c54319863b0c5a00c4183931a806300c423f82ee860f4d641a597bb072d0bee099875b2bce01048be84d9091606a498d41c5a2fa18b4670857b03365e3c3a4404182661d6caf3917d0c6e18cc31d862d02e65b7c3f396fd2cb657f4b9b8085076601bc03680f706c20104b97856706965eec1cb85da80831f9c099875b2dbe5bf46dc85810e9245f431b808500da01bc1b095fd07660714b85907901ee035c038973704d2596caf3816d0c6605cc8d0850103120a5c38a84b1085e18445b287a509f606a41cb82ab00820c1c17d8a0d218d0c1e5db8c6f16ca0c1c289875d0f5217bc34c85ed03ca408a183c3fd02fa3c02020cbb718de12c47f28d1d00821d3c2f7859d0eda0c1a27dc1330eb645f431b96df2dfa0214037806d06c2579c27d90b08f4b136428d95b10a2e56d42eb475b8fce15543a4448b8b0214942458522875f098404b404181ba3f9402083af0ec21d6c41c87a503ca3ea44408564853b0a2414e863c8c173434305849a818711d474280c324691f6636786d30a4917fe79c87d922d10f3e8ab8f2d09e644b2108cf3b22d613cc89c41eb83d608440eb41ef809e59c420583b1177e48241e783c70bfe07bc83945178a36145a014c02908f211f47534881988633220a6cb6f1b9e053475d45cf921e22048ad8403225509fe13f85cf05fd0c1e18389a31261243e202890e927f5a4469b484190823d1a498ce550d32399a487c3ff080e44ca46bc47d1d4922062008409225d20b64168fce90ab0c2496d923090833afc0bd8dc68eb3571c3ac482d9e1205ec701475584ae1d523c9c68f0f2659b2414c261175d1f5e1308bac8f5717942f68bcc8eb309643328ce319e218f2284d0fd0a123de23abcfb31cb63eac7d695ce8e334a648c1926a8e174e2488946e18e5a2eba33fc5050a1a3dd2331c049009e34ea2f3c3592051176e7e490b10b9305f477a4513a0ba3ebc0be8ee889f73bdc0be8fbe840b081477f8fc302f637ea102c20502fa05fc6d844ed9bea) (ReplayFast.packedGroup 6 0x143c54b40c1894629fca288833271d00be01781330b0e0a44007897d02e600041a080c127ce001c000830105f6150c85340c18dd2003c4be9737070e46c41cb80031906228c450889f10a620f48cc800f12fa00140608261187e4dcc2dd40c1ad6e177c35b80c10c0604e429183d510d2500408e41b5800e06d21a0c54903cd0c0693588a3113e214c8cc9309023a5ba461f41e7a8f6274cb9440e396d22e2c61982530bbe5adc051408b8cb60c02017c08b0522038c2c38001005e35fc0038b0b09b2079c58b867b2462228c45092ed0f920d0459786f11192518c5764341a6ca2ca461994630bbe507457641e7800e2c2c2198685203e10c44ac9271011e2cbc563863d013219543548b290782178c70c402f81c6022c2c380010522152438488951126223440787c92302471401781e706821136918867b10fd0d0600386f109b22324654834083cf1524093c709111a46043958ca9162500be00386852aba407c2188959011200bc0bc81091b1a52cc71883870be500be003901f0d0a10cc938808f0c7a19543958ac3164a48c430f802f160d038e045829109f6038c0d98127261606cc9f6926b1782001c62a8543214e2dccb9b8638824f06cc2198685203e256498580070e5649ac6358bd7024e429c6a389b91715077e2ef86552cee1b02071cfed09f5022e14885490b0e022c0ef80e30002079c58781b916410c0682f89230169079e0f38e3f162d079e32d8709238a22348c0924716022b442e9868705e251920efc08b0522161c071800102ab15242a19737029a2c3c55f8b210cf642e20a6c00702aa0c042ad8b17160232442978feb01322b447018b110d0e05341c3415582aa1cbc56386d71615055655e86d71601038e0458587036600049aa8fed083102560d98001012a10642af85610e122db46278637112d025631581548117001c14884330d0a557413381e70da20a442c380012aba596c21985490112022c1c381790212043c493882d1082141c57a8abf2a4a2c82045c0072cb61a1423b808b012a3a5c3d286b10caa173c071844d03be2b1c5858b21165202642978e1483bf1c244498897107a1e44abe88ef157e2c0c2b28b1b22fe20dc14f85f50c021d7a04ad65b012a2b1c58595831641025638491c5112620f40ef86552afa025455f8b03163621bc0ec875283bf001c8749677159e2b4c36085df0ba5053632a8e968117001c34a86dd1a8e0e2c74b87a50d6219542e780e321661134b019263066605346ef808b03be27ec3848893107a1bdc1168d4b1f411b76493960321491b5e04c852f1c511b46148800704ce557434284330b0e000436881e78cb649c4b3b96fb0d8253ccb4285fd0b96079a368d65b0c62157c0d98fed18ba2df431cc1270132351c6ed46378f2245fa318c1b326a918ae6a38fe08bdf14bc59145d9873a42ca0efcac716522c2c04c8de11bca38a471281df296905560aa89268b8b1cb460f45bba5a232ba2ccc5fb1899165e536883b1495098e131811c8b2b171426d4113aa76044c449459393a629b22b1cb791a4d149e901800701e232b227dc0010b0d1376130811c89b719b4b7f44d789ae34440c7818d1c95135e7c9900285770aec2f28a288947193ca15446f95de2cdc09183090c862042231c3870c2d115621990c4883f215453443b7800e0eda04acae5160623bc04a8b1a8833158499243e18e92161a1efd23f168d0ede5dc951d03450d06a318ae286032afc2ad8abc8577289451085d314590a464c5858684c720ec5294223a22a28b20ffc5610abe2a2a0d1c3e11c2105a6337867b1521030e25b80c2828756bc18040b38aee02ca088c1111165014626c805081ff11546e640c785760d0204ac551012902ce20c85ba80a30edc26b40218aba27ca003c6370dba151c010856f0042001c2ba822312e6013c026804b0b2a0142010c00712e6013c026804b0dae1b742ca8563004215ac2b8805187be149a010c631000e012431b804f09461b7436b856312e6012c2c98595004215b41ef89e313ce27442f1879c8043001c36e86d70ac6017c031853f0b0d003607f841912a5001e00385711ad6003400380210ae227046a64021800e00342b88d6b0ae2008402881431a9901460d18d4c804335ac81d802126da3532006c0070ad615c40b4400780a2001c2b6800d1ad5001e003863100a215b42b7862b0166305435e80c7106a57c2063c56d182a15bc318862b0d7a2534af840b3800e18c4028856d0ade18aca818947018d001e00380510ada35aa003c0510ada001c006d63f1a99001e2b686310dbe18ac0038d6f052230542ac86bd0bb20e2a003c56d0b32001c0ff8d4c800f15b4318862b2a0616542c9860708c615bc00383bf001a58d427d80b31a8e02340d78980801b15b42ca85930c6218aca81860708c6001c1df96050ade003436b891b0a922f4c2ca85930c0e001c01b83bf0dae1b7436f86d104d2571c6898cf7196a366c63f8d19029e08ac25389f5238a17ba0b4c007077e3042028c55500a1031e2c985950c0e57c2028c0512a16031c02885751296264c6b586df070e0e140b480fb171e47941a341698c7218ac4c88d4c818f01442a996fc80a3031c02896031a81031e131805180a253d42c386dd0dae149402885950b2e031cb1f84dd07e60f7c682894b132600040e481b31005))) (q (ReplayFast.packedGroup 6 0x46e129813f0a92046ca0693d51535046e54f94fd0235094e129833b8a925ce419d46d7a45e4f7401e46d184ca0232129c1330a92094c365cb0d24be224c41e85ef0df1094e00181330ae215240d98709201e401c44c87ef04a6141c9378f528d8303cc9a746bd95122ac43f88aac804735d4b0190d4800f001c01146b7800e3a5a28bc0070a2d0a76003829c8d63001cbbf46a7800e365220bc007082d1a860038cfe8d2f001c6de4675800e5bea325c007286518f600397928503001c140429b800e0a6a31cc00719650a1e00382868653001c1944285800e0a12085c007021518de00393e28c57001c61d4243800e090a2ecc00718f5166600396768b2f001ca914195800e06522c9c00721d113ee003902c8947001ca8d448d800e260a228c007214d0f860039270878b001cb84436f800e4cd21aec00711910d4e003848c8573001c15c42c1800e0b02198c00706610d2e00386a68693001c38d432f800e5472195c0072a3d0c6e003894285f7001c44542e7800e48ea151c00723e90a66003863c852f001c37142918bca5f8a136d23916cd098e0d9900e84a75b1459142238ca2193c5b540038aa6000a0fcc7a72a75030657d9375163d02561308ba4805f00140fa899a80070254001802f0a9259c406084fb09565ce4528826717ce164c33d84a30656158411141df82d248c20a6c2631551046e09f870e818300bcb38800309f60304a7c85870a461bc40b981312ce20efc2a4811b150e28b4555858d0cea094c3958aa51146228440787d328a629a42cf8a430ca61d241338a930ac2108c197845104da0d7208dc5490e92046c0038543257e43a403a865507a5046e8e28276818305cc27d8003005e0efc2a480c1153a28b45d0855f02362092060c00309f6161c2a480c10e9104fe321864f150904f62cb8a84820318bc31a86bc812b1f9c2c340038006161c3a28290808b4cbc6a24003805e0efc2a485872ce20254022800f026625f4291900529ea000c00081730e92320c45188a1107a16ec374826102020e1c5af834903b21e2a022c0950b0e01140008d7f005e59c402280950a920efc2c38001027a2c8429181312fb20c6ca148b2f0cea1d249188c331142229c2f187d3107a1fbc59483530caa082c9fe868715b504f65d0882510564604442924723262c5c219826709321a2c22c40958a9204f404a800f026625f40f384fa8007000c14c849a827b05cc04ac02f2ce2161c022854900020254a7c86f10e92099c09340958a9200bc0228587000259c43a482670e12224c4468899107a46043f78095246218b432d867b2e6e05345874101a6e630fca0b81fd0bbe1cc42cc820912060bea04ac8db2461011600383e1005e59c413385870312150c0ef804529e60f2c1e8807100ea53549a792bf08c6429c9e8839b070a17ca022c007005e0f842c385432ce2099c0c48175012a196c12c90a70c7a4da43508045140601c403683d30b3e57bc08082972a225f6409f87ba8203286c30b4045800e161c1f0802f012a09642a1865b0c7a1a94b3882670312429c9b480dd0d021a84134817502ee077c34a892502020a8c1b7837906da22fc1018045137a07e44ab83c500f2051c09e8857167e03740d990b3215a3fe4173888113f504f626b87d5081206cc1738756812b001c2a1967104ce161c0c485492e6e04f4343825f21d21ac432a83d107a600ac0388077269e0254166831b0696086a09ec0072e6e05d42c381df0a8659c41338695031215249b4809529f2148c1ce86f1027a4dec2f98075028e3bb43d283d313e2195474b866b0bb200042b081b3234e42b47ed82e7230917660c485d883bf59c413381890a9253d40ef95e729ba148c03a806d07a653549a7859f01290a9e219869683bf53cca6e8075079500be148802f0e8a161a0dac6cb106100be1488549005e0a9c2c3800103be06d430fc173095506d600081b506a30cac0b985928657497c4469181195205cc5f341b580021a14aae8959036a05cca5983872362164a0efc54906022a1c51681df152619ec9f688a1107a12ac195864b0ca62a9452193e70dee177cb5b83510fb10cae003867b09b20cac55586f10a4a23241a8c131083d0cae51693ed114e1fbc450883d0fa6228c211867b0ac21bfc2c68253154a19541a8832b14ad0d4640b80b723fa122452183d527ce148c534813128a5077e00384330d0a557480f826715560f54129949303be2a92180c30106a2288453e85610e5d0d463279187112622343e9918106a2173e6548a2286a313649f68705151e1bc4292813117ce001c464945314bd0c0680f830124a22a0a180d01f0866001c8c3888d230249ac44c87ef112a203c976864f0e0a48c4529861f214e28fca57811d21d2195455083c128b626fc22842a7805e0a442a484fb054e2a74297830106a241dc54943518a5e000c1a88a5686032a742978a2d0abe4f5a153c0c106020d0453f82a714f90d066678a8b0cf64452180c003060247145254301a30e22348c08ccf24d6293a060c0c1027304e4180889f0ea2461c510856114f90c061808a2527da2a2a180c55f248e288a09cc4a30e5e29f2060d55d04ce0f5406081391442157c53f41398866193c8c38895112622349769181297649ac3828a4f15320f9400390a714760224a578a7121d2255c32a831912d2) (q (ReplayFast.packedGroup 6 0x8e52b8a550226294a008c01101c6000c2b8802300d256bc25f92750d822d340468d888183098453840698046154c00180110ae2038c9e08069110e030415d8a2a80d3043c0bc80691a6a4afa034d3c1097a1a3c99b80688183000c2b880e30022008c2a0854329e64f042a48887027e12f434791dd2cae01a404683ef0db605e431c81090c7e030409c8385070e2f2ca0b95ab118229e4b9a8aa481832a744cf8a7080470044001857101c64f042a4929304ca008c06084cb2b5e49d493783f106da023409c8a248183000c2b880e300224a4c13b93c101821b44514884d14550306937937d1b4e3f72011d29304ca4f0425f933724de02345168a29022628aa008c5530022000c2b880e327821524b4a85430d82008ca79965505d2030493a8b4d072a11441c38463039204e64a4867f0a11030617496951a6a537495f813f02720722011c02324ea0db485496030079008e94986c12782129469a94dd257e221c0468023018214bc01e836d0375077e1308afc8207321c16f8bc0808b0a9402240c19606040c58f4011800615c407193c1097a12fc34784c123ba4cdcb2b86cf2d2a2d34034801101820e3ca798179114a0fbc08481399aea3fdc65d850d14e90306b1b808d00472ccc56d884d165d00469e093372d2a1524008802301820724089811b8a5e5fbc08e40238a923a22008d3372cae2d349e084a506c64a4cb1b808d0022025c01140118c863614a9d88951126211434f869b0022331c2f286610b3e1f1c57441038fe22c72071c0e302362acc30f810281c7154c081800f0266046c0018571027225f40ef81e7001e0014b4a854302e605c4374822308a20e1c01e8e0929ea0264291967101c5088eb478397035e53d491741e7801e25f40ef84a50a9234d4b4a817329ba1ba413d803d245e320c1c381a91146148c407885307aa59c432093e719425e8413741df82e6091a09cc103001e04cc08d8003094a12fc4be81730dd2091c13785bb0c8a17945f441038236000c2b884a502062acc5168553150e04e4549867b0ac2108c8079121090e02c40c584ab011a0db4a7a803b11aa107a09cca2d1566129425f8aaf1b26582491c8a9d1146407c42282911555040e08d8003094a152409c81030aa6079c0ef8b0b162e19ec6bf92311146228440787c90c82518c5948aed0b3e46d456341df8206000c2b8811b0272079cb4a86c103be1b5a0f3c571097e407cb4a81e708b230cc59741e788de53d436b41038272046c00185710aa6040c0f38b2109ba2c5a0f3c41904c5040e2b884a50a9212fc21981e716162c8459984d30a5e19bc322824b02062ca46dd8e9315b6328c34f41e784c6157c62e8c990c8a48e4aa1907d1146323c5be88451b7622445e441038206463c56341398236000c09c8b370366154c63984a50a92091c0568005062650a465781e7097e022c64581031726108c32992430132202c4098cb91bae376473987ef06660e7c1358dd083cf32c4322866d0bca0556ab7869a8273046c59b80030ae238e49a04127a706023208dc0030a92046c25f84c7024e04e41a8817319cd04e609381390a92003c0aa897d02e6079a0aac0030236049c00784c7097e12942a4817306ca1754327925f112a203c92196750c8233cc1df93e715f1049e09c80030236131c09385490602131c25f84a5152a2a24327925f112a224c407883d0c8259d455383bf015a1bdc00284d4824f000c08d84bf0ae20554093854907321b043c687090f7e1132093c0030ae2088c001811b0272055426c835d0de20c4c25f85710d82049ca7a8340824f1524046812686834df4129834482ab000c08d84c70a9205546c785a106c9055609c80030236131c25f857102aa088eaf383592d2a10ba0aac4d90a920d74378808b04461c3444c87ef0a861b040aa868704be164c1a595b7059a351c8ea886e82ab0e743c68add27ea2b2209cc0030236131c25f85710a9204e4099815502e613941a08a7f0ab629f2272d16f0a5e1f6c5384155953e333c54441398006046c26384bf0ae215240aa84e502722a7c54a852f0aba45ba272ca25145e288c26ec52f0ab645ba129c36d216d077ea7a808c82ab000c08d84c7097e15c40ef84dd06b2498cb4a86c12c060234011803d04a60de40aa44dda1520cee9ee90b684a707242ad887e83bf000c08d84c7097e15c42a481df0d96498c09f41df83be17bc86641dfa4de04fe360808c8237154c08d80030ae2152412984dd2bce04fc387888d2302224c41e8895101e1bf4252833b03be2a2454a8a6b2cea1be427984e519ea555a26ec13f0e1e22348c084d9094a0cec0ef86bd19ce1bc41ae433b827e1c3c446918109b21294ac786bd24721372129c33b04a513763968491812e465a237c52309220232129c54904a61c2444c87ef1af25b1464b42538236000c2b885490dba34d4129800f09ba11ba129cd35094a1b7c4be82528dbf136436f84dd1b1d1b7e252835d0de2137436f46dd89b215c425285492b1e1b7436f825382e6094a36ec6dd04a51b7e58687f116611b760d9942f1fad137636092bf0119094e1b287f109b9046e2a980030ae21524129813f02361b74387888d23021b7c5428a9b145649ac9238feb0a5e29545488aa321fe05cc2198dbb070d1b7e09f940c8dbb046c1298a9f145e134c0b9861514f5) (ReplayFast.packedGroup 6 0x6f43cc879b0f3e1db43bf87670eee1fd440395dd0f86134c18496bb0eca1ebc4328825013639fc02480110a5a13dc1ff8443101259bcb0c87a1096a002c32385f11a41026e03f80b92cca01ec21e844723fa026a0bfcef302fe42440f7832f035642020f7c057212e07bc2858fbb01d2052c2318d3d1a7239fc23e82e9037a1e643cd876d0fe61ddc4d187c32d76227c935856885d3425c0f7850d21161404252907505d20db484042e980aa53cc174966083df015c84b8fbb094a118c43587890fca07bc73f847d0ac907be9e4965a82ff015c252852d0b0d03669c6959280af05fc84380572a163bcc0f7909309e2424420a80d9033a042c45a84270d264c7c214846d09050366a858ef3212e015c8478e7f01b22ad4845817f210e542c77981ef212613c4848841500ae0ec4237850123f25982237d50b1de6425c73f819100ae423c23e949510d507bea858ef302fe421c02b908f0ade425c8488507080a07bc73f80d903221e8c435908b0f0a59c4403843b2ce507be077819d23ca418a0bfc3bf2a162d442b78d7280af15e48488573212613c4a858ef28027004c7dd403b8762015a009d063090e053c237906302ce07bc0bf846300762e147b087c30eee1e6c0de8ce5002500ee28085371ec200ec8404487ac063bca237c1b10b05004e07480db211e004c73f41ef863e557a0bfd093036207bc0bf90751be658fc084846f108642da237c1b103de424c83a963f02fe37cc85b836d00aa5afc6dc858488c7118c7b0818d212d118e0c49097031e39fc840810f26f602246d3817888b31b241978b80889b0904497442f8cae164a212c39d12460b3220ec41d00f20904a39441fa66e009420cc0110b050e7e024804b0eb90dae30083a286030c04000928b166e153c83a910528ae5db42a994dd09610d9602592de86a34e4443442a39d32229a136cb690fa22d4a0acc2e504da05640b98b5282b30b9416f8b3b02b22dac13682a305b31d0ca8042a385ca2da416f8b3b02b22dac13688e10fa20442136c2e5157609b40d98a3684db0b941368e7716a509b6172815916d609b416f96d7167509b61728abb04da2d4c8368a3684db0b9455d8111026a0b7c59d815916d61a4416a838f245649bc7c08abb022204d49378a3703663d242ba92bd084d0566172815905ca09b44588b6884db0b9451b869504da229c3f782a306f60b9451b869504da229c3f782a3114220f448e96e101461aac1a891cc8547003cb628aba822329fc0f88c5f02223174151874718b60b64581830b83664c2c91c42d982223174151874718b607c462f89bb001e01541bd972517665c8c62b83512b710a8e0888c5d0aaa044462e82d917e251145b18a7f000a07c462f82a3189e19ec39197c506f6316c01382e506c90b6653f831f0546313c0f88c5f001e2c0c43893ec85470b640f88c5f022231741518bf10f62511462d96ed16c50a8e16c811118ba0a8c62b830b16c619941be8a3085470a8c16c825f0222317432e848c8617044462e83092a5e316c97d86572fa90b6653f811118ba155460c80551606044462e938d18ae0b645f894590fba5f0c18542d983e2317c0888c5d000a5114be28b6320fa316a151ca7f0546316c5d982d905be07c462f867d001e0d968d38b0285b3316c5d9811118ba51145b182d914fe07c417e9075171a0dec02a839a85472ecc0888c5d05465f045f842a3822231741518c1906ca2d8c32b92f50bbe31949ab8c5686cb07c462f811118ba511430e8bf085470a8c1f08b62854707c443a8c5e83e304449728c5c82230dac20c8c5f083e316c3a28683073e2c0c1b2838f17662ef45b1865b054610942178313022207c4a4795cb27e6049a0f8c005176626ec1a194e303e241041dd820b23c23162217c4250832317c20f8c5b0e8a5782212c36d06cb106462f841f18b61d141cf8b030d060d9485b8359291e0cd42ec91e5245e29fa20fca7f073e2c0c5da921a883329fcb87839f2d8a2c0a1dbd6310742184c6c0439f826629fa1c1c0110b010dae1308c1886cb062453f81b31f92468c84d43518aea15b400843418682178c2f68bd4869712dc214949f0d0a19643a28697260d0d063d58bce866756e4ac940bb81be11ec05d430195ba0b7c59a42e9aa9e126c345818485770e0cb56934a854b004429685490e710a461b6922e84f70edc7a48ec1031e05ec723965b1b9109de8908fe3031a3e02137c685198109ae32d82a284c71d1410b424b92765ff40164247884a2eba111c42514ed085e25f8586835b177c2f281ac83771cb453641598e5a2d4a0a6c35f11a900462aa8010827b14bc60c40e384c22bc2011c561042d00568e688ba80231524001857101c64f04008950102b2008cad784bf098e015409e80151556092c54e4015829a29c400a8a7e829b1f4408e8a6f14da37fc1b5413d94ae293c3e88a488047000c071801102b215c4a8093c10a9204f41118023250a19ac034816f029a06ecb998a768047008c0b7824713b606ec0a642479536091c554424b952631b453c4247952231b453b4223800615c4071801102b2015437795751fb904f6a8084a5096e4cdc099802302de04f448881e795361f4453b416f9556213455741598ae254041c88d012cae05bcb478cdb17f6056485b41bb85be1794920413f84c229ba034c2611491))))) (q (q (q (ReplayFast.packedGroup 6 0x85e383853e83cf0134024868705a5076e16f8954839b17944f541a5809e01240258f8708fa39220cac56108a65b7c475414383060c9c4f340cb8286032c06cc05d00be1fb2065c195039a42a406c88df0e8e06940ca80d911be017403088d9019601a4181884d11a2060c472831d2de21d6446595fd0ab256e2065c1cd0286012402580cb063a0e343dd88ac839b017c030835e834b069447288af032a050c02f8061063a0d7c43a839f116e0e3445641a581b2237c3a1806100be0d7c8548195832a069445e81cd0286060c1c988d12e6601a20e6c195063a06960a180d911be0e441c6837d11ca01a443a88ae832b050c00d801923b5050e02f805d034a050c0e18195063906960a1801b00325d940bc4143828605cc456419581b2237c0c1874305b2234493a8069109a23620a1c18900be0174024804b00c2070c0a183570f75050e06c88df0aaa46b206cc14311b2036445888e48287050c02480d911ca013c98688c30cf648c444f91990ea221dc0b988bc8287013c024930d11860364472804b115a158408d8bb927ba185a08dc05f00ba070a06cc05d00be046c0e188ad01b223643a280490096023208dc0d911b21d1493a839104c222f206cc18311a20364426806881b3060c46885e517b222bc336804d00921a44bdd82d50d39032e02680490d2232f400d801902f201240258c66814304546c58178805300a42944031a66e04cc97281732a021a3c0659337000e01a432d84c30c7a028406c9733041629b453c825b05aa00c482040d99532046c55540a1ab964fcca7d8216800f076c10c868f0852032c12b80d90142076c10c80cb08521a3c17382570662128c32d800705360a240a181a523da0ec43778194834b032c32d800709461a3c214825703b6028414d83310512050c3508cfb08224f9cb22860d068634cc03983170251050e37683e50692259a050c0cb0d1e0cc40a182890141050e0ed8219019610a4347825701b3337c1d8897a81434c7425c80cb06b2050c007843b0d2a09a423b909f1f7a03a4256881d0ece02841a58df4819703643a280ca8287069484d40cb81b2032c9e081e681b3032c058868f0ab24d2c3a180d911d1032e0a182d90195050e1d28133028608fc0e6817314ed050e0a180ca847f032c0a182470dda0d8c11f81cd2a9a27da123c0cb047e07343a0860521b5032e06595af0161032e123823f01961f4412d8110819708fc12380cb04c64f04aa68b4508e62e2a131c7450161032e12380b1047e1a3c66883932a02032c376826303620c341d387eb0fd21f4c8cc834d04124eec169426381962fec03a807304de1aec9b7425b874249cc8c34247816256bc12380b102e608fc0998a35233a224c44c883d0fde1be41d4852d0362098a123c0b102e630845af874502e64f04a80811d175e19e43d98a78847f091c11f87452cad091e12381730726096c15882e104da1f4428081891672244c48b918705ba0b6c14742e1856205cc11f82612b5e2d5a158c25b072605cc11f865105ae0ac417085b725610b86ad78ba685630b8c17082d704b60e4c0b981890a021f444a28941233a0a3e4498899107a1fbc37c86f706d60e8c204828e84b70e4c123817304b60b5c414425b848e05cc1308b5e848f050c11fc1cd0d1e091c39e9501072208fa123c743016108fe3eb82d713f1073634a80b1039a1d0c69441cd8d2a155405841958836256c0ca825b0399079e98e84290d1e5fc439e9319266e08fca4286a11c4505be02a80688243177c2968dee81631a3c1ad80b102e604cc0f388c081630484347824702de02c439482b081630b7c058433188520cc2158c001266e04cc034428f82664b62058c643243209343398701112a22343de8845236e0ac444892a301621294147416f874a04cc0b787e72a0201a20b7c3a5026623f40b7441b800a256c14b42578cce095c14c43a58d1e0d6e3c992848663199c14c425b8cce0a6412d875484fb177c833424782e6091c32186fd0d1e23f408e8331072609f2198c17311fa1ca4000933702660c461118068848f05cc18888fd048d0c460b988e1026629e2167d21b00d6224a13ec27d10a2219c06583310622091416743318b1a19b42f2827d109e21441ad88670842462a190c6450dee55b45a342e98cfa0e92154c2570c9a1a1ca6281cb8cb60bc4bdd81cb054108d6219955d0d0a05062cc9306820f0bf40054013820e004c0a041ef87f24b62098c33914b102ee16281cb2731026e0e592908027147c28c83308017026c009800b1ec2066c05d9091001653dc7b040bb8262002c7b080bb0fc63bca0bfc41b046904c604d97dc8177026c27890928137002c7b0809b212215bc2b58fbb212e423c23181ef02fe0aa473f847d0262147484583f9017620e42b242a9834e11620bfc1ef013642442b78fbb00163d84a7a8ef3029e15ac84780e908c6425c0de87990f3e2004403817f0a761474845847912160aa4b248321210d07be280817f81364244098c00b19963d8204dc00b1ec2012c296801100af043c0cd93e8801704c402b8fbb0026118c005908f0ad6425c848850701360044024836511e2015467e90748137015c009800b211e15ac84890970a0e00441b288c68017002c02b84a52c4e161a005c0571f7603a400985490296118c69e8d391de604140bf8df31702) (q (ReplayFast.packedGroup 6 0x7e02082628037013c02585230236006c00f88ed0032032c02780492dbe0c14475856d0a9a00a200fc0191a19006e19380490096032c4c28365009e006424d800f0236010402f801d003e0184031835f2dbe136417083cb0a560c1436d86f10ada1d241a283470c1e53b438b96a68033006402682890036085c2b58364803700642bc83648033017c02e806503860534032804d008a032c02f805d003600640308179235a04ac059814306fa0d848eb8204829b15540264065809a0114065800f00aa5cc42b891ac809b0534022811b00820174027804900c60134473845f03ce46f4b6f84ce809b053408d81a3120a0a3c02f806100ba018c484804d0d6a23aa026c14d0236241414781a3008a013402485532dbe019416a811b00be018402e8063029a24240ca866f120a190c252869f052621942298751096e461c47541e78236017c030805d00c605340d18909032a24143218045094a013c026804908be0b248de82d508a60a4a0d1c11b029a24140ca84a50236060c47c866d0c861794ad09218832b010408d814d11fd036617a84c8808b032c00d8019029a05e41b683750236010447f80d900ba013c024806100c6065405484cf11d6275c1658611091a0c043228985146223e418180450a9e1c120cac0cb0aa6261426485770285053602080cb00ba018c0b9805506ca5b7c26c856b233e133a0a1c11b009e012c291813911e1046e0c4805d009e00640a6811b1a1a050c15d8195034615cc027804b0a4626ec065801f00c626141e5854d0bfd068e00c805d009e062408d82bb0152050c02f801b056106560a1811b1a1a013c0a6818900ba006415d80a9130a09bc0f341438236013c02482cb0032032c02e804f0312046c15d80a913ae34340249697009605342918041003e018c0a189eb13de26ec30889e7130a0f2c2a6819511ba15542e089ec832b15cc2be94708287013c00c81890236017415d8d0d029a032c025855f139e15340a185731c4e45242868f908287053402780490096135c6e985050a0e063c724411b80be017400d8019034602a408d81950561046e02081a3009e012c0a685230196046c97281f903e227444f5814313da12a42a887f083f3013c025814d0a46046c972855d13ba086406581a3136a154400f801d0032006c02084f9048e07e44a842198032006c0c481788347062402f805d0aa6068c0e1898500960534024898709ae13c42b141a3809e012c0a685230312017c02e8453038600042c1414d8b6a053208dc189023505360a6819580be0174a5e414d80be006c09480cb0032012c024805d0152086446e411b88a6277c2ae89ee8083010402f805d029a52f408d414d8082032c02f805d009e012c0e1857b0a4604ca08dc0410236032c02f805d009e012c0308063029a15e425f8523026623c4484845304d905360a68041009e01249868305033e23b20a6c04100be01740e180410196013c02580610266148c2bd94fb216d01060a680cb032a153c0204195809e0124986404184f6032c0278049009601040ca81a30a4626146df82e10ad63ca42cd8ddf02f6387c23d8dac8347065413d81a3029a032c099872f11d906560d180cb032a04cc2294195834609ec02784d9009614ac17086f10a4614b400f80632dbe0f2c383814d05c605cc47c81950c9e247cad184d511e90b8e396837685c323b40b98261131d010602e80412bfa017c031855322fa131c697427b8346012402589870a86198c13d42b18252079a13dc05d009e0064024804b0aa602a44c281e7079a148c10cc56d0119079e065801b003206240bc804900962ddc2b1892702f60db47f041a38236017c02e804f009a006c00c804900c2018c0d182190cb2131c4ef81e702f22424b6f8553085a27bca74862b18a625bc1e280b70d0228141eb8c891cdd079e17780ca8347046c0d1826102e626ca0d1c11b0092032caae89df00be018402e80631212006c00c81790152012c15889850be60dc40f3896f016e068c13d82d9831a396a158c05f00c20174031811b1212006c00c81790092012c1b68616851f153c065411b8306032c0278049009656bc3a2930d24ea096c08d828f048e0db4046804f009a23e447888ed11ce0f5c1059042851f032cad7804f00924c343a2927504b6006c00c81788237032cad7804f00924c343a292750236096e1c88026829b096c00d801902f2096c0a680cb00aa56bc147425b829a013c024825b261a0ac44ee42d38e8a49d2158c05d0196017c0e1804f0092012c09985230af215ec182425b829a01240b989052aba277412d814d0ac2157450b95af13d9096e0a680cb0366017400c80490b36399426380b70152272c4b58de104b6026449b414d8036053400c81790aaa032c00780052f890a6e3418298829b032c0a687b1001d053614d837b00be01844c2814c8537017c02e806100c60a6c15895fd18a6155c1be888e8563032c14d805f003604ac02e81c30aaa4c6a14dc05f00ba070c49186570196017400c837506da5c0c14c80a90a86112a147c28f142d0a4e3378292851f1cb44d642898aee0d92137c57d04db013c025916f190a454a131cb5b12660b5c4b1425b84aa0bc43439328816715dc05942178b0602ce02e82170e3e275c0594247871e091a10bc05f00c6085a123c45f123213ea11fc8d72281) (ReplayFast.packedGroup 6 0xc5e991830da30e0be625482f915250c0e52f8a392a5e4d5c54642f989524b9454a830305f2297a181c4a925ca2a54180c5552dda48e430e8a392dce29bc3598a8c85f35e5c17ad6ed14710bce0db820c85df055c60142ed89c20072152c37f288a199415280b3878a02ca173c57300210b8e776976c85c351fcaf48010853f0ad478e93a882df1ca40008121aa0205bc090850125ca0a7c624802504962bf409a850128ee468c7b7429f95fa04d4280829f28ee536436c91a31eda1574616919f0ade3da214fcafd0a02092c9ff829f036629e214fc1350a0232dc7a2427d8a5e26aa00bc099002d05be667812182424d249728c3682434d2409086e714e104869a4950115ea22643f796c514e101f6ac6919c8047177cb31400380460014001806900aa2b3403e8baf25ca5e5c2aa97c517622ce483e8bac80fb000c0348e57174d008e0118bb1172a000c5d392e5175e1bf426980012afa4f0443d811d0b1a555a011c003174e58cc0b78acc8007000c5d7802325ca2ec2011c12100461ca40018baf0e8e1554be2938d0d9e2ea4b6f82e1174623dc566839b07823072011c02302422eb40018baf0d9a2eb408e85e5108a1ca403e8b3900d20c841588ba280471bc413e88a302422eb40018baf0aaa5b7c170917d17462b34319802284fb04840018baf27da2b342aa82e082432e940019367175d000e090800311622eb2090cbb10dde38045d280010dde000c5d693c1023a0484a9d85492c4904860018bad0bca19c444a889310a620f426c938480071404ad78bb100062ea40349313112a4bb44298121174a09f425f86851746509c214811d0bc60d42090c1b91761000eb6f8ba32b5e2ec400197f72d39000e26c8703097e55748cf8549116a0a3c0018121092909f69b2827d053d0b8626c917d00d2032c00742b1af2e02b415897971c36003c18582bb8e5a2b7a158c2b1000a1b941be82590cca513c91c88a10f920c2c007946315cd0ac61be9584854b18d439a9204852705dc26f804c8513417c595427ba43a5f32137c3591b5653ea136cab1104e2a9a128c27b14560944516826f111a46041369239145d09ee1368a2f04f601a41288a2d276a09ba13dc251145a09bc446918104da28bc2e78293051228a413d8a1904a228b4137888d236e2254976843310320a9c06483e52562287c3158593009a288432a831912d2143c513429384a228b4137888d230209b451784bf0b9d0a261288a2d04de22348c0826d0e5628ba13dc251145a09bc446918104da28bc9359231247201a433d8a2b08a210cc51142518aaa09ec128828914561d1cbe2938d0d9e286450e8a2703c24bf42ef8d9125e247ec2f3428984da28bc13d96ed143109ee1368a2f0aaa0a24515827b2b725bc4513427b84da28bc128827b14390a262aa866504a228741368a2f0e8e1c9413dc37d0c3a287a128c2512f2e2862128c0052aa609ec510826d145e28ac1728251143e0a241bd86ab239a0a3e2b885750ada08fa144ca2b04da28bcaa88a2684f709b4a1b8a4684df09bc8c38a2084df09bc9898a2684df486c90c8a2b0c26131c1368a2f115222ac2b3970f074648c41d0815301ce228416a883d1c1a1bdc51485e90bd64b62061c8cd0185022e00c808a84db1f9c050c26d014228aa136c68304da4a14512426d9b1214bc34192e5145a1be443e8751233a461c50c83c514410286394800125ca28b46c492932d9e01a200ac0150141098e00a841a84b7005420e424b802a1062123c015083d08fe00a838284330054125408b802a022a10bc0150549004600a801080070054001400d802a0032102c015075507e600a860283e300544ba41e7802a0bca0edc01505f1073600a82ec834b005442441a3802a27fa0cac01513b1060e00a8328829b005442d408f802a023a0a1c015122904e600a833c82570054402411b802a1eb2065c015086d02d600a83b28167005405a4079802a25f2032c015078d018e00a897680c300544b8405f802a25b202ec01512c9013e00a895a809b00544ab404b802a254a024c0150925011600a894e8083005418d402d802a0eea014c0151279009e00a8860803f005449c401d802a00b200dc01500f100663a2801524ea1a0c4b64015803e00743a1801d0036006408d804100be017400a88ff004a4e4a00ec01d0196046c00d88f1001e012402780190936274402089eb003e0174030802706f65c9418181db1255007600f8049009e006424d801b0236032c025804511da00a400740158196003c00f94450092013c00c849b00360074013837b0029011602280cb001e007c024804f0032126c00d804b0053009c014837b02710116024804f0032126c00d811b00be017403080631212114c00c804f009200a42978eae8053006c275401f8092013c00c849b0036046c065805f00ba0184031804d003e04cc47888ed120a24241479247113e1d44a9d401f8196006c08d8049009e006424d804100be017403080630306011401488f113ce003c013825b048e2f0c0e6905f0606007c66640458306032c00d811b009a01240278019093623b44ea8027048e21344a84029809a006c0128183023600640278049008a241447c828f07ae00a403291450952154c47540658032013c02481a50a0e08fa022c0450195013602080cb023623fc022c01b0265))) (q (ReplayFast.packedGroup 6 0x246838cdd031635640068d53010e357420a81471cb21e64400877f2bba140401b80f91aad00de1fc803681f347e49d040f5810e589c6ae409f9ab2002468381471cb21e6440080e9001a354c0438d5d082a089c67c80430b1e16341fc81ef07b608840a5847718a23494afb8167057e426a004c00d1aa6021c6ae8415044e33e400485010ade35942868d572b2659c49d0865f23f2042c85a4009844e33e40068d53010e3574a858ced020a00cc6ac80430b22163c04f886b0f021e143a6856f0176355cac996710cbe002407a8cc3216a01ec2138cdc81eb00346a980871aba542c6768033082a35641138cf90086051c09c810b0442337406f8760801300346a9822719f235640438d5d2a1633b404f80bb1aae59c421d83b110d61e043b387870f5216442c58059080e359c09585ad1a4a34540f2800904d253ac66140bb8b1e1634250409f810e35742b78189001a354c0438d5d082a089c67c8d65032233746a880ef084e22d4161869310e64c7c1d89612810f021c04f8d06813b037c0068d53044e33e402181470b22163c3a6809d0f0211dc23d81371aae14049d0409f854209b204ec5910b1e0272043c1b10a5a08fa006c58f0b16003404f8d5d080213cc1e18ced087613bc6b080bb1ab2110c6618087002102ee04f8d5d09de02e61738d60813f589c67684f51ac215b46b4405b831a3592006c22719f21fdc3ff876d0efa027c683800d07ea10041ff840307ee35746ac8d671aae016c69280bb19da03d407980f919ba330c0c580b92cca0aac1568477091e346a07ac11b1a7d02ee1138cf9050e1f0c18f876b1a7d016e00684031ace0ffc6ac84011aba01140b08ced09ea15ac6b0400d81ea3574006962719d900de2c7858d05e9003601b87ff013e341c05d80f51aba1fdc3bf8801044e33e402181470b22163c2c681050e9621ac28082cf00b6057c0a58cdd1a4a01ec66180f71a7e00340258d59081e355c17ac47b07b50b3e04f8d0701ce03a46928d59001a34fa0afc22719f202ec43585010086051c02d814b1a4a382c6a8414b845a04c669f96811acd02ee1138cf90086051c0c58cdd1aa2382c69280e700b6089411682291a36359c05d8d1481eb0b3c075d4dd02be34fa04fc09f1aba13cc136409f85ea1fec3b487ff0fee00dc1138cf90086051c2c8858f0af2356407580d701f603bc07a805b1a4a3374661814b0452027c03d8d1b1a7e3454134874b0262041467640eb8af235640b282f50fee200401b822719f203ac6ab93331ac903ae3ff822719f2010c0a3840f0b56088402d80eb1a4a012c69f42f587fe100c6ac8d67040a34fa167c4f319d90a962bb8d68854313c46b085751ad1089e15086c919da015ca7b8226854306a46a8428782f605f466196951ac1089e6ae84f1002235820a5c225044e34940958d66828f0a1c683814b19f2053c6768d3f02a635740a38012850f015c67c814904db542c67641cda1c23dc40c88e8c836b42cc0c88e82827f56b486c4121a2422e1c75b40a5839a09543338d83054202940fb801a80d704fc09081b5156601ac17c8645067e2a9413696ed148509b655992390ce2228c45088450fa620f434d85df282e29a434d85e51556177c34f86f905be14bc0348a9d2fd2489a0dad77902421a54035867105f2191421d826d2a2e461c44a880f2cea0efcb358a4527ce02b20ccc35d0731055631281350aba0f5c0da4121827e0be40aa8549051e4f040cc8aab122201a49a3838f04c204820ccc06b027e06642f286710c8a2d1c8ac8867153a214441e86ef09b221e20ccc2f902aa15243f841978c8a0f7c8c3415580d604fc0aa82f90e52065c3f880012c4a4f0401294811531065e3f39625153a0094a4041558a961f9cb1293c11c8a2a7209fd2e502aa01ac17c855503320a94adc8197050e5bb491c89af027d0a1e2118645014e5bb491c88a3101e211422783671cf6024c05182d50eb1066615286710c8a10ec2a495b9032e0b3c05396ed2472228c45088452df220f434d8e7b0332028caf282d500d21be433294412de61a3429682872dfa08fa167c549032e56e433896ed247226a409f4197ab72065c62396ed2a86028a0cbc005032d0a9600091cd059d0556972815500d60be437282a5059f0cfc55342a58dca0014b769239032e228c053884506fa0d9c0514197aa86187453141558aaa01ac0aa872d00021c7c9c68665032e0cfc051415580d60554000938d054a303c433883d2dc24b9455342a5a71a0cfc09f4155adda48e445188a1108a0d9c09f865d02aa28d41bd87c71465055632e97971bd21f1c52d413f94e637a4051406b80d62a5417a806b02aa2a4c54a97970602297a035c15515260be4322813f059e0a9452f8303071e01a4448884d10ce01ac54743038e52000495342cf82aa2a4c09f82cf05f228e44b08867107a5b84546865d0e520004acb8302859f19bc54a8d490dda19cc0349439027d055632288b1152a055431086731a9201a437694392dee29ba0aac1550bda0b3c546415585f219140aa42cf85f259ac51c88b1152a177c2f29417151e0b3c52f42f9861a0c5c00084a9112a0c645458317152a134c17c93c1151e211418d92930c2a048218dce2f00d10c662548317063212a418b8a9505f214b42a58bd100024f045474319952a12944438057047d) (q (ReplayFast.packedGroup 6 0xbea040d50d17fd01fe34381ca80b70ed46704059834e265a022c56b05cd00ee09580450afd00e61308a6c806b01ac0dd402781de06845fb401babde070a006c00d003600d47eb401b801a006c74a80df004d006e00680d7003643fc0558f110072020427891052d0642ea01cc00d1c120394013d0f9003643fc055809c801b006c0098e1d00fe42a401380590076207c00d90ff00263dec0558f11020a42ec278910500b600e43c280110ae6441c87c80871d2a06740064087803643fc0558f1100263dec3d1967317f243ca006d509065e4424006822d0015016e009818900b602ec462405b8026016a03fd0a9004e016400d90ff00263dec0558f11020a052401980430e9e13c43bf91050072004402dce9f01de0f748714059803643fc05580588077009c00d90ff015600ec02cc405081243e488480d9040a42a201dc0131ef602ac788801b21fe00ccb5484f10442441485493f30021009e00d90ff00263dec0558f11020a00cc6b6800909ce009c87983fb00761de4b54812506122484aab822b25ed00ee00d90ff01563c442789105103e004400d90ff01563c442789105007615cc87c403b894a006c87f802721e60fec02d84af096601ac24d82a71169009e00d90ff01563c442789105217659c421d845d08ce43e470484050076009c3b4881f00fe12bc74a8477084d009e00d90ff00263dec0558f110066009cb54403b8156006c87f8f1109e2027a013c22127e642a200dc0131ef602ac78881491ada002400d8fd7006a009c01d8059037a1e643cd877f0eee21ac3e1850109a60c24aab90a90f8a5a04191822b2211016602c808721e5016600d80ab220e036487c803d007601640138fd7006a004c7bd8f11020a052423c850d156a04dc74a87852cb6201c3ba40878156006c01e840f010e03dc02590a8810f00ec0058225045a08a48239109013640aa01dc02700363f5c01a80131ef602ac78881490066010c01d8e95014a036401e90f9010e441c3af847d0ee2208c4fd80bf08760b7cb9f9074814b009c00d8fd7006a004c7bd80ab1e2205240198043037a4b643cc80870efe43e4435856b0a02441c882850d09ea43cc40d90ea8077009c00d8fd7006a004c7bd80ab1e220524052808721f215ac06c9107220a06f427a879921d61dfc43585010a1a00ec8794087804e006c7eb803500263dec0558f1102920fe420383ff21e6442487583b1017206f43cc877f10d6140404340b9803602ac01e964709910296013801b1fae00d40098f7b01563c440a4803300864b643a7803d01761dfcb1a800f035621ac82f850100a9009e05c801b80263dec0558f11029200cc02185790ade43e4882801b1d3e438c45a810b084e382c1628e0908ee002c82380e5088a13d4112882321d6101c88495092151006e06d81c10ade4414883857921f205940558f1109ea43ac20a801b004e153c21c800f033a5bf4a75872304b632ac74a80a503ee1b14005893f08fa040a013c16501b607040558f110ade441427a90eb082a006c11091070af243e40098f7b029200cc021819d1d2a037c23e876f1c125bf421d8823004e42a206dc2510ade059405591d9087102ee055832f007902e67eb80131ef6063488340abaa16589c1254087ad0242a2009c08721fe004c665408780ae14b4125403581c200d47044013810e015c00994f70b0d021e0d490e28027015c12580571fae021ca7b805702b602e42808013015502e6a6e80d88027056c02b8fd7029e42a40098f10810f039c07080db017241d47048e95096e021a055c1890156015c7eb9107037a1e643f985648157441c05d80e90a3a02ac8798481034e3a52074c057049502ae05580bb08ee441c28e90f309021b0474a40bb80ae092c9ff805708ee441c0d38e9508fa120487c90f3081a0fac125856b2e1502ae02b8477220e43e42c38479015502e607380e101b641d47048e952cb657dc22b8465057102ae08c90f2813f0044882409d9e2215cc2789104810f51ac134808101da02ac141829520560d4cafb86b905560bc415e91090c4616cc82390eb21e6071cb1194cd2a2500d607480e701b643e483a8e952cb658d4333845705060d4c15c95f6804f090488484070af243e2006d0f91c1203940b180fb001a4424226814d025643cc87590ff08864ee4883400d8ffa43e470480e5004e08f401a902b001a43fca2e94971ef500d6013823d010e027401a40878ee643e47048163010e43ca04ec339272d021e02d976d03120674b328e9480b711dc23d84271d2900d6207840b217500361fa840f082a43cc87583ad08864692004c00d1aba03ac676800909e202e2006c2a5001300346a9858d010e357420a8009006600d46768161048600de378853e801335640048d0701d2021c6ae800d1aa6089c67c81470b1e00dc661805b1aca03d4676810502f606f43cc879f10021dfc4038a072bba355c280809c80b7089c67c800900b6341a01bc0091a0e089c67c805b1ab20024683800d1aa600dc0768a031ac2021c6ae962719da05f41138cf9020a03a40a38e590f321e7c3bf88072bba140404f8d57013b4e84b38847708763f1409840378012341c6ac822719f233740c580f519da041404e807b198602ec6b0817d006d02ee6ac800d1aa6089c67c84672ce2355c05d850d1ac900de1138cf9020a) (ReplayFast.packedGroup 6 0x346a7a931a802704ec34a96df09b20a3c02281730a86015c0d381a902823f74b5c80d1006a003c0098147216d0586b9c8a8882bf5b7c8d0805729ee168c95f415b80ae53dc1254159af2e01220a7c16f000505362c088b52a9d052e18988ce829351fc17095e90b05051e002832d052d051610a801c8287067c8d641319482128c54840f3aab64b8c35f4071a66e1a3c21994f300e2553c50a82ca806b00d40988a5081670094125401980320032033d32d01e6164c043401982e6132c00c84bf0d8215c426386af0d761a8c00280b32e16023c1e5886f240a270c63e401982860b4c39980670032092a033c31312f2019c46741438626001414b84df251a023c357854505350506008917c80330c4c6ce816100ba0c4c0b08141003215dc4f48241133900660a1856b02e648142bc8bbb04ca051400c8db90aee370c07b414582e65fcc0a1c313028605840a081730d0e097c16684bf0d81050e119822f068505060a1823d125100d601a8a508273058c9f995f904e608cc1c69519059104de1c3800c80c301740ca8061156204c60358a88825f076cb95412b872a1cf2092c35d29e6098a032d6df00c904562a7825080cb10cc2a9865f26764a5c24184b708e25c2c041811707920cac03291f904ba5852042c34511aa080408a86550ce9012600780308037006c007978304e60124042812f024a155423f4125824a02160978131001e15d4095978304e6012400d830727ba0212098c575003642c4007812b2f0609cc024801b001e15d4af493dd060d04ae3f392e5024b006c08dc3fd001904662ba800c8217440478681811c0d041e3148db28037003c00d4105a23a064474d41039aaa109a07ccae9159617ec57740f7811a094207ad32701ae153c0ff40e984b25a8c07487590e920032075d5e52bad03a667180e901d61ccc00640ed82ca14fa038d38326d20994038814481d7338c48640e9a4f24f6a073c1bb1511037e06c80de81c3110423a8a5d150228dc0f095e904e6081c818903509ea3b9a06cc0d928e1037e8b68f37030253ac71640db836a3d9206cc4f120ad035e21a8250817f41e41e584130afd00c6069803114d602fc4588a66817f02fc06c919f09c25c2c21986852aba022400e80d714ba095c71e40d7817e099c06c91a114c214bc06b80d30876174c75196710bbe5adc53140d9817e00c453580d30e0610cc2a9828f14ba461c4469181247249ac533806908a20e2c00640d7817e00c453580d30e0610cc36986eb233e4cec022828f14ba461c4469181247249ac53380690d0a557432a927d0281034e5348555017e4adc36997c514ce10cc0188a6b2dda48e4519889f1bd25e448cc8a5b261201a205fc03114d61c840698a5d017e29a40358a670e8e1554be286e514c6035c5ba83c114be00c453581732f5a094206bc0d314ba02fc534855500d6299c3a386572511034e05f8a6914be00c4535842d0aae5b7c530855b01a6299c42f82611146296c42981732f9a2994b768a331bd209641be89070daa55e2069c0bf14d21d1cb0340bf817e2984b6f803114d6297c33d889b230e297205fca5f006238fc53540318fce034c0188a672a024f04034884d14c900c606980bf14c209e4a8093c114b601a4532803118da297a069c251017e298409a8359017e49bc7b740bfab5e299c05f806b2dbe297205fd337051e468205dca8700d62aba05cc745107d02ae3a295c8814b10ec05296fd0b0a029421d8db8814b02ac05286650e3e1c941be843b013a003c9c694f319a60f442a680af04e65e0cb0f80b9005251c205cc665064a4a22052c43b2e6e02940d880af998a02ae04e95e6813f4e3432b809e814b10ec04e9737014a57a400681eb0b8d029604e95e708765cdc3dc900b014a0274007809908764e34bc183d30171029621d8cbf2015027eb598f67015e5834362807100de1b8204ec09f000a1c7c32b872306f6027400b80ab15f606cca768b5d26a6307c04c938d187a5c2c1e883c10a9a3fa4a3c8e16813b005c04f80050e3e195c316872306f653b404e80bf014a02ea05fd2e5172102ee04e8017013e001438f865726a65bac63880bb1669027600b809f000a1c7c32b862d0e460dec9a994ed013a2d9c8be805502220da4584409d800a1c7c316917d013e4d4ca76938d013a028cb85918c813b1c8c1bd809f00aa005c002871f0cae4e3405d8b270b16092404f80990e460dec02a8017000a1c7c32b863f0c524d4ca76938d01762c7c707809c817706cc2a68c44813b2c542a683c10b8635ec70b40178156027404f80050e3e195c9a994ed002e4d4cb85938d07a2027404f94ed01734304051401785ca005c00597370c125db4a6e87b881571c8c1bd809f00aa0014aa5871e813b027c002871f0c5a1c8c1bd809d014b45f402a409da6a6001438f862d013a45f4088409d814a02749a994ed02b2027c002871f0c5e18a4391837b073202ac33791a710c62bc2055cc2316d62c340d992b1026a1f841aa879704125b940c940a5a6a653b40ac80050e3e195c083409fa6a653b404f80a5146e5bb404e8a88814b027404f872329da0dec9c68ce724725bb445185f90145027e391837b000a1c7c32b8a7729da2904124938d1546162c9a98a852dd62ac4aac8a91233e13448e1409d800a5bac38f409b87120032043c0d30d0a)))) (q (q (ReplayFast.packedGroup 6 0x1dc37794d91a0201ea03bc04b0b0a155400b808302e601dc04196df002e42640258585047e14ec2aa81732c4e05c41cb9537070e04bc335809b245e23cc054409b99ce1ed4b4e80e68107012c2c285550a9208fc2968017002605cc03dc7391181012e00b819f21325464b6f96fd0312140402540779bd604da025d121222e3a8470980e508fa01eca6b4017802e015c01ed4f7047d005e26c8017007a4adc8cf8433051e4cdc1cc839d05a20dd40ba81770d261154153863704320b140eb804b047e145c2d786ea8097005c26c803d233e0a3c99b839d08aa382c3499395203e01dc139875a807b005c025803d00ee5e0c01a4077802601dc1cc839d04c204e40fd4077910e15bcb12403d8026012c00b84d9047e01dc01e86ef2c160d741b1835903f502061b6800c80ef14b40098261000201be04b93d68097005cb6f95af07320e74025823f0a7614f40f3806f0ada45f400f8dcb2c4e4f74aa282a92e6e016c3bd825080df56bc1ce823f0a7614f40f3839906ea248cb6f85851bd61b0c36285552e6e195406382d102ee1bac21280cf285201bc3ad404b802e56bcbc18035007b4f74006403589b215d42bd970b0471005e01a8013234600f41308016807b00d4025803d22fa18cc316970b09b25e0c139823900ee15ec3614077805208e2025c4d9233e00d401ec57504e64fcc85b4035802608fc29e803529f657e4120948f009600f48be91a11b964cac1d78bb8809708fca7d82410a7a57e411f852d0026012c8be91a10b0a372c58a80010cf6159a025c23f002615242aa856d1fba1b148908b35012e274c5994035847e00d42b690b6807b15b413b40379eca3efc0c690b2806b08fcb6f917d1a62589c019d0ab216213d477b4017812e42ca009c0330a7a14ec34a80170c5a45f4022828f0aaa5b7c01a80132c4e18bc3168629203e265498f849905fe181c04484310a3628442d281a50b2e026c0b9801480271a5400b862d22fa0114019856f2dbe004c01a804b2c4e14f429d8629051e4a142aa862f01ba00f403b8081142216a42d285a7006e541c235403789b200dc0f8864b0711020637586072736059ca1480370bba003c1f3801480ef02240b8813a80975cdc04180a90cc236da01ac0170c5a45f4314828f2dbe00d4b9b829d001900d600b862d006645f429d8045051e00d402580170c5a00ccb13917d0ade18a41479285008a155400996df01ba00f414080771b4204ea03bcda126a1012e4ca8e0b01e2012c85b4035802e18b4019962722fa15bc314828f250a011400985011ab631d46bb8c1308b60374500818d08ee5252019c0170c5218b48be828f008a15542a4862f00265b7c26c94cf0a4a148ca4880110066542cb7e85232ce21f6434a803500ee28441759784806b002c2308d7709e60a32019d50b036259c41ea8629250a18bc31686950bbe1044307937104fe488449889c5047628440eb809b02e605d40bb8219084e02ec083811b1e06048c07c8bf309b6213c3a8953f141202045cf401780261a54b6f84d900665bf401a8017299e1f64292852300721554022950b2ce25d8c498807780ee542c34a89b7094e06c48c388990fde046c34c83a882373cc489884f322b901de63091711e8213cc89f4017802e00d4b6f80332dfa004c280856f2c4e15e48d0842722c23acc8ba8f9908fa06442624017adbe004c2a491a1006a589401c80dd0a9e00cc2bc853d084e45f42a6801b2342014400b830518a900e6b8591a109b2533c29196550afd00d6b6f80332dfa004c34a84d90fce0a3c2bd857d22fa4684a6787d90a4659c48dc9763147a542c03a8077007201ac01a8a81151229f408d81731852158412840398d2a00e408d811f079e1fe208fd2ad0e925e5c00d411b98c2084201cc54d18c200e40c08f3509de3c8a01cce2b09de3862019c033000200cc14791a100265c2c030852d0071037629696df00d600e4544406189b2533c2919655047d00ce34a96df049614b429d853d2c4e00cc0228db923425894267806f198a018401cc66f0acd00ce125853b00265b7c2c285550a8600e4b2d973f2e6e020c054808d01ba589ca47811b00de1a54280948f02f631bc471816703e207446bb8c1303a61e140198043167e17dc3b04039adbe047c0b9814702c201ac01c41618026047c0b981710b0a150c2aa824b2c4e14f429d96df001e00f434a838702f6059c0b0417ba7ce07f4137890f0a71059e47181f10c0d058663a95f90915051e08f817302e205b42c285550a92092cb1386952dbe02c40b0800f028e06ac91741619b26339ca0687b4828f001430583150909047e0a3901f266e16142a185550496589c00986952dbe140408f8161054e3714b4d839d05fe22720b0c08909b20b041f1851b011e098c0afc3852bc1047e23b8ca509360234b3882511afa35d408f856507fe20dc41c8783100e144c25741478b0a150c2aa85490496589c29e853b00265b7c26c814726921bbc7ee93c126d214ac1f694f306da00f407b41478176589c34a84d9007a04ec2938089269e4da463a8db705fe1a3401b86b71426049404d413b807a35f404682910b3a12a443f40138d2a004c0af828f02b502ee34a806b02c202ea009c6952dbe004c8be91a102e618cc0d493ef006a004c0d4917d00ae04ecb6f84d9001e032cb5c823f1b72) (q (ReplayFast.packedGroup 6 0xd6004803480a300249ab404995125bb451b403f8ac218c2004c0090001004e00b813280131d1c1478013007e0024a76866506b2005c5188049001e13fc85195e70b924d52024ca9b02d214bc2b34009807e1d1c147801300121f9c1308b5d009201445a7952923590146004803f0e8e0a3c009826100922d0c93588a113c256e405185670fa61bfc25d94530a06005c5bd4049ab72028c2c586ff29122e240248b4f061201442ef86f7124221ec8c087cf232e48c41a792270cf6142c1048b7124c22dea028c07b061252245c486ff0fa620f425d834f244e1be428197da80932d74adc80a329122e2434682ab125a5c940488ac516f6025c24881352ace4f5c450953502a606dc29987d30bea083201fc261051e004cadc87e7007e53b43328c47009253b41ac8c470da61b3c332866f2b720964af3944f247222842b3883d0a5a0144abe8e41152e0ccc2904051a9da579c33295b905625cbc1018e408093029c007804906162bda024d72300060954a27403f851e004cadc800900a1004e004828f0e2e00fcbcb89fd04c228d400987c10c622ae2009c03f2f2e00243a3828f0e2e27f41308a3516ba004c02a403f84c200fc007871500121d1c147804914ee37a45204049807e003c38b871500120a3c0248de9146648e445096f10f8e028a024c03f001e1c5c38a8009009205645a44049a4722284b7887c714e500fe3f3803f00920d641cc826100b21bfc91c83091142350caa34059857648e41518a5a80931d1c1308afb012e18c453b403f8e2e1c540048747051e0d8c6f48049007e0146b7880a28093290402c8ac4807f00fc02492390c4e28ca024d2391142229c3e387ef2d8a2ada01fcb4f14822b143e387eb2d8900263a382612dda01dc00487150e2e0dec024803f00a2020c02e4051810600c201fc051007e017602c8aea807f00fc02c8b2680a300c4551803f807e01e43e24049801e012443a806900a21f243e3803f154501463f588a1074248c416a922d02d1002603b96ed04c209a43a3828f0fce56e4004800513fa56143148051012205cc8d6805d073a025c8cb93d7114254d4204883d0bea01bc04cd57d163d01be8cb88a70fde22843e982ab0b7e5b1454d88d300dd024637880d510dd01be09a95670a6a0bca02ed5b900ba2c9c24888a70fde024202ed5b904d2050cb9282fd179e5cdc0378aa280a301740284091ad8a2a8a02ec747051e01dc00480052b0a5bb4134948900ba050cb9282fd17aa2aa4b9b806f85ae34b202ec747000a5614634828f235a09a43f3839d165a2aa4b9b8099036637d409c8dd880a31d1c1478077001256e4b768c9f18661cac45188a1114e1ef43f781f306825c9459396c500a100263a3828f2b725bb437f83590012017403790a30612024464f872b2a8e2282048c3090dfe1b1c274884680df301ca448c0a80bb1d1cb76826100de21d402e406f851e56e4004807704d2097c346806f0d9e1b5438888b9003e0a62037c7472dda56141ac8261051e0244296806e812356e437f809117ea318c04d86c6812356e404886f1012e465c9eb88a30a5e4bb460085d11919024639386292b720244af38e408137428c27190a081230ad414f82130bb9020e3e3807b9142124203bc74704c25bb403b887b00f346042484077aafa005c61a406185da467a02ec069001e2b6402cc1b326161242028c0eb295900a61bd800f06fa0144139978301f65dbc171802902ba10bcbc4855501bd01461be8f6706f615546628f6705c202ba025c0390c8604543868893107a1be400b85ee80735d1c12840358aaa0272019c379001900be00980b2802f004cb6f8017005e014402291a12c4a05cc6dc816d006634d401a803914a204a42bc8cc4806b00cc0288017008a05cc017962522fa004c26c819b00b206a412584690196003c5284033802e0144022917d016a05cc01796df09b200d40cd80590352092c2348d312c4e032c1ac8032806b132c266917d0c6618ec316970b2342136401c853d00ba012c01a86db07b259542954051802e011401780172dbe45f4b12932d02b636e401c85792c4e01441cc805b01ed0146017815b0072005c29d96df2342014447984ce80a300bc0ad80392c4e005c29e853b2e1645f4048801523421364266805d0096007c02881db18120e0400640518c5a5edc1ec81f90de5012e319863b006a5edc0bf85bc806b068c11882370bae1b6c0eb402f802e15c42bb857d23425c2c030802f028203fc9be86c91c8100beb6f80170ae236e42bb857d23425c2c03081a9034e05cc26c810f00c6050404887e7002600bc3a386bb12fe083c01a8359070a426a01ac63b009e01e40f6832503ae0e1c0ea402f82e603445284017adbe136400b804b0fce0a3c8be91a102e602d40b680510e8e00d429d853d0af634c4b13800100ee003c065802f0de25ae403d965b038901ee31981af072e079c68b860d1b9501de3da80e7061e2f9a01ac04b00a21d1c00b828f016a05cc8d0823f00ae06fc01a819f293a53746f1909a80a3005c025828f02e646843f380132dbe1d245288d79001e1714bcb8051047e015c01a819f293a15348584051851e45f426c80cb0de25b7cb9b80130b8a1f9c5288421234215ecb13805113f236fc15782b7012e11e442e8c808097005c009804b047e161429685490aaa) (ReplayFast.packedGroup 6 0x32c0538107248e228444f882f107a1d448ce9313146a29cc297919310b2177c08e8681299501262a988210cb21a1407f8048820f20842ad855f14de094434280ff830609d2008c3950021033625f86851032053469180cc81f31f9c12340f5819e2c3c3e88af280e3035439e40258fce4d1c008c7e71fba004439d80f524ea4ae46b1802500aa03045488a7700d231b4554401185a6009400880b100e203fc10b401180e21f9c6b180110ade4da43c6409584a22a445548a9b01ee01a2012c7e71fba009404a873b01ea0154060852f2235025607c809501ff5e6401140f98fce3f7405940958fce3f74012801100e31f9c6cf40118fce358c0c4807125723f7402280110e7603d4a7983f32f32334c182821f039e0252038c07128ea0042031c0f506da018a07ac7e7252603d407c8359291e417c08640f98fce42da07ac7e7216e1f9c0058d6302e64da43778359291e498c82f927523ca0234480409f8fce4a4a029c89311424edc90c4005800a306c07c80f51846027ca44811d203e29b4099970f2d8a2bc2002c09f01fe2d4c3288053000a03d461180f9233a5bb493290b9112a307c08e86210cd61edc2fe84bf235103fe029809f01ea308ca0b85df116230cc60f85fd0239014e07a8c23013e014c4588c1e80a7014c5a9809f01f203d46118685097e0edc16a969f1c1a177c37d405397be027c8ce88930f9220f4a5b86f70df207642ef852d01fe307c32a80530b7204f436786d32ce2148207fc0f9035a04f207cca6d01ea308c60b80170222156c92388a1105e1f4c60b80f9023a005c088805507ae2bc409a88fb0a2903e660b80f9183e027c32193ab01ea308c018d247006103e607a8c23182e19ec04f80ff0bfa306c32480f92b1503fe07a8c2314da305c04f867b002e044402a855b248e2bc4ac588a1026a192432887d328a6306c5a9941717bd03e62ad803081ef082c33c815481eb03d4088809f0fce03e460f80f723ba243460b868904f6047207bc0f501f2307c01287e7013e044407b8af10dda047413d8595182e091ca3b8c85111103e63f380f5022203dc57880f91836195409a95a50aba08d460b40f9a9b2027c07a811101ee1bb408e9373110621f44298751102a467460b805916a503d653680f72b5e307c07a917d0a922bc404f8bb52a7503de00b805514d903d6219842d0c661f9c942873d278204741ca816f182e456408840f3833e417a078c19105b1035e0b78c1e8013002406b40eb801203d2073c009264d039600488c081c300240ef40df8012351a06ec0091a1503660048e9281ab00244c540d380120e1a068c0091641033e0048b168197002453c40c780122aba05dc009166d02d60048b2e8163002459940af80123262054c009190d02960048cb08147002457640a180122c2a04fc009184102760048ac681370024334409180122ca2041c0090dd501ee0048384805f1f9cbcc802e804700243f3800b004601ec048809b01062c8204dc00901221f9c9a480831d25024600b8b1e81071f9c9e082df01064cdc9a48ad715a217940cb96df159d020e5699293039101ee00487e70016008c03d8e932526077a03dc7e700f6153c050407b8a5e008c0f487e7278214bc0418b2d0a021f9c58a807b07ae085c2b7914d2f060fc2041c7e70d1e34a42198045042e15bc24f80ef23ca433203dc50122da009466a849d1659008e004802300f6077a011c0230d0602acad781c9199e038a011c7e70d0602acad7929327821bf4005802302222c1c56784d30a5e19e410582d71bda283c55d8ae1160a0de4a9c40238d06152c8c38893107a333c5698b1d12ba1bdc0118b1a80f700243f38683015656bc5908b0b00f62c5c004852f0d064f049498b2f15b65e2c3858023165101ee00487e70d0602ac5859307278219549498ed880ef00241c54071a67251d42c440638fce003202ec009026d0126219804880b312fc34287e71bd604aa028c0090a6202c2023c00902bd010e02380430a2901262a384e10ce90106002804120bd00fe8ee86ed00e100d626c806280134b94004402981b251c46e09134801300d402c80290012155401f97ed00ba5c2c05f8051002e0122028c0090cae08d42aa928900761334b8580bf2fda15e48f286c1013a579c0f582ef01be036c128403b8b0a15fc6c38dd502ca00ea024c09f013a012408887cb2c660942024c09f013a0e040248051089207ac88f405186da384a024c36d222100a602c803500ba00fc0048555013a01dc01481490aaa0024b9b8cc4805301dc028805d007e00a40048555013a094403d804923424a2c2c181eb27fe09da03dcaa3148226c48c881e110961f34a5b404980d6012203bc03f00a2017400485552f060274af483d300ee51e403d857901c101ee004809d00f33b847204077813a006c0b280de8063005c0884029807e01740048555013a014401880090aaa02740528ae1169606cc83e8719001a2fd45cb83810cae08d404f868700522fbc079800b0ac209c201fc05d0012155404e86650e4a0df401f8031014a09845ef403f80ba155400486650e3e1b4c8cf872506fa00fa037c017018100fe30e80a7014a2bc401f8c1680bb0024b0340598012155404e80ac806b002401a81730aaa02740078ce6806b05cc3818035001e034c30e800f0012155494580a7092d))) (q (ReplayFast.packedGroup 6 0x26a032c6c50025017e06680892ab9016e0ce810280230284008404384ba01fa01fc05b013900860c48126802700fc00b805f06c6025c054801300420acc54d4021808600fc05281890152004cb9d88a1113e20bc3a8919d261e461c0328a852fc204c40108aa8808700fc02f8363012e010c0548013056601a202fc0070026153c01f80a904c2025c096942a8087010c126836300264cfc0034043807e02a400b80970086511c44f875115364c3c0094043808600fc05480a50312004c03197ab2389010e01f80a9014a0ba444f8751012e01ac05b803f01520294174889f0ea2004c8c384d300d6324417488a1105e010c45387ef1146205c3de867d0026234c288958b0c361864a04805f126901ae009930f15210196053801280c7154c03280c2807f1f9c00b80a50312004c01f8a9b0a9e4f04649806306c6027c0358097178e31e410580b7012a085c1399475043a39c204ad3691d61018e00b89a7007f004c0318007007e1a449ba80ab01ad00fe03180070fce02940c4801326ea000c01f93c1185603dc08e40638fce005c0528189013e018c03580af277e0252057c013014a153c1b1809700263f7c27e8794815335e405680010066004c6bc8ab1014a062405396d5112620bc00b8363012e507c64d40a580ee005c05280130fbe2c7a052c0130a9e09440b980068027005c05280b10026031a052c189015e02943f380a8815f02bc2af813503120354ad240a98152028407240a9816202bc09a80a90aba569205cce0b01d102863f3806a8127045c99d408f81fa023a017c02f0175023e07d80ef02d5014e3f38030801300c40008009002e014c073943501a1014e12880090372008a004c01700621a54342843307c20944147970b0a8e38f404784d100125c0432a805301a2028413e8090806302e400b80310126461c4469181199e030405e8b228183536403181c8817b32a401140b9802e024c018843b2aba08d41338251065e196c32a96710dce224c41e80b91fd60f048e78abe817355f458d4093806202e400b8092817310ecaae823504ce0944197865b0caa59c404e86ad0121024e0688023005e38fc05d4031806200bc05d80a10cb2131c21696df049e0cdc11a80d1077e008c0739247114220bc04980912ac2078c05a4093805e02ec92388a310a64bb440a80b50d024a7cae486a10bbe35c404e40318062024c32c8999098e5b7c1278235004600346028b23098e572436286810bbe2cc48898853110617bc37a409380622c34a6c806301c500c6018823504ce094431f86590caa0f54aa08b05112a224c429883d242a2c1c1f4957d022100c60498023017222348c080308173024c00487088127008c32c84c72dbe093c19b94c501fd01c61458346805f1f9c038809301620364017800a80e3024c348807101c102ae3f3886d0e6d01c61c780708127038403194d88047033c0118af30126509458c409380461f9cb0580f48047008c58a80cf2d9e486c568888d013e460491c8b188047008c2638b01002e02e4587402380462c64ad78b0f0002033c4cc80c08047008c0678017161e02ac35280b916025c0c21682450ec60b5404986a1014e194421f919c817314bc05e80ce8157033c00b8b0f0156177c2978101017202f4580402380462c6400b8b0f019e02ac2ef8151017203066678b008173033c20b8ad119220942055c52f019e04546f74099820a3df2029c0b900a620f4055809881730d8c04b80ab9cae4c3c449888d107a460437c8fa5246214b40d8867b047e12fc587405986f203cc02c40a7814e02ac9878a4500b602ac98780172c6628ea055c8990fde02e402d80a7015502e6446918100b65cec00b8bb51475017e16d82dd00be1222055d6c51489017e1fc92ca80b702ac56480b904a2176c0258fa5158a06c402f800d042e016c19d405f95923e940d885db01720944147805f00b64f742a790b080b70cd4a4794e500b5017e1478ac91f4a06c42ed825102ee017ca4791d72c06338202fd0a321361544491805f157502e61288ab706120772055c077014f029c040c011004b1f9c0408024814f1f9c04f805c80ef005c0b98048801f003c003406f80ee0032035c06323b9016611f824b00320352024c055000f0984035805914f6012453680070196461c4469181247249ac53b934d00d101ae02c8a7b009229b40658a6f0cf6193c00b80c10ab6562a02cc04914da001c3f393c1029e014408e805d008e088c53786770e3a03041eb8d990bbe178c83f404980b2012453b4059800e1a5402c8a7b004a1f9c9e083930621016645880ca800f016453780cb000e29dc90d888d230201ac060924714f6225442997cd11fa0472035c00714ee016403596df00090166037800714ee016453d866f0196190c128855f2b1501660038a7701961f9c47e91dd023a1b644068112800f01640248a6d000e032c11a865514e63fac0374059800e0a3c8cf955d29e613840448cd30039001e128800714f629bc9f6889f0ea2032c024918714d9001e537869504a21f9cad78007018229b42ae814f02de02dc090400794ee1f9c02e80a714de001c02c40a78fce29dc263865900ba061c34180ab2b5e02e423b836f014e003207fd3a10609029e23b87e700ba0a0421596e3060901260248a7b0fce2662024c04914de5b7c0608821085a) (q (ReplayFast.packedGroup 6 0x5e2000c00900225e0cb85800700360f2c00e8cd3002e003400f84270af600041cc8012803b0044a8597832e160f2c00e80210af601e2010c0112f06001c01d857f22fa03b200ec0112f06005c00e801f81da15fa00ec0092e160044bc1801707720f2ca8584270af60004009836d0295004e001809901d6007c88c4007800e05cc00b80110012000ca3b8427002602a41634013800e0dcc1b680110026542c46740078012004400b800700aa109ca3b800301520b1c0088017000e015413993f3015201746698009084e00141cc839523de4e7c9e0821b2f761b6ca858071119d004600b80108027001400780a900dd004603b800900221b046d2823e8023007400980770022000a009c7e701650046008801303124f740088616803b004403b80030026004430b818900364f7200ac0df06da03541cd401180ee49ba004c07700220054054800900ee0e7400a800900ee005c01080e72a1622d403182732f06007402285790049007600e889c8013005c03b8063000610cc9378023001211548de808d008a15e4b38950b00510026011801700ee018c00a8089018a0024013848d08660e649ee800f00de01a443781f50b620a4c02683bd0249002603b8023002e49bc0318003002a09dca85951902ca00241538045004b5c2c05f8028801309cc06291e52f060224012800f02ea097c505800921110096044800529e6017402788cf050a0d1a011c0a9002b01dc00b80150176008c0369383004a1ac405380750056031c1f78215241a1b64147919e804b005405d8089051e5c2c0304023802a02ec063807f051e54648d0957b0b01005603f8077002a08fc04781c300ee008c0378077004601fc00a823f2a16058c0528073004a094c0424025800a034c042401580ee005c063807f002a55ec0b28584802b02ec00b8d23270601fc06380890a82035c04b8ce50106005415f856f000656c413b401580ca032c2e583e5002a0a5a011c09f01ad004600d80250fce23f400880f9266e5e0ca7983ef1a520114153401b81421f9c48680bd004a4f0436d801b0496339469194fb00460204b138cd329e6001410d8185068a031c069934f0059008e01280bd0091006e05e80230266006a011c02529e6542c04080a1121a1b6c3f393c119a609ccbc180050436008c46780c701a6109c016c0952f75004e0098bb8804f0b0cb1b401f89de443200dc025000d0066007806e80231f9c0288010802703c4723818f1e91003e0b9801900260d640168003003e00bc013803701de070c0b28ef7001e42bc00d828f09e242c2013c02d00260d6400c802f004e003c04f8067007900be00180db00ae416c741401f80064704af48036803300640d5801e803305cc00980dd004a0e7401780a90086030c00c402f8006004c1ac802d003e056c74581911edd00b60098359214a037485940218006092c9ff8020803f0db419780b88033007c06c401384b20de490280330152027c00c8031019e02c49e5804102e60cbc01a80d9015e00b401781990b9a004a01ac25906f2030c9024031806602a41bc806b012a00bc02c94fb2c4e2352017c25906f24814045839c8043348c010401b813e021c03380d4801f02a4144400b86da0062004d1e707ca0512002c009005e016c0038005001657a400794f300f65e0c00d815700625bf404987128063042c0018031006a467ca6940358db24b047008398806300c401a81911d7e06046e340359c7606046d14031a1f638148778f0b1d222b547bb402f801201ec08c4023802e4f041f7401d81a2553c34580aa801b0ee4087803480170024af48007001e53cc03d9783000a002c03183cb027e4372005c07b000e0024007801b02ae000c21381cc801301ec007800300122624197861680130d64003807b09da003c0849443238201ec30b8002800b059400d4003801202440018aff000a0272001c0910006005c57a40038122002c01794350ab6008c219957d0a5e21ec03e9181007e49ac05b8002801700140058025015a00e4017400b8152011c002c091001200bc00286432432224c41e86f72dc2177c57b94170bc200fa002c017012200240298aff001600bc57a94350ab65c2c01180bb00be467c08b80c9003a1ac40668097000a3fac57b4009804a00bc02580088017005c017828f0aa6003410b80a306f200fc0058030814702440178af529e6017400293d107a22bdc6d48ea3227a141ca3b8f8480170b94071800a813b1f9c023409184a200bc2a7899f005f02d404e80912de200ba04ec02f01460274b7680b580120382051c0e10b3e028c12897a7005e1fac45083a1246248e439582d50cf602d4011807f0181004ebe7801280a7014c00940098012004a018c0310025023e047801280bf017c00940e78d2a5e6201dc03b0025006600c8012810b0214009406780ce004a043c08700250396410801281c71a54bb7408b8116004a06cc26b0025010e021801281af08d400940d59bd6004a068c16b0025033eb518012819b1a9c00940cb9a3e004a063c2670025030e49180128183383400940bdab5e004a05dd55d002502de228801281635bd400940afad3e004a055c6950c1d02a634a80d4814f1aa400940a58d0a004a050c6830025027e32d80128137196400940978caa004a04ac2f1002501fe25f801280d70bdc00940698d2a) (ReplayFast.packedGroup 2 0x1051e00140088007003601dc00180010a82542c0048427008a0a3c00b83b9058e066436d8015119d001600c8004800301dc0038011001209ccbc18427000215f44af800300360b1c1cc800f001601ba000c0070022000404d933b01ca5d9c27094eb001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40233 : (runProg 6 (evenMask 217) (s40233,get4 s40233 0) p40233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5971 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h42 h60 h64 h77 h78 h91 h96 h106 h109 h111 h112 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s40233 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R Z7478 u64 64),(R u1 Z4 1)⟩,⟨Z913,Z4701,Z913,Z913⟩,⟨(R u4 Z1833 4),Z5386,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2699,(R Z6840 u30 30),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z202 65),Z3861,(R (R Z7659 u31 31) u64 64),(R u65 Z202 65)⟩,⟨Z1104,(R Z4843 u78 78),Z1104,Z1104⟩,⟨Z1995,Z5743,Z1995,Z1995⟩,⟨(R u117 Z2833 117),(R (R Z6982 u28 28) u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z384,Z4113,(R (R Z7763 u30 30) u111 111),Z384⟩,⟨(R Z1232 u96 96),Z4991,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2189,(R Z6222 u111 111),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7126 u28 28),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z670,Z4310,Z670,Z670⟩,⟨(R (R Z1547 u78 78) u96 96),Z5178,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6627 u64 64),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3424,(R (R Z7264 u31 31) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7514 u28 28),(R u65 Z28 65)⟩,⟨Z970,(R Z4739 u78 78),Z970,Z970⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨(R u53 Z2729 53),(R Z6868 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z254,Z3883,(R (R Z7692 u28 28) u30 30),Z254⟩,⟨Z1124,(R Z4889 u78 78),Z1124,Z1124⟩,⟨(R Z2028 u111 111),Z5855,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2890,(R (R Z7008 u31 31) u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u42 Z456 42),Z4154,(R (R (R Z7795 u31 31) u64 64) u111 111),(R u42 Z456 42)⟩,⟨Z1296,Z5027,Z1296,Z1296⟩,⟨(R Z2236 u111 111),(R Z6449 u28 28),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3206 u125 125),Z7148,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z736,Z4406,Z736,Z736⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z5207,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2582 u58 58),Z6719,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3475,Z7399,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R (R Z7587 u28 28) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4764 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1935,Z5576,Z1935,Z1935⟩,⟨(R u53 Z2754 53),Z6905,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z315,(R Z4007 u78 78),(R (R Z7717 u28 28) u64 64),Z315⟩,⟨Z1165,Z4915,Z1165,Z1165⟩,⟨(R u112 Z2065 112),(R Z5985 u28 28),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2908,(R Z7044 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R Z543 u91 91),Z4197,Z7818,(R Z543 u91 91)⟩,⟨Z1335,Z5068,Z1335,Z1335⟩,⟨(R u109 (R u77 Z2328 77) 109),(R (R Z6494 u28 28) u30 30),(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨Z3292,(R Z7172 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u112 Z793 112),Z4492,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u42 Z1729 42),Z5266,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2623,(R Z6747 u64 64),Z2623,Z2623⟩,⟨Z3546,(R Z7436 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R Z7641 u28 28),(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R Z4790 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,Z5693,Z1963,Z1963⟩,⟨(R u117 Z2786 117),Z6941,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4046 u78 78),(R (R (R Z7738 u30 30) u31 31) u111 111),(R u4 Z345 4)⟩,⟨(R u32 Z1193 32),Z4940,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6070,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2944 121),(R Z7086 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4239,(R Z7839 u64 64),(R u68 Z587 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5114,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2421,(R Z6553 u30 30),Z2421,Z2421⟩,⟨Z3355,(R Z7237 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z882,Z4598,Z882,Z882⟩,⟨Z1796,Z5329,Z1796,Z1796⟩,⟨Z2667,(R Z6790 u111 111),Z2667,Z2667⟩,⟨Z3595,(R (R Z7458 u31 31) u111 111),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R Z7483 u111 111),(R u1 Z13 1)⟩,⟨Z917,Z4716,Z917,Z917⟩,⟨(R u4 Z1838 4),Z5407,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2714 u124 124),(R (R Z6847 u30 30) u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3866,Z7671,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1110,(R Z4848 u78 78),Z1110,Z1110⟩,⟨Z2003,Z5749,Z2003,Z2003⟩,⟨(R u117 Z2843 117),(R (R Z6989 u28 28) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4118,(R (R Z7768 u30 30) u64 64),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z4998,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2198,(R Z6310 u30 30),Z2198,Z2198⟩,⟨(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z7132 u30 30),(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨Z705,Z4375,Z705,Z705⟩,⟨(R Z1551 u78 78),Z5183,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u112 Z2506 112),Z6646,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3430,Z7274,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R (R Z7521 u28 28) u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4746 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z5537,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),(R Z6875 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3973 u78 78),(R (R (R Z7696 u28 28) u30 30) u64 64),(R Z276 u78 78)⟩,⟨Z1128,(R Z4894 u78 78),Z1128,Z1128⟩,⟨Z2033,Z5862,Z2033,Z2033⟩,⟨Z2896,(R Z7021 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4169,(R Z7802 u64 64),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5045,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2240 u111 111),(R Z6455 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3211,(R Z7155 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u77 Z743 77),Z4414,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z5229,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2599,Z6726,Z2599,Z2599⟩,⟨Z3495,(R Z7408 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R Z7601 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4770 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1942,Z5582,Z1942,Z1942⟩,⟨(R u53 Z2758 53),Z6910,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z323,(R Z4026 u78 78),(R (R Z7722 u28 28) u64 64),Z323⟩,⟨Z1176,Z4920,Z1176,Z1176⟩,⟨(R u112 Z2071 112),Z5998,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2927 57),(R Z7052 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4205,Z7823,(R u4 Z548 4)⟩,⟨Z1339,Z5074,Z1339,Z1339⟩,⟨Z2348,(R Z6517 u28 28),Z2348,Z2348⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7193 u31 31),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z817 1),Z4506,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1750,Z5283,Z1750,Z1750⟩,⟨Z2646,(R Z6755 u31 31),Z2646,Z2646⟩,⟨Z3566,(R (R Z7444 u30 30) u31 31),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R Z7645 u30 30),(R u68 Z166 68)⟩,⟨Z1076,(R Z4797 u78 78),Z1076,Z1076⟩,⟨Z1970,Z5698,Z1970,Z1970⟩,⟨Z2805,(R Z6945 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z352 4),Z4068,(R (R Z7745 u30 30) u111 111),(R u4 Z352 4)⟩,⟨(R u32 Z1202 32),Z4947,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2141 42),Z6110,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2981 121),(R Z7107 u28 28),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z595,Z4247,(R Z7843 u111 111),Z595⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),Z5136,(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z6565 u30 30) u64 64),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3375,(R Z7243 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z890,Z4606,Z890,Z890⟩,⟨Z1808,Z5336,Z1808,Z1808⟩,⟨(R u60 Z2674 60),(R Z6820 u31 31),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3615,Z7464,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R Z7488 u64 64),(R u1 Z18 1)⟩,⟨Z947,Z4729,Z947,Z947⟩,⟨(R u68 Z1854 68),Z5413,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2718 u124 124),(R (R Z6853 u31 31) u111 111),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3875,(R Z7681 u64 64),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1116,(R Z4855 u78 78),Z1116,Z1116⟩,⟨Z2010,Z5806,Z2010,Z2010⟩,⟨(R u117 Z2847 117),(R Z6997 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4126,(R (R Z7775 u31 31) u64 64),(R u65 Z427 65)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5006,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z2212 u59 59),Z6330,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3195,(R (R Z7136 u30 30) u64 64),Z3195,Z3195⟩⟩,⟨⟨Z723,Z4388,Z723,Z723⟩,⟨Z1595,Z5189,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6670 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3456,Z7283,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3721,(R Z7545 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4751 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),Z5553,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),(R Z6880 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,(R Z3981 u78 78),(R (R Z7701 u28 28) u31 31),Z281⟩,⟨(R Z1153 u31 31),(R Z4900 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2054 u48 48),Z5871,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2900,(R Z7031 u111 111),Z2900,Z2900⟩⟩,⟨⟨Z493,Z4175,(R Z7807 u64 64),Z493⟩,⟨Z1317,Z5050,Z1317,Z1317⟩,⟨(R u42 Z2246 42),Z6462,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R Z3237 u31 31) u59 59),(R Z7162 u64 64),(R (R Z3237 u31 31) u59 59),(R (R Z3237 u31 31) u59 59)⟩⟩,⟨⟨Z758,Z4419,Z758,Z758⟩,⟨(R u65 Z1689 65),Z5234,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,(R Z6737 u28 28),Z2605,Z2605⟩,⟨Z3527,(R Z7424 u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3787,(R Z7620 u111 111),(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),(R Z4778 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1949,Z5658,Z1949,Z1949⟩,⟨(R u53 Z2762 53),Z6915,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z330,(R Z4032 u78 78),(R Z7728 u28 28),Z330⟩,⟨Z1180,Z4926,Z1180,Z1180⟩,⟨Z2083,Z6014,Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z7073 u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4212,(R Z7829 u64 64),(R u4 Z561 4)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z5087,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2368,(R (R Z6533 u30 30) u31 31),Z2368,Z2368⟩,⟨Z3331,Z7200,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z849 65),Z4520,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),Z5301,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2658,Z6779,Z2658,Z2658⟩,⟨Z3574,(R Z7449 u30 30),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3835,(R (R Z7649 u30 30) u111 111),(R u68 Z170 68)⟩,⟨Z1088,(R Z4817 u78 78),Z1088,Z1088⟩,⟨Z1974,Z5704,Z1974,Z1974⟩,⟨(R u53 Z2809 53),(R Z6968 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4088,(R (R Z7751 u30 30) u111 111),(R u68 Z366 68)⟩,⟨Z1212,Z4967,Z1212,Z1212⟩,⟨(R u42 Z2149 42),Z6138,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z3039 121),(R Z7115 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),Z4266,(R Z7848 u64 64),(R u109 (R u77 Z640 77) 109)⟩,⟨(R u77 Z1481 77),Z5144,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u112 Z2494 112),(R Z6585 u31 31),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3385,(R (R Z7248 u30 30) u31 31),Z3385,Z3385⟩⟩,⟨⟨Z895,Z4673,Z895,Z895⟩,⟨Z1816,Z5354,Z1816,Z1816⟩,⟨Z2679,(R Z6826 u111 111),Z2679,Z2679⟩,⟨Z3620,Z7468,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7508,(R u65 Z24 65)⟩,⟨Z966,(R Z4733 u78 78),Z966,Z966⟩,⟨(R u68 Z1862 68),Z5523,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z6861,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z248,Z3879,(R Z7687 u64 64),Z248⟩,⟨Z1120,(R Z4871 u78 78),Z1120,Z1120⟩,⟨(R Z2024 u111 111),Z5812,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2878,(R Z7004 u31 31),Z2878,Z2878⟩⟩,⟨⟨Z440,Z4142,(R (R Z7788 u31 31) u111 111),Z440⟩,⟨(R u121 Z1279 121),Z5011,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z6398 u64 64),Z2219,Z2219⟩,⟨Z3200,(R Z7141 u31 31),Z3200,Z3200⟩⟩,⟨⟨(R Z730 u31 31),Z4402,(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5199,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6699 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,(R Z7289 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3754,(R Z7567 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4757 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5558,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2748 117),Z6886,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z302,(R Z3986 u78 78),(R Z7707 u28 28),Z302⟩,⟨Z1158,Z4907,Z1158,Z1158⟩,⟨Z2059,Z5971,Z2059,Z2059⟩,⟨Z2904,(R Z7036 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z526,Z4186,Z7813,Z526⟩,⟨Z1328,Z5059,Z1328,Z1328⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z6489 u64 64),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨(R Z3259 u125 125),(R Z7167 u111 111),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u32 Z770 32),Z4478,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1700 65),Z5256,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z6742,Z2609,Z2609⟩,⟨Z3538,(R Z7431 u111 111),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3800,(R Z7635 u28 28),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z4783 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z5675,Z1957,Z1957⟩,⟨(R u117 Z2782 117),(R Z6936 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4036 u78 78),(R (R Z7733 u30 30) u31 31),(R u4 Z335 4)⟩,⟨Z1186,Z4933,Z1186,Z1186⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6030,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2937 121),(R Z7079 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4233,(R Z7834 u111 111),(R u68 Z580 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5109,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2388 112),(R Z6545 u30 30),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3341,(R Z7227 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z864,Z4540,Z864,Z864⟩,⟨Z1787,Z5308,Z1787,Z1787⟩,⟨Z2662,(R Z6783 u30 30),Z2662,Z2662⟩,⟨Z3589,(R Z7453 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3854,(R Z7655 u31 31),(R u68 Z174 68)⟩,⟨Z1099,(R Z4824 u78 78),Z1099,Z1099⟩,⟨Z1982,Z5721,Z1982,Z1982⟩,⟨(R u53 Z2819 53),Z6976,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4104,(R (R Z7758 u30 30) u64 64),(R u68 Z373 68)⟩,⟨Z1224,Z4974,Z1224,Z1224⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z6193 u30 30),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64),(R Z7120 u28 28),(R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4293,(R (R Z7852 u64 64) u111 111),(R (R u77 Z646 77) u78 78)⟩,⟨Z1531,Z5160,Z1531,Z1531⟩,⟨(R u112 Z2498 112),Z6614,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3415,(R (R Z7254 u30 30) u111 111),Z3415,Z3415⟩⟩,⟨⟨Z903,Z4690,Z903,Z903⟩,⟨(R u4 Z1825 4),Z5362,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u60 Z2684 60),(R Z6831 u28 28),(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3633,Z7474,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R Z7480 u111 111),(R u1 Z8 1)⟩,⟨Z914,Z4705,Z914,Z914⟩,⟨(R u4 Z1834 4),Z5388,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,(R Z6843 u30 30),Z2704,Z2704⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3862,Z7661,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1105,(R Z4844 u78 78),Z1105,Z1105⟩,⟨Z1998,Z5745,Z1998,Z1998⟩,⟨(R u117 Z2834 117),(R (R Z6983 u28 28) u31 31),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,Z4114,(R Z7764 u30 30),Z387⟩,⟨(R Z1233 u96 96),Z4993,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2193,Z6302,Z2193,Z2193⟩,⟨Z3158,(R (R Z7127 u28 28) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z675 u13 13) u30 30),Z4312,(R (R Z675 u13 13) u30 30),(R (R Z675 u13 13) u30 30)⟩,⟨(R Z1548 u96 96),Z5179,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6630,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3425,(R Z7269 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7516 u28 28),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4740 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z5531,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),Z6870,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z264,Z3884,(R (R Z7693 u28 28) u30 30),Z264⟩,⟨Z1125,(R Z4890 u78 78),Z1125,Z1125⟩,⟨(R Z2029 u111 111),Z5856,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2893,(R Z7013 u111 111),Z2893,Z2893⟩⟩,⟨⟨(R u42 Z459 42),Z4166,(R (R Z7796 u31 31) u64 64),(R u42 Z459 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5028,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2237 u111 111),(R Z6451 u28 28),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3207 u125 125),Z7150,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z737,Z4407,Z737,Z737⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z5223,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2585 u58 58),(R Z6721 u30 30),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3488,(R Z7400 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R Z7590 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,(R Z4766 u78 78),Z1018,Z1018⟩,⟨Z1937,Z5577,Z1937,Z1937⟩,⟨(R u53 Z2755 53),(R Z6906 u28 28),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z316,(R Z4008 u78 78),(R Z7719 u28 28),Z316⟩,⟨Z1169,Z4916,Z1169,Z1169⟩,⟨Z2066,(R Z5989 u30 30),Z2066,Z2066⟩,⟨Z2909,Z7048,Z2909,Z2909⟩⟩,⟨⟨(R Z544 u91 91),Z4198,Z7819,(R Z544 u91 91)⟩,⟨Z1336,Z5069,Z1336,Z1336⟩,⟨(R u109 (R u77 Z2330 77) 109),(R (R Z6497 u28 28) u31 31),(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨(R u112 Z3293 112),Z7190,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4493,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1735,Z5279,Z1735,Z1735⟩,⟨(R Z2634 u59 59),Z6749,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3550,(R Z7440 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R (R Z7642 u28 28) u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z4793 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z5694,Z1965,Z1965⟩,⟨(R u117 Z2787 117),Z6942,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4047 u78 78),(R (R (R Z7740 u30 30) u31 31) u64 64),(R u4 Z346 4)⟩,⟨(R u32 Z1196 32),Z4941,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u42 Z2137 42),Z6078,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7087,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z589 68),Z4240,(R Z7840 u111 111),(R u68 Z589 68)⟩,⟨Z1447,Z5129,Z1447,Z1447⟩,⟨(R (R Z2422 u45 45) u48 48),(R Z6554 u30 30),(R (R Z2422 u45 45) u48 48),(R (R Z2422 u45 45) u48 48)⟩,⟨Z3357,(R (R Z7238 u28 28) u30 30),Z3357,Z3357⟩⟩,⟨⟨Z885,Z4600,Z885,Z885⟩,⟨Z1802,Z5331,Z1802,Z1802⟩,⟨(R u60 Z2668 60),(R Z6792 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3596,(R (R Z7460 u31 31) u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R Z7485 u64 64),(R u1 Z14 1)⟩,⟨(R u27 Z935 27),Z4718,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1848 68),Z5408,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,(R Z6848 u31 31),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z213 65),Z3868,(R Z7672 u64 64),(R u65 Z213 65)⟩,⟨Z1113,(R Z4850 u78 78),Z1113,Z1113⟩,⟨Z2004,Z5752,Z2004,Z2004⟩,⟨(R u117 Z2844 117),(R (R Z6991 u28 28) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4120,(R Z7771 u31 31),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5000,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,(R Z6314 u31 31),Z2202,Z2202⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7133 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z710,Z4376,Z710,Z710⟩,⟨(R (R Z1552 u78 78) u96 96),Z5185,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6650 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3451,(R Z7275 u111 111),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R (R Z7530 u30 30) u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z4747 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z5538,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z6876,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z277,(R Z3975 u78 78),(R (R Z7697 u28 28) u31 31),Z277⟩,⟨Z1129,(R Z4896 u78 78),Z1129,Z1129⟩,⟨Z2034,Z5864,Z2034,Z2034⟩,⟨Z2897,Z7023,Z2897,Z2897⟩⟩,⟨⟨(R Z490 u106 106),Z4170,Z7803,(R Z490 u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5046,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2241 u111 111),(R Z6457 u31 31),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z7157 u64 64),(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩⟩,⟨⟨(R u77 Z745 77),Z4415,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1659,Z5230,Z1659,Z1659⟩,⟨Z2600,Z6727,Z2600,Z2600⟩,⟨Z3498,(R Z7414 u31 31),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,(R (R Z7604 u31 31) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1036 53),(R Z4772 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1945,Z5583,Z1945,Z1945⟩,⟨(R u53 Z2759 53),Z6912,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z327,(R Z4028 u78 78),(R Z7723 u28 28),Z327⟩,⟨Z1177,Z4921,Z1177,Z1177⟩,⟨(R u112 Z2073 112),Z6002,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2928 57),Z7070,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4206,(R Z7824 u111 111),(R u4 Z551 4)⟩,⟨Z1340,Z5076,Z1340,Z1340⟩,⟨(R u42 Z2365 42),(R (R Z6529 u28 28) u64 64),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3317,Z7195,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),Z4508,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),Z5284,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2647,Z6760,Z2647,Z2647⟩,⟨Z3568,(R Z7445 u30 30),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,(R Z7646 u30 30),(R u68 Z167 68)⟩,⟨Z1077,(R Z4798 u78 78),Z1077,Z1077⟩,⟨Z1971,Z5700,Z1971,Z1971⟩,⟨Z2806,(R Z6956 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),Z4076,(R (R Z7747 u30 30) u64 64),(R u4 Z353 4)⟩,⟨Z1205,Z4948,Z1205,Z1205⟩,⟨(R u42 Z2143 42),(R Z6125 u28 28),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7108 u30 30),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u77 Z637 77),Z4248,Z7844,(R u77 Z637 77)⟩,⟨(R (R Z1473 u13 13) u31 31),Z5137,(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R u112 Z2491 112),(R (R Z6566 u30 30) u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3376,(R Z7244 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z891,Z4608,Z891,Z891⟩,⟨Z1813,Z5338,Z1813,Z1813⟩,⟨(R u60 Z2675 60),Z6821,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3616,(R Z7465 u111 111),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,(R Z7501 u28 28),(R u65 Z20 65)⟩,⟨Z950,Z4730,Z950,Z950⟩,⟨(R u68 Z1857 68),Z5414,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),(R (R Z6855 u31 31) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,Z3876,(R Z7684 u64 64),Z228⟩,⟨Z1117,(R Z4857 u78 78),Z1117,Z1117⟩,⟨Z2013,Z5807,Z2013,Z2013⟩,⟨(R u117 Z2848 117),(R (R Z6998 u30 30) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4133,(R (R Z7779 u31 31) u111 111),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5007,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2213 u59 59),(R Z6346 u64 64),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3196,(R Z7137 u31 31),Z3196,Z3196⟩⟩,⟨⟨(R (R Z726 u13 13) u31 31),Z4398,(R (R Z726 u13 13) u31 31),(R (R Z726 u13 13) u31 31)⟩,⟨Z1599,Z5192,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6678 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3460,(R Z7284 u111 111),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3722,(R Z7561 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4752 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5554,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2744 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z289,(R Z3982 u78 78),(R (R (R Z7702 u28 28) u31 31) u111 111),Z289⟩,⟨(R Z1154 u31 31),(R Z4903 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2055 u48 48),Z5954,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2901,(R Z7033 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u27 Z505 27),Z4176,Z7810,(R u27 Z505 27)⟩,⟨Z1325,Z5052,Z1325,Z1325⟩,⟨(R u60 Z2250 60),Z6470,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3244,Z7163,Z3244,Z3244⟩⟩,⟨⟨(R u32 Z761 32),Z4420,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1692 65),Z5249,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2606,(R Z6738 u30 30),Z2606,Z2606⟩,⟨Z3528,(R Z7425 u31 31),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,(R (R Z7631 u64 64) u111 111),(R u4 Z153 4)⟩,⟨Z1044,(R Z4779 u78 78),Z1044,Z1044⟩,⟨Z1950,Z5659,Z1950,Z1950⟩,⟨(R u53 Z2763 53),(R Z6916 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z332,(R Z4033 u78 78),(R (R Z7729 u28 28) u64 64),Z332⟩,⟨Z1181,Z4928,Z1181,Z1181⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6018 u111 111),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2933 121),Z7075,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4218,(R (R Z7831 u64 64) u111 111),(R u4 Z564 4)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z5103,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨(R u112 (R u109 Z2376 109) 112),(R Z6537 u30 30),(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨Z3333,(R Z7201 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z851 65),Z4533,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u106 106),Z5302,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2659,Z6780,Z2659,Z2659⟩,⟨Z3575,(R (R Z7450 u30 30) u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R Z7650 u30 30),(R u68 Z171 68)⟩,⟨Z1095,(R Z4820 u78 78),Z1095,Z1095⟩,⟨Z1975,Z5707,Z1975,Z1975⟩,⟨(R u53 Z2810 53),(R Z6971 u28 28),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4097,(R (R Z7753 u30 30) u64 64),(R u68 Z367 68)⟩,⟨Z1215,Z4968,Z1215,Z1215⟩,⟨(R u42 Z2151 42),Z6153,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7117 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),Z4270,(R Z7849 u111 111),(R u109 (R u77 Z641 77) 109)⟩,⟨(R u77 Z1485 77),Z5146,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u112 Z2495 112),Z6602,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3386,(R Z7250 u30 30),Z3386,Z3386⟩⟩,⟨⟨Z897,Z4678,Z897,Z897⟩,⟨Z1817,Z5358,Z1817,Z1817⟩,⟨(R u60 Z2680 60),(R Z6828 u64 64),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3627,Z7470,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R Z7511 u64 64),(R u65 Z25 65)⟩,⟨(R Z967 u91 91),(R Z4734 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1863 68),Z5526,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),(R Z6862 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z249,Z3880,(R (R (R Z7688 u28 28) u30 30) u31 31),Z249⟩,⟨Z1121,(R Z4872 u78 78),Z1121,Z1121⟩,⟨(R Z2025 u111 111),Z5813,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2880 u64 64),(R Z7005 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u42 Z444 42),Z4143,(R (R Z7790 u31 31) u64 64),(R u42 Z444 42)⟩,⟨(R u121 Z1280 121),Z5023,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R Z6409 u30 30),Z2223,Z2223⟩,⟨Z3203,(R (R Z7142 u31 31) u111 111),Z3203,Z3203⟩⟩,⟨⟨(R u77 Z732 77),Z4403,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R Z1603 u96 96),Z5202,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,(R Z6710 u64 64),Z2560,Z2560⟩,⟨Z3470,(R Z7290 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R Z7568 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4759 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z5572,Z1924,Z1924⟩,⟨(R u117 Z2751 117),(R Z6891 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z303,(R Z3994 u78 78),(R Z7708 u28 28),Z303⟩,⟨Z1160,Z4909,Z1160,Z1160⟩,⟨Z2060,Z5974,Z2060,Z2060⟩,⟨Z2905,Z7038,Z2905,Z2905⟩⟩,⟨⟨Z532,Z4188,(R Z7814 u64 64),Z532⟩,⟨Z1329,Z5061,Z1329,Z1329⟩,⟨(R u112 Z2273 112),(R Z6490 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7168,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u32 Z772 32),Z4480,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1703 65),Z5257,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,Z6743,Z2610,Z2610⟩,⟨Z3539,(R Z7433 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R Z7638 u28 28),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R Z4785 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,Z5676,Z1959,Z1959⟩,⟨(R u117 Z2783 117),(R Z6937 u31 31),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4042 u78 78),(R (R Z7735 u30 30) u31 31),(R u4 Z339 4)⟩,⟨(R u32 Z1187 32),Z4935,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2123 121),Z6054,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),(R Z7081 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4234,Z7835,(R u68 Z581 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5110,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2418,(R Z6546 u30 30),Z2418,Z2418⟩,⟨Z3351,(R Z7228 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z871,Z4547,Z871,Z871⟩,⟨Z1788,Z5309,Z1788,Z1788⟩,⟨Z2663,(R Z6784 u31 31),Z2663,Z2663⟩,⟨Z3591,(R Z7454 u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3858,(R Z7656 u31 31),(R u1 Z176 1)⟩,⟨(R Z1100 u30 30),(R Z4825 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1984,Z5723,Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R Z6979 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4105,(R Z7759 u30 30),(R u68 Z377 68)⟩,⟨(R Z1229 u96 96),Z4975,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6202,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60),(R Z7122 u28 28),(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60),(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60)⟩⟩,⟨⟨Z663,Z4294,Z663,Z663⟩,⟨Z1533,Z5161,Z1533,Z1533⟩,⟨(R u112 Z2499 112),(R Z6618 u111 111),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3417,(R (R Z7256 u30 30) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z905,Z4692,Z905,Z905⟩,⟨(R u4 Z1827 4),Z5368,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,(R Z6835 u28 28),Z2689,Z2689⟩,⟨Z3635,Z7475,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3645,Z7481,(R u1 Z10 1)⟩,⟨Z915,Z4708,Z915,Z915⟩,⟨(R u4 Z1836 4),Z5389,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,(R Z6844 u30 30),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z207 65),Z3863,Z7663,(R u65 Z207 65)⟩,⟨Z1107,(R Z4845 u78 78),Z1107,Z1107⟩,⟨Z2000,Z5746,Z2000,Z2000⟩,⟨(R u117 Z2835 117),(R Z6984 u28 28),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4116,(R (R Z7765 u30 30) u64 64),(R u1 Z389 1)⟩,⟨(R Z1234 u96 96),Z4996,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,(R Z6306 u28 28),Z2194,Z2194⟩,⟨(R (R Z3179 u58 58) u64 64),(R (R Z7128 u30 30) u31 31),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z676 u13 13) u30 30),Z4373,(R (R Z676 u13 13) u30 30),(R (R Z676 u13 13) u30 30)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5181,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6634,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3427,(R Z7271 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R Z7518 u28 28),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4742 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1877 53),Z5533,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2735 53),(R Z6871 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z270,Z3885,(R (R (R Z7694 u28 28) u30 30) u111 111),Z270⟩,⟨Z1126,(R Z4892 u78 78),Z1126,Z1126⟩,⟨Z2030,Z5858,Z2030,Z2030⟩,⟨Z2894,Z7017,Z2894,Z2894⟩⟩,⟨⟨Z461,Z4167,Z7797,Z461⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5042,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2238 u111 111),(R Z6453 u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3208 u125 125),(R Z7151 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z739,Z4408,Z739,Z739⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5224,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2597,Z6723,Z2597,Z2597⟩,⟨Z3489,(R Z7402 u31 31),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R Z7593 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z4767 u78 78),Z1023,Z1023⟩,⟨Z1939,Z5579,Z1939,Z1939⟩,⟨(R u53 Z2756 53),(R Z6907 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z317,(R Z4015 u78 78),(R (R Z7720 u28 28) u111 111),Z317⟩,⟨Z1172,Z4917,Z1172,Z1172⟩,⟨(R u112 Z2067 112),(R Z5990 u30 30),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2910,Z7049,Z2910,Z2910⟩⟩,⟨⟨(R Z545 u91 91),Z4199,(R Z7820 u111 111),(R Z545 u91 91)⟩,⟨Z1337,Z5071,Z1337,Z1337⟩,⟨(R u109 (R u77 Z2339 77) 109),(R (R Z6498 u28 28) u31 31),(R u109 (R u77 Z2339 77) 109),(R u109 (R u77 Z2339 77) 109)⟩,⟨(R u112 Z3298 112),(R Z7191 u28 28),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z811,Z4498,Z811,Z811⟩,⟨Z1741,Z5280,Z1741,Z1741⟩,⟨(R Z2635 u59 59),Z6751,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3563,(R (R Z7441 u28 28) u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,(R (R Z7643 u30 30) u31 31),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R Z4794 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z5696,Z1966,Z1966⟩,⟨(R u117 Z2788 117),(R Z6943 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4048 u78 78),(R Z7743 u30 30),(R u4 Z347 4)⟩,⟨(R u32 Z1197 32),Z4943,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u42 Z2138 42),Z6094,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2977 121),(R Z7092 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4245,(R (R Z7841 u64 64) u111 111),(R u68 Z590 68)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5132,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z6557 u30 30) u111 111),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3359,(R (R Z7239 u28 28) u31 31),Z3359,Z3359⟩⟩,⟨⟨Z887,Z4601,Z887,Z887⟩,⟨Z1803,Z5334,Z1803,Z1803⟩,⟨(R u60 Z2671 60),(R Z6803 u111 111),(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3613,Z7461,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3674,(R Z7486 u111 111),(R u1 Z15 1)⟩,⟨Z940,Z4719,Z940,Z940⟩,⟨(R u68 Z1851 68),Z5410,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2716 u124 124),(R Z6851 u31 31),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3873,Z7674,(R u65 Z214 65)⟩,⟨Z1114,(R Z4853 u78 78),Z1114,Z1114⟩,⟨Z2007,Z5803,Z2007,Z2007⟩,⟨(R u117 Z2845 117),(R (R Z6992 u30 30) u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4122,(R (R Z7773 u31 31) u111 111),(R u65 Z422 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5001,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2207,Z6318,Z2207,Z2207⟩,⟨(R (R Z3183 u30 30) u58 58),(R (R Z7134 u30 30) u111 111),(R (R Z3183 u30 30) u58 58),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨Z712,Z4377,Z712,Z712⟩,⟨Z1593,Z5186,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6662 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3452,(R Z7280 u111 111),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R (R Z7536 u31 31) u111 111),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4749 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5540,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2740 117),(R Z6877 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3976 u78 78),(R (R Z7699 u28 28) u31 31),(R Z279 u78 78)⟩,⟨Z1135,(R Z4897 u78 78),Z1135,Z1135⟩,⟨(R Z2051 u48 48),Z5865,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2898,(R Z7026 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4173,Z7804,(R (R Z491 u78 78) u106 106)⟩,⟨Z1315,Z5047,Z1315,Z1315⟩,⟨Z2242,(R Z6458 u31 31),Z2242,Z2242⟩,⟨(R (R (R Z3234 u31 31) u59 59) u64 64),Z7159,(R (R (R Z3234 u31 31) u59 59) u64 64),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩⟩,⟨⟨Z748,Z4416,Z748,Z748⟩,⟨(R u1 Z1663 1),Z5231,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z6728 u111 111),Z2602,Z2602⟩,⟨Z3500,Z7421,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R Z7615 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4773 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1946,Z5586,Z1946,Z1946⟩,⟨(R u53 Z2760 53),Z6913,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z328,(R Z4029 u78 78),(R (R Z7726 u28 28) u64 64),Z328⟩,⟨Z1178,Z4923,Z1178,Z1178⟩,⟨(R u112 Z2076 112),Z6006,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z7071 u28 28),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨(R u4 Z555 4),Z4208,(R Z7826 u64 64),(R u4 Z555 4)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z5082,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨(R u42 Z2366 42),(R (R Z6530 u28 28) u64 64),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3319,Z7197,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z843 65),Z4510,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z5298,Z1761,Z1761⟩,⟨Z2648,(R Z6761 u111 111),Z2648,Z2648⟩,⟨Z3570,(R Z7447 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3831,(R Z7647 u30 30),(R u68 Z168 68)⟩,⟨Z1079,(R Z4814 u78 78),Z1079,Z1079⟩,⟨Z1972,Z5701,Z1972,Z1972⟩,⟨(R u53 Z2807 53),(R Z6962 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4080,(R Z7749 u30 30),(R u68 Z361 68)⟩,⟨Z1209,Z4950,Z1209,Z1209⟩,⟨(R u42 Z2145 42),(R Z6129 u30 30),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z3036 121),(R Z7109 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z4250,(R Z7845 u64 64),(R u109 (R u77 Z638 77) 109)⟩,⟨(R u77 Z1476 77),Z5139,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u112 Z2492 112),(R (R Z6567 u30 30) u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3382,(R (R Z7245 u28 28) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z892,Z4616,Z892,Z892⟩,⟨Z1814,Z5339,Z1814,Z1814⟩,⟨(R u60 Z2677 60),Z6823,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3617,Z7466,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R Z7502 u30 30),(R u65 Z21 65)⟩,⟨Z956,Z4731,Z956,Z956⟩,⟨(R u68 Z1859 68),Z5417,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),Z6858,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z237,Z3877,(R Z7685 u111 111),Z237⟩,⟨Z1118,(R Z4858 u78 78),Z1118,Z1118⟩,⟨Z2016,Z5809,Z2016,Z2016⟩,⟨Z2859,(R (R Z7000 u30 30) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4134,(R (R Z7784 u31 31) u111 111),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 Z1270 121),Z5008,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2215 u59 59),(R Z6361 u30 30),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3197,(R Z7139 u31 31),Z3197,Z3197⟩⟩,⟨⟨(R (R Z728 u13 13) u31 31),Z4400,(R (R Z728 u13 13) u31 31),(R (R Z728 u13 13) u31 31)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5194,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6685 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3462,(R Z7286 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3750,(R Z7563 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4754 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),Z5555,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),(R Z6883 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z291,(R Z3983 u78 78),(R (R Z7703 u28 28) u31 31),Z291⟩,⟨(R Z1155 u31 31),Z4904,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2056 u48 48),Z5958,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2902,(R Z7034 u111 111),Z2902,Z2902⟩⟩,⟨⟨(R u27 Z512 27),Z4182,(R Z7811 u64 64),(R u27 Z512 27)⟩,⟨Z1326,Z5053,Z1326,Z1326⟩,⟨(R u60 Z2252 60),Z6477,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3246,Z7165,Z3246,Z3246⟩⟩,⟨⟨(R u32 Z764 32),Z4472,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u65 Z1694 65),Z5252,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R Z6739 u31 31),Z2607,Z2607⟩,⟨Z3530,Z7427,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3792,(R (R Z7633 u28 28) u30 30),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),(R Z4780 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,Z5661,Z1951,Z1951⟩,⟨(R u117 Z2780 117),Z6934,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z333,(R Z4034 u78 78),(R (R (R Z7731 u28 28) u64 64) u111 111),Z333⟩,⟨Z1182,Z4931,Z1182,Z1182⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6022,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2934 121),Z7076,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4220,(R Z7832 u64 64),(R u68 Z574 68)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z5104,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨(R u112 (R u109 Z2377 109) 112),(R Z6538 u30 30),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3337,(R Z7212 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),Z4536,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5303,Z1765,Z1765⟩,⟨Z2660,Z6781,Z2660,Z2660⟩,⟨Z3577,(R Z7451 u30 30),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3839,(R (R Z7651 u30 30) u64 64),(R u68 Z172 68)⟩,⟨(R Z1097 u30 30),(R Z4821 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1976,Z5719,Z1976,Z1976⟩,⟨(R u53 Z2817 53),(R Z6972 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4100,(R Z7755 u30 30),(R u68 Z371 68)⟩,⟨Z1218,Z4970,Z1218,Z1218⟩,⟨(R u42 Z2154 42),(R Z6165 u64 64),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64),(R (R Z7118 u28 28) u30 30),(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z4278,(R (R Z7850 u64 64) u111 111),(R u109 (R u77 Z644 77) 109)⟩,⟨(R u77 Z1487 77),Z5147,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u112 Z2496 112),Z6606,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3412,(R Z7252 u30 30),Z3412,Z3412⟩⟩,⟨⟨Z899,Z4679,Z899,Z899⟩,⟨Z1818,Z5359,Z1818,Z1818⟩,⟨(R u60 Z2681 60),(R (R Z6829 u28 28) u30 30),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3631,(R Z7471 u111 111),Z3631,Z3631⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R (R Z7512 u28 28) u30 30),(R u65 Z26 65)⟩,⟨(R Z968 u91 91),(R Z4735 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1864 68),Z5527,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),Z6865,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z250,Z3881,(R (R Z7689 u28 28) u30 30),Z250⟩,⟨Z1122,(R Z4874 u78 78),Z1122,Z1122⟩,⟨Z2026,Z5816,Z2026,Z2026⟩,⟨(R Z2881 u64 64),(R (R Z7006 u31 31) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u42 Z450 42),Z4144,(R (R Z7791 u31 31) u111 111),(R u42 Z450 42)⟩,⟨(R Z1282 u91 91),Z5024,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,Z6418,Z2224,Z2224⟩,⟨Z3204,(R Z7143 u31 31),Z3204,Z3204⟩⟩,⟨⟨(R u77 Z733 77),Z4404,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5204,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2576,Z6713,Z2576,Z2576⟩,⟨Z3471,(R (R Z7291 u64 64) u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3757,(R (R Z7579 u28 28) u31 31),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4762 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1928,Z5573,Z1928,Z1928⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6892 u31 31),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z304,(R Z3996 u78 78),(R (R Z7711 u28 28) u64 64),Z304⟩,⟨Z1161,Z4910,Z1161,Z1161⟩,⟨(R u112 Z2061 112),Z5978,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2906,(R Z7042 u28 28),Z2906,Z2906⟩⟩,⟨⟨(R Z540 u91 91),Z4190,(R (R Z7816 u64 64) u111 111),(R Z540 u91 91)⟩,⟨Z1330,Z5064,Z1330,Z1330⟩,⟨(R u112 Z2275 112),(R Z6491 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7169 u64 64),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R Z780 u48 48),Z4490,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1706,Z5262,Z1706,Z1706⟩,⟨Z2611,Z6744,Z2611,Z2611⟩,⟨Z3540,(R (R Z7434 u28 28) u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R Z7639 u28 28),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R Z4787 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,Z5678,Z1961,Z1961⟩,⟨(R u117 Z2784 117),Z6939,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4043 u78 78),(R (R Z7736 u30 30) u31 31),(R u4 Z340 4)⟩,⟨(R u32 Z1190 32),Z4936,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2125 121),(R Z6061 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z7083,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4237,(R Z7836 u64 64),(R u68 Z583 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5111,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2419,(R Z6549 u30 30),Z2419,Z2419⟩,⟨Z3352,(R Z7229 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z873,Z4548,Z873,Z873⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨Z2665,Z6786,Z2665,Z2665⟩,⟨Z3593,(R Z7456 u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3859,(R (R Z7657 u31 31) u111 111),(R u1 Z181 1)⟩,⟨(R Z1101 u30 30),(R Z4838 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1986,Z5739,Z1986,Z1986⟩,⟨(R u53 Z2821 53),Z6980,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4106,(R (R Z7760 u30 30) u111 111),(R u68 Z378 68)⟩,⟨(R Z1230 u96 96),Z4977,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6206,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7123 u28 28),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z665,Z4298,Z665,Z665⟩,⟨Z1535,Z5163,Z1535,Z1535⟩,⟨(R u112 Z2500 112),Z6622,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3420,(R Z7261 u31 31),Z3420,Z3420⟩⟩,⟨⟨Z908,Z4693,Z908,Z908⟩,⟨(R u4 Z1828 4),Z5369,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2693,(R (R Z6838 u28 28) u64 64),Z2693,Z2693⟩,⟨Z3637,(R Z7476 u111 111),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R Z7482 u64 64),(R u1 Z12 1)⟩,⟨Z916,Z4714,Z916,Z916⟩,⟨(R u4 Z1837 4),Z5404,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2713 u124 124),(R (R Z6845 u30 30) u111 111),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3864,(R Z7666 u64 64),(R u65 Z208 65)⟩,⟨Z1108,(R Z4847 u78 78),Z1108,Z1108⟩,⟨Z2001,Z5748,Z2001,Z2001⟩,⟨(R u117 Z2836 117),(R Z6988 u28 28),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4117,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u65 Z415 65)⟩,⟨Z1235,Z4997,Z1235,Z1235⟩,⟨Z2196,(R Z6309 u30 30),Z2196,Z2196⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z7129 u30 30),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),Z4374,(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5182,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6642 u111 111),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3428,Z7272,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7520 u28 28),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4745 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1881 53),Z5536,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2736 53),(R Z6873 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3886,(R (R Z7695 u28 28) u30 30),(R Z275 u78 78)⟩,⟨Z1127,(R Z4893 u78 78),Z1127,Z1127⟩,⟨Z2031,Z5859,Z2031,Z2031⟩,⟨Z2895,Z7018,Z2895,Z2895⟩⟩,⟨⟨(R Z487 u78 78),Z4168,Z7801,(R Z487 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5043,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2239,(R Z6454 u30 30),Z2239,Z2239⟩,⟨(R Z3209 u125 125),Z7154,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u77 Z742 77),Z4413,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z5226,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨Z2598,Z6725,Z2598,Z2598⟩,⟨Z3491,Z7405,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R (R Z7596 u30 30) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4768 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1940,Z5580,Z1940,Z1940⟩,⟨(R u53 Z2757 53),(R Z6908 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z322,(R Z4016 u78 78),(R Z7721 u28 28),Z322⟩,⟨Z1173,Z4919,Z1173,Z1173⟩,⟨(R u112 Z2070 112),(R Z5994 u31 31),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2911,(R Z7050 u111 111),Z2911,Z2911⟩⟩,⟨⟨Z546,Z4200,(R Z7822 u64 64),Z546⟩,⟨Z1338,Z5072,Z1338,Z1338⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6502 u28 28),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R u112 Z3304 112),(R Z7192 u30 30),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u1 Z814 1),Z4499,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5281,Z1744,Z1744⟩,⟨(R Z2639 u59 59),(R Z6754 u30 30),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3564,(R (R Z7443 u28 28) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,(R Z7644 u30 30),(R u68 Z165 68)⟩,⟨Z1070,(R Z4795 u78 78),Z1070,Z1070⟩,⟨Z1968,Z5697,Z1968,Z1968⟩,⟨(R u117 Z2789 117),Z6944,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4056,(R Z7744 u30 30),(R u4 Z351 4)⟩,⟨(R u32 Z1200 32),Z4946,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u42 Z2140 42),Z6101,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2979 121),(R Z7094 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4246,(R Z7842 u64 64),(R u68 Z592 68)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),Z5134,(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨(R (R Z2424 u45 45) u48 48),(R Z6561 u30 30),(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩,⟨Z3373,(R Z7240 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z888,Z4604,Z888,Z888⟩,⟨Z1805,Z5335,Z1805,Z1805⟩,⟨Z2672,(R Z6819 u30 30),Z2672,Z2672⟩,⟨Z3614,Z7462,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R (R Z7487 u64 64) u111 111),(R u1 Z17 1)⟩,⟨Z944,Z4720,Z944,Z944⟩,⟨(R u68 Z1853 68),Z5411,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2717 u124 124),(R Z6852 u31 31),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3874,(R Z7677 u64 64),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1115,(R Z4854 u78 78),Z1115,Z1115⟩,⟨Z2009,Z5805,Z2009,Z2009⟩,⟨(R u117 Z2846 117),(R Z6994 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4124,(R Z7774 u31 31),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5003,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2210 u59 59),Z6326,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z7135 u30 30),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨Z714,Z4380,Z714,Z714⟩,⟨Z1594,Z5188,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6666,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3455,(R Z7282 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z7542,Z35⟩,⟨(R u68 Z999 68),(R Z4750 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z5541,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),(R Z6878 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3980 u78 78),(R (R Z7700 u28 28) u31 31),(R Z280 u78 78)⟩,⟨(R Z1151 u31 31),(R Z4899 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2052 u48 48),Z5868,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2899,(R Z7028 u111 111),Z2899,Z2899⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4174,Z7806,(R (R Z492 u78 78) u106 106)⟩,⟨Z1316,Z5049,Z1316,Z1316⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6459 u31 31),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7160 u111 111),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R Z756 u111 111),Z4418,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1680,Z5233,Z1680,Z1680⟩,⟨Z2604,Z6733,Z2604,Z2604⟩,⟨Z3521,(R Z7423 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R Z7617 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4775 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1948,Z5654,Z1948,Z1948⟩,⟨(R u53 Z2761 53),(R Z6914 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z329,(R Z4031 u78 78),(R (R Z7727 u28 28) u111 111),Z329⟩,⟨Z1179,Z4925,Z1179,Z1179⟩,⟨Z2079,Z6010,Z2079,Z2079⟩,⟨(R u121 Z2930 121),(R Z7072 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4210,(R Z7827 u111 111),(R u4 Z557 4)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z5084,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨(R u42 Z2367 42),(R (R Z6531 u28 28) u64 64),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3321,Z7198,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z845 65),Z4512,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),Z5299,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,(R Z6763 u64 64),Z2649,Z2649⟩,⟨Z3572,(R Z7448 u30 30),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R Z7648 u30 30),(R u68 Z169 68)⟩,⟨Z1082,(R Z4815 u78 78),Z1082,Z1082⟩,⟨Z1973,Z5703,Z1973,Z1973⟩,⟨(R u53 Z2808 53),Z6964,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4087,(R Z7750 u30 30),(R u68 Z365 68)⟩,⟨Z1211,Z4951,Z1211,Z1211⟩,⟨(R u42 Z2147 42),(R Z6130 u30 30),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z3037 121),Z7114,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u77 Z639 77),Z4252,(R (R Z7847 u64 64) u111 111),(R u77 Z639 77)⟩,⟨(R u77 Z1479 77),Z5142,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u112 Z2493 112),(R Z6570 u31 31),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3384,(R (R Z7247 u28 28) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z894,Z4620,Z894,Z894⟩,⟨Z1815,Z5352,Z1815,Z1815⟩,⟨Z2678,Z6825,Z2678,Z2678⟩,⟨Z3619,(R Z7467 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7504,(R u65 Z22 65)⟩,⟨(R Z964 u91 91),Z4732,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1860 68),Z5521,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2723 53),Z6859,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z243,Z3878,(R (R Z7686 u64 64) u111 111),Z243⟩,⟨Z1119,(R Z4870 u78 78),Z1119,Z1119⟩,⟨Z2022,Z5810,Z2022,Z2022⟩,⟨Z2866,(R Z7003 u31 31),Z2866,Z2866⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4135,(R (R Z7786 u31 31) u64 64),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1271 121),Z5010,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6370,Z2217,Z2217⟩,⟨Z3199,(R Z7140 u31 31),Z3199,Z3199⟩⟩,⟨⟨(R (R Z729 u13 13) u31 31),Z4401,(R (R Z729 u13 13) u31 31),(R (R Z729 u13 13) u31 31)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5196,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6686 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3465,(R Z7287 u111 111),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3753,(R (R Z7565 u64 64) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4756 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5557,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2747 117),Z6884,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z301,(R Z3984 u78 78),(R (R (R Z7704 u28 28) u31 31) u64 64),Z301⟩,⟨Z1157,Z4905,Z1157,Z1157⟩,⟨(R u112 Z2058 112),Z5962,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2903,(R (R Z7035 u64 64) u111 111),Z2903,Z2903⟩⟩,⟨⟨Z515,Z4184,(R Z7812 u111 111),Z515⟩,⟨Z1327,Z5056,Z1327,Z1327⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6478,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7166 u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u32 Z766 32),Z4477,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1698 65),Z5254,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z6741,Z2608,Z2608⟩,⟨Z3531,Z7428,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3799,(R (R Z7634 u28 28) u31 31),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R Z4782 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,Z5674,Z1954,Z1954⟩,⟨(R u117 Z2781 117),(R Z6935 u28 28),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z334,(R Z4035 u78 78),(R (R Z7732 u28 28) u64 64),Z334⟩,⟨(R u32 Z1184 32),Z4932,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6026 u64 64),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2936 121),Z7077,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4230,Z7833,(R u68 Z577 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5106,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u109 Z2382 109),(R Z6541 u30 30),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3339,(R Z7224 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z859,Z4538,Z859,Z859⟩,⟨Z1782,Z5305,Z1782,Z1782⟩,⟨Z2661,(R Z6782 u28 28),Z2661,Z2661⟩,⟨Z3579,(R (R Z7452 u30 30) u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3841,(R Z7653 u31 31),(R u68 Z173 68)⟩,⟨(R Z1098 u30 30),(R Z4822 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨(R u53 Z2818 53),(R Z6973 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4101,(R (R Z7756 u30 30) u111 111),(R u68 Z372 68)⟩,⟨Z1221,Z4973,Z1221,Z1221⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6166 u64 64),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),(R (R Z7119 u28 28) u31 31),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z4290,(R Z7851 u64 64),(R u109 (R u77 Z645 77) 109)⟩,⟨(R Z1495 u125 125),Z5159,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2497 112),Z6610,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3413,(R Z7253 u30 30),Z3413,Z3413⟩⟩,⟨⟨Z901,Z4686,Z901,Z901⟩,⟨(R u4 Z1822 4),Z5361,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u60 Z2683 60),(R (R Z6830 u28 28) u31 31),(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3632,(R Z7473 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R (R Z7513 u28 28) u31 31),(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R Z4737 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1865,Z5528,Z1865,Z1865⟩,⟨(R u53 Z2728 53),(R Z6866 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z251,Z3882,(R (R Z7691 u28 28) u30 30),Z251⟩,⟨Z1123,(R Z4875 u78 78),Z1123,Z1123⟩,⟨(R Z2027 u111 111),Z5853,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2883 u64 64),(R Z7007 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u42 Z453 42),Z4146,(R (R Z7793 u31 31) u64 64),(R u42 Z453 42)⟩,⟨Z1288,Z5025,Z1288,Z1288⟩,⟨Z2225,(R Z6446 u64 64),Z2225,Z2225⟩,⟨(R Z3205 u125 125),(R (R Z7144 u31 31) u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u77 Z734 77),Z4405,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),Z5206,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32)⟩,⟨(R Z2581 u58 58),Z6716,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3472,(R Z7292 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R Z7586 u28 28),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4763 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1933,Z5575,Z1933,Z1933⟩,⟨Z2753,(R Z6898 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z306,(R Z4002 u78 78),(R Z7714 u28 28),Z306⟩,⟨Z1163,Z4912,Z1163,Z1163⟩,⟨(R u112 Z2064 112),Z5982,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2907,(R Z7043 u30 30),Z2907,Z2907⟩⟩,⟨⟨Z541,Z4192,(R Z7817 u64 64),Z541⟩,⟨Z1331,Z5067,Z1331,Z1331⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6493 u28 28) u30 30),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7171 u64 64) u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u112 Z791 112),Z4491,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨Z2613,(R Z6745 u111 111),Z2613,Z2613⟩,⟨Z3543,(R (R Z7435 u28 28) u31 31),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R (R Z7640 u28 28) u111 111),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R Z4788 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1962,Z5679,Z1962,Z1962⟩,⟨(R u117 Z2785 117),Z6940,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4044 u78 78),(R (R Z7737 u30 30) u31 31),(R u4 Z341 4)⟩,⟨(R u32 Z1191 32),Z4938,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6065 u31 31),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2943 121),(R Z7084 u28 28),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4238,(R Z7837 u111 111),(R u68 Z586 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5113,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2420,(R Z6550 u30 30),Z2420,Z2420⟩,⟨Z3353,(R Z7235 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z877,Z4552,Z877,Z877⟩,⟨Z1790,Z5328,Z1790,Z1790⟩,⟨Z2666,Z6787,Z2666,Z2666⟩,⟨Z3594,(R Z7457 u31 31),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3860,(R Z7658 u31 31),(R u1 Z182 1)⟩,⟨(R Z1102 u30 30),(R Z4840 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1992,Z5741,Z1992,Z1992⟩,⟨(R u53 Z2822 53),(R Z6981 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4108,(R (R Z7762 u30 30) u64 64),(R u68 Z379 68)⟩,⟨Z1231,Z4978,Z1231,Z1231⟩,⟨(R (R u42 Z2162 42) u58 58),Z6214,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7124 u28 28),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z667,Z4306,Z667,Z667⟩,⟨Z1544,Z5164,Z1544,Z1544⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z6626 u64 64),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3422,(R (R Z7262 u31 31) u111 111),Z3422,Z3422⟩⟩,⟨⟨Z911,Z4694,Z911,Z911⟩,⟨(R u4 Z1831 4),Z5371,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2696,(R (R Z6839 u30 30) u31 31),Z2696,Z2696⟩,⟨Z3641,Z7477,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40233 ok40233)
