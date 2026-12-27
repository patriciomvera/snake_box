import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37296 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473751) (lf 118759604551736) (lf 90117)) (node (lf 11068532859376786292748) (lf 1135043453861691397) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232238784527) (lf 1135024762163740756) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859755) (lf 96766553096206) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 98964972404743) (lf 13959413840) (lf 10403045515)) (node (lf 29140480991253) (lf 9298194935630231552044) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 9372063007504822370404) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974931) (lf 104466222317588) (lf 974931) (lf 974931))) (node (node (lf 5838675991) (lf 1035930177802911802) (lf 5838675991) (lf 5838675991)) (node (lf 105015911211163) (lf 8855355991966666555450) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057741) (lf 936845486160740400) (lf 68725987057741) (lf 68725987057741)) (node (lf 136904835801273) (lf 990879889287249946) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8338730055520019054755) (lf 138546787287045) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 8412679180088710447180) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 7231916387398939181068) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227941) (lf 14765260892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3424613) (lf 118759873036376) (lf 1597587)) (node (lf 130304812884109) (lf 8412553061706957799468) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781587041621250719886) (lf 1144040757645852756) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177933) (lf 891790797853736974) (lf 16175177933) (lf 16175177933))) (node (node (lf 1171471) (lf 1026915281966759980) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 8265060178308352278580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1022435872064864268) (lf 135804250415255) (lf 135804250415255)) (node (lf 1108019663920054450) (lf 107762072190996) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416393367) (lf 1008918475643289676) (lf 12416393367) (lf 12416393367)) (node (lf 17047216314) (lf 1080966172667183162) (lf 17047216314) (lf 17047216314)) (node (lf 6510338127) (lf 114361960783952) (lf 6510338127) (lf 6510338127)) (node (lf 1711436585663037532) (lf 118757591285786) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8412526037914533249156) (lf 1117010363385823237) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 9371972922318135263308) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 882782499087351820) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 8117459195324550135844) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1171591) (lf 3441009) (lf 14765506652) (lf 1171591)) (node (lf 1360147563424301070) (lf 8855364991469339918380) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 123709085573325) (lf 9371972927815693402198) (lf 123709085573325) (lf 123709085573325)) (node (lf 909415) (lf 84672327663636) (lf 909415) (lf 909415))) (node (node (lf 9731956877) (lf 98964972666932) (lf 9731956877) (lf 9731956877)) (node (lf 12819161239) (lf 1080962874132299828) (lf 12819161239) (lf 12819161239)) (node (lf 66526426865689) (lf 124804502634516) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549813) (lf 103364831658006) (lf 16980549813) (lf 16980549813))) (node (node (lf 6241345557) (lf 963883575726948357) (lf 6241345557) (lf 6241345557)) (node (lf 55530505183301) (lf 8486529196882861523002) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401323098192) (lf 855762003921321996) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17114775742) (lf 104465953980472) (lf 17114775742) (lf 17114775742))) (node (node (lf 3825606697) (lf 1135030260326170720) (lf 3825606697) (lf 3825606697)) (node (lf 1663115) (lf 1135020364117213262) (lf 1663115) (lf 1663115)) (node (lf 132506789404873) (lf 5682272792713718054926) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522881) (lf 101166881374256) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1253509) (lf 3187075) (lf 13154107460) (lf 1253509)) (node (lf 131953274978448) (lf 9150548925446248644652) (lf 131953274978448) (lf 131953274978448)) (node (lf 5839167571) (lf 9150621011627589025888) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 855774099086278676) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 1135006071204577332) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 8855473082258443518004) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570648) (lf 15235268768) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2089207) (lf 8117459187627968741398) (lf 2089207) (lf 2089207))) (node (node (lf 157236471218190) (lf 1144027563506122759) (lf 157236471218190) (lf 157236471218190)) (node (lf 98531217821732469624815622) (lf 7896134317226884448332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 846761401736445964) (lf 1859747) (lf 1859747)) (node (lf 3244301) (lf 891820489096872004) (lf 3244301) (lf 3244301))) (node (node (lf 352291) (lf 1080990361923141637) (lf 352291) (lf 352291)) (node (lf 121510062301381) (lf 9150611994532729618510) (lf 121510062301381) (lf 121510062301381)) (node (lf 893027) (lf 882793497424855054) (lf 893027) (lf 893027)) (node (lf 3408207) (lf 8560280138883256778800) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 12752224350) (lf 77978150488493595035746308)) (node (lf 103915728511147) (lf 1144050653250650117) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 1080987063388209236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 103363623239694) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 810742499852582956) (lf 14496284760) (lf 13624369291)) (node (lf 11363716797751741530132) (lf 9372026947921477763116) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232775721043) (lf 9372026979807314968678) (lf 52232775721043) (lf 52232775721043)) (node (lf 679987) (lf 972880883537870868) (lf 679987) (lf 679987))) (node (node (lf 14429659287) (lf 1116994970222804997) (lf 14429659287) (lf 14429659287)) (node (lf 846779546229620890) (lf 927843783457488954) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241820749) (lf 124807187726392) (lf 6241820749) (lf 6241820749)) (node (lf 9187586568371679461560) (lf 91269800181786) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 55528894341157) (lf 139646433132549) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 9298122895628379537484) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 7674674273965792755724) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 6789194542823244169252) (lf 3375405) (lf 3375405)))) (node (node (node (lf 106501) (lf 3408231) (lf 15570796648) (lf 106501)) (node (lf 8707709976289488486540) (lf 918828887621337132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1135043453861691476) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 118756785979406) (lf 15906676909) (lf 15906676909))) (node (node (lf 79174434898054) (lf 1080958476085460997) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002857884217955877012) (lf 9150503893848021368884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 124807187382286) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121131093) (lf 936830092662407188) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563877013) (lf 1035940073407561804) (lf 14563877013) (lf 14563877013)) (node (lf 2621488) (lf 8265105217603160948794) (lf 2621488) (lf 2621488)) (node (lf 8523604055) (lf 1022431477910601798) (lf 8523604055) (lf 8523604055)) (node (lf 139104597409980) (lf 127553684439066) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 6912548903) (lf 1135024762768031830) (lf 6912548903) (lf 6912548903)) (node (lf 5167996995) (lf 9371981929517390020684) (lf 5167996995) (lf 5167996995)) (node (lf 57731273498665) (lf 8117540246923703418892) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309881) (lf 96768163708966) (lf 3309881) (lf 3309881)))) (node (node (node (lf 139269) (lf 3539313) (lf 891820484667686980) (lf 139269)) (node (lf 401449) (lf 963864884029325356) (lf 401449) (lf 401449)) (node (lf 123709085573265) (lf 9371981935014948159574) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 103364831641620) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 1008905281637974068) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974287270054) (lf 8265105214304626065460) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103972048106303450790821912) (lf 1022435872735952918) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523817079) (lf 1044923084547358742) (lf 8523817079) (lf 8523817079))) (node (node (lf 1279072873453092876) (lf 1026933973664432206) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 97926681079912863791333380) (lf 9371972912422530613306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 6051198665889813790732) (lf 123709622460577) (lf 123709622460577)) (node (lf 3416479) (lf 12752224416) (lf 3416479) (lf 3416479))) (node (node (lf 11879653543) (lf 1035953267547095140) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 8486466157483194499150) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388457) (lf 82472901722126) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211591) (lf 12617908272) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3416479) (lf 8117540278809540624454) (lf 1384593)) (node (lf 3959840803) (lf 8486511174787770613804) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 9298240000213807661152) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 8560027921910960783380) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 918836587625283642) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116994424494424216) (lf 9150666023434607001652) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14832787659) (lf 124809066578008) (lf 14832787659) (lf 14832787659)) (node (lf 2039929) (lf 114359276273686) (lf 2039929) (lf 2039929))) (node (node (lf 123156108083344) (lf 117656804573268) (lf 123156108083344) (lf 123156108083344)) (node (lf 118211393151171) (lf 9150512914241415659596) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280644) (lf 103364831576076) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 13154648132) (lf 3293463) (lf 3293463))) (node (node (lf 12550774955) (lf 1117019159478976519) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 9150621001731984375886) (lf 130306155323533) (lf 130306155323533)) (node (lf 909355) (lf 10738581518) (lf 909355) (lf 909355)) (node (lf 3211601) (lf 882808893406216248) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 107764756758596) (lf 1597573)) (node (lf 103915460059277) (lf 1144052852877934716) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644899552838074382) (lf 1035953265466703956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501029) (lf 990896381156360206) (lf 8389501029) (lf 8389501029))) (node (node (lf 5167751181) (lf 927836090164428844) (lf 15570108510) (lf 5167751181)) (node (lf 103916265447589) (lf 7527109350565335220276) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 9298276037806919712880) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 882809990501924884) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 1135009369739460666) (lf 1677910037) (lf 1677910037)) (node (lf 139100906021037) (lf 8855364999165921312826) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980386013) (lf 15235219512) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 891816090647707674) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499043) (lf 1008923973201428566) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 8855446073854818779212) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777095) (lf 12617613324) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 8560081973902582349860) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155205) (lf 3359083) (lf 108864402604102) (lf 1155205)) (node (lf 3288686607) (lf 8486421102795223040044) (lf 3288686607) (lf 3288686607)) (node (lf 62128917192781) (lf 8486511197877514797142) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 9530228750) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113259295359110) (lf 1135001672419213317) (lf 113259295359110) (lf 113259295359110)) (node (lf 12416606359) (lf 8265069185507607035956) (lf 12416606359) (lf 12416606359)) (node (lf 1108003719927611542) (lf 124804099981326) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 120956211920916) (lf 8389566517) (lf 8389566517))) (node (node (lf 7969822190145161576596) (lf 1117004866700378188) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13356277955) (lf 9298122885732774887482) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051161) (lf 124808529166416) (lf 53332690051161) (lf 53332690051161)) (node (lf 2089087) (lf 103365234393126) (lf 2089087) (lf 2089087))) (node (node (lf 1035920284480454790) (lf 1026943869269082208) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 9298276018015710412876) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 9396011020) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473723) (lf 12752044070) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598057) (lf 3252619) (lf 8560226106682844512324) (lf 598057)) (node (lf 7583703057) (lf 1080958476085788716) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353681) (lf 9298276023513268551766) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 936836693356052500) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 1035926879268028468) (lf 14027071633) (lf 14027071633)) (node (lf 1107989973884518550) (lf 9371909858729212428340) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136904298930391) (lf 1022425977399590938) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 104466222333974) (lf 8523800663) (lf 8523800663))) (node (node (lf 156136825323532) (lf 1117005965339246597) (lf 156136825323532) (lf 156136825323532)) (node (lf 1026930679425286276) (lf 9371981919621785370682) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709823778976) (lf 7305577262904345001996) (lf 123709823778976) (lf 123709823778976)) (node (lf 3383707) (lf 120958896832604) (lf 3383707) (lf 3383707))) (node (node (lf 12416524453) (lf 1117018060839911524) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 9371909873022863589454) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803241) (lf 7674539167076483022862) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195211) (lf 7969876242132420296752) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1646761) (lf 3539325) (lf 120959567364166) (lf 1646761)) (node (lf 12148170915) (lf 9371954890327439704108) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 9372081019704308629600) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919390896) (lf 7231916391796985692180) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5704687637) (lf 102263641767994) (lf 5704687637) (lf 5704687637)) (node (lf 1414197357163397146) (lf 9372062981116543303732) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 14765670554) (lf 1859744) (lf 14765670554) (lf 14765670554)) (node (lf 13872496543863466033208) (lf 10067099670) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 123156108083344) (lf 125353251864660) (lf 123156108083344) (lf 123156108083344)) (node (lf 7896134315035445444742) (lf 1008918473160163404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076771388835266596) (lf 972865489838211084) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473693) (lf 13288865862) (lf 3473693) (lf 3473693))) (node (node (lf 837764100167843978) (lf 1144040758115811430) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8117504253868195217548) (lf 9298239990318203011150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 846767998940528654) (lf 1958125) (lf 1958125)) (node (lf 3375445) (lf 990896383974932536) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 108864268386374) (lf 1204363)) (node (lf 103915728511117) (lf 8412526040109193527340) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 1144039658134208596) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389500973) (lf 7674728318260832927758) (lf 8389500973) (lf 8389500973))) (node (node (lf 774698310208405636) (lf 963864887183458348) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025317) (lf 9297996781644673400884) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511405016791359471638) (lf 124805308317708) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 104463537520660) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 112155823800325) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198964) (lf 963872580610719802) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690001999) (lf 124809066807384) (lf 53332690001999) (lf 53332690001999)) (node (lf 1711436586065756268) (lf 12617728026) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 125905692598437) (lf 1035945571099918422) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 8486529206778466173004) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394310) (lf 104463000649740) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457327) (lf 12617809956) (lf 3457327) (lf 3457327)))) (node (node (node (lf 122887) (lf 3539307) (lf 118760007254104) (lf 122887)) (node (lf 1360147563826987046) (lf 927836086876094508) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 101553310987325458780586000) (lf 9371954913417183887446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211023) (lf 82473304375316) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 1144008872412823596) (lf 5435957263) (lf 5435957263)) (node (lf 12416508055) (lf 9371873829932193398836) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769431) (lf 1022425976996937748) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980582645) (lf 8117261029244364079126) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627475) (lf 1144026464464650316) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 8855446063959214129210) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517712) (lf 15235481688) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1720444884832075870) (lf 990888685782925360) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 3825541159) (lf 1080987064797626464) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 1008919572671791182) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738601) (lf 846758103335731214) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375425) (lf 127554489745446) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1253511) (lf 3449251) (lf 118760409858116) (lf 1253511)) (node (lf 97318323159184) (lf 8265105209906579554348) (lf 97318323159184) (lf 97318323159184)) (node (lf 8855446076609906966672) (lf 9150612004428334268512) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129454063665) (lf 1044923084413141012) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 1116991671687872519) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 9298167918430513791028) (lf 8120639513) (lf 8120639513)) (node (lf 136904298930377) (lf 124805576917028) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130775) (lf 12617695254) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375530511) (lf 1135020364721520718) (lf 6375530511) (lf 6375530511)) (node (lf 47834058006599) (lf 9298276008120105762874) (lf 47834058006599) (lf 47834058006599)) (node (lf 843875) (lf 81373255860236) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 107764891516996) (lf 3260681) (lf 3260681))) (node (node (lf 15637881001) (lf 1144039658134208517) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114897932) (lf 9150593980134220103758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150634525732254580904) (lf 738678309348737038) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457357) (lf 108863462883376) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597722763) (lf 3441023) (lf 8560262142076933308496) (lf 9597722763)) (node (lf 1466515) (lf 9298185928430976794668) (lf 1466515) (lf 1466515)) (node (lf 51132995510293) (lf 9150666049822886068324) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 7231952420594004721684) (lf 958563) (lf 958563))) (node (node (lf 810731505810817156) (lf 1008908580172857402) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 7896125300132025040954) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 15235055652) (lf 1810525) (lf 1810525)) (node (lf 136905775325369) (lf 104464343318554) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11208532131) (lf 131950321729620) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1117004865827668044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474179749) (lf 90169349013516) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408159) (lf 990910676015480920) (lf 3408159) (lf 3408159))) (node (node (lf 26941055082509) (lf 1135039056419192944) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 9372081009808703979598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958115) (lf 91268994875406) (lf 1958115) (lf 1958115)) (node (lf 3490133) (lf 107764488110136) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 120958627840056) (lf 548869)) (node (lf 11068532857727317475340) (lf 1135043454465704056) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 43435743043599) (lf 1144031961552699476) (lf 43435743043599) (lf 43435743043599)) (node (lf 1663147) (lf 101164599672846) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 126452897726469) (lf 127557308317776) (lf 11476787339)) (node (lf 31339638464533) (lf 9371981911925203976236) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 9372081021903331885156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974899) (lf 882808890990297108) (lf 974899) (lf 974899))) (node (node (lf 5838659603) (lf 1035930175722176519) (lf 5838659603) (lf 5838659603)) (node (lf 102816351084699) (lf 9150503897146556252218) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 936845487771353136) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 87971265757210) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351717) (lf 138547391594580) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 8486466156383682871372) (lf 7047028807) (lf 7047028807)) (node (lf 9003056068993060733092) (lf 7674638245168773726220) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309861) (lf 127554087092318) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3457381) (lf 14497054808) (lf 1597603)) (node (lf 6936768500368374268044) (lf 8486340038001930223660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656526) (lf 1117024657037197396) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175177901) (lf 108861181181966) (lf 16175177901) (lf 16175177901))) (node (node (lf 139279) (lf 1026915282100977708) (lf 139279) (lf 139279)) (node (lf 9002857885867424759972) (lf 8412634130898297126964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 124803965763596) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 8117459186528457113620) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 1026932871938015237) (lf 14563877015) (lf 14563877015)) (node (lf 21475295280) (lf 1116994970223018042) (lf 21475295280) (lf 21475295280)) (node (lf 8523620447) (lf 1859774) (lf 8523620447) (lf 8523620447)) (node (lf 139104664395965) (lf 990876586725834778) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8412526040113556504708) (lf 1117010364258517078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143177) (lf 8855473095452583051340) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 107761535320076) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 108862657576996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3457393) (lf 1556574) (lf 1237127)) (node (lf 1450033) (lf 9150512896649229615148) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 8855473100950141190230) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735119) (lf 738678309751390228) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 98961684070407) (lf 10805715087) (lf 10805715087)) (node (lf 16577454231) (lf 1116991671688134708) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769417) (lf 15234924564) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443547829) (lf 104464343285782) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241345549) (lf 963883578881130574) (lf 6241345549) (lf 6241345549)) (node (lf 55531042054213) (lf 8855464078357723643962) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961617) (lf 7674485122781442850828) (lf 123709890961617) (lf 123709890961617)) (node (lf 140204243271870) (lf 882806692772347960) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 7046832169) (lf 1135030260460388448) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 1144027563506171982) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 7305586271203111387150) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 104466222546992) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3219847) (lf 127556503011396) (lf 1384581)) (node (lf 1080961228892078224) (lf 9298122878036193493036) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5704933395) (lf 9298194964217533874272) (lf 5704933395) (lf 5704933395)) (node (lf 132507192074417) (lf 7231862348601457147924) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 1144013270325116980) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 9150620987438333214772) (lf 16711622809) (lf 16711622809)) (node (lf 1117012018962432152) (lf 107762877947972) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577781975) (lf 891795195900248086) (lf 16577781975) (lf 16577781975))) (node (node (lf 157236471185422) (lf 1144027564110495822) (lf 157236471185422) (lf 157236471185422)) (node (lf 98531217821735768226848774) (lf 8265069198701746569292) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 693631314737446924) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 990899680899203140) (lf 3195157) (lf 3195157))) (node (node (lf 483371) (lf 1080990363332509798) (lf 483371) (lf 483371)) (node (lf 114912724033677) (lf 9298185947122674466894) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 936836692953399310) (lf 893003) (lf 893003)) (node (lf 3440975) (lf 120958090969136) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 1556668) (lf 1138821)) (node (lf 97318390292621) (lf 1144050653720461432) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364581849158054887438) (lf 1117015860944044116) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389533805) (lf 12617629710) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 837764097616855084) (lf 127557845188696) (lf 7453250302387237781643)) (node (lf 11363716796102272647188) (lf 9298276000423524368428) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232775721031) (lf 9298276032309361573990) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 990895282047385620) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 1116994971095728186) (lf 14429642899) (lf 14429642899)) (node (lf 855786745484361882) (lf 7896134307331279798330) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369941) (lf 936849884207251512) (lf 8389369941) (lf 8389369941)) (node (lf 1121531562716496056) (lf 96767358402586) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88253503491431971867082756) (lf 139646903238740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 9371909871923351961676) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 101164465455116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391789) (lf 846773497975144484) (lf 3391789) (lf 3391789)))) (node (node (node (lf 172037) (lf 3424615) (lf 990899682912469060) (lf 172037)) (node (lf 8707709974640019669132) (lf 7896125292435443646508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 1144050653250650196) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 990869989656068110) (lf 16980484301) (lf 16980484301))) (node (node (lf 927820697673220230) (lf 1080958477495304236) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424645268) (lf 9298077846437966217268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068054) (lf 1022425976594284558) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121131061) (lf 114359142055956) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416458905) (lf 1080976068271767557) (lf 12416458905) (lf 12416458905)) (node (lf 21475295280) (lf 8486466146488078221370) (lf 21475295280) (lf 21475295280)) (node (lf 8523604047) (lf 1022435875957178438) (lf 8523604047) (lf 8523604047)) (node (lf 139104597278908) (lf 103365100175396) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 10847144904496058220550) (lf 1144031962022789206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167996939) (lf 9150666036628746534988) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642343) (lf 118756651761676) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 101166210285606) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204805) (lf 3359091) (lf 108864805060676) (lf 204805)) (node (lf 7583703081) (lf 1008900880974118956) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595473) (lf 9150666042126304673878) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114734831) (lf 104464343269396) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 1026919680013271092) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287270038) (lf 8855401024664405458996) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103972048137830297584074776) (lf 124804636852246) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147495) (lf 10738647062) (lf 8121147495) (lf 8121147495))) (node (node (lf 156136825372692) (lf 1035941170838618117) (lf 156136825372692) (lf 156136825372692)) (node (lf 125907840344261) (lf 8855473085556978401338) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709823844560) (lf 846758103201513484) (lf 123709823844560) (lf 123709823844560)) (node (lf 3449251) (lf 107764757299268) (lf 3449251) (lf 3449251))) (node (node (lf 12416524455) (lf 1080989262411497477) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 8855401038958056620110) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 720660612304289806) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227975) (lf 12752126000) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646737) (lf 3441021) (lf 972886377472131142) (lf 1646737)) (node (lf 3959840787) (lf 8855446056262632734764) (lf 3959840787) (lf 3959840787)) (node (lf 1728707) (lf 9372026976508780085344) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 90169885884436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220629) (lf 927843786745823290) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9298239976024551850036) (lf 1531963) (lf 1531963)) (node (lf 14832787611) (lf 124809335013468) (lf 14832787611) (lf 14832787611)) (node (lf 66527500640313) (lf 8117540252421261557782) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15033704600) (lf 123154228576340) (lf 15033704600) (lf 15033704600)) (node (lf 127007486173379) (lf 9298086866831360507980) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280612) (lf 104464343203852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375389) (lf 936857584882286662) (lf 3375389) (lf 3375389))) (node (node (lf 11611234443) (lf 1135033558256893957) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 9298194954321929224270) (lf 121509793800333) (lf 121509793800333)) (node (lf 811051) (lf 6493992582353198022670) (lf 811051) (lf 811051)) (node (lf 3244369) (lf 103366441812024) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 13154877508) (lf 1138823)) (node (lf 103915728511141) (lf 7527082324569524437036) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300615) (lf 1080989262411497556) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693645) (lf 104463134867470) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 94563637493765) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447573) (lf 8264979113515059462196) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470535) (lf 9372063014101892137072) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007219) (lf 936853186030469140) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 1144016568860000314) (lf 3825410071) (lf 3825410071)) (node (lf 139100905971885) (lf 9150512904345811009594) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353229) (lf 15235268796) (lf 16980353229) (lf 16980353229)) (node (lf 1007675) (lf 972880883940524058) (lf 1007675) (lf 1007675))) (node (node (lf 125905692565667) (lf 1026938371710943318) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 9150593979034708475980) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777063) (lf 882809989965053964) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359023) (lf 96768029491236) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1220741) (lf 3391851) (lf 13289111622) (lf 1220741)) (node (lf 3288653839) (lf 8855355984270085161004) (lf 3288653839) (lf 3288653839)) (node (lf 62127843418129) (lf 8855446079352376918102) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1135001673023848492) (lf 1187857) (lf 1187857)) (node (lf 12819308711) (lf 8855364995867386429492) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 15234875406) (lf 1777753) (lf 1777753)) (node (lf 7852564565) (lf 9932881940) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 1135019264605519877) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 9371909862027747311674) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051153) (lf 15235416144) (lf 53332690051153) (lf 53332690051153)) (node (lf 14093884496544902529118) (lf 11141382182) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1384489) (lf 1026943869403299936) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 9372062994310682837068) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 127552744914956) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506491) (lf 107763280150566) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 114362363281476) (lf 79791760605869320014184452)) (node (lf 7583703085) (lf 1116987273641623596) (lf 7583703085) (lf 7583703085)) (node (lf 8855446076609906966728) (lf 9372062999808240975958) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718415) (lf 972865490375082004) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 1080962875541815348) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 8412724202890844700724) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 1022431474957811738) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 891816090379272214) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127759) (lf 1117005966212005966) (lf 1812127759) (lf 1812127759)) (node (lf 1026932878448541828) (lf 9150666026733141884986) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709555343520) (lf 7674512144379207122956) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178761) (lf 12617777246) (lf 3178761) (lf 3178761))) (node (node (lf 15637749925) (lf 1117018059967332359) (lf 15637749925) (lf 15637749925)) (node (lf 100344237589254090412032012) (lf 8412724217184495861838) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 7969687072256372719630) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375437) (lf 8117450194722365145136) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7379454317793767374980) (lf 3359103) (lf 13288325190) (lf 7379454317793767374980)) (node (lf 12148170899) (lf 8486529189186280128556) (lf 12148170899) (lf 12148170899)) (node (lf 51133264076869) (lf 9150621013826612281444) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367650955440) (lf 7674638249566820237332) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83418980840614172431630340) (lf 963872583764852794) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104749883086422042) (lf 9372080995515052818484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14765605018) (lf 124807187562532) (lf 14765605018) (lf 14765605018)) (node (lf 13872496542763149099064) (lf 127553416003606) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2617548835) (lf 126450682986501) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1026932871938080844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132901) (lf 87970326233100) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490077) (lf 990906277968969808) (lf 3490077) (lf 3490077))) (node (node (lf 1417261) (lf 1144040757645852679) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 9372026966613175435342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 7674593210272011567118) (lf 1941731) (lf 1941731)) (node (lf 3391829) (lf 12752191544) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 13289095238) (lf 1335435)) (node (lf 130304007577741) (lf 9150395803058917769260) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 1080990361923141716) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315497005) (lf 882783598598979598) (lf 7315497005) (lf 7315497005))) (node (node (lf 918813498284261508) (lf 963864884028997639) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025301) (lf 7600977391653600460852) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215052822) (lf 124807187365900) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1859795) (lf 12751896596) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 112159112200268) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198956) (lf 1008908577555513402) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825498701911) (lf 15235252318) (lf 69825498701911) (lf 69825498701911)) (node (lf 1711436586065756252) (lf 12751945754) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 125906229502117) (lf 1080981565829988357) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 8855464088253328293964) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 12751831052) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506479) (lf 990896382632755236) (lf 3506479) (lf 3506479)))) (node (node (node (lf 188423) (lf 3285391) (lf 14497071192) (lf 188423)) (node (lf 11142328842870677880846) (lf 7896134299634698403884) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 101553901283135817486237712) (lf 8855464093750886432854) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 925807) (lf 720660612706942996) (lf 925807) (lf 925807))) (node (node (lf 3288473613) (lf 837768495663366196) (lf 3288473613) (lf 3288473613)) (node (lf 16577405079) (lf 963869282075836468) (lf 16577405079) (lf 16577405079)) (node (lf 66526426882073) (lf 936830092997951508) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114405) (lf 84672461881366) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627467) (lf 1144026464598868044) (lf 12550627467) (lf 12550627467)) (node (lf 8338874188302428700867) (lf 9150593969139103825978) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457348696) (lf 1859678) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902529118) (lf 96767761432624) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288670245) (lf 1080987064931844192) (lf 3288670245) (lf 3288670245)) (node (lf 1695947) (lf 1026933971449708622) (lf 1695947) (lf 1695947)) (node (lf 132506789404901) (lf 7231790287708884205582) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408193) (lf 846777896827027504) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1384583) (lf 3473785) (lf 990899676470018116) (lf 1384583)) (node (lf 131953275011240) (lf 8412679162496524402732) (lf 131953275011240) (lf 131953275011240)) (node (lf 8855446076609906933904) (lf 9298185957018279116896) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992464) (lf 10738630676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 1116991672695062580) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 9371954894725486215220) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930329) (lf 124806382223408) (lf 136904298930329) (lf 136904298930329)) (node (lf 2040055) (lf 990896381693231126) (lf 2040055) (lf 2040055))) (node (node (lf 157231907782670) (lf 1135020364117164039) (lf 157231907782670) (lf 157231907782670)) (node (lf 47834057990211) (lf 9372062984415078187066) (lf 47834057990211) (lf 47834057990211)) (node (lf 1876195) (lf 720658413146783756) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 120959031050332) (lf 3293449) (lf 3293449))) (node (node (lf 1400875) (lf 1144039658604183652) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 9298167932724164952142) (lf 121510062301387) (lf 121510062301387)) (node (lf 9150666052579047833768) (lf 792721504877281294) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490125) (lf 936845485825196080) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10403029131) (lf 3473791) (lf 118761215164496) (lf 10403029131)) (node (lf 12550824099) (lf 9371972904725949218860) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632900) (lf 9298240002412830916708) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 7969822183543728963604) (lf 958547) (lf 958547))) (node (node (lf 98966046916740) (lf 1026922976333217797) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916399648923) (lf 8265060181606887161914) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767885) (lf 936839988602601510) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905641238745) (lf 882793498230161434) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11476967587) (lf 136347495596037) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1135019264605585484) (lf 1646665) (lf 1646665)) (node (lf 134705543946405) (lf 7674593209172499939340) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490079) (lf 118757993988184) (lf 3490079) (lf 3490079))) (node (node (lf 11068262641749675245580) (lf 1135039056553410672) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 1008923970718318676) (lf 1695823) (lf 1695823)) (node (lf 1958091) (lf 7231916388498450808846) (lf 1958091) (lf 1958091)) (node (lf 3539285) (lf 108863999754296) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 12348801080) (lf 155655)) (node (lf 11068532859376786243596) (lf 1135043453861691399) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232104534031) (lf 1026943867054456916) (lf 52232104534031) (lf 52232104534031)) (node (lf 1071986468854513834) (lf 882808890587643918) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 13624270987) (lf 138547525812229) (lf 990910671586295896) (lf 13624270987)) (node (lf 64324987297813) (lf 9150666019036560490540) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 9150666050922397696102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811091) (lf 891816090245054484) (lf 811091) (lf 811091))) (node (node (lf 10256777027746147745798) (lf 1080966174076698682) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855787295844221098) (lf 9298077849736501100602) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8389402717) (lf 11811971120) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 1044923084815794202) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 55528357404707) (lf 138546787287047) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436416069) (lf 8855401037858544992332) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 8560081960708442816524) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162407) (lf 1310814) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 14765490268) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 8855274919476792344620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416623758) (lf 1135039055815114836) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980484325) (lf 114358739402766) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723147) (lf 1035922479140667397) (lf 5301723147) (lf 5301723147)) (node (lf 9002857885867424759956) (lf 8486421107193269551156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 124805308334094) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389599349) (lf 891794096388620308) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780629) (lf 1026932874152804428) (lf 10805780629) (lf 10805780629)) (node (lf 21475295280) (lf 1135009369000935482) (lf 21475295280) (lf 21475295280)) (node (lf 69825364418639) (lf 15235317828) (lf 69825364418639) (lf 69825364418639)) (node (lf 139104127525053) (lf 120956614574106) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8412526040113757855876) (lf 1117010364392734806) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 9150621000632472748108) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 936825694615896076) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 120957285662756) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3482023) (lf 15570813032) (lf 1368199)) (node (lf 401453) (lf 9298086849239174463532) (lf 401453) (lf 401453)) (node (lf 123709085573321) (lf 9150621006130030886998) (lf 123709085573321) (lf 123709085573321)) (node (lf 1040495) (lf 792721505279934484) (lf 1040495) (lf 1040495))) (node (node (lf 11879456911) (lf 963869285229969460) (lf 11879456911) (lf 11879456911)) (node (lf 16577257623) (lf 1135006070466052148) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769369) (lf 124807187447830) (lf 66526963769369) (lf 66526963769369)) (node (lf 1135043461982748852) (lf 936836693490270230) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6241296397) (lf 1008919575154917454) (lf 6241296397) (lf 6241296397)) (node (lf 55531042086981) (lf 9150611983537613340730) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961569) (lf 78074720927756) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 972878685319921720) (lf 3162371) (lf 3162371))) (node (node (lf 7046897705) (lf 1144037459715145824) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921925) (lf 8265105228598277226574) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803301) (lf 8117243010447808053262) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195205) (lf 882808892869345328) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646725) (lf 3375485) (lf 936857580453101638) (lf 1646725)) (node (lf 1466419) (lf 9371909854331165917228) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 9371981940512506298464) (lf 1761491) (lf 1761491)) (node (lf 132507057856721) (lf 7305649324896429572116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 1144013270459334708) (lf 12013756563) (lf 12013756563)) (node (lf 136901614280873) (lf 9298194940028278063156) (lf 136901614280873) (lf 136901614280873)) (node (lf 9150593986187843141784) (lf 124807858618438) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023655) (lf 8117504223624242528278) (lf 2023655) (lf 2023655))) (node (node (lf 1288081172219478030) (lf 117653516222469) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 118211393167559) (lf 8486430127586663841868) (lf 118211393167559) (lf 118211393167559)) (node (lf 59930162274341) (lf 84671790792716) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162391) (lf 107762877710404) (lf 3162391) (lf 3162391))) (node (node (lf 3959775267) (lf 1117019159478976517) (lf 3959775267) (lf 3959775267)) (node (lf 130306960662733) (lf 9371972923417646891086) (lf 130306960662733) (lf 130306960662733)) (node (lf 892971) (lf 990879888481943566) (lf 892971) (lf 892971)) (node (lf 3457359) (lf 11811930160) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 972885284268736580) (lf 1204357)) (node (lf 103915460059301) (lf 1144052852273938437) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465358) (lf 1135030259721961556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 882809990099271694) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 918828887084204037) (lf 14764720220) (lf 1155085)) (node (lf 11363716797751741415444) (lf 9372062976718496792620) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 65427317923927) (lf 9372063008604333998182) (lf 65427317923927) (lf 65427317923927)) (node (lf 2023669) (lf 103364025892884) (lf 2023669) (lf 2023669))) (node (node (lf 963853893275631750) (lf 1135009369000722437) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399665325) (lf 8265069188806141919290) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389369933) (lf 1022435875017654328) (lf 8389369933) (lf 8389369933)) (node (lf 1121530463204868280) (lf 101165404979226) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88255274378863047984037892) (lf 139646433132551) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 8412724216084984234060) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 990895281510514700) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440941) (lf 855780697229885476) (lf 3440941) (lf 3440941)))) (node (node (node (lf 303109) (lf 3457383) (lf 107764890976324) (lf 303109)) (node (lf 8707709976289488437388) (lf 8265060173910305767468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 1144052852273938516) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484269) (lf 8560280120191559106574) (lf 16980484269) (lf 16980484269))) (node (node (lf 927820697673220230) (lf 1116987273641295877) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819308723) (lf 9371864822732938641460) (lf 12819308723) (lf 12819308723)) (node (lf 9076770979996205891734) (lf 936826794463068174) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 118757188632596) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563942553) (lf 1080976069681348684) (lf 14563942553) (lf 14563942553)) (node (lf 21475295280) (lf 8855401027962940342330) (lf 21475295280) (lf 21475295280)) (node (lf 12913288357932668993614) (lf 124807858077766) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 139104060407996) (lf 104464611803172) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 15503532199) (lf 1144031961552699399) (lf 15503532199) (lf 15503532199)) (node (lf 5302214667) (lf 9298239989218691383372) (lf 5302214667) (lf 5302214667)) (node (lf 66527500755017) (lf 990868890144440332) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391803) (lf 103365233852454) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335877) (lf 3424627) (lf 7969930296323065118788) (lf 335877)) (node (lf 401425) (lf 1026915279752036396) (lf 401425) (lf 401425)) (node (lf 132506252353741) (lf 9298239994716249522262) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 882793497827508244) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940557) (lf 1026919677798285319) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675349635222) (lf 9150548929844295155764) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103972048137830297449857048) (lf 15234940950) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147479) (lf 96767089967126) (lf 8121147479) (lf 8121147479))) (node (node (lf 156136825372684) (lf 1035941172919189582) (lf 156136825372684) (lf 156136825372684)) (node (lf 918844288368394372) (lf 9150620990736868098106) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013430876934635680) (lf 855765302456254476) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3514795) (lf 114361827065936) (lf 3514795) (lf 3514795))) (node (node (lf 15637749927) (lf 1080989263820882020) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 9150548944137946316878) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835899561) (lf 6493947546356924235790) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260743) (lf 7305793455477668479024) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384601) (lf 3473789) (lf 118760544075846) (lf 1384601)) (node (lf 1482931) (lf 9150593961442522431532) (lf 1482931) (lf 1482931)) (node (lf 1728659) (lf 9298276029010826690656) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 6789194534027151147028) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46730922074131) (lf 927843786880041018) (lf 46730922074131) (lf 46730922074131)) (node (lf 1414197357163462698) (lf 9372026952319524274228) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832722075) (lf 15235022942) (lf 14832722075) (lf 14832722075)) (node (lf 13872496543863466164312) (lf 990874387702579222) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15033704592) (lf 123154362794068) (lf 15033704592) (lf 15033704592)) (node (lf 127008023044291) (lf 9371873843126332932172) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598382910851810972958756) (lf 882793497290637324) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3391773) (lf 108862389338182) (lf 3391773) (lf 3391773))) (node (node (lf 12550758563) (lf 1135033558861054054) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 9371981930616901648462) (lf 130306960629901) (lf 130306960629901)) (node (lf 614443) (lf 7674584203072756809742) (lf 614443) (lf 614443)) (node (lf 3260753) (lf 12617973816) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 972886383780364358) (lf 1204359)) (node (lf 97318390243469) (lf 810742496564248620) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 1117018059967332436) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693613) (lf 12751847438) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835723) (lf 94566926155820) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859493557) (lf 8486340042399976734772) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641372183) (lf 9372081028500401651824) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 972881983049498644) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 1144016568994218042) (lf 5972893719) (lf 5972893719)) (node (lf 103916332548268) (lf 9298086856935755857978) (lf 103916332548268) (lf 103916332548268)) (node (lf 139103322218701) (lf 124807724630084) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 990895282450038810) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436579) (lf 1035945568885194757) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 9298167931624653324364) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 936853185493598220) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408175) (lf 101166076067876) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1351813) (lf 3457387) (lf 114361960742992) (lf 1351813)) (node (lf 2886000655) (lf 9298077842039919706156) (lf 2886000655) (lf 2886000655)) (node (lf 62128917192777) (lf 9150593984532266614870) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 720658413683654676) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 1144008871808172037) (lf 1140973581) (lf 1140973581)) (node (lf 12819308695) (lf 9150512901047276126260) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348821) (lf 124805308383252) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564533) (lf 127553281785876) (lf 7852564533) (lf 7852564533))) (node (node (lf 221195) (lf 1135019265209892940) (lf 221195) (lf 221195)) (node (lf 14161584323) (lf 8412724206189379584058) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 124809066037336) (lf 53332690018385) (lf 53332690018385)) (node (lf 1720444884832141422) (lf 103365905481776) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2751782949) (lf 1035951066443415557) (lf 2751782949) (lf 2751782949)) (node (lf 1679563) (lf 9372081008709192351820) (lf 1679563) (lf 1679563)) (node (lf 62129454227497) (lf 5682263785514463297550) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522875) (lf 891803991993270310) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1106053) (lf 3408249) (lf 972885277960503364) (lf 1106053)) (node (lf 132503030833321) (lf 1135001672419541036) (lf 132503030833321) (lf 132503030833321)) (node (lf 8265082710607389065360) (lf 9372081014206750490710) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1144046262788341966) (lf 990879888884596756) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1543675923) (lf 1116991671687872517) (lf 1543675923) (lf 1543675923)) (node (lf 8120639541) (lf 8855446060660679245876) (lf 8120639541) (lf 8120639541)) (node (lf 136903762043081) (lf 1022435873004388378) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114800375) (lf 972880883672088598) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375563287) (lf 1117005965339246599) (lf 6375563287) (lf 6375563287)) (node (lf 1026932878649892996) (lf 9298239979323086733370) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1013430876934635680) (lf 8117234002149041668108) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211529) (lf 127555966599272) (lf 3211529) (lf 3211529))) (node (node (lf 12416589993) (lf 1135032458745249797) (lf 12416589993) (lf 12416589993)) (node (lf 100344827885064449117683724) (lf 8486511193479468286030) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063144) (lf 8117261024846317568014) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391821) (lf 107763951239216) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1138699) (lf 3383707) (lf 127556637229126) (lf 1138699)) (node (lf 1532083) (lf 8855464070661142249516) (lf 1532083) (lf 1532083)) (node (lf 51133264076821) (lf 9298194966416557129828) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085497268139327664) (lf 8560081965106489327636) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 810731505810817156) (lf 963872583899070522) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559987) (lf 7600977394952135344186) (lf 105016045559987) (lf 105016045559987)) (node (lf 120960373571738) (lf 1022424878559035428) (lf 120960373571738) (lf 120960373571738)) (node (lf 136905775456473) (lf 792721505682587674) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2885984291) (lf 126452763508820) (lf 2885984291) (lf 2885984291)) (node (lf 8486466154191170060422) (lf 1035940071327039564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644037) (lf 10738565132) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522845) (lf 114359947477072) (lf 3522845) (lf 3522845))) (node (node (lf 26941055131685) (lf 1144040758250029158) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 9298276019115222040654) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941707) (lf 8117315068041846112270) (lf 1941707) (lf 1941707)) (node (lf 3424597) (lf 7969876246530466807864) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597579) (lf 3375461) (lf 13960183888) (lf 1597579)) (node (lf 103915460010125) (lf 9297969755648862617644) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074416656582) (lf 1117019159478976596) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175177957) (lf 107761669537806) (lf 16175177957) (lf 16175177957))) (node (node (lf 918828891447050372) (lf 1008900883457245228) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 918833285667848244) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 1022425976460066828) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 7305793440084505690132) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 963882476215304197) (lf 10268893333) (lf 10268893333)) (node (lf 138551150149804) (lf 1026922976333430842) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510338135) (lf 127558584074344) (lf 6510338135) (lf 6510338135)) (node (lf 1711436586065690716) (lf 107762474844186) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 6641602578041397330052) (lf 1080981567239487574) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 9150611993433217990732) (lf 15638012101) (lf 15638012101)) (node (lf 9076843046387410583718) (lf 7969876222341210996748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522863) (lf 7969876235535350530084) (lf 3522863) (lf 3522863)))) (node (node (node (lf 319495) (lf 3375473) (lf 120959030509660) (lf 319495)) (node (lf 1360147563826987022) (lf 8265069181109560524844) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 101553901350691461298454544) (lf 9150611998930776129622) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735143) (lf 846761402273316884) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 918833288956182580) (lf 5435957261) (lf 5435957261)) (node (lf 12819259543) (lf 1008905279020630068) (lf 12819259543) (lf 12819259543)) (node (lf 66526963769429) (lf 1022431474555158548) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114357) (lf 792721505414152214) (lf 16712114357) (lf 16712114357))) (node (node (lf 102264984453258) (lf 113255335444485) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 9298167921729048674362) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 15571116136) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114775790) (lf 11812470832) (lf 17114775790) (lf 17114775790))) (node (node (lf 3825541157) (lf 1117015861816655968) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 1080977167783460942) (lf 13893197963) (lf 13893197963)) (node (lf 136904835916005) (lf 666610816484802574) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440961) (lf 7231952435987167510576) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1646727) (lf 3506553) (lf 120959433146436) (lf 1646727)) (node (lf 1080961228892078224) (lf 8486466138791496826924) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609772716176) (lf 9371972933313251541088) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 6125057704176870785044) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 1135006070465789957) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 9150611980239078457396) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867454570696) (lf 124806919094328) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114783975) (lf 12751912982) (lf 17114783975) (lf 17114783975))) (node (node (lf 1288081172219478030) (lf 1144027563506122757) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 56630687948871) (lf 9372080998813587701818) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 82472767504396) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 12751994974) (lf 3326217) (lf 3326217))) (node (node (lf 368683) (lf 1144039658134208519) (lf 368683) (lf 368683)) (node (lf 114912724082829) (lf 9371954909019137376334) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052578913616040) (lf 103364831592462) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3539277) (lf 114361021104176) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11476770955) (lf 3506559) (lf 990906273539784784) (lf 11476770955)) (node (lf 12550824083) (lf 8855473077860397006892) (lf 12550824083) (lf 12550824083)) (node (lf 102762089264516544363790356) (lf 9372026978707803340900) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958515) (lf 8117396136133673811988) (lf 958515) (lf 958515))) (node (node (lf 98966248267908) (lf 1026922978548154426) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916399583387) (lf 8412634134196832010298) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057749) (lf 15235072038) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905641238713) (lf 936836693758705690) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013838499) (lf 136348368306260) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 1144026463994544204) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 6789194529629104635916) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178789) (lf 14496825432) (lf 3178789) (lf 3178789))) (node (node (lf 11068532859376786292772) (lf 1144046255673950320) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232238784583) (lf 1080981565829988436) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958059) (lf 792711606051405838) (lf 1958059) (lf 1958059)) (node (lf 3359063) (lf 114361557975096) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286731) (lf 3211609) (lf 127555697705016) (lf 286731)) (node (lf 97318390292645) (lf 1135043454599921784) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 1035951066443415636) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 891816089842401294) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 138547391594503) (lf 120960775323736) (lf 11476885643)) (node (lf 11363716797751741530148) (lf 9298239971626505338924) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1761367) (lf 9298240003512342544486) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 936852086518841364) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 1080966174210916410) (lf 118207768879251) (lf 118207768879251)) (node (lf 855787295844221082) (lf 9371864826031473524794) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725718556749) (lf 15235153968) (lf 68725718556749) (lf 68725718556749)) (node (lf 1121531563521802424) (lf 10738679834) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 55528894308389) (lf 138547525812308) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 9150548943038434689100) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 96766418878476) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 15570567272) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3359079) (lf 1540190) (lf 1089541)) (node (lf 8707655931444491223180) (lf 7600977387255553949740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 1144046255204073556) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15906676941) (lf 972855591146553358) (lf 15906676941) (lf 15906676941))) (node (node (lf 647183) (lf 1035922481221517356) (lf 647183) (lf 647183)) (node (lf 9002839869819446395028) (lf 8855355988668131672116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068102) (lf 87970460688398) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121131109) (lf 108861583835156) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393365) (lf 1035940071326973957) (lf 12416393365) (lf 12416393365)) (node (lf 2621496) (lf 1144016568389894202) (lf 2621496) (lf 2621496)) (node (lf 6376054863) (lf 13154345028) (lf 6376054863) (lf 6376054863)) (node (lf 139104597410012) (lf 10335535130) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1368103) (lf 1135024762163740677) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 9298194953222417596492) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498697) (lf 114358605185036) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 127554355527716) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3506545) (lf 7674737355146901635140) (lf 1630343)) (node (lf 7583703085) (lf 9371873825534146887724) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353743) (lf 9298194958719975735382) (lf 132506252353743) (lf 132506252353743)) (node (lf 909391) (lf 828750302298963988) (lf 909391) (lf 909391))) (node (node (lf 14026940559) (lf 1008905281503756340) (lf 14026940559) (lf 14026940559)) (node (lf 855785096216887446) (lf 1144013269855010868) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103971162662587912732344344) (lf 1022425977131155478) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023543) (lf 990879889018814486) (lf 2023543) (lf 2023543))) (node (node (lf 156132396138508) (lf 1008919575289135182) (lf 156132396138508) (lf 156132396138508)) (node (lf 97926090784102505085681668) (lf 9298185936127558189114) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890896033) (lf 720657313635139596) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227907) (lf 12349341752) (lf 3227907) (lf 3227907))) (node (node (lf 11342766245) (lf 1035953265466703877) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 8412679181188222074958) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 675618015739559950) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162439) (lf 103365904941104) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3391869) (lf 114362497499206) (lf 1253521)) (node (lf 3959857203) (lf 8412724198492798189612) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 9150666047623862812768) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856689) (lf 8117306064141126238228) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 918836587491065914) (lf 14161240211) (lf 14161240211)) (node (lf 136901614280857) (lf 9371981916323250487348) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454455960) (lf 124808529707088) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2023639) (lf 936831192174034966) (lf 2023639) (lf 2023639))) (node (node (lf 10805772432) (lf 117656670355540) (lf 10805772432) (lf 10805772432)) (node (lf 127008023060679) (lf 8855365009061525962828) (lf 127008023060679) (lf 127008023060679)) (node (lf 64328208785445) (lf 792721504743063564) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211543) (lf 1044942876427747396) (lf 3211543) (lf 3211543))) (node (node (lf 11611234467) (lf 1117019160351539302) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 8855473096552094679118) (lf 121510062301325) (lf 121510062301325)) (node (lf 909411) (lf 87970460450830) (lf 909411) (lf 909411)) (node (lf 3490127) (lf 127555160834096) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 990899682778251332) (lf 1335429)) (node (lf 95119232770189) (lf 1144052852743716988) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 1144037459110920276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194605) (lf 936853185627815950) (lf 7584194605) (lf 7584194605))) (node (node (lf 5167521805) (lf 918828890909671468) (lf 127558113624156) (lf 5167521805)) (node (lf 103915996995749) (lf 9372080991117006307372) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775720983) (lf 9372081023002843512934) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 12617678868) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 1135009369605242938) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 8486430117691059191866) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305037) (lf 12348842040) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 104466222366746) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414891845003001860) (lf 139647037456468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159881) (lf 8486511192379956658252) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 103363489021964) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 7674638258362913259556) (lf 3457325) (lf 3457325)))) (node (node (node (lf 565253) (lf 3506535) (lf 13154893892) (lf 565253)) (node (lf 3288686631) (lf 8412634126500250615852) (lf 3288686631) (lf 3288686631)) (node (lf 62128917192783) (lf 8412724221582542372950) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 120955809267726) (lf 15906480301) (lf 15906480301))) (node (node (lf 113259362508934) (lf 1116987274514333740) (lf 113259362508934) (lf 113259362508934)) (node (lf 12416606375) (lf 7896134304032744914996) (lf 12416606375) (lf 12416606375)) (node (lf 1108004270018969750) (lf 78071970119694) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8389566549) (lf 990873288190951444) (lf 8389566549) (lf 8389566549))) (node (node (lf 14564139161) (lf 1117004865827602437) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 9150548933142830039098) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 15235334214) (lf 1843297) (lf 1843297)) (node (lf 1139544861982818492) (lf 11007164452) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 15503515811) (lf 1144031962157006934) (lf 15503515811) (lf 15503515811)) (node (lf 12175202411205714526218) (lf 9372026965513663807564) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500754985) (lf 120955675049996) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440955) (lf 12617826342) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598021) (lf 3539315) (lf 936856480941473860) (lf 598021)) (node (lf 925745) (lf 1035922479140995116) (lf 925745) (lf 925745)) (node (lf 132506252353737) (lf 9372026971011221946454) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 891800697082265620) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 1035926877187244037) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287171734) (lf 9298122882434240004148) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123709622509769) (lf 124805308432410) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800679) (lf 101165136543766) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279072873453092876) (lf 1080977169192976462) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8412634141899923931268) (lf 9298194943326812946490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709823844512) (lf 7231790286609372577804) (lf 123709823844512) (lf 123709823844512)) (node (lf 3547567) (lf 118759873577048) (lf 3547567) (lf 3547567))) (node (node (lf 11879653541) (lf 1117018059967332357) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 9298122896727891165262) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803273) (lf 846761401870663694) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342663) (lf 7674728336952530599984) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646745) (lf 3506557) (lf 990900775981645894) (lf 1646745)) (node (lf 12550840499) (lf 9298167914032467279916) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369477) (lf 9372063005305799114848) (lf 48933972369477) (lf 48933972369477)) (node (lf 8892402629997261095088) (lf 846773496901402644) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5704458261) (lf 102263507550266) (lf 5704458261) (lf 5704458261)) (node (lf 1414197357163462682) (lf 9298276004821570879540) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 14765670602) (lf 127558583844968) (lf 14765670602) (lf 14765670602)) (node (lf 13872496543863466164280) (lf 120956346138646) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 123156108083344) (lf 125351037140997) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 963882476215369804) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678058756990325784612) (lf 936836692819181580) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440925) (lf 1044943975939375174) (lf 3440925) (lf 3440925))) (node (node (lf 12550758539) (lf 1144040757645852677) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 9150666037728258162766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133264657432618) (lf 90169483231246) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342673) (lf 972881985465417784) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 990900782289879110) (lf 1597575)) (node (lf 130304007577765) (lf 8264952087519248678956) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967751) (lf 1135032458745249876) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501005) (lf 7305793436785970806798) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552868493) (lf 963864884028997637) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973625493) (lf 9150422829054728552500) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 9372081032898448162936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 990896381559013396) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 927853682350473292) (lf 3825410069) (lf 3825410069)) (node (lf 1135011022429913260) (lf 9371873833230728282170) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 138553499295948) (lf 124808529936464) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347548) (lf 103364428546074) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413531813) (lf 1035945570965700694) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 9371954907919625748556) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 990896381022142476) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440943) (lf 103365099634724) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1613957) (lf 3506539) (lf 13960200272) (lf 1613957)) (node (lf 1360113478563840014) (lf 9371864818334892130348) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 62128917192721) (lf 9298167937122211463254) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523751535) (lf 7305586274501646270484) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 1144008872278605868) (lf 3288473615) (lf 3288473615)) (node (lf 16577454265) (lf 9298086853637220974644) (lf 16577454265) (lf 16577454265)) (node (lf 66526426882133) (lf 103364025933844) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852433461) (lf 846761402407534614) (lf 7852433461) (lf 7852433461))) (node (node (lf 483355) (lf 1135019265344110668) (lf 483355) (lf 483355)) (node (lf 13624729795) (lf 8486511182484352008250) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800657) (lf 14496325720) (lf 53332555800657) (lf 53332555800657)) (node (lf 1720444884832141406) (lf 104465417109552) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 3288670247) (lf 1035951068523839584) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 963883575726997582) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 720657313769357326) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 936839988267057190) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187975) (lf 3424633) (lf 8560262135479863541828) (lf 1187975)) (node (lf 132503030833297) (lf 1144008871808499756) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855378520966094717072) (lf 8855464099248444571744) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 87970863104020) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1116991672560844852) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 9150593965840568942644) (lf 8120639529) (lf 8120639529)) (node (lf 136903762043033) (lf 124804905287706) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 103364160110614) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375563279) (lf 1135020364117164037) (lf 6375563279) (lf 6375563279)) (node (lf 1630279) (lf 9372026955618059157562) (lf 1630279) (lf 1630279)) (node (lf 827491) (lf 666609716973174796) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 1540256) (lf 3227913) (lf 3227913))) (node (node (lf 15637815465) (lf 1135032459349426276) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939107644646129676) (lf 8855446074954330406990) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855486620552901755048) (lf 84671925010446) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440973) (lf 891809489551409200) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1006739467) (lf 3408255) (lf 972891875030270032) (lf 1006739467)) (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 48933972254741) (lf 9371981942711529554020) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 96766955749396) (lf 974965) (lf 974965))) (node (node (lf 83572884127876) (lf 1008908580038639674) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559979) (lf 918836584202731578) (lf 105016045559979) (lf 105016045559979)) (node (lf 14094516378) (lf 936838889090973732) (lf 14094516378) (lf 14094516378)) (node (lf 136905775456441) (lf 103364831690778) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422855203) (lf 131948912214021) (lf 3422855203) (lf 3422855203)) (node (lf 8486466157489772093574) (lf 1080976068271833164) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 134705812644005) (lf 7674584201973245181964) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359007) (lf 13959954512) (lf 3359007) (lf 3359007))) (node (node (lf 24741897609229) (lf 1135039055815114757) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 9372062995410194464846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941675) (lf 747675609777618958) (lf 1941675) (lf 1941675)) (node (lf 3473749) (lf 8117450199120411656248) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 990910677894529112) (lf 1335443)) (node (lf 130304812884133) (lf 8264979109117012951084) (lf 130304812884133) (lf 130304812884133)) (node (lf 936862535504150670) (lf 1135033558256894036) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16980517101) (lf 8117459183229922230286) (lf 16980517101) (lf 16980517101))) (node (node (lf 918828891648401540) (lf 1026915279751708677) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322458773) (lf 7896125296833490157620) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1022431474018287628) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 8117450179329202356244) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 963882479369502796) (lf 10805780631) (lf 10805780631)) (node (lf 17114325179) (lf 1035930175722389562) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701903) (lf 1859772) (lf 69825498701903) (lf 69825498701903)) (node (lf 14020088513050675347548) (lf 114359544709146) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412490009117514285188) (lf 1080981567373705302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 9298185946023162839116) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 8117450174931155845132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 107763145932836) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3408241) (lf 1044956072580546652) (lf 581639)) (node (lf 1360147563826954254) (lf 8412643133699505373228) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 101553901350691461164236816) (lf 9298185951520720978006) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927759) (lf 693635712783958036) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 927840488210939956) (lf 5436219409) (lf 5436219409)) (node (lf 12013854871) (lf 1026919677798547508) (lf 12013854871) (lf 12013854871)) (node (lf 66526426865737) (lf 1022435872601735188) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980549861) (lf 828750302433181718) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111373) (lf 113258623828046) (lf 1812111373) (lf 1812111373)) (node (lf 55531042021443) (lf 9371954898024021098554) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457315920) (lf 720654015100207116) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204243271870) (lf 103366442352696) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 7046766629) (lf 1117015861950873696) (lf 7046766629) (lf 7046766629)) (node (lf 1663171) (lf 1117005965339295822) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 81373390077966) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473729) (lf 8117396151526836600880) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1187973) (lf 3539321) (lf 1044942872669569092) (lf 1187973)) (node (lf 131953275011216) (lf 8855401020266358947884) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728595) (lf 8855473106447699329120) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 6493992585651732906004) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 1135006071070359604) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 9371972909123995729972) (lf 16711622837) (lf 16711622837)) (node (lf 1008925627905540248) (lf 15235252384) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783959) (lf 107762206408726) (lf 17114783959) (lf 17114783959))) (node (node (lf 157236471218198) (lf 1144027563976278094) (lf 157236471218198) (lf 157236471218198)) (node (lf 98530627489893313900199942) (lf 927853679062138956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 720660612170072076) (lf 1859779) (lf 1859779)) (node (lf 3195149) (lf 1556640) (lf 3195149) (lf 3195149))) (node (node (lf 3959791659) (lf 1144039658738401380) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 8855464089352839921742) (lf 121509793849485) (lf 121509793849485)) (node (lf 909421) (lf 104464343220238) (lf 909421) (lf 909421)) (node (lf 3359055) (lf 118759067680816) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624254603) (lf 3539327) (lf 120960238452816) (lf 13624254603)) (node (lf 1482805) (lf 9150620983040286703660) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 9298276031209849946212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974947) (lf 101165002326036) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 1035930175722176517) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 8486421110491804434490) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 124807187660848) (lf 6510321749) (lf 6510321749)) (node (lf 136905641107641) (lf 972865490777735194) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11476983971) (lf 136347495596039) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 8265105227498765598796) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 846773496364531724) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195173) (lf 120957017243740) (lf 3195173) (lf 3195173))) (node (node (lf 90673421184014633310388236) (lf 1144046255808168048) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 1117010363385823316) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859787) (lf 8560081961807954444302) (lf 1859787) (lf 1859787)) (node (lf 3424599) (lf 8117540271112959230008) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p37296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d23a6c74d102d138618f8af089bb137403784e0a3531b9c258425fa27e1e4a12dc25f00d2096a8a2d1a9228a2bc4849c31f212546a68d48acd228a2bc43298527156946a68a28af1234f1b7c257c31f0e8112a625786970951468e3268604a28b45148ce519f877a0ee401251458a522b348a288db0a462b5c1dd813b08ca2b0c27784f90a22143c5778aa90d5e185c8cf91a315c61c5e3888717234b458c8d051a386de109c20e80c70151468638886cf0c7a1cd28cfc7110ca219345718ae90d9e45b48b187168b1f15642c7519d8a5614a455a90b71599466e2ae865106de1b8c2cf51998d5e2b0a390c6af0e41465e0e681c70afd46562ae8561036120c63a888310bdd464e38f85ef10ca21d44185191878246328c7c089027246361df8024a3170edc1d98024a3130c44316822488b3219c22c917ca30f094c32e51858b4616328c1c82b10f146062af8561004945fe870917d8e221ce28bdc6d10a4a1cca3ecc8450fb145e632e917790ce21a441f51758e22438439a51738f720ca28b8d0a5107945be31780f4a2db18dc8b5c7110e6945a638e91678a162b0a8b2c55b0c5203d28b1d13f10e51e763a888650e311d3e3a7879c90572164415516183c608e28afc1dd048e08e2419c8330bdd45761ae858e900320b44228800a2b7032c13051598e7644e411c5157908a20d28aac5e50bda197c118840ca2a7209c3a8886522a3182c8a7c70f0e3145362308496a297119427747338e221cca8a4c87310ea1f4a8a3c12f05d145162958ab4a2871194258514183c6093c11c513f90ea219289ec8450f3144ee38881e304821cec89cc799108a21ea3acc83b0eb144de13c86a101c60b2a89ac33106e544ce022859303610aae01a81c702f20682150c2a10d260aaa898c0cf02e1026601882190131037623284f081b7037406d86a0a25f09bc182512d8dce0432895c26d059544a601986bd01f9449e1c9841708ad3dae1c0838b1ed54496019812700e5165e2ae85970c093dbe0bc819e9ecf011c19b83b106e13d867b08f6f06fa3d9a7b0c38307123d82891c39107260fba07ac1e90c09001e06c80f48003001c00081bd031544861da8604a23f04ac0b3511d808e0e5c039511b9f0e19647bb5119843a444288bd111013644563178224a22703240b35111806202623bfc8630efd443e095816e8f8f21843e347ad8f5a21a43bc510d814e0582885c1e904560894184807b0196026a884c1890e95441e31286bf0e5144161d080728bc3178438f88650ea21eac42582ed0bd61a2a2f0c5e10bca1a2c1769103909a21643d7510181ae03ea85dc71121ca431439d474b8a120d1435980910aae15c4410874b0faf1e343eb90bb21ff17b41eb50fd80ce137a41bc7db0bde1d3441b50fb88ca42dc27b90f9877e0dca87bc8750f5511663a4887688a7114c035845882db05b427b50f5885614f285dc61b217543ce388864503c61ce486282f0a193155c35a8615219143c613782a8a1df12d429c50ed8ab615f2875c6e70d4143a61da84f4a1cf1a4427a50e58e2204dc871c1df05e1438643f832921bf1d3c3e050cb87361c0a85cc2750d414276852880e94fb42746428c892172432c64386b90e52278c315862d174629f47ab80911b22032404f50dd88ca436e1dd84eea1b30eec27b50cb8a461c4486c88650ea221cc86550d98e22141438d86af1835435e35886190e31434e13a8304a173322438890b91696434c3a887b910ca435c64385050e361c74358861915c20c3453e50d7862229f486ac2450651434e4398c8921a3148c867c7112197191439c50b9a172432c64350cd8e22433285ec711217a1d4443290c30f5a1d2443b90cd8e6e1ce433b85df0e31430e177867d2185432e2918711026e141485e875110ca1c6c33b867d0e6e0bbc862c877218321a43d650bd8e221eac43982ef0d061cda85cc711218a1eac3d687510e92203c3bc8877217142ee0488202a173148c38887370e721b1c368864318862f9c09b815f01fe11941dd84ab09de12cc27c853aa163099c176509da13a1aa460d509da17a2d2c85890c1190e322436485230e221cdc43987510ed642ec570826f0d8242e42fb862b0c5a0c245d1909d14f942e64398751101e42c48608c871912148c39784f9217143260c48570a177322429186c90e221cdc439875110a60b5485d86f0a16343046438c890d9242c285ed0c1190e322436485230e221cdc43b87490f5a42f4862c1372189431e16a8326a18b0bc417781df04ce29f41898ae0a17b322429186c90e221cdc43b87490f5a430464390c502660bc417781df04ce29f4570862d0d821cbc27c90bca18b04dc78c50c18a0a4302861c2f10bca1c62860cc890d92148c38890c110ca1d444398736a1831a9464487110e3542fe1ce85daa17b21cc3a8880f217142ee25e8c1aa173306c25e853aa16f0eec85ac46509ed42ce388864503ba1cd42f78877106721a441950b18e220c441878a7d15c20b5485450af8d4a185c38c50ad8d560b5437850ab86620e4435d8350a153091432283250e6a429e3dc90a590ea21ca851c74d10f942860488d68a13f13d434f8308a13b04cc281909b8122053284cc4fb08f5425e27a816d88d611b4012416b82d6019c0b65095866e0de2849c6e10e851756033806d04c5174e2e980710ba9) (ReplayFast.packedGroup 6 0x155c92b88b30c2a09140ee8569047a207492cc8750f25495e0198031006a089c0ed81e9121e1c4c176826504ce237c92ac2df054d49462ab805f0016015401b9250a4a71ce433485a1006e490c4eb855700be00c40058055006a1af446f81891166089c0ed81e9121e1c4c13382ed24a31eac43a881d0ad2184c49a8443015a387239cc739006a33e439c80372486275c69285631a791ce672e8738a0ab1934223866a9cbb018402f816686470a0c1914e59806a00dc7cf47e380be018c12c4739a0aa1ce44f687e30d7a237c4c180372486275c0198055002200d403280f11cb2398c72e834506e624d432684430cd5396601980371c9a158c72c473f8c961cfa927c031006a19b4926c5fd044d415639c8055001e018c0d847398fc6260c34680372486275c03080650c92166433587390886111c1b791b5126a27044d484df141e0d1428d84b520a91ce63f1868d249619243358599130600dc92189d700be002c02a801100ca25640568371249a11548da8739141d493601b844d09a224d438583450566029c706524b8c92166a3f1c7e3141e1b5432587050cda1cfc121924985a60c7c16f890f11be491e38981e304ce0c8c1769245a1ee1ee2877c4fb21dd39a60ee82388fc700dc92189d70fc62564326866b088e110c734893513060d1401b90609cd3270428d89a910e7145c86e47e38fc6147c29289c113521ffe36c84d10e051f8e43989c10c861c443f1864913da1b3c39d887910b21ffc36d870309a239a492347e390e62704321866b0852113449a83a7248a10243f188590ffe491c36d8702a48f12cc26889a913061b448a6524586ae491c381859909a24912923c6d70db249164f68e6986ba26a2439c52f07f61c4436d870505a646dc43988750f7239a433a8243064939a602f80650e72115272ec033006a39a473285891cb9490e2ad92428e732704221895908520ed439c52438d7617142be47398a3e190c3888031006e0fdc39c84f923cf21cc43a91e6a4832114411523f8c7a162a3abc8510eae014a91ec43d2437486c029523b904221644355239824201ca91bc8050ecb21843b2523589b601ca919c2e300e51d8e4318762899b0e1c266523186ea109a917c4db245b1144039522b80860114168484d90b22006426868a8f4321a43d047e98da6125c400858a8ebf1fa4431875ea4530c841645227825a033c0395225808601141665223873e1c0a910c0d100e5487e3f8847e936326c44d98072a43b13343acc0530eb2202290dc75710a21faa3c0c8510f0148664ed89df00e5485e0638072a42b0b3407f815ea427429c1925211825e01ca907c21906354836232833906e1482e16882c901be048408652098376062a903c69709dd48168f184f50c0a11b423581eb03ce0092901c5050a7947fe068816f00de116a8fac6dd0c9e1cfa0f2c1df03ca062a574c8590ffd1cd639a84e1152d1cd68fa8ac30e6a2bbc5748acd0e4a144456b84dd096a408a8fac73515de189456e862b155217d4561834511ae13bc23583530a124172574c73515de18ac554861f15d2189456e85f511ae11942778ac30e4a14441a28ad708624074809839906a947c640c87e6a33b04bc0ea80d300e5286e3e187b48e6b467450d862f155247fc578850d23e2219443a88730e6a480c34191f4a407188c8b68ae88e6b467450d862315d247fc578862f155214348f8886510ea21cc31b871308ca2b343688734905b2114416519da33a21d4432916723e1455e2f791570f6146760ef87130f5621cc8ff8af105e20bb40998683233a1cda900c4dd096a42228ffc5f1239947f6122823ca3f70dbc2cc51f990e61eac8fbc7110e6a1a0c17651f58e2617d427784f709f204cc8f882ef23e743dc43251f18e26181c38e51ef80e2098a8f6d1810c0947ae0b58cf0a3d321a440851b9a372219a8f3c80f0a791f7e43a87dea2bb15648ae51e58d9e18f439951e38bfe1a6c27a51e186ba162a8efc16b1f0147760b58f56a3b7168c32e51d98c3e1cb28ebc1d505d14756048834507ad474e1d883eea3a310a42d0866aa13f425c184909f04f609f48c851cf8eb2014a84bc60303da07bc84b47a9901a1ea28e6c6e10e7947262ca85d88ea31d443c451c58c4219aa8e0c6370e6520d641a85eea36b192c39e51a38c460eec8d151698a221cac8a2c69109dd13868a2904309c2451417c902689c346d48a291c115de1c3c8b481ef078213cc27b84f90a1e1a7c2328ac315520c2c56686af0c2e1c7c432875110e613828b4d1c115de47241da8aa90c2e47143a888650e1e45a28e2d1c907762ad42fd91c115de1c3c8a28873238a2b348e591b715e1472e36f873ca38b21cc46b88db231a471418591c115de4514270d1c709c1472646d91c115de1c3c8da914509e613dc27c850f0d2e11942358ac315522b3435786170e3e21943a88873238e2bc439e86530c9e2ad4571837906ba41ca8e3c70f0da21cda8e2c60303da05b28c6c69f04f609f48c684f6a38711ac01247498e92219a8e0d1b5228a235c28884f309e217d41e083b50d222aa43978ac30622286c04e8509012236b28dfc42d0cbd46f60f7813b061146ee035806f02d146e63a488110a7946de3218738a36b45148d9c16b1f0946c60538de6a35f1c3c30c82450e3a46b619491ab90ce21a43dd48178c9a)) (q (ReplayFast.packedGroup 6 0x14ac2948bcea5131aec2e28702a50f0ed427b83010c094a1630a818903f947ee36c864d0aba16fc8fd470d8e1a4a0e02384a8a503158430081a1044d49ce1d3842b0819112e12b844a9f6338541198fb0a1970b8c939457d8d76432c2be5277821249da918c01d077a48c2386c6d9095212ac19c83728e171c2c346870ca4ff04b40b8527d872a0e6c19d523589b248d293dc12302421c1a93cc64d0762108a93bc4d7095149d636d922b05a20b24905810924e70b8403950358db6174417087049d4b35ac72581451eb536f67548dbd07fe3a92818ce13206a0ffc8184dcb9b9634fc09f8db6a4e33c0476381531bc949be32684430ce1112e326844b0ce149b6852881ca4d71844934c6ad23d3078c9334867a3d2219a933c6451cd31c3c73447ab91ce141c47747518ea21eaa932c691093a1c1a143c557103a1e7c2b582870b420b4c38252618d5a18448a747b58aba1ed292bc6d50e7d1e3e422878e9f9b3e6474782831fd939760188037089a0fe23cec16f19e11c6609f8cce815b02b472e8cf0815b02b401b92430f3a495c38c87930e1e232c45d86110d5a19147e64799806600d435e90f08e33495c38780372486017c03186db0f26232c30886ad0c8a498446885bf0c92166c92685990cd6069c121825901ea104c45f871910da21143cc9263814e08fa930d2570f2600dc92188cb24bf1ab492ec6110e71496e77a8e45027e359a92bc79311c6495636d91b4a3f319342238424a14f429c193471b8e1e1c6a858c1e321613f3e72d813f1ae91ed62df86d724951e7672e86db015a1ac438780372486017c031879d1f9e276c3da88fd23f20964450924d0c321ce44e447b58c8a00dc92181e304ce0bb43d887b5108a1f0c3cc887f234227242df924b24a349340d38243047147e6018803503d208ac7af803300620be489fce5b1aea04fc7834fcf8e1e00cc01a913f11fa078c13382ed0f5621d43dc8e5b064e0a0c797479d8db602b413f805f00c618443ce8259249a47e418b8fcf0c22155c01a925103123e62928c00f001607c438788b71116229c32581e304ce190430282ed074a455a8fcc611227e47e47e7d25103123f3a929c64d088e19c2928c6b10e72229a926c5bf2493192433651f980be018c12c8035116e09140c48f92a27f0c7c39f479d8f3a3f3e01a8f2e8f3b1e747af4fcd83c639a638c8dfba27e47e23f2c8450fc91e7605686110d621c3c6fd85bf1cd23f343ce89009f9b1ac43878031006a07a41138243235a1c62734c0ad0c221ac413f87391cd20c640198e49001a002c09e80311f6735a409f8ef69cd3017c018800b00aa00d40f4831f045602a417c8e6900663bee71d8db702ae395a734c0f1131539660198031006e39346b6813f1df537ee0568e590ac6493c121861100661ac43878dfb1d691e760f1826705da1e743d54e59a49e090c3088033006e1ac43878ea11bf71c641418dd990e2338e86f83248e731c3c8d28718815b02b439c85a1006e490c4eb879311be338c45985678312159a671c601006200d411386691cba17e42ff805f00160154054842312b2029c6524ca784ce0a1a411c545226102b672e80ac8f4b0a1c41188450f49159e35a85570c2a09140ee856b03fa208442c878c815b02b465385671cb1329e02f800b00aa00d40548dd89003237c3c9c6bd0f250c8e1228e68815b0c8c2b380ac8f8317f43384567806e490c4eb803113060d1449a85671bf60fca2b3c3b11bc10c8e0568801006e490c4eb8031006a1e4c46f81891166338c191924d0ce10c8e01b924313ae02b440085670e7216fc4f6864100c6015400781b10aae090c7d98fcd1ebe1b6c320879311be3ecc350845f00be00cc0058055249202a45078db7194e1b3c19182810f821a2c3e1884e9f9b1b6c92987069f67099413a890f1e871c4c0f182ed047a44f43d84ce3806e490c4eb80ad10021e4c46f818911661ce401880350cd2089c11681e90f260c62400c0372486275c35e898311be0d140c48935116600dc0188801076a0fca400c739006200d43348227045a07a418c40ad80c6015439c85bf001e06c44f680372486275c0088065015a3d0c92888010ce23ecc326823312b20dcc7e783ff1f99200602f8063048609643c988010d6a237a400c5a10aae00cc01b86db0f26237c92a8e4d19c63d64924832305020ab450787bd0d421b3c42c845f100149563c986db0e0e155c0188035006e494c1328275121e1c4c0f182ed0f5621d440e85690c2624d41f98603063208aa929c061001a015435082cd093a0432881d1030d1549467a180372486275c3c988df0d6a00dc92189d7031249444594f439e861ce2928c7390b4200dc92189d70aae00c401a8669044e076c0f4890f0e26099c17687ab10ea20742b48613126a37ee2218de1814e2562056c0ad13051e4e01980351bc102b639c85bf0b4200dc92189d70d6649447a180ad0db61e4a056c05f0062002c02a8035006e19c42fe864d044e02b445982451bf51e4e01980350f26237c6f0c26d24a91e4e02f824313da190402a8031001600dc3c9893507e637841d880ac8f271acc2ab86130ad220744118875108a1e4c3fb823d03c6243c13a80f10a121a8422f84829e871af437e88df006600dc72682831e85494639c85bf13da19042d080372486275c334925324a2) (q (ReplayFast.packedGroup 6 0x186451950fb8c8e43ea9abc5a10b354d561219350a6a71ac438d5351814e191c11e534f8d4a1abc611534d8eb62192939c0a70c8e49ca9a5c6a525414d263018228a68f01b40b451ed827604e418091eca68b01ac1a75343825a139c035816ea6830914192506f892241ba99fc74d10b94cf6033845ca67704dc177533984de0a9210fc21f0c0943d629190f4a66f066c99ac6290b094cce3138350a6630c3c397532f88c211ea996c6d1096a4cae39b909d0a754ca60f48304a64f09bc35053258d5e12d438d932390ce14ea990d21b08754c7e30886ad0e3d4c7604180b0a25f07a4897531b825601ca915c3b524554c66220850f0aa14c5e3b9814ca62b0dbc20e53138ca21a44346836f0b321bec25353038d5e1b4425a93030a754c4619a834ca61f1b74986c64f0e794c2e30c914ea613431439b5307897214ea982c7c30fd54c0e408880f0e92429438f93018bbe1cca97fd2410ad14bf60b58f5ea5f70d1430986b308c211ec3fb87f124821fb42b4849725f316841ab85989ff703c40a54ecf9ff6124476752f78b424bd625986eca5e7458c8a752f182fa0672977c0f109061c7c976c7f910dd4bae1988370a5d3453c8f982eea5cf04dc94a52e58a2a4ac2971c59f0b3207342ee436580de119485b8365099e129c254912d81be44b2970c4771d654b7e35792a0a5bb189435f8726a5b710ac96cc34520a54b5e42586ed25ab1ff4429506d874641b22bec5cb0af94b4e313834b21d94ace31292b2a5a3020405452cf8e922152966c0a71c41464e1d39192a59704bc27352c983b2175a963c6a70b4a1bba962c19b0bad4b0e04080b0a5833e1c7be86eb1e8d4afe2d2915f8c26457a95ec19b054540168029090a577186438f52b9868a417284cc345096a11843599098a56f1af415252b5820a1d943a352b38d7e43b2958c62b0e4d4abe3758496a55b020405552ab8bea1c9a954c44107621072953c6d50e794a962b4847b25471fe441252a18a024a7e30b871ea53b18ac2898726a52b078c94a52978776144427752958e3e4a068f982f0a4cb031c057523f8c561ca2918c653239548be0688168a457143c27751938e1e078c8c9520b8d721c12904c1d70bad478635484bd0dd9457e1a28568a2b312e437651558daa44ee329873c9c0f0d740538e06a22f031405750fb83ba203220fc5fb083d401680286eb2111040e19883748203040408187450e8d438e25b86ec850f1ad414350c3807e4a5a858c64722a942a638891588bc31c3c2f0487580824a52434c55b2501218e00992308fd315643f44861889e48ba42cd22b2415215e018911690a31c3c861484f8e2242a22bec55b0af9212e36991e0908b191489d4843808e43ea3a5c61b0e951f9e2ac87e690771a5c93248398e2642c241ac559247d079601681e4904f1c4c8714821805a482240fc63b22bd0bc638982f08ad3155c2b4458b8ab2162a0c6c02d0319063e016818e831700b40c54349805e0d221a3c02f068d024e0148092820b00ec08240f3805603ca0d5c03d03550d8601f836086bf00fc1af4363807e0d8a39bc7110e6d16362ac858c8f1721a43c5476d90d21db23eac8690fa91fce43487f2903321a440f475b90ea1d6a3fec875104d1fb643a87fc8eef21d43bb47cd90761fb23e5c83b0f99002642880088f0f21443c347c390a21f2a3d3c7c30f4d1e463e187908eeb1f0c3ba48039032200a3fcc8190ff11f6e40c87da8ef720643bd477390321dca406c84510691fd642288428fdf216442b47a390b21e8a3e8c8590fe91f3e42c88208f6f1edc3f747c58f6e1f3a3c1c80d0f050ebe43183ae8f0b218c3e2474590c21d123aec8610f091a2e427868a8eb7212c34545ef907217ba1d7c7d1075d014e3ae80528eab1d6c02947538eaa014a3a3c75300a500263a38008a5370d1430986b307ae023411581830ae1461631a8559230946de38891b685db1c4c17642ef8e260bba179c71305e51c7e387871e8e3b1c3c38e50af8e1e42ba2b5c5570ad515be2ab856e8adb155c2b645718aae15c2884c61b221143e602390f8a51b0104946444b8c46112a93ec55f24f9492e2ae924aa4f3110c93c526f8c4249ba72ec6211cb94836023920ca25b010c8965133839244ca04cc0cb0131465e2ad9196a26b011c89a518983d246228bdc64322f53dbe0e38f6e800f00cc003511980f644620d8c04503610dd6023837486f3011c1bc4373808e0dca1b8c04706e10dde0238376a12b011c84a419f806a067a04ec0310139026e018809a830315840c0433b8abe0cea07dc03301f503de01980f681630104058459f8aba167a880c03322010436021810c815f010405740a9808202a2055c0410155027e018809e81f300cc07c40fd806603f22bfc55b0afd160e2ad85828b3b15742ce459b8aba166a2ccc55d0b31067601a819c834b00d40d241a1806a06820d1c03503450d3e01b834e869b00dc1a64353806e0d4a1a8c03706a10d5601b8354a1af1c3c86b45818ab616022c2c55b0b09490e30e9242a32b01148ca50ab806e42aa94cc4910dd91d163a28008a52f02fc1bf923ca52b02a404180850c094a4e7f38fdf0dd63f02948c24f048a2a1a19cc3750abe0ce435050a388ce11a401247e78c7a163239dc7110c86103439d90a30fcd4a3e34786950e054a3604280aaa517) (ReplayFast.packedGroup 6 0x52760d882c8a9370eec20e54998b4618d48c35497a8ce1bb2a4ac6ed25aa162aa49c0d304b152468b585e905d911c63d187ef109a0a2423886f0a91f1fbc4204ca785aa329a8c3c60f230d523630f947ca9171b848da54898c96472aa43c5110e555216375847aa9074c441a68331094d52060e981a4a8ff0e741aa547d8a221c9aa3dd245064951e63709432a8ef0c4c883547583be0bb2a2cc6370d9216c4a2c916aa3a711048e9545fa8be21eaa39c25322e951c613790f10546049c07b546f8c161c72a36c819107d5016a028878a8d716c42b594670ddd51a62d88568a8cf206442a52ffa5fe216a9cbd241272d48be096922ea8cb42948b554638a0a1c72a30c5a30ad1517e3fa865ca2571b6c16f912aa8bb4274399545b8252137a9adc62926b551668b8865a8e4313f4390545794fa317aa2ad4510246043424e82bd27e9514e2e880ad00e5514607080e327eb1bec37a86a0820f007c00c810727e9513e07180e10d41512e03c80c101514d86061816681e7035407943f98bae4d842ee43f187f217d41f8544387da0f7c302543f8c5215fa9d9c029017a1d1a8ffc3a108ba3cce33286610c091e1e2a18670886f1b0c2c2442588ee0cbc1a3441f883e1092049d1ff1f0a093c8ff865701260f0c21887871eee14bc21b8f3c8f0f01ac03882611e7910de069845c8357019c2724093a3fe06ac32b843701251e061f3845c886f14bc79e80cb086e3ddc29a8f7d04c21d86038806d09bd10de67880cb04b60984a1f820b00e2194c167845c812747fc0d5930f0cae14bc04980b3086e3cf46ba8f77016a37a4130943f00e201b40eb81c903aa455420c84e51f0e3ccc7a38f7128963df2049d1ff0356195ca2180931bd2055c0ac8f071d96037c086818d80da4eca049d1ff1aea031432b82610392073c0eb81b304b607cc8ff8f871e5e3ccc0c68761012601d4054418d8f021e1c0b9818ca89b09840ea81d70e15512e24586eb0b123112a24c39706ed511e2f885fb07e94d1e370913aa3ff14bc0b547c3a1ee1ee4193475d8cb242420d5c24f03550d8e23284a68693168c1a441aba462195c29781ab287e47fa0d5c6570a5e510c0d5843706c506aea21875d0cae14bc0d5843106c51d7632b852f086b10bc1b1d3471eed06aea2186df0e82195c29793471f0a3ddc2978657268e096c0f98487086a14d47be81ab04c2019c06580c51aea37a4014803900ee024c3b087c302b23b2c24f8f71056a0b041b18f471e6606a4a238756835701b40d981d503ae073c0e48f471f0e3cbc799802d02e600f4a2387530e8e1dfc3ae818d831a168c0d55447822e044c72d8ecb288b035c07b5347819e4d1c13054438a5e51060b58f3ca2f3182c8bc51ff8a5e47fc79e543f81a6116c0388260a87b182ca1dc6b1229d50e6136940aa86f1b843a0432d865a19741f4c7f50f7d0f7631686c10e5d0b3e1ee83e90c090b1e1678699058d50d607286a0a86709b435054318af21772a17c48709bd50b606c80f685770aec15886a0a85715e41a8542986e616ec22d542780f6026aa12c1ab0eba1df2a11c2790049508603c80c1015547de85290f723ed507e3dd87b9218242948fb541d8d3a1a54166541b8e26506440687b110f647daa0cc67f0d0e505e8b59415a18a0bb2a09c07d2823033404d540f839e06828bcd1790e3d50360e8819ea8171b6c16454098d5e13f438d540788ca12aaa02c7ef0ddd500e2ef916aa207440c41c53c5a78a0c92a00d23b0ad14ffe34182eca7fb0adc159924aa7f7049c14982e8a7f31b942cf53f78c321abc8a753f5a14612aa977c6b125dd4fce36791a1230620d29f8c69f09554fbe3528716a7db078c11e53eb80f202a2081c39102054fa63f78878a7cf05cc0c553e5842a067a969d0ed25a6040a9f1c0c504b11eb60f1910d0f5a0bc29f0c1510eea1fea9efc27521d54f7609480fca7b7309c5d793d995da31f48848a88a7af458c38e53d5814e34fa9e9d1630e354f46230847ea79f032404f53cd818602ba9e5c651035e167a9e4c6510c094f1e0a98ddea78b1e2c3dd53c381e20a229e0c42b17094efe0788acaa77b0b4c19353bb8d4a1c6a9cdc275063e4e6c84953b9896a14ea9dbc61326f94ed613382eea767019c13052378996035491b8104a76303c424144c9a46e13229d7c6c90e6d3fee6138ffb15d94eb69d68bfd097a312a9d6c4b9096a308a9d5c62d06221ca29c3c6db270d4ea60d3823ea74f02f421f875f8ebe024a9d2c6170e394e8e06f810ca74307749a852b785be4ada9cfc87d10de45f439b85df0cee1c7a9cec65321254e6e2fe830aa70f1af49c353998d924db2854c64521514e5e0c1856aa6f309bc9bc53958ca21b8c1b78598a727062435a856aa7231a0c39952b784da4ada9c7c6af0e354e363608728a7171ae4383538984ee06c29c3c2df0e0d4e162f2871ea7071b0c350538186ba10429acc61726b14dfe308861914e94df61a28570a6f7066c15453798336442a9bbcaa708562aca9bac2fb0d414dbe9b78f5ea6e73d7c783937185f23d5a9b7c2f91e0d1d3e8cf86048bdf029c1d382410e9e17ba95ec6c325794db638f91630e6d4dae37186a0a6d311041d893158ca24c529b3c6b125754d9636a8740a6c701e401253618dae167a9afc6b10d5e2b029aec6b10e3d4d6e0cd857ea6b3)))) (q (q (ReplayFast.packedGroup 6 0x4b92adec6910d2e1c1aaddc55f0aba1a6c34a84a72b730e4c1b955b7824a059a0d5c06b035556d631d823c8933125c0aa84989187189446155b390fe45f2ad8c527014e371c71384911c4156be08f810d08da13baad6c19303014cce99983f4ab5321b49208570a8c356a40b0509d8c12518229fd09d0a7d56ae06192acab531dec43e55a7803a0084235813d09e9569634982caab470324ad0c07b22214b5e36984b725ad41de286850b16e141ae713907707fe41aaacfc6490b315676852917aab3706247c5559986ba16943f45597a39e20242654f67883e040cabd8f670ca2108aa1ac0e728695656313857eaaef0cbcabb42cf859e026aac9c39308320dc20b4c52f02d1548e0669522ab2315140b4558f8cca1772ac6c419015508b62a2812d09cd088e11185f70459562e010942aab1304b421d5567825e559aac3c39d06a156161cb8374ab070fac04d5581825e1c041d184e2aaff032404d557d819244429c1c26d270555ee1988391069955e61cd84deaaef0dfc1af557583b201caab9c5f5084d55c62e2861d0cd955bea27810caadb0af416186a0aad70e541b840c180f2030404d556981ae0432156c2b7055a1a82ab3c1d905d1559606c95388027002c0098072a25344a407b556381b603daab0c37f07fa10e2aafc06700d6139aaaec39f01a21152aadc333069d556607c9129a252036aaabc1d90bb155562249234aaa719442cd555188821372aa7c07d00fe1812aa6c579069d50ae1ce942aa9f3188ca7c47c982464e8a3afc0c1222110ee01880c900e501de1c280b9079601dc3af843a882b105420d8604868f0df4197835f068e1e143e4554b8ca61d0aaa4c6a5229d551e0ef91f687bb0c4c1ee5545866a0d4aaa1c61d20a90816033806f08b6188422a41fb83f617941025431873a50c2aa0c577055554fe0b9803d0ea61dfc122818aaa7b01b40388351004203e2a9dc023003e0d4403780f8aa7304a407b50fd80d643f20c7c1b502e6063a3e5c1d903a215fa001c7cb239e000c1af510581a64412a9bc1b1003602aa14dc29b29d554d636086bf034154ce112822b0196026aa98c2df29d50a5e07d80f7052e04a4384552f81024602a96c2df1c0530462d58c10aa5700d4018822aa81f156c2b0940eaa5304a4273552781ee0a92a22c11d288954960928170aa470f9c04d552186120c82a8ec55b0abe547267ac02f005a33d2a8fc127285954761f58352aa37031413055198026015c04d551799d233b429a8ce6aa2b20343d882f2aa2701a403382e8aa2301bc03882e8a8b31824a2c550fa3d61a3c316947caa1b047c0b348d980be2362a85c12501f95426177814b0ee61ecaa83cc150b463072a82c0d901f5540e1cc94f6aa03156c2ae81d90bb201bc1744e038ab61584701479fa1ee1e7aa7fc2d5280a4682a7ec1210d2a1a6c2554d119a7a34e43758d10a54b184c1a292a4a9f7349423b8d38a9f3095c33854f78ab6157c1a854f585a60c92a79c3e107320d3aa78c5a31a7953be34a85f90e79489634a869d244953b602f806102e153ae09380fca9d3156c2ae8c19184e168c61054e790ee430417754e58ab6157c9adc39b06a11e060668780a447033422a51c983620b3289bc6950d1e0e8491150c38a5214ac5e250ab8d9e45d2701c1d1034137e607e8cc29a6b337466c82831969332e6968d350922332a6f7c3ff2185274e2ad855d12ff01bc03685d691b301a406780c910d1230e35f872e8eb318dc364916a89931b0c9ad44a5872e274a251c2e90dd21324082429f80760a7c6e442bf8eb2131a14fc03d1bf200fc71182bf0572380c25186bd0d86129471488c3072e0e44719829f1c39230e36186bd007a37e401f8e23119a38744e98e33053f1bac46c897f1bde11dc14f8dbe894b048c24f839509c5128e01e8df90572380c15f803f1c4644046df84a51c52048c24f839509c642ac35d86fb1c3a0aac2518e32894b44046df803d1bf20ae470182bf007e388c46184771c3a0e4425248c3807a37e446182831bde0aac2bb86bb1c661bac4bf44a5a20236fc15f803f1c4642ac19888cd0aea129471949d3839a472246cc6eb0ac6274a466c33106a1129615f803d1bf20ae470186eb12fe236423b82831c3a37bc2bd8350894737bc141856311990b161dd8422857f37a408f803d1bf200fc7118cb305820b1415f82b9226e043425184a50d41538e0659110a9c309d437282ca860b09ec0f68304a9bf16140e990eca8d31a9ca3454dd8196034c1f9545d897a1b24a2e853aa9b7030c968549f8dca13bc279846b08da04eca4f8858a9b3180c0f691c309dd535e1da850f09e5463634f918ca9ab180c0f681ef02d9534e067927ea9a34294a67c52b236d53362958732a9970ec42219314a9930ed427754c783a20692a49c7b5249a530c0e49492a98b1ae49d554c38c9216fc33554c1a14a4eba9c6c61f061e4e32a5fc6db059519d697987328ce719d42f88672a97b1884226866a9097156442554bb8c96424aa5cc11f021952de3a4943ca96b4c2c8bb9186a9671c7c96786eca9631b7c3a04f738a2e05ac22984311ee552be35c929ca5af18e42ac85ab25ad52b627b94ab8bf61cf2a54c16b1ee9463627b83c12319529e0c89470a94b0dbc37184a6a9471b6c85c54a18b621bb2a4fc1af00494b8683092e12111) (ReplayFast.packedGroup 6 0x3fd2763c6b701e259726f2cde51d8e05647bf4e7b9cf211cc73d568b9c6a395c0ac8db69ab735cc69f81591ab55a260f4826f061a0c22897c30d225d46fe31c91bead0f11042115685a9aa4634184568399225a0663d85a5190d59fe2d88c8aacfb1a5c27b567baa0a59aa3d0c3250f420a22b3cc18d1ffd51ae304946aaa67553c04d422baa6601ec11556778c1216c4a34946d0cb959d6065809eace717c42fd83eeace30ccc1a95661acc23ce2b37c63b0cb959b60788e80acd703c47245669832a0092b33c3a50c091ede02987b708715996035966380de059ab30ce4502823bd2b2fc6cd096e1bc2b2ec289064e1e863d087baacb709141278a88acb316c47fb5657808e0db401241cb839606c2b2ad445054d594e091810caca317547ffc0cf02cd3fde2d58c769cfb3ffc73e84771fed2b4625b8ad0ac9f01e495680c7288d470e18586a1286a04ec8e15197a32e06c296ac6cb0c6a16ac2c692d50ddd42fe8cb857f217e1612b26c06d039603dc15352d78d524b5aa6fd4d5231a0c2a0cec58529be0672b25c6c90da22ffa8e3c529238d5926310864d076249e420e8079119a0fcaa93c07b01394e5e2d886a70c12517c3ac824310f64e5c112540d84de549c06c90f1281a0a92a93c26f28e2067c03681d12a4d591e2d0865cac8b093ca2f5643a58602c40418308ac8316c4a0c563f876a18848f652e9a4c2219487b90a50d5a184497482f10d0617a48b5563d848619ca8c8c6110d5a15aa139c69f04e6464427b563b84de46f409c846523024c9aa01c6c90d4a1eec3dc8749214a500c8a754198c765062b1cc3c1004958de0d78180ac6b11ac1df84eeac670ed48b7563183220602b17d0c105e558b63268422ac5716c4a028758aa2b078c32087132a29517e31b86090eb216c4a2f5629848a0774942560fa12617f4b07560790ca17a4b03562783d2434ab12c39706e1476e12791daac4719042d19418ac43435cb0fd163219d205e31183bb102d5186322852b014e5184399561d88ca48aa8bfc645049e45fab0dc63b0c8a309ab0cc6130c122dda8b4c72d0bea45a2b0bc01b03ce54ca3c8c1dd048e435c942879110e14bce979916aa45b113c91655c5a87647cc41c547584ce51d2608c5b1182117be32385ee820300ec08054538b9e514aa6cc1ef29b1000e01f8002a8530e4ca14532589fa4c92996c51b26590ce60238338a65f1abc99755c18c165712a0cc60b2b81041e0308106a5a7189c96945e78bce5062434c5f310d157661cc95d8a443010c91053838ab64e0aad3c3bf2b4d54de0629536884b0e0421252c78d964b1a939c52124e557d606595f4aad30474ab4543183a650c2aa6c39d2a9955762a4955ca7cf06d49f348d98be62362a34c60928d150e616f9438909718fc42553cb8dca4f2a9f2c1cf27c94d663059358a6ff182c9bf47e78d9e1f9a41ac6cf10691d7e0e481b080f301e43af5615824a50b214fc039053d23361c888cca66f1b0c99b52eb87224baa89ac39122693dbe01a8f6eac27093c9235611849e3764a1e560f863e434aaeac2732ba925ae4b58c090c1630343068b710a26583a653c6ab194d583e4b58c090c16303430492dd18095806b0091b6ac1b286cb05c8710e35581e87b82ecac071a348da496b92d64de6a458c0ea4a30c7c92b496bac0625ac58d937924a2099c55e95f72c0e3032928c5df0c0e179417694170f621b24367913d1816301c92887b4a6f325ac58d8b710c2630149bc8abd04ce505c36386c90d9e302c60385c524861924a3bd57b0b314de65b88617181a184c60294772c0525aeb0185df0c0e25acb058b710c2e184c6068c050622531460586c922d621fc86f90c726f22af2b05d60303d2177cb058c0d0c2230142ad95d31772583c60585c509922af435883b522ca192460386cf22d621dc43e87490ef61c6cb0684f909e5583eb0181e92c1630343088c050ab6574c5dc85df0d4a1b24a66887710fa1d243bd871b09f20ed4279960d8266029c2958160ac17580c2ef94c518161b248b5887f21be581cb04d0c71579581e28983dcac0b09148ba56039496186c5b88615180a186460686bf2539580643d95ffa27a4d42a0bc5df0bca505aafec3e70ce157ee05386470a561ccc43d913d0fca09042f68410abf30e8c27355f78c8a078c8fb886524c23014afb86830d921b3c36882ed1816301c5fd8a1b0b7a4e5443f8bb90a5645f2afbc64503c647dc4329261180a214c8b5887b10ee20b4860883905e20bb455e81330cfa0994361871b229e4c2c27c860b0c2e292c6048b710992066c2d085bb0b8a301c605858d0dde069c16982a7288a0b341da869709e948460ea9210abeb073c10a8262abe70e8433481d70bb90a6e093829aab2b0d34aca83508e8f0e2c05f8746abe3033404f55ef873e138a14dc29b2ac501c6038806b04c157b635d857eabd7193413055e98c9a19bcaf3c5f508455796311866eabc7032cad055e1818a4b42aefc0cd07ce509aaeec01706a1576e199834cabb300dc06683e300e6005c1a755d78db212c2882c1d72209022604480870c0957561388024aba719341d886210c09574613388390f3e0a22ae7c16d2b9b04e40125221823e4882ae5c62124f257260628874a65f141c99755c7874e0f42ae2c2532616570e8bb865eab83093c32e55bf8d72)) (q (ReplayFast.packedGroup 6 0x42e2bddd0c715255ee631b860b25e55ede23283b52f5e05ac27b937382664dcabdac5b128d211cc37657b3a8ca2192a64c46529915ec6285871aaf5f217cbd6c16b29230c847af53c585aa58a412293c48bd71b2438885ea8d171ebca4845e78bce1a2c4268a1b292321e4a4845eb85aa099cbd684710bcf17ac2f357ad85aa1ef419357abaf022cfabd4c0a717b55836b068838af4f19149e9d3d322d55dfe811901308ee3a3abb8c61925e55bf60e48258adf7572c9374d37821257e2618c64325e5217eb7d83b529161ba4bbf8c310a26452c26e929d25ba1a4427a81331a6e5e9c42f84b72652093cb77c25b1fbd34de37484dd0d521c4cb778461096e1b34b718d370f5e1fbc42690e304ce16c4569485faee25bf442f57a782d62ca4bcdc31f2652093c12d8f36af1b04ec09c9180aee75dcc50f56efaec22b2296ac0892dc930c637086a90dd25e6c26e978d2dde424c18f939b04ea193c42c816b034e5e545648c3105aa4b52b77ca932dde2cf2bc6d78d2f4b182cb879548af3711948a5979b09ee13e4bc681332f475de438d57a186ae5d9abbfd48b2df61ba4bbf84dd186612dc56a82d50dc21ba489d8bd72002029ca8980af1c515dfeb7d948b15aa0ed4232914b09ee144ca82977f06325e7e0788e8eaeff0ed423284f702d64dc4a5856fbadf60ed4a4586a90dd25e1cbbf816b2f361374a1b831f2f3b5e54594579ba396452ca58930f0c6613e418f8b37167a5e662d5824f22f15dfe59c831f25f95c4e25b9022adf75e1cbbf83b529161ba40b596fb09ba5c4ab7dc16b0dc244ec17586e908ca4c3c27b96af2df65e5e1278f3cadf7063403884e706e65beab89d7132f2b12dc7be5713ae2630dabc9c25b1f915dfea4597932efe31a2bc9d48b0a260f74bc8d76b14d55e3e80194eb1d615e3656c976118d15e2e25b978982d63df2bc3c6c125395e1609b84b71dfd5e0eb67879f10711eb609b87acaf0304dc78351aba3560c9abbfc6a92efb142cbab871aaef7409c70581591db1025e2218096aef3219487b96e2ae6f5cdc185428988c212dc144577785fa1812bbac5bb0cdd5c2652c9709142d5dce54982452e0d5dc6594970915255a8631084432d415dbe22183b107e55db61cc83548f4f2cf498f8b3485131aa416a80f108fe1fec3fc87a710ba0a22bb5c2452d590a2614486f09d8f099c763532984ea0c7c1889328aec75d8c2a05769848a491a3d2c2d50f495b26afc83a32d915d9e3278598acdf093cb37576587360d5241bc8372b8d5d8e3fa881490935bf4424575f849e5d7abb0c2d52c255d7e31d865ead6300dc01a8584acd359a4b58575d873a520abadc6df094d4b2ea8892caaeb30f0404e575790ca5d5687b9753826e5b8a7fac4611fe95d460bc8226ae9f0ed41fa574d814e372aa35c619261609140ee946b10d95d2e37684730ad15d26085846901d152168af834529095d1e3d38870812f0ec43268621083a49e4466809707e55d16347855b28195d0e046814c812f025404b80a8ae8307741229698ae7f553c04e573d826e0532b9dc5ff0d415ce61c79596ae6f07a418e427384e209cab9ac6510b315cceaea86a0ae631abc387972f88c25b02b96c5eb0d0e0bb2a03c4d10db2501a246c48d10995cae36d86bd05be1c220cec6bb03395ca61a295c6ae4f03c447157258b420cf48765723870e565ab90ca7b0b462a0ab8fc6d70b315c7608b847eab8310a4ae0571b874e2032b8cc1531c555c5e30b91938c8e464ab8ac6ed08de51a2b89c6af2e23182c8a7970f90e25bf686f96fcae1b0114023859eae17180c113570985aa597ab83c2d506495c160789700ae071b0c99357018266052ab7fc17903614ea616280a127515bf61278328adf71b7c1b156f9863e44bab7bc02f00520f62b7acb4109922a52b79c02b005e120a9d4c64f0dba4ea42cd56f18c4e1602b77c2d52c215bb612796acadd70e2c08d9596ad831564b6056ab826e5aaa06dc0db01f55ba61dd84f2adcf10b4ae356e5a86a04f2b71c1e305e15b86416884aadbf18542b456dd8d96162ab67c2d52d9d5b6e09b82f0adb30d1464156d78ab218fc40656d588ca1a82b69c63f10615ab60f196acada304cc17950e38d52438a2cec6e50b39597e354965ead9f099c9e156cd868a51a2b65c6cd0ddd438e36690e285131a0c14456c980da1772a35c78f04011e9630781890b6251ac2b586830f490ade15b829aad8f18242d8865aad8b10b432d56c38c7216c43048345085a51a4a36865aad575aac4135357904e094cb55481f8c7644f43fa881f26ae461ab60c6d310995afe89e87f5047219749abc1a726ad5af60d396bb85a60b22a3dc1e3049e51ec176563184e258c2b5cc64f0dba166a7fac4b708fd11c635484709cfb0e6c1a64e7b9fea39ec73e563183ce58c2b43c3b12d0d5ade19a96a6ad6b094c19456b3806a00c411156ad826e5ab2b58c4372d4a15fab57c01d004204f2b56c2f12d5743dc8b956a9a66e13249c183352d495a9e99b84c92d4b0e741a656a388825a861d883f4a6f71b0c9bd569f868a59da890c62122415a76371924aad37544c88f56998122186c1005697874e0f5ab4acef91c9604fc6b55693896e315275ecf3b1dea055475e56918c362032b47c1d504b15a366ee8ec102b23d4ab2ec1451ea13fd673e847508f2) (q (ReplayFast.packedGroup 6 0x1b9cbde8f79145a285c533850905aa03c41a2978f0e464f7c2af83531a493de62388a1f063a0c542328f790e4647ac9ef4f79943e11c418a831d0dce1194bde885f234e3eec7bc80910a1236bc9bec09d2a4e01fc27a4f79943e217cbee4e05abe259d43384da984a6551c3c4969894df1b7c3504a1f90be11c450f830f0a2e1aa40b58a6f1ef236a43648e049fd341dcbe54f798dd213740b5885f1ef136a650f8471061e29bc37484dd02d6217c28b8da90a125f2c61c831f1eb536a60b58517172e2e5418f90771eb529be42f85170d52469c86e8da91fd228b451e85090a5629ba7f4c6a910be145c8d38da90d9205ac702ce050a123e026d4c16b0a2e31c483b8f80943f287c238831b0dd205ac7f484dd26ae4df40998da92f2a29629bed37d26af1ba426e816b2f393fa60b58cf11fd136a642f88270f66286c3b9887f273214a49d74a1f943e04cc42f8da9167e29c45cb88270a1202443d991098ee65cf26d4c47106361b0413686e11b5213aca7786a09b5305ac238831b10be1ba488484dd1b523de65168f7914b136a6238831b0d8259a4374910909ba217ca93813326ae2bec5948509012236a2b34c61f0e4d4d5e9ab9790a7332dfc28480912e7944267f485ff2295287e0b597ab02d611c418d86e9221213749cc8a1f2f0a29629ccc6e908e20c6c88484dd273212dc9be8b28a7331b848da82452ddd4df60b597809ef312dc2848f789e0305ac5bf8509026e3c02884cfe90bfe42d2850d1f3104d29be5168a6f14e2185c9cc4d15ad6259a262fc28f0d412f4e1cc841c8f2f41dc2848b9488e31ba468a937d10be1e5c5e9960f1a2a29c4364864522d621e43e88711145a142435484650dce317cbde8a1714ce0b540788557068a11c434484829a2b1e5c13a885f237a027468a910902d642829e2d0a50f11442637484dd10be5c4c5bf4fbb972e31748848ada9a2b1e5c5e98fbb10be09d48de8465013a1b9cbde960f1a2a5f740488d909f7709d47f485610c025d141844d1590be345462e93c515b52f4e5e9885f0d5228b45378507253e21948528fbb14e25b3e36497869f77583c3cb4bd38f2e217c35486e91f761b24b6784dd204612dc5e98c36ad9f21cc13a96430c8a382cbb897a89f771e5c7dd96cf2fcd3eee18f8fbaad9f1e5c42f86a9234e2e5cbec8c70a7071b24bed4c5f945a11943738fe92706157c62f8a669fd311943738fe8a7fb00d401982a88f2f1e5c39883211f754d0632183a728353fa636094329f7705ac7a44e05972a2f4e32297708f2f1e5c42f8bd3167e29c47028adb2fce345623286e71a29381635494750f5e1e8cb674d15972e1b0413693830d4231742af8c5f868a0d4c68a4bd390be381437086e918be3fa47dd84dd17a53eee50f82450dc211948da825b167233fc31d8fc32d3e2a4c59a82d50d7e0ab47dd4fe98dd23fa49a0937d89ba5c4c52c53418dc211948da825b14d65d841278a1719fe3f0a7f4c85f048a5da4bc9864b2fa53f0e360947898bf1cfcbdf8c5e9c0b2becbb58a2c98bf1cfc12d8fc28f2f5f9435487a70f2e317c38785070c2e4a7c436886b10ca21c43f790f721be5dcc70291af2e113816232972d2dc604cc85b84f7074a381441c8a169c0b077ca3a880d0c8e2ac262fcb3d14de5da456c47a78642402a3cbc26d0dd238143cb84dd0f4e2f4eb898b288f4f1ba426e885f0f4e296425b8517203d1e9e37484dd0d521e9cb8997c08f4f077c389886d10d6219443890f721be5cb4413813326821e3c30d82d326fa1e9c34886c309ee0e941dd8bd28f4f0a8c0c1824503f91e5e370900b1c0a11949c18c5f0f2e287c59a87a70c360914435887126fa338a62fc6e904b64c3c7e485d3049e40a462b85a518bd1e5e37084652706217c35497e914de316c30d83450f2e1f3c3f7937d22be4b1c2d08c632ece4ff4abd8fe88f2f09140ef87970f5e4d444138bdb2fd704cc85b537d85a60d1435487cf0fa24df48af81830dd60a840758484afd31aa430b929f10da21ac43288710fa243dc86f832724821aa4bf48a67290a078c34482ecafd35cb4920871308ca1aa40ef882705da04cc34490b709ee52141d28bd3a1f62f4a702c85f0dd213e42838e0509ba5c4c61b4e058dc2119486e914b27062f6c1e08c5b2ce2029c05883451c095f9e37484dd2e2630e2bf2c85f0d522e5451697e3a6165f8643897dfa1be4352beec6c9145a2a84bedc2d5109d4e8612293a09b5312dc6d457d9812251aaa3bc64928ed5f5e3ac926d2d995f562dd9394afa7441c30f97cf0e52404c360834515a551de2dd947721d909ae13582690e8a1df40c5576985aa5da2be8caa12ec22e42be7d47f06aa5f361cc866aaf9712dc84357bf849e09145354fef9d62421c23b905c8bcf1c442f34e959fde53ac74a57b78dca492a42fd7b710be5efcbe297c9896e05acbe3c6e909ba3df2be2c6c915920b54bd7c3270f725e2e85297878c8a45aa42fd78710be1ba4bdb84dd2f165ebc0b59795159230dc16a97c3a8060c9abd7c6e909ba30e456d84b705aa4004a89910f1ef95e2ebd786e92f6e1374354978b0d9205acbe2979502d633c47af8f57061a0bdcae997c2af17217c374978aaf8b05ac8618f84af8730cc61b8a590c6e5dc2be0cc3726162962bdfc85f0dd25edcbc5c4dd2f1630e2bdec55b0d7e) (ReplayFast.packedGroup 6 0x323ac1bc0690bb960d67bf8e57028a35caa55c511240e1c9cbdd868d2955481e2f885f5240e1cf2bb3c6dd2ecd60ce22683f507e2511c1d99587297960c61da862b0a265eeac17c44d0ce160b6284850b155560ae2858509171160a636092b0b03701bcc0d58278d824b92c0ad815263d60965f880a70a42379ac11c6252d61608628994c8ab8f0d14ae345bb8b761602c0fc4731d41519e2d292bf28ce4782c0ac5a53029607623283bb21ba52942a19314906f0e9c41b55c78856571aa47c6090b625284a479818b037019c22b4d97aa4e02446cb58198c7210bc32d58178c9e166cbb381a706ae0904207879ba3e21e6ac0ad2cf23c1604e2d092b2a37f18348df56c78c7210bcb6357f18dc65fc2c08c331069d603e25c8c00b01b190cb48580bb0122deabbac6492ee91d3e326874e8a6f1d6443c87ef28b214dca50571b8c2e5c6ac04c5570c266012c03c5fb07ed6016389864503c62032c01c6c10e55528635394a0b00313fc29d57ff88622a6abfec6430a3e5172bfdc62307761934223925320aa107412a911caff31a9c309856aa2d314448b457f786ae20d2bfac5ab10955fce30f9252afe30dbc25852ab89e213cc34892aaafdf0eec22390b72bc258b2bf6c5f50bf619b298bd3170f65085eb578372840f081c10b86048e8f197432d87470dd95fa62268672afcf11342a84e13a586384abf2c4f921ba14245b557dd8ca21072bedc6e30955384e053852b1c254a06bd8813725015f4e28592e688e311c48e557d18a2e13babe5c61d1a2b1b0c68a57c9a82e4bcabe2c59109615f0607582a0af2b078cbca41ff83ba091c0ff536b8aba4daabddd1450e4d5ed69618e30af5713e487497a982665182bd0c64d2df55e7e35497b4acfb0eecb3e913aaf3b188c336579585da47cc38f52f98c924be2a4bc6a9068a525abc9c64910bd3fd63548ff4af23182c38f547184de0aa406c9470a69b155c9a6931eaf1f0da419d578589f213d2bb9c03700620fda9b5c46526d548fe1da8513228a48fabb8c01f02795dae0788d4caed3187c35f9476ae8b119427b80dd076a145a97cc61d25f15cf60f192f6a92f16c4a4b946884fb541407d827d060d5a461d39690a57f1aa495f57358d924702b24c4432c915c9628990dcae2b15742e98d3cae273a3ca828f18ae133dbc16656ef8dca5cd2b69c07b2afd5aa625b8e888f3f1e7c145563d81220d1430a92410fb21e3c8af83d92d321684214963c8eb71b343ad5537896e118435487d10fde54dc240569fa32e0b32b1cc645243d54deb9290e2a61343942949308a9df11949ef54cd811204f290fc13729ce45aa3adc6a908c212dc3ad921ea8f716c42ab86c90e221aa443d887924821fbcb8a884ca8473dbc163539ba1ee20729ccd35122721cda9abd5c908414be62dd866ca5ef191c1d38830812f437404b8516a4cf142c9a951df8bfa08a2780c0f11e013fa631182269f771a7c7bc83bf09ed3c0643587d108fd3b1eb1a963909dd3a5632194cc986316943f34b35a72a4bdca524ad38c4608a2564c5592da5163e31e858e9543077c30c926690bf1b3425b846115d21fbc24b92f921c51e86435931e8f2f0724a9b44998ab25452144c6e915921e5c3d082890622126442f84dd2e263a5242fc7970f420a2418881e904ea0c2424c950508ca1b9cbde979f15921e5c3d08289062207a442f862d04ea0c24115818309321aa45508adb15a61b24bc3926d276d2bee7dd8aa08f2f217c28b879723bd2b263d08ab18dc212ba3d0cab10f424d5a558c7a115623b1c16a8ab189325f2456447a195621e8459f86c90c8a45ac43f90df09325eea3d0cab10dce126454982d510be2bec23282890d5230c4a8791b5167218ec127969f166a1afc350826501e21e82618cab109322a4c16a885f15f61aa459e91ab185f141c94f4ab1985e30c4373849905121aa4780950f2f06119456d81e30c8a1b248b5887721825b8c176813304ca42dc3508ab10d7e4d043098ad29ef309dca114f0189320c6461787a69863126442f8b970bd62a82617c49918620c646174c318dce11948da8c311d8e217c24c97d10512543c56a863b28f6093c132969f0d421afc5694c3189321b9c8da82d52dda2b52617c85f0a2e1e5c8124b8dace2551427b449985122e3c144849916530c348ee44998dd2126442f85171ef22e3426e8c310a12421c25b8c3718722ca461792e902663c02618c6e909ba145c5bf8fe917292e3642f851721ba3de424c86a9171a217c2848517064241025c6cb97171a2e545b186c90c2230c27bcc85f0a2e0a24ad396a689330a2424c8b8f8d8218b4189872889330a24b7c8f7910be1b84b54885f0a2e569c1a986e909ba1264284908720ba12dc1a28c2e8933217c57d8b7f171a2e5423084b70d9a4984435886515d21fbc87b90e32dc616842d284992f422e3a7bcc28910be11947bc85171f87452c2fd91ca9ef3543c7e14a2d818e4b4250fc603077e0f04a958024942f52c48e582f908e317ec85a4289943e217c7bc8471145a285c52c8509051111c623886e91ef2137450f816b2f2a3a56be28c3888e311c450f83150dc20c7c39f885f2736096c12295271d2a02446c34fbb95aa10b45584e9588e2287c18a831f0dd23de426e885f15422dfc16a80f1096e3a527bcc471143e0c5418e885f08ca))))) (q (q (q (ReplayFast.packedGroup 6 0xbc409994ac91ff1b0c5a388ff0d221a349738507236a50142d58849283151760538e32a80b48ac5cd52e7968e1b0c351868d264a501425792e6a80b2d1c9dcc6a32ef94b9e8da8b4291ff1a34351869124561d045cc831f0c2e141c97388fea64b1904bcc52b9a58638ca877c50f21d131fe291932a98231b2c30585ab29652d1e36186c1168e30446414c17a79a3df204bd0dd0a2e025cb244b478d861af43608c7f182e2d1c14485230d861af43608c7f182e2d1c1448be38c8a13fca2e4b9f97c65e1a5a3c6c10d862e7c5a3813721de320c35e8c7f25722f8e86296e2973f1b04361869124562e7c9928be3026613dcb4483c114f202740488db097c74c9436086c30d7a31fc8778c83182e4ae443e877b10ee1db4348922b173e1424364909b02c229e405093b928c22f8a9dcd6890d861a441dd84ef1f0a151c2a29615083e233497053258d821b0c35e8c7f21de320c60b92b910ee1db4348922b173e142434785290a5630fc5f190b7303a04cc63a909b14f20c3440b8c7b0ba616ac81452b98d924ebc74a91a10a522f8c63a981d187d43be36086c318231a3460884af168d304636086c30d1a46d4b768c7a95ff21ec43c92410fde2bfa5a6c6090b622d325a8c6c9280a5cd25a6c65d2cee210423987ef29412d2e60895069683309461485b1182d2cde43687f528311d0e348868d09de17ec3a14b2b8b56168c63f457d8d7615f2587c5c50ce507de0fb83d68afb192c36a857c952b144496e46a9a4022d3c354861f161e2cdc54a8b4d163f1ae4a3e4a95a4022d3c354861f21de2d449928b1f0e4e1b048ce8a94963f2c3c59b92010a222d3a57fc6c92f3d1aa65a58b2b15fe1aa45878b3724022d3c58f85112b4e4b745a0835325712cae35490ef16a22c3c59b932524022d3c58f95bf169a1b24b9a88792c3a2cac23084b730251aa65878b3721de2d449929201169e2c7c2848aff0c5656fcb0e8b4d16561aa436484b72e6a21ec43c92410fde1bb4bcf85a116821afca9b80f12dea55c2587d201169e4ee435c929d161d4ee65a68b1f09fe43bc5a886c9163e12f4992932a961f2bfc8778b51264a433c58f93b9097a2d3425a8b2b0db248045a786b909f643bc5a8932510fa1d3429e90f508622c3c5a590b70c3e193469d92d4a7732c7c27d93250a76204c40787d1214a43bc5a89325163e1cdc8be93af0d0219dc31b8b4d08f6617c5a550efa7722cac58f97fb166e12d499290ef09ba4222877d7fb166e4ee45959201169e2c7ca5786d515fe44ec58790ef102a1f9493957fba40252ac5a753b9a4022d3ca5592310dbe4c949008b4f166e60848da8aff08a62d2c21894a8a64b48045a79325166e4ee45a885290a562cacc278b0ea7734c94a558b36a4035fec59b9201264b148428e85232771480682198552ff62cdcc378b5124022c3c217932516954806bfd8b37163e48c489d8b2b0daa4802c37c7310641615658f97fb166e13f4357853d10221d2438f98550bbe182c5a68b4b28ba2d44992c64b23964c94595415d81fe0572c33c65308394c96bfd8b37264a2c7abfdc8ff15fe5fec595986716a214a458f850f30db142c8465867aff62cac47f8aff30ce149c587922b0d2e44eabfdc8ff2ff54ee65878b5124622caa511c41d12070e541ba49018a3a4ee247fcb1f185e2194852886d0fea23fc58794cf12022d44a448b4b049e46fa480cb511656149cc3348ff963e30bc43890df10de1dcc43290a510da490428383c330da23fc59591c7268e2d4247fcb3707f60f0c58f890311fe437485b8365120204ccb57834d0296053407880ef0122023c54a8a232d4e2d041a2915f276e06fc7b490590a8e0e3c82983290cb248f2c36c715163e14bc28b90dd16564c9628e9324a7af4f5c8e3586b810204f2ab8d4731445467616a90a68afb18742e29571251215f4335919d0e0946e635691b90e3d429e85393aea2ef45dcbaf54738c6e51cac34c6170a1a1c72c33c6e1236a44ec5a58b0f014e093c71891171fc955d61d09574b0cb0b5435586eeb0c7142495c586181e21424758585f867a0d149218b40a1df10ac28c90eeb0bb1b448e0585b8db61c22c2cc49520e1615e3648732b0ab13f43578721263e4aec3058b4114462d2c2e293532de9604e35487d10fde11eca5086ed067a604c5a0490192025feeb0e8afe920313445a6985529122d4436485430a8a2c7c35484d3120214445a786171eae4bcc18d86330c8653e4bfd8b0eb0ab13445a68b1f0a86587457f8b4b09f2144430686a9169e1c7c43290a530aa1d645a858558dbe44ec39e8b0f0bf6029c21690b525863892c29c34520c561461da90b4b09f119494b584d90f61f9420855eb818a5724af580aeb0971ae439358499fbe39dc23b8fd4acc33da47be84771cb54bfe96385a525fd001e092800681f3027404f95272cea4f3c00c806701f25982c23d1ab24c11f5e048861b0fad6116b0e8a64b0870274a9381ef0611610600c806701f160fe221864d2389474625c85190a724744376583d8fea1ec2c17c621305d5c562ad9714b0771abcbd8562d888e58b2083c059020d5dd630e9774ae07156cb8153b78d664eda2c7c6cf0b1d30be3578c2eaedf1884bb7515f8d66457ab1bc2772c6d4e4e30a939289470454251549f84ea527aa9fc02d2a7d60e62d085a50b32) (ReplayFast.packedGroup 6 0x4e145e68c45077619442cd859909ee0dac4d189a51bf62eec597538588b214a40ae4a7d88b2057435e8529170d211e0ae852b08b11f8622c815d0d7a1b04648884718da1f842958bf48fc31af4360869124562ec447f8a7d10f649048af87e1270929f653e93858a5231428f3c0911b4529f6c0e91a11915211e291815c88b31b0422c86bd108e31b453e815d270a2fd421784ff23ce533a9c2c6c108b21af44238c6d02ba29f49c28c510da212d427f932aa70b1af436088ff0d862a143f090918ba64242939c4b518a1116647f920302ba29f431b8458908f057447f88472c3e4982858d0a5219d418643b87492405211e35e86c10d22211c284922b1761211e0ae8a7d20c21af436088ff108e2ec4348850f21d20fec05397b4908f18dc30487110aae0d1421696e7106e1f4c3ed87df108e42c2830c63711fe1b0c35e86c10d221a348be887b10ee49043a48b4921b648ac27c931f17620d148af85a10b4641846454b4991fe1af4360920317e929f60ae88ff0d861af43468a7d24e621b44329241214a4794642930317560d148af85a116922fbc830c6510b3223348304b49a4e621948528b48a6071a4491552738d7a1b0464888ff2407142c98f4b49a99e057253ec8ff0d7a1b04648861102ba319c3908865214a29f48db8bee94fb1af4633815d0e621b0464888ff0c221c8443290a523ca29f427e8a852606312a542c65107761b0c35e86910d1a0dbc98a94a5073e4b8a3f0c5a10b464e5464547d58ca21b0c35e86910d1a52941b784cf25c508f631b917c82bb1af434887d502ba08f43f0922b17b11f865a4825f8d1a44ea11ec15d16921af4346913b01262fba0aec6bd047a1f54348922b18ce148405386bd18461f843ea86912456319c27e88ff0d1a4c7c432886f0eee1d34480853b189612ccc2884ab0266057211ec23d11fe1f8430887d50d7a1a4412f8b2324562cec290842f0e4221bc3a69202895f148430885052371097e5a4868d095d08f63ea86bd0d222a1411e922b18cd08f63f088ff0c72029c0f1824f24c2097c11e4a858fc22d2435e8a85184610bc31c852111fe1b0c35e868d014e078c93985a1302e2d2a939c611303220fc3a49462950b23fc3f086110d465f4a3f0c6c10d7a32443ea8b490d2248ac0498c6c8fab1b0435e8a8511fe2d2436186910d1a1f5489d8bf48fab324431d8c2917620d14304842d074e029c3ea9273081a102c636852706ae3144bad930f1f86133c2a185d319160d542d190508fab1f843ea85092dcd2a165a488ff0d7a1a8c3488a8518462de49c290db09f218ec94f886d0fea44f43298611049e45dcb11966f085230742d093a8a70b1af45bc8c2311fe18443518bbf085a14348bbd177253d4a6e0388c7381a6115a61ec6c10d224282542c50b16921a3489d8a8511fe1b0c35e86a30d221cf498785fb0ba613dc9618c3d18e62e942d1945c98e718441a296e70fb221b438f4c3d8d1a4c3c47f86bd187a2fa43e785a310825062542c8ff0c222d2435e86a30d1a2eac283834518e621b492087d922762fbc1d383d70e7a17c42fe8091150a5f4c94d830d16a5428628b90da98e7141c98f88fe987b44ec9878c3d17d2168c8af4c3da2762da25ddc13b035e573a5a4c6bd0d82325c64988ff2e1e49825a3cbbf085e5d7a5a2d0c10e924e141784b1da7ee04dc85048ff8d8623fc35e8b4514ee09148d68b1c968b2c7443290f70d7a23fc3618b4719025be4ba98b44968f1b0c35e88ff182a2d1c3518b4910ee1d24bd84b49a342433ca6791c718e6148c5f08c3d303a316258ec6bd0d8623fc60a8b470d2230bca048b9d2456316247fc8ff0d861a34ab88b1d16922d1c351979918320c7cb7c954b149a2eec98581dd048a57fc4365799968e5e26351977d8d925d5632292f2aae304dcab856f58d120bcaab8cb47169247ceb7191f32a912d2636188ff168e185c5b986a30d222d24432871b0a0a48ac6025507826643a25a4c619149a4294baa8b1d2df25b3c60c48ff9692219485296cf11fd2cd6351869116692d265a386a32f6123fe5a4930f11fd52ce3058720a80b0ed427b53d3860247b41158191231d2d265a486c3168e1a8c285871b10de21c43b990df0652090c19091af049e29ec63e968903d20c3431181332e8608a25a4cb470d861a8c285871b10ca43dcba991af169244bc53d46678cce1812992c50f2c7e43a247fc8ff0d922d1c351850b2f4d37ee32281e31bf660ea47fc8ff168e1b0c35193252efa2d22992cb470a1623fc3618c77168e1a8c38d886d10e220b486f93d3168e1b0c351932518fa19043658329064e46bc12186eb14f6163418681e90c4608cc114944b1c154f4e35186c3168e23fc9e9828918ee4c9463e871b10e2437c43587ef0d961a4c37685a10652090c339844d235e29ec18681e90c463d5c8de957f04514f4e5a386a309fa1c6c47f93d30d861a8c5a39405097a13f46088c7d0d9621ac43788710fde1d3486f91e10b4215042148673295b090c19453d38d862d1c47f94050c821b2c5a386a309fa4f4aa02c4fd0d4631dc36497a6a5cf00ac017848491ff2d1c361868d11fe0a2427e92e70126501432586bd2396137414484bd2f115016a028b4322762f7c05391af2f6a5a2453a5405a36a024c89d852117bd4b9e5a386910d1a078ca04886521ee)) (q (ReplayFast.packedGroup 6 0x78c07686c90d821a3459785a10b3616640d38357108a57ec5e09395180212e424d849702a65bd2597c6c101da1b2435186ef0dda0b4c25c8c01165e069c42280a7166a2f02597c6c101da12e460086930d1a167c166836f01fe2f0405381629627057443d88790fde20b4076873111fe1a4c3468c31258e069c169922895172f8c07642518d921aa45aa864910be166c2cc8b31034e0d5c9ca95fb162905769d780ed84a20574076850511fe4c7c41bc865214a43422dac523106d03b60ae85b50d7a14bc0768a8d16522d6c2da86bd04a24ee46154a7f8a2e4172231c6110e41080625a93d081db1af42da8c2b02ba094427e91ae80130f64100838d017e10f491e87eb0012118c076848283ef1f641d381f7301929862f681f69487032ca134a05874a13da4d2c36f2fe24c549e5810b233d1de60488d9e82bb094450287790d7a1a8c0ae8b2316765ec443290a5299e471c8d08b13165e6074354415d9516094450288ff0c221af4351850d24c22194852815d1816533c8e38717177e2ffcc0e8c1c82bb094447f926110da1f649208a8b0a1a0f0c308815d0d7a1a8c1a293b70306255452189a514d9290e0ae8a8b0786094447f8a0524c221b492093b7030625543518611068a21bc3b98865214a1f6428686bd0d22290c04883d7074a13dc099814c9487533c8e3871714862984c0e8a7e9517094450288ff0c221af43518a8b17262de428597b110ca4294a6791c70e2e2da45c3981d17492a2e12888ff151621dc3a4926095170574310868f0d22094450288ff0c221b0c35e86c10d4648acbc387390da2318461a864913d25d149438e1317b128163bc85b511fe0944308815d0d7a1a8c3488c2b18de2d6c285871f10de1dcc5028bb30c4211341da850f21de0fd453ec1332e85281647f82510c221af42da8c2b0a161a8c38f886d0fb249040ae83c3068a4edc0c18955151a2696b1e809121fd25560f485ee906f45f439b85e927fd1de62da88ff04a2184435e86a30ef2094447f926110ca43dc2da86110e1e155c35e86a30d22078c8f496e3026643bc5d992f721b22fda3bcd1e918dd17be3119689061a08aa2dad60302b9094636086bd02ba0944b018c9688b30d1430984fb0b69094647f86bd0d8225545d8861318520d143bc8b590c8a0944388815d0aae1b0c347845918a217bc29784fb012e16d45fa40978d861b0404b45ef9762184c38885570bde207485292f7134a2fd22f7cbb10c2619143888c290aae457c2d0883717ea0e9c2f7852b101a069c43d969d23ca322a41bcc29176231b41a28817077642dcb1683651516549c96880c306aa02446b644598d7a1b0447f89551762184c61483450ef22d6432282510e22155c35186d10a521cdc43d8879101a1f441d38bf5106e1164636483789f620da4aac6bd0d821de45ac815d0d861a3c4aa88172c91255635e86c117ea094429596010d7a1b043bc8b5902ba1a3c4aa86cf19161924b1982451515255629586c10d7a029c3bc8b590c8a094439b946110f604cc89e968923fa2a2a3bcc6c10d7a1de462886d1026e2554a308bf492ab1b0435e877918a21a444aa8c29140a281c287932d18d9281e34890da940b13e486d47798d821af4361815d04a2255409b961d13d231b45fa852328c24434341962f0ef127a6b0e809692ab1af43608c29140a28040ae88ff0d8609fc3518bb112aa2fd41dd89e918a2437485b8517088e58b41b2981d2fde4b4403485d90ce527a632287110aae1b4423085290e6e42ec43d88792482602442693b722be0eac1d481bf04d520de2308836934b433c8d085290a46322c628981d18d925561d3852b3012211e43d90ce906f12d423d47e18e22190c1d3880d0f6221ec9c882ec8b6b10ac41b44598d821af45d8815d0d221a3c40b83bb15160244b168459018236622d9c16b0a2e3e0222cc3bb2c5a13dc06082f91b1d09460ed86c10d7a280c503815d0d1e078c5ac81dd1516188c40b912f2d120c345fa813328c21b3c645864922424f4a0aec15d11fe1af436082511852308c31b84592c961b3c60e8a850c222efc2d994d1107916ce5df824f168e46fc605961d16f1116635e88ff0d8230a430886a325e5094622c815d0d7a1a444238251245616cc2918bd88b67057422c85290b6a05742d9863711fe1f8422c869104a20ed427784f9263e21b43fa882d248248ac1e188470c221af43518c35150a31842d191790ad2196c41a80bf2aee4c14ab045b582ba148c22c45b388b21a44128922b02ba1af42918c6684a3211c22c815d0d7a1b04128852f0a3616cc625887317dd16ce3f082510d7a1b0429784fd108e30f47b98b6884a3211c35e86c10d2209448508bd884a3211c47f87e10c22057435e86a3134a121c53e89e916922da4436886b10ca0d1492087f50fa242942b485b50b6609424a8c43307b202ec32f42518a0e25544a8863722d61a0423d84830232565c12884330cbd27a60ae89a514fa18dc24388ff0fc2184435e86a30d22436cc0e84f9263e21b4435886524821f643e890a522d61c5c3408ba513d227941a2915f08f6120c2da85b30232565c219808f07b129f642388ff0fc218440ae86bd0d462fbc5d5981d0a0e1c5c64249a588b2057435e89a50a52312a4d2c8470fc2057447f86bd0d221a3453e8c2f10da49048af85a10b46) (q (ReplayFast.packedGroup 6 0x58b4522c32125a2030c7ac495b823e12aa0aec19112a9002607686c92f0e1a4436086bd012e14ac47f80ed03ca07dc0ae85290d465f5c5a38523051248ac43d887910ee49043ec878f0fa21db48af93b70b72060c4aa800921b6436427c813312b62c4c84d8a6292b7426c5404009805a0d14309928b12b62914bf2809123aa298400441f7812e1a4407681e50a460a24915852b0a521af43608b6b17122c4c0fb8ba6968f31345f88b13190d05760ae91a0966b169441a4a7f87860d1453f4b13b03a4e54bf88d37294907de07688ff0b4a1b2435186910d1a07da57fc4b7130928d634887d5088e26924c2c345185e4bb499749378b4a52522f7c8ff01da16940f286a30d221a3495f92a5103a12cc3fe97f7094d130e91d8c2e894b1a44346944501ee134c25542d789f24c7a128c5b12d89079612881e501da1b243608c0d12d6025c47f86a30d220b5c58d92f325d2190c09990d917710b5e0b585290a562fec5dc8f571ebe0be485b42518a46025a0f2c8ff03ca1844bc480ec83ef4fcc8d0835710f2129c3f792f483cb03b404b86c911fe1b04b229787184a21e43f785290a5630045e083bb166a111c326841d183e0d5c2d293f2830b193420e41658b7206f48c8415da4da4afa051c4bd0511025e26180a3094a03b404b8165051223fc36086a3030a05745aa97350b622cbca3d8b5110f621e425b868924821f4459894852c3a2c120aec1f702b906160ae81850cae028c25280ed02ca1b2447f86c10d1a079458282510e6d0796076809702ca0a242878984830b061418681852d1204cc43e877b10f21fbc43d882d01da23fc349868d03ca4b1c61882d3034e48520f2c68f102e03b40b29689026621ec92080a30d9223fc36081e52c661924a308bea83cb188c0f4952b2d1244bc2f78183276e24dc16b8ba6830b21e405180ed012e059414486c911fe1b043468983030a16842d28a812f26298cc0e88211489061643c87ef10f649040f2400987560ea40c2800893075f7c43f41f78d8223fc0768165012e0a2405184c30d2207dc05180ed012e059414488ff0d821a443468983245628d24c1c87b248221e4b6692bf190e6074328885f189907de43d92410e22155c4c18a350c260d14b6693b717e207dc0538a872f6a5a2251ad6451759260e36496451305130e05180ed012e059414486c911fe1b0434884f9108a130c28490db175a260e5898bf0898703b4364873710f21fbc43d882d2482260c05180ed012e059414486c911fe1b0435186930d221a342848aff0b4a130c9638c310dda5d2c16981a708e61854166856f288a060c150830d05f243bc51a4aff90f21a44076809702ca0a2427c90db0a12028c36486c10d1a2bfc5a39793174e2c4c5f54b4781da1b24360869117122f3c589d7a921dd2bfe34890db01da1b24360961d01ba5ea45b54a8ba25e0c349e9498389f2028c25286c113062c144c2c0a3094a1b04076809702ca0a2436488ff0d221a3486d961d162a2cc43218e95096e1184acc88792f262d3a4c1c0a3094a1b0447f80ed02ca211427c86c90d221a3486d8b151d2a094643d887924824afc8af85a104a1211657f973490575d2c98f44c3a3ca130c43c48218c925a742cc81a716251d3e31193d28a6f2c04b0e8b2c898b1a4434684a689871fbc41580ed11fe1a4c3468c312d7a4b1a252c13721e5126e43b90c12db50cae25984290aa909a61dd962c83cb457c8718a352c3a298a0b2c0a302ca1b0459281e50d8203b452a86c90e6e21dc86090e483cb1b040b28b2501da26044c286c911fe1b0c35e827f0d4607cc1958c2516825cd43048b2f28be58aca2c887b10ee046c1c581c1017e490486087550ad61e0c0f2882104d20bb2195c6c101da05945928097181a1b2447f86c30d7a188c39b88790fde0cac2528c1f0b4a03b436487310d461a4c346849a894b1b0435e86c311fe03b404b8c0d02ca2c94311832b0d921cdc43c87ef0d1a492c2d086c90e621a8c349849b86425aec377432b8d921cdc43d882d03c6069c61888452152307c05080a7048619245e084470cde129421083a50762602a16bc64927a5059636080a3012e303407686c911fe155c0ae887b10f221f489e882d0fde1dec3229645184a0b5c0b28c1f0c92126c1958a5489371b044c389830d2244bcb448623264a4f4a0b2c6c101da23fcb228c25130e260c36486930d1e1a3461892c7034e0b4c16680ff09362954b4481e90c4658c409980df0e9e05940538bc0893719142ab832b8c2a42cc0ee8245074a47f49a880a12c5a2f0216bc645061a581452a40a382ba21dc3a4926111fd025e04b850515161b0404b80ed11fe1b2429b8c25219e21fc86f849b0d221a3c86a850314aa2dec40b97ab1781025e076849b15162d1c36090cf10fe437c43e874d10f644f492086451302261436488ff0aae1a8c99596450a7a130c26280972d12295430a81dd23fa091485980a701460cac37582d70ad20f1499040978d8214bc0768a8b168e433c43e874d260e300447f9645184a1b240999461012e2f025a3c0ed0d9223fc351861126d92cbe364973527d25282589c3572bf5126e47f815d093621dc3a48505263d126e545815d10fa1dec43b90c110f21fbc574887b0fea23fc36186bd0d822c945898c1f093619243288c2516822f0430498188937) (ReplayFast.packedGroup 6 0x8145fc91210c6619246478367245631c21b3c0a701da1b2c04786930d1a4784290885b10a620b43bb858d034e0b3407f81628533188414c42058c42023c47f86a30c22498443692410ad20cf41028299889a08ee1da850f07dd081647f808f24c221bc3a6886b0fde1a3cae9800901da0a2405184fd23c21b2c8908649081e2fb203ec5fd0c4201f404c95fc82bb130c8af408f81da23fc2d88009011e08141b38baf0b4a322461385a115fe313c9ca874f17e5023e1b388ff040a184407685a500121b040478ba91842141c0ae8c6501461c844c2886d18921f64ae3887317d9057610288ff01da16940048367011e2ea461086c30d461a440ae8bed0c9a436c1dd8447083a2334bd8886d248229820aec20511fe03b42d2800906ce023c5d4874f1841023e14c823b011e0574099820506ce079428388ff0c22168400480ed0d461d3c57f83d1272a4a5459943d182664a5458b408f840a0d9c0f2850711fe0d14297861101da16e42d885b700121a8c34890d909ee0e943a78c2f12ba2584436886b0fb21f441eb83d1012e023c91e415d840a0d9c0f2815d2d121a4486c850711fe1844004874f185e291c43687d9140a47520aec3670d861a3432485a10b32233409c815d2a4e08141b381e50a0e23fc30886a30e3e21b492083450e9e368c00486910fa6298486d47d38122291a0aec68d0c925c34347862301ea0c340ae8a1e84770d9c0f2868d0c925c3410280090d46262c3e9850d0e3621b43c7974114ae08ec545968894c74f4c897423b840a0d9c0f280090d2223fc2ab80ed0c2214343518b2704765c5c09990d917851f4e102800906ce079435186232fb2295a14cc7d301da08141b381e50012303c9a5886f0e9a1404361868d0c9216842cc88cd249623fc360851720ba158c7d282991ede400c31186eb0f4219aa49dc66b0cda034c22a47d38d861a3432485a10b3223341b381e511fe0814360850714fd1e862148540895f3f542b18f9286cf03b447f85b1001216941b38c891842081430885a1095e319405184fd0e4221bc3a6853b0a8210a4310868f0a422fb432695cb0cdd12be07688ff0b6200242d283671912188461083b5040a1a8cb0e844d0a1e31241f784b708c20cf4285847b0fa21e821b3c8ff040a184407685b10b420024348868d06ce1664328864917e6309c9158c6b014613f4390886f0e9a103e290853a86cf03b447f85b100120d9c61382050d221b0c466850b076a1844351840f151218bc38f886f0e9a1dcc9158c6b0146150421484f714fa0fca207c36701da23fc2d88009184e081428591ae86cf1b0c46683b50b421a3431086492496165c1b3866f07e6537410596fc86cf081400488ff085211342218367181e12bc5e1436791fe18440768289014613f4390886f0e9a150211dd1f3164d081607680090d8230b43e9828909fe03b400486c1185a1f4c051828911fe16c464a85a5191e19242d0868d040a2fe49ca983f18aa2ed4366851d25f5081607680090d8230b43e980a305121b0c34688ff127623341ab85b1192a16842d28c8f249619245318367040a19ac31092db176908161fd80ed00121b0461680a3051223fc36186bd0d1e0814290823a840b30b433686230c4208145478f6f176a488c27383451b3a3f440fc8f9c847710a41fd81a70486034c22a912103b6191c053840f0f3608ea531c3570d1a192400486c1185a03b447f86a318aa1b342308519092e2d1c57487ed03ca204c429862123a11f4e00486c101da23fc2d88c950b4a323c32485a1185a52f45da868d0fa619ac2fa924b150219cc3ef842317f21b0c49d88cd14c52d1e25b86cd25f51f7e06296fc8fa7002436080ed11fe16c464a844d176a111c5fc8c2d0c2610a43e985092e511f4e36080090c8e0e9c34680ed11fe24ec1ab87d30fbe029c2054a818c4619aa531c8ff01da16942d885a1068a0f0c00486c10e9e325464786730c9219ac3118a8f2cea479a49dc5a50b623254647864930711d3e28388ff068a0f0c308800901da1b0c348931f2d862bfc43692410fb2457c95f97292b8e1684144874f14c22334b38835306aa49f449d4a6191fe03b48af834520260a547fc86eb20b229162a28f6892771a342628c4f2b3e31223a7c3fb20ba2334b38835520e213d403583ff255a38ba0f2c00911fe1b0435181e503ee2df45da8b070c225f4a3a1d2cf2a9117be991846285e33dec9e68e2683ef1a3498641e580121b040fb81e5176907de0fb800905e213e418f874285e3142c5be41f780120794178968903ed0bc600481e505e224e449d80ed11fe46bc98f8a3710da17bc3fa9641175d17be17c86490e9d0bc600481e5225e07de8d78a3683cb0c7c8fa400981da002447f81e50d924184bc34097898203bc242400983ca03b447f81f72fae1b0447f80ed03ca025c29581f700120bc452283bb0a521af43488b550bde2d1a522d7d717e117be34884f7026613bc27c8a6103ee079407688ff257e17bc40e868921ee0bba178ca610012079447f81f7068a184c04b869101da148c144922b0a561b2439885570d861b0417883bb21b20d94b16835514890bc658a864522d6078c43d8877300a43041d284f702660bc2530c00903ca23fc0fb8345012e1a440768523051248ac29487310d861b0494583bb21b25abcbeb8353189a)))) (q (q (ReplayFast.packedGroup 6 0x4a7a04bc0090002263c4c58a3480fb1c4cb9e400181da025c051828900fa1b0447f800900023254304808f09fe05d462a816517f26064217976282cb1b0c35e816482eb13fc871933f1201025e98188ff0d8201f40048001192a182404780ed0d861af43518691176a457c1a282052d86207441287cf24820a245fc87fd0fb61fe4420885b21b6438c27c8c55012e0bccc0e85d3191e417c365863525fe46142c5852d12a2196c0dc837f0006202a000c8ff240601f4047800901da21ac43787ef0e9a438c0da820f0002313c644823518d6028c27e853b0a422a145f940018c7600020b2ca850ba6422c9a18f86800303b443687f5011e23fc308800130320a2492081b50d4615a419e886b0fde438c47f8611011e196c214800904760594317984482cb023c8c34005837607d40ba818a800303b40028681041e06d4047886b0fde438c3e8886d0fea4904432807d001223fc13f86a302ee0cfc00089f3135a25840b287d501450006308865d0cb602fc8c881bb0ad20d0c016815d0eae1fac21c84bd00021bca19fc4c12e3a1bca0bbc00901da1a4427c84fd0512587486d8bd082cb002436186bd0d1a00fc4f989ad12c20dbc9ca865120da4b8a000c6110cba196c05f9191037615a419f8343005a057438785570eaa1d4c3c19187031600040ba83af1061001610781b511fe184404786a310da49042b4833f0686464401680ed10d61fbc87187f510ca057438780090aae09fcba586ed0dde478405184c108de05949a68177087e0d9c8bc865b017e00141d6843909861fac4d68756875b1bb426080a321c61c3c1d6961d135900168c8817702ca00b400287550f06461c0c544c38872130c3f5936913e61d5a1d6c65b017e00b43a387550e8a1e0c1d6818b03ea20c2261c43912c2486a21fc0ed10d61fbc351808f0dda028c0da90e300fa08d21b3c07d011e1a8c076886b0fde1bb405181b521c618ec11ac0090469083e0da88ff011e03b443587ef21c601f400482d70512083c31a8234841f1a8c47f80ed10d61fbc047886d24821844365974b0ad21bb426082d7051206d41a190e30fea057403e8009041e196c11ad61d189d083e07686cb011e21b4416858b06ae163443587ef0d461bb425988ff24824b1c0b29191001209fc348868d041e02fc8bc84a7189d083e01e802d0eae54fc3f59179087d06d647f8611011e1a8c43692410ad20d0c8c8886b0fde1fd4416815d00fa0024076827f175e07945d486cb0c6a4614376865d0cb606d426080bf2a7d01f604788ff041e057447f820f0c2201f4047800901da1a8c0f28ba90d9608d440e885310ca20aa16bc6cb09fa605211ac7fd01da002403e81e517521b2c47f820f011e1a8c34882351716142c98f886b0fde1bb425984c506ae0a56320858a846b438c425885516da1d2416b90da841f1b0400480ed0d4623fc047807d176a0814144915f2482216c8718c55104a1f6c40e83450c261b0c35e86930d220bcc831820f046a0a541b290b7303a111c16285d9027601a405442958a120d143098bf9074e029c8ea8e1d151e0c34b2142359a4e1ff42fd86330c9a192427b8bf9191e4b0c1d386cb0b1a2b2411a8e1c841f01f4360800901da023c47f8bb522be490442d90e318aa0bcc40e861316ba0a5410742f38d862334bb284c4852b1c4c326864917f2323c1d381e31591083e47f80090d8201f45da820f068a1a4434782950c0a13dc3118a8f2a4e479a14ac8ff00121b0403e8bb5068a2d74284813720ba13b478e420f8d82002407686a311fe023c03e8bb5040a0a248af924110b6438c62a83450d861a4c348868d0bee17f430197cf229613dc043820f027a037c52284aa841f2ed417e81e93086479c5474205a2be490442d84bd09f6478434092a480fb002407686c1040a0a5419e829905120bcc03e844317f213fc07682890a4210a4051808f0d4614e440a88131022203c92087d10fde43043bb91e10de61a0434182d308fe03ac00486c103b6023c47f86a3041e0d9c54786150ad6060c15082ed16ba0bdc17e816b2d290d9e0f48b5d026e4432107c69107ce43a4099910c80fb002436082f301da0a5419e829901460a2410286030c42023c47f86a307de0fcc27c944b00fa1bb442e874d0a76148493c8bf880fb0a2427c80a30d021b2c3668c8f18aa532c5fc85210a76205440992410fa21fbc23f86f301d60b4c03e82a10306083c2b58615151d0bce0768295067a0a64051828911fe08143018621011e1a8c308836709fa1c84437874d0f42130a14ac08f01da23fc351829505120bcc30894010e410bce076829501460a24102808f001223fc36186c10d460bcc54796df104a49043fc885b23c21a0427f847a85e7076c0f48b5d09fe04dc1798811120214ec62a852113d22fe2179d0c10fe60bcc344847a852b081430185fd0c42023c00480ed11fe1b04351844d2c3a143c1fa829518aa60bc871820b10b62a3c92096de852b023c47f86a30529130e1f7807d07e50816102868f2ba6023c00480ed11fe1b04351869122421924981828901460d9c5fc8c8f0a421b2c05386ed10a621743bb874d07a314ec0b084f92a0d0d9e05182890c221c8427e886d10d649043e887ef2322478437981830d020b4cbe0847e852b18442b487cf10d6480a102c68f2ba600243608691052a) (q (ReplayFast.packedGroup 6 0x8d462c4343a24207dc302975906850d9e324864d18c22f64367852b27310d0e0fb8a6d0c0a44841dd8b9317b202449ea41ef82d607dc5368245068217dc2fe81ef05ee3cdc77c94e32b925a546ef944502a60d0a0fac1f714da05ac1a0824504ea0c2466f8ef71e6a17dc2fe81ef29c657247d98ddd03ea054ca228ec0868307dc53689bf137a04ec09c918125fa0c0417c816b06810d0e0b58ec28683091479a825b2bc657846b48ddd0122029c5c995d317b10cfe31f915c841f0efc19d41f783ee31641078c6d05e70c44883420fa5fa2ca456b831f18de083c63382f1ae1e50f2107c16b03ee31642ad8b2915ae205c1078bd910ee029c3a48de905ae4d4c057942124ca2e4c27c944729f10b5e286861726b907de0fb831102d608d412fc31f1ebd08d66368c6f24c23d7c43282f9214a471ca678c35216e2f62107d4cf102e2f620fbc27516522b5c60580f103d20c24a8281f582d639220f2c30d2d1209bc9bd951f25790026186800882eb1a24340867b01db505cbe49607229d025e0518c6f096a314a047c001006a00cc1534009800209bc9fe8008800b0fa41944001812e0004346913b000a07940fb8000800b03b4002808f00021a44346922b051205d4327851d046905d607680050d2248ac144808f096e23fc28e81f5011e03b400280010d2248ac14486c111fe1a3489d8beb0b4a05d20f2c0ed000a023c25b86cd000223fc36086a30d1a46d40f29497130a083a0f2c0010d1a46d40768005011e12dc36086a316ca2dac5b3850b1821025e0768005011e12dc23086cd000223fc35186910d1a079412f8289012e261429382d715d21fbc24b86ed29420d5c2d09767236a48ac5d142d791fe00140f286a30c2221ac285871e84bf12dc28c81f484a33a2423c900c83cb0004b0186a311fe03b4002808f096e025c1fd80010d821a4434682510512097cb61922b03c9097e25b930d041d094635188ff01da001404784b707f61b3400086c10d1a1464a47820f0c9e08d642f881309fe24020f2c6c103ca2e9a107cc87012e2fc20c5c55708b105ce0f4830d2229023e0b980ed041e0014047828911fe00040c5831f0d1a08d439e930f0bf6522430890b5026647cc29b92010b4a057211ac17301da083c002808f051208d4000818b063e23fc2ab86a30d221a3491591b5170a2cb4285971682e708d432380ed041e001447f861104fe1a8c2d8966f049e52d4420883d22f259dc5a687cf0fde496423986cb0ad61bcc0de926302e650949f34235800a062c000831f041e08d447f86110d461a3489d97d3161508d647f8611000a0004351868d291244ec11a97d3162108d634680010e7a18cc2fd80ed11fe1a8c2d8824f22f213e48a5420f841e0004360868d04a208d49868c46846b000407688ff0d8252249878c870b6208d2128d13b261a2faa107c0ed000a023c14488ff0b4a161c00086c10d221a341078235245646d45c496c3189908d6000868d22761b0c35e94890e7a174c2fd80a7257242d2107c0010d1a44ec00288ff0d861af43608691179e522491582f30ba6614c5b541f589fa17ba047c0010d1a023c0fa913b11fe03b400282d700021a348da930f01262f9a0fac8ff01da023c002846310de1d3427e84bd081d06ee32591c4811f023c1fd80ed000a12f429780010d861af436081bb09ba029c60b8e29268637a20ddc5212396192c32780932d020812047c0010d821a3489d91b501262fc2002c0ed000a07d447f8611011d062e000868d0e81023e09b91f2800b03b40fa808f046a083c00288ff0d7a2c24290825115ee2c240538521031606ec58c42518c22140421591b8811f083c0028b1b11fe023c0fa423584be0002107c8ff03ea1844002800101da1a3410791b5164208d4aa4420f8d1a03b400081f511fe1844aa48865046a083c2ab8691245646d403e8b76846b21b43fa80ed03ea590447f420f80021a34107913b236a2ef2107c8ff03ea1844076954910da1fd4b204205a61e42420fac0010d1a46d436088ff0d861af46128b410c122124b3741bbb0a24b0c0dac16b1bcd062e24384b909ba0bc204bc6cd06ba18fc49b40058d82025c0008005297630920b2c30129a9025e00280012df2025ca5d8c0914a214148d7409780025be400286a30d221a3491591b516ee5f64528400994c65a22002c0ed0d7a000432b88ff0b621b0c18f91f50ba64112000c0090002001452b88ff0d8230b4bf09260800b00040048005061a2c9c47f80090d820004616808faeae4982002c009000200145be808f0d4603b43608c2d11fe4984308886d248215a419e87f52c82309c14c91dc800b05944368001001203b4047800507861b0461688ff24821e3cbfc81830a1a4c7c43290f72e82295cba9809682cb00243608001185a1a8c0b241778d9a456204bc955164d001647f80090d8200046168611011e1a8c6138005181e4a84218886d0fea586c32d400591fe00243608001185a309c0bb84f9263e21b443587ef2c36002400088ff01da1b0461686110fea062c5e1808f0d4649042b483412ff220b4387898d1312155c13f865d0cb602fc0dd83c5101a00143be877f0f8e1d4c0da8c032aee025cb6e8c20836b1b3425d86ec831718e4128417780121b040008c2d01da309c47f86110d46281c5e1863904a220fc3a481658a1a) (ReplayFast.packedGroup 6 0x176a2f4c5e918491af66128bad225e541457580f11d22392c2a3957f1d260f2c6a64685827604e46128bad13f62a1ca9380911b260d1463d8d150bd35414bb58aea894b587423292970a222ef45b3963501ba452c28481390bea129417c83111b2e2902252cb67177a1cbc4618001094a2f7c1a98ab3068a03c474145b993f24a5c4a7447b8a6e056c23d85b90d0a119437386c104ea587435e8001264e4dac21f855f0ac217cc2fc813902760094004897913c64d642f446c18086011c25846bdac3a14ac360827508ca1af4c0e936b177a2d9c55980f105ae21bc438877321be431c0a585190266055ca0386bb09ee2e348808bdf078202c41a28dba8d7b14ac35e86c189f2142c86e8bbc8d7b587435e8aa7174646949a946bda6be185c94f871710de306c5708be70ee603c4b8090b68d1753bcbc6843e8d0b11ec291852b137226ec5eb90b7027204ec8c0868518120a2428c868728ae148c2958bd7216e2b5435889bb027626e409c918129de1aec92e8c568d0f4c4ca774685800253ba2dcc15b0a6e11ec2dc86398a52148c61945b982b614dc23d85290a6e056c342813917fa142c34385b901f62b2c0788e8b05f23a5a2dcc15b0a6e11ec343868517fa1abc28597a70cfe0eec27786970d3e04e431c85b9027658d401286c90d9e146462182df293e06bc16682f92ad24ada343c15b0a6e11ec34285b9027618e409c91810266143c2758b850c2e2ff413a86af0a161ce438d8c4310de1b943b986a1029600049df468588f619fc1dd86390b72535cb4290d92dd2117c27c8529170a2ff430b86af0e7246bc6218a5f0ca20c348b28acb0b6e30ea33fc5290a562f2a31cc529133916e6294899e88f7309c35785b90266142c23d8aed01e2052c3ba960a88f727fc2dc813913fa04ec8c0800129de09bc0008c270b72142c4ff813913fa04ec8c081330d5e313c28e84610a4e31ac5f986390a5a12dc36697b110d621bc3e887ef0ee611fc23d86f1029a03ac19e82d3011a0a941868a8921362ebc33cc50f08820fc231cc26f00021b6c16f93870f92136c895912905f20a9231ac4650db210fa2dcc7150b72535c5d78c270a1627f44ff9685231a46bc544830d15da03c416b886d10de21c4920877321be052c0aa81570c6a119485b86e709ee10fc1e080b1218e1464a0386bb288a31f45c68dbb276e158c8af463593fe27f4b42830d15da1c542dc94d7175e0b5c43587d1184e03c430b850b29be1abc62784610a4e3fd4977847f17e6146419e83450966122c1dd90d918fa56f4348869b08d6459431490ed056e0ad432895851c6d16e663597450a3a313a2dbc34525dd14de0ad8b570a6e16dc5aa815b16ae16e428785290a562cb4588981d0d522c0430b8b210bd31abc39c45b982b62d5c2dc815b16ae43742f445ef8c5e474a2dbc15b16ae16dc2f4c529165917861a287788b6f16dc288815b16ae43742dcc52b162116de0ad8b570a6f148c59c415b9562056c59c851d0a422cb49188b1082b72ac4a558b55268e2c442938b2d0a6e185c36f8465162252ac5aa930f23963f0c2fd84f9164242d4b5780a70d5e04cc38f88650eee056c07f84ab0962133c1b9459fa3020004350846b294e00922cdc0f11b6d161e24584911de115de04d809f0c46553a29cc6030bee5dca296c519068214bc8d945198682148c28e85211926312c9188bee8a03024498b8826898b114c21594a8898304849d14479a01e3a2c23b901e847f20e43a89628846f08fc2f4823686830d040f743678c8a0d9a1a1c2451f950d061a185111922143c5d58617269e308c1a097d316a50d061a185111922143c5d58617269e13e438f8865214a0d048e38739299e312c642981d17dd0d06649831f0682324a1e2d6370aee166a1a1c47919220d0c64983c530da308a23cc34319260f14b1a92dd3062308c1a98c79175610e61a2850920b50f16294852b189643745f74343868617ec8e64343ac6a13bc8a584f30d2e312c89d930f17de32141bc835d17de4b0c29392cc86831b843a08c9283df0d0c63681ef253a07bc1da834318da144c8a241ef86822b5c60586b703de2cec13384c105da286c43f83c518ce2e4c23c8c6f068631b48d0843918c230d4372846516265da45ec8c590c264d02261d1a123061f9a260c1ef03c62cea25dc28b092f1e8c3454341868631b45c78b9318161424536809103de2cec8848340878b11e46378637172607bc59d83c514da077c6d443c5972607bc59d8479068631b45c78ad704ce302c63786b7087230d430681e32c720f149a086cf0b422f649ca8c6088f307bc59d948b2dda319a237c6d10a521cca231c67d229d0cfe369833e868707bc59d81372dc6286c438834288b300042ff83c12e6510feb9d84f68873118436885e6881f1a5c39e43d98d0a19e433f86870bc10f4e1ec85e307a50f1641c983d2cdd0ebe2ae855b0bb10eb6617923b276d0d9e73483670cfa50521b3d16b0cee39a21a1d83b18150d063d981ef2ea62cea11ac59f0b360cdcb1241f7aa9e02620fac64521aa5f8c3dc867728c907be0fb8a6d048a05ac0f7825b1e7907be0fb8a6d02d609140f7855d19c2318418f8641215631ba0f7c1f503ee29b40b58341048a077413a81ef06160c7c637864506ce44845c996990f1208d492c8343014247f211ac61d0c3e))) (q (ReplayFast.packedGroup 6 0x1f9c4aa831c92bb201c46c85a506f6061c0c188f9030615742ad87e703122a344aac2572202543469a48f986f61a74347965491eb1a5434e8255232a48a2478c80711b20dec478811f19e123c68988cf091b323640c348ed93e2169450548d98b4220562f985f90cd9201e2d081870bf217cc3368807030e16842f985f90cd6347c4158cf90ac6540c6924807830e16842f985f90cd607542ad855d0ac231dc4038d2f0b1206c467e48078ab6277c4ed80d303aa1a5434e855d0d1e0e4c90c921129fa0ce2266c2431bb111fe2ad8243030e095c53d8dd9261510ce6ec9260884b16840c386950bf2156c2f9855d0d1e320c5088a0f191e169464b866b0cda40d4382913701a648ca1bdc55d0ac21d7ca0e42638da616320c3c8150ab6157447c82630a5e11fc2e989d325921c0437482df2a5a0dec1d08397073a33d446c8cf91a7234cc6978d25007e03f4661811908ee133456388071012061c3c291cf0866109246cc47f11f2156c2ae92c9073a174c16f870113a6156c60c8d391a4a11dc6fc447f91f211fc13188150d2a1a3c46c870312ba34f246cc2e10d2a1a742ad855d0d1e31dc69e928f09b2134419c8d2f0b12465467e447f91ea2052131c8f904c6241c4aa4263902a156c2ae826318ba53c4632426391f2205469e88ed05c24a3c23f88f104a6341c13180cf19e111fe40a855d0ab6257463b88ed05be2b7c4ef89db2a5a33e4259950f190650f4358886b0fa2236486584d5188253a4230973109fa0a0423f48d991b233c24aec8ed2a5a33e42b194e51a4925568878cf091f323e44e989070f3a15742ad85d30d2a1a3c383893712a3151467849378bfe1a6c27749078ab6157447fc06b00d2175a47cc8150d2a1a3c38288f5ae2a23b62ae88ec91e3156c2ae972091db23b42d885a3191923b62ad855d1fee3202474c6591a0d215606495b69057156c2b08213039e067a40ac81510aa2bb42ad8c7d0aba322416f882a90ab09fc40a8e0310aa33c446c911e90bf15140b548558ab631f4544818919f120562ad86950aba1a3c40a85d313a6215438348158ab631f42ae8c890d2a1a3c40a48558746175c678806902cd21262ff855b0be6157c1cc83f506a520ae29685a52e29209e06f952e902b1c1429685a51a79204e1d185d6902315742af83fb014e0d741bc8caa901b557c405c39f08b51fce1d083ae8fd72bc40788c2a8fcf2bc456f85a515cd1f5657980f118591f4e2fb85fd0cd91f1e78381431ae91de63bc8e5a8f43033cb47478b873e485a2c7d1e52306163a3bfcf2f1aea07e479e477d851207ba3bcc1451ae91dde30c95488eaf1e2c3ca4751849e3f2a3a7c76d02951d1eb9b83068e8b008c0d783728e5f17c4af346c1af16214a35ecf7921d51a2e2e785d100e514de29b868b11f2015c023804100ba1af426895bf0d7223d436088ed0e5e1bcc29294ab12291cbe22b85432cd11b0635c841f0a861b0235ec05900ba1af427146c18e4e17c4ab946bd808e010c35e45378d1623e4360961d11ea244436088f10d1623e4287850b0e5e0104023868b11f21b0436188ed211a616429b472f8d1623e402086c1008e1b0c476872f0a4e587447a472f8d1623e42a18911211a142c47846c38882107a360c9110d1623e4023804111d21b0c476841f0a861b0434588f90082011c476841f0a86011c02190dd11e223d428398591ddd1b0e361890711d2015c02e83fb085a115c840804700821c86712840720cd1b0e361948b12291b0e47486c30082011c34588f923f223b42958041008e47e447686f3a10241cc1ff8e308d870104023868b11f247e447685432916245429586c18a1a4232345c04700861a2c35ec46523511a2e29786388d0b1b7c23286c08c73017402c84de8c6b369c78f813f1d5517a632198568b731ae49584537808e01040218ee11dca0ffc6e24519872a0e7c20e44a58c9a0eec9ab866e800b093c002975e88f716fcb8f4365a6a65d1c145422b9af636541598d8882b7056c29b847b04560d94252852918991296252923f0cfe18e428c92970a2216e423588c306a614a42848c3b068a403a252c6390a220c3cc1892ab2a0a129428c98610b7314a45fe45198a522e12252c52915950d961158c95189e14742938c6b17e6309c28892970d224b945d7916925ba4eac18793d8845708ac64a89fd13fe11941b286b904ea528cbc6863486cb1b9c4fe89ff08ca09d4bde868b18fa00045768c2701e20d94635961d0a222ebcb1a80dd0a120d141a995051d3d0d96613852d08ca14845f990dd1626144c6448baf0d96519a115c46504560d9485b81390276148c4dc89bb18d230248c082890a320da635c94a286cb08ac291852b17ad08aeb0e84650a5616e425289fb17e242dc1b28139027646041b482f9060217a434283550c5208ac2bd94ee8d0b42dc17c813b07763094b0e8bad13f61194bc795cf0d0a541457580f1032631ec1a28e82832718a40c996168d0b00040c894708bd314ac2528bf1216e0be4b0e8bad150e549c048825b252235fa1b4d0b706d2589c342436986ca437485b981d077630942f483690d0a44bca828aeb01e2392c2a394db083d1a16b0e8bad150e549c0488d9a8bd30bec17e813b027258745d689fb08ca573c1a686bd150e549c34280910c6217a40009703032a1b640c085832c9a) (q (ReplayFast.packedGroup 6 0x1a542fc85ff0ab6157c3478c99005210940a180b529ca33ac66f8ce90b5e23d41128f6b19ce108467283532b0e337438483ff078633bc08d86eb0b5105a633780a11a4a17e42ff88e5109253942d788f5084224540b494f7288a23c429788d910460d02478c06b2a4923a669e88e91a6505a669280a1109223d40b489150bfe16bc2fc842111f234942d794e512aa04fc6508c9f11e2328a4aacd250b5e539465e8cc1197e23c61ff88f0922b23d4a7286950d36129a47ccc9d027e32e247ac55b119905a669288490b5e334c0508cd107fe05a4a7b48f1891614d41a0416999a217fc69285af0bf21084a728cd50d2a1a6c035806f02d2129c66b848b068123964728d2491db01bca7b48e58192598ca7b48b9825a059a337c8b90cde349447289368cdf34943378849909253da337c0a11a4a17e42ff855d0b5e108c89a866f1047208c69883ff1a5919be69294e50aba44d434d8695094e15a446c83410a5e156c692855f23760d421a0cd250b5e539427c8bc50cde0d0246ccccb11b2122c2478cc691b334ac24a8cc88ad3047c9d143418bf2156c2f9855d178e2f245e786110d5a1c7c43692410ad216842d185a50cd64a3c1a048b99172028469286950bf217fc34d855d19da32d446c842319ce44d42008ce529ca33a4a8b84a70916154c5e248e58ab6157c03d83eb268a560a46cc55b0abe0e642d7834f19d60f8c0a28c988b53156c2ae8be917c2168c2d493209173349406c94f700de03da411c401080e34a240ac6950d36204602180470959201e02093628fe7089c18e47e787ce145a06bc0d723011e86061911e8f0743848d0475580da059a3a1c0c32b6d1c660b58ce08d9704b4411466f8ab6157c34792e506a516be2ad855f29e50aa61548d3c899b184435695a9263d0c5e18b8c0f0a1631c218bc50509fe30b2171c4912b2d0aa667e85891a5d089614994ea83fb4e4c9cd947483a3004c888407580ea17cc347947d23d5061e16a924680eb07f40c3807503a254c411281d90cdd08962fc85f3044a07543364225a7f634720e8c1fd030e08940e882a905c617e42f997cc85c753dc11242a98ab615740ec85ae83a308940e881fd030e156c2af82e105c6576415487192b0e1b2a154c5f90be619c2112c2250d9607440fe81870e322052112c1d103fa061c2fc86010d3a17cc112831721a60c2415482b50b9e1c043a184cd0ce11d0e38081870b9e0b8c0ec80310d2a17e42ff869b0aba032c33495e12196447421089f5095a258c40889ae862f07f40e881870bf217cc18b85cf0e021334338871981960864b4744cd83fa074401880cd2196169c4c74317844a07f40ec81870bf2156c2f9855d2a0217643f9830d00d65a3c338422583fa07640e881870bf217cc11283170fe6483c3384317844a07f416f8318844b07f40e881870552089406584cc844b07f4a9681d1030e17e430085f3044a19c40668cff048a0c5a154c1d90bf21a742ad85f30ac21a3ca8087f305524f9433846cb80ea3472337d3fb1a3d16be1ce85d883a307441908d228b4f53ec66144cd83fa0b7c03a81870d2a17e42ff869b0be6157438084cd0cd2010c020804711ca27d448a8421095a20e44b189af2dc21ec218bc1fd05be01d40c385f311720c5c68e84cd85c6514a0e8c1fd00ea061c2ad855d03a207cc266806b0b4e555c16f831d19be17e42f987a101a219c22d3c5f90be633bc3d080d10cdd13360f9968f099a0c74148911f1932336c0fc8cd8899b447c66f41d183fa18042ad85f30ac2169c2d684cd1c0607440cf8291045116b60958ffe899b07f4300869d0be6089c26690d306120ad4a6d8cc51952056468d45a783fa01d4300855b0be615846778cdf03b2133418695010b4e068411345a783fa0b8c03a8cef03b2061c2fc85ff0be6095c33480ad0d1644740208421194a029c4b144cd83fa0b4c03a855b0aba0c7453d8a83151e0b7c30886ad151a1b2c3a186ee83fb07f4678447f839a06c2212c719196907f60fe837b023e3ffa16cc06b02cd07f691281870d2a17e434e85f30ce203440fe950d059907f62f985f90cda19c41d086950ab6157434781fd039a04b438385d883fb17e42ad85f30aba19c433683a101a20734a2985d8831f33c408ec549245d01d634a868f0b42201c38285a1030e2054212855b00ea320446c82d90ab601d44038c810ac2067c2d3831d084a201c2ad80751902158416c819f0aba31dc2d685af031e1a9453d930b03fa0dec34e868f054e133408e86eb02ce33a216cc1fd0ab601d40c3880719020dec16c86eb1a1220ac47a830d12a90b660c3855b0aba343468c82d511ea0c343f3418f831e061a0fec55b00ea32042ae81870b42201c1bd8c770b5e16b4212812311b207f490c818f84ae063a0fec5f90be60e7c335418f8aba156c63b864104861a944ee89d914f6096430c930b03ba02cc23f886d05b20b543c7913d0eaa07f41918783031d23662ad86a5030e0954bf18a7a80eb10942ae861111b2090c03a8c8d235a55222d3c69d0ab6157434782a30fce0b546844075900e23641bd855d11da10943568611244a061c32b869d0ab6158434785a711e214bc4ae88f9281e20ac9f281cf054a067c06b811d03e6460491680751936345c93093a7079656a247cc95d19e6201c46c837b030e23e44aac55d0ab6) (ReplayFast.packedGroup 6 0xc401b806300ca0ed428783f30c4e43444d84891886618dc33c8247086e19d43d587170a1e434446347ab806200dcae083f08e2f182c018803710f621dc3fa87490cbe5e4421484f907e119e62198657086e1a1c2db88890cf252dc43b46798866195c21b86870b6e1cc438b889930ba45ec4c2867911211c5e2198657086e1a1c2db961d21a22272343c4370cea10cc30586870e2e47a44454717886e0ed421984370cea18dc8a8886d0fea1c5c30587ab06ce23f4477862f006200dc1fb83f309f210a432d80f125e61a0434192ef0ac60d923d5c8c5117637ec4604717886e29f435d84330c160d9c485843708661b2430586750c6e4bca343c4370cea10cc3058637006a00dc5508247118a22ec8a7879110da23f43fa86272c8e160233ac6a30d5e1ab453e89708b6f017c018803500c618bc0f48261044d10de21985b70d0e19d421b897d0eb221dc3a4850d2f2110de33a85b7086e1c5c3be46758b6e1a1c219860b0c6e19d449847178d0e10cc3058c2f0a0e219438b90a50eb208f48b689e70da2268c295981d12a51a1e35286af12f916de21b84330f2616dc49088bd0d0e21dc11e916d23421b44494891f0a56607448b4687a96e10ca2dbc7930b6e21dc3a48c2f05ae23022dbc4330e6208f48b691a10cee1b442db8967132e141c305805f001602a44b08651058a10a48bb45b78b6e14ac3d58975127e157434347ab88665c3c61745b78866182c1b385b70f5623aa479c0f11fe923ae21988ef185e2194852886d0fea1abc305871722da480436888f3049e50648df85a1272a23aa462c4330c1618dc3c9836711de242c35786758d924bca2dbc4330c160d9c4734437886618dc868860b006a00dc43d88770fea1d24a59891b08624a844ff865b0d462672219cac9086e185c2db8037086619d446292432efa25f2462c8c50b6e225421985b712e210dc048926110da1e3c21b81dd0c2e16dc1018189118110ce46284370786015421987151359015602a800d00160044be5443384de023c16984370866228442780910cee51aa219c26f011e0b4c2db8433048a2252462c033006a231400089b7061a43c24dbc8c5006e4cdc21b8617136e23f432286ad25e61b243c9890a936f10dc4a2c61706cd231621b86170b6e19d48f485b70cea191421b8617229e4bcc436886510e21b243c790df128a231448549458c4600c401a81e9295a089a33ac6b1118116ee368851b0ce910de2db8945086e2b245478035006e26dc30888c10d6225c492185810b7625f42d089750d9253fa4dbc8c10d625d5438a86c9136d2b5e324847a936f2a3c056897c886f25142db8ac9006a00dc5478437112a23e418689b70c2225c24dbc97124d223ba1b3c1e306cd25162db89450002246c53e89710d5a0914550843311de0b4c137808e928b18642db8ac911821914358930b25e621944db86d1214a25144b34ac98b6e25e24dbc8c121ae219485296cf12f9253630e85ba8b6f16dc56448c58e2a191446281e323ed231601b924311fa22ecb148943111516de2db8031006e60ec436886524824294bc391a10d92279ca6786d112a6268cbb793952faa24c42d0915f13a116de4628865214a16da4a1c6230159231661786af0e2a4c2c54780ac8b6f1e4c2db9787128a1b4446245b78c8a00dc9218731128a5e1c8be86810da2250c4c9891f0c22141c2db4945a342002c02f80a9219e148c2958945136e09a44a649458f6a16fc8fd8945280e134415c870a95931914c1d8865214a43dcbc3917d0d9214b43c988d31072056a2ddc035006e16ea547c6210c46223a545c03724861ed44e44a8581e222f2508c3450a0e2842541c9cd125a1aec53e45b5a1ee42942da4a81a2be22f253fc8b3122a228253ec035006e189c2c24a6d81e2234a531c6370cb929864fa892c948b187cc25477f82e21dfa520c3451fa928d67ea83cb1b0d287e31b9186937f00d401b89be94234d9c91d90c8940f069c3da4a05806e275c92189f893ff1ab495049fb8c3a16024fac62b006200dc1da851307ed1786018803713ea22242f088ca93eb00cc01b89f5068a03c474f49f5806600c4450809101e235524f9c03b256927c66d990630796420a4f4c51f0bd1277e7298d71027e3bfa4eecde91d96054c78349d99df24f1c76149bf8d764cd24dec62f044d26e61a280911b011e661878798935f0b5473d49ad863623e24d5c8fd122a243a4cfc26d011d26762d0858312e12646505898b00c2018c47182e92e4e0b54030805f0066059c72348318aae20c43c49284931f1acc952498d86e612c24b1c035006e189c4b14985916e146c44e4943935600c401b976f1286147c14c899092c75ac42c086bb0bb525864b0852b0a4e26aa4b0c95f0a52250a4aec6e7000209b4b6a4679806200dc33c49558c161c5a48ac6bf304523e6000826d27f90d7e19780530f8a50bc1af48f5839a0e5c2ca85d687230e44c0848f1a7ba0004ab148eda80a145a472c8e5209e0ffc82448e5880e100482348b984320c72424c0a1067a169a403c0310ac2157c403466f8a8e33c22d7c55d0abe56e2212c3a10849035e02180d6814302846788d25196623b49b045a981a2059a212c55b0aba19a4904434188c2120a112c6570bad05a606488b8814334942ff869b0cde05a4050951d09e9028666780390142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c3c98437049e183c02f8063030e09841e38645086600c401a832d0c5a462411389ab03b617f434386090d521b6cb5f87bf06510cb63a88437049e183c02f8063030e09841e38645086600dc53f888911160cb4adf88951482223a196c7ab0c1200cc01a80371f1639bc7e282830ac60cb23a8c437049e017c031818704c23f2421b824f00be018c0c38261086600cc01887890f0e1d444d54789886e093c02f8063030e0984019803111761d4673b8d870ea204fc17c8f0a8f0f10dc127805f00c6061c1308035006e12bc2b344378c1e017c031818704c20f1c48a8035006e273421b89050f32462446988ab0ace09142574437878e24540c389cd0c1e1ae43c388d30d6a20e413387b10f5e165c92087d10f461a04363897914da4f0c14582d3086e457c53047878f26183e1e381870f0e1b24bc3887f21be1f4c3c4860f0cea435445547898fa61e1c02f8063030e09841e38035231222ac9c1878911a51f4e3c3805f00c6061c13083c7122a10cc01a96450fa626ac8c488a127061e2446547d38f0e5914364978710fe437c1e38915030e5d8446586752d6a22823c3c063030e01941e389150bba017c13080330a5a2744127868713ce15743c397870da2268c9ca895313ea25744be893108ae235c078842d1ce51e2618788f88f0f061c296824f078e24544e8805f00c6098401a80370c1221ec3fa84af2cdd1a1e304864523b645c48d0460f8d92061c482859711a50f1e1e3818700be00d4031860f04c23e4a307c433030e093c4fc43c78866061c4fc824f0866061c4fc805f006600d401b80630d0e098473b879311be0f1c14188b3064a26fc3df89d70fea18242578a62878f1a1c219818713f21914388805f006200dc03181f303ba183c0c4825d13ae3f546c38d050d7619e453e883f126a0f1c41946878866280c343878711661b24219818713f21914b2293832f0e275c46f887b00021fd433c47878866280c03080632d660eac487830d11be0ba4384c2d51f811a1e0c3805f00c6098233cc035006e5ac42c186072c8d165e1339638875347dc3c44187830e0ea4364847a8753061c12283a90b2e10cc33c8801140519e63678597030e07cc30f867929261e4c46846798c3e24542cb818703ba07cc322800b001e27444f388d70c2a157432488f9061e242c0f896672835165e0c381f30fc609140ee864508661c4401a93830b2e1b3c33c89150c3e1a1c4e889e70c2a08fc0c4855d0c9220c44858f8b1f1a0e9417b86048d0f187c48a81f30fc600d4a498f930312272233cc657140627b450287b52c52069c3c492590645165e0c3847b848a0ea68709786830f10cc1d48597030e187c47c86870cf25acca95824303d211ea33cc3a90866165c0c388f90c3e29fc44488af0d4e1b243f186788d0f0ea42cb88f90d0e222445786c184ce1b24b1c468787525acc12186450866165c0c388f90d0e235c364978710f644f48b081a700c2475c175861f0e621ca4346869324511a1e12183a90866165c0c389150c8a099c923883905aa58e43d88a1b0d8e1b44367913d10fe268c4f393ed22c245f40d3924b233657cc4a984012039061e4598a032d66188c121952b11f207a446f8187121d165e1d484330b1a250c459458d8c3e126e35c8728875310cc1d488b30c46126c0568a028937188c2198031006a1b241d5890f03d20c3411388df2f0e090c16a921287571b240f1849b2f0d0ea6343870907520eaa2a0c0f11ca9104e031806105d200cc01b890b117626bc47743ab86220eac121841308f7242c45d86c905aa484cbc344138486078c32283dba83e0ca21d5c61f122a19140188035044e493c0ed85fd0b420eac8fb881d07b6232c4fa8a8111810f6e3228033006200d401b82672c721b244e883db1cd635647508e5b0aca53b4a0d982f078e24c21edc0f112f90eae219890b135622ec36486a705aa1b0437743a98e120c4430f8031006a019435c984b07b60ea435486cf2f0e21f443f874d21be1b6c3c18243044e17f419382430ce210a427c82d30e0e12cc3c3854111ed0ea6032861f0e121ae4c2583db0d0e2454018803508f6089c3e985a113ea19140f191f7103a003c03181b108260ea43678a8b1252457c4ba43a98c8a078ca0d91f7103a009cbc3963910f619f4133882d117a220446588d107560ea42b5858d035209aa23dc1e300ca187c35c984b07b6543c48a8645006200dc104847b0c9a5dbc3028413074a506a23dc24303c6187c48a864513ea104ca0d83a50c0a198c23d963904ce22f41d388be88f719140f1941f0d8e53d49054413801e018c0d8841304ce58e43678a8b0c2624a2209c8bd0c26232a1edc6490b7e493436b87b508f6530c10487030b2e150c20983db12751c2634388890c3e1c24457984b2926229c8d08877218220e444585110f57018402f8033006205c47e7936e8e131f8c2198a7f0d0e222435a861f0d9219e616a978710f21fbc33c46878c3e19142198313061e1f8c53f888b03c647dc429826d0f26023c45782d30d921a9c33cc6ef258e168492488a68ceb017c031831304c25aca21bc5a10ac61c24259848088671a1c13a8433086e19d433c808f05a64544438824f19c51c5e01a80372de119e633c843311221e443058637048e10dc33a87ab09f25e4443687f50cbe10a438b806100be) (ReplayFast.packedGroup 6 0x22ca115c033006200d46a98d771b060a0c119822a84631eac11f823102e227e430b83db2b8a2414053800b00be0014055823f00c62004130800b00be00140558061006600c4b5982f902ce372a400c031006e38341e58d40846308fc0b887ab13f2185c1ed86b100be019400283c308ae178400580ab014e32b4118929f10ca01f4482831f1c1d1f4e11f805f00ca00141e18457001602ac01a87d28f57017c032823f000a0f0c22b842d0f551f4e0538dec8f5708fc02f806304c2102e1278fdc845f18341ed870f0d6208bc8a74231806200dc70c83cf1a8508be216860d0c8e0e9c02f8065047e00141e184570bc2002c05583db001e018c43688650fca1fd432f865b0b4208c42058cad06ae4bdcbb3822f036237ca118c42d0c1a00cc01a823104664bdc67d8d21197633dc15982831a15001600285e1830e08fc4fe8171141e0f6ca1e886d0fea50642d0805f00c6098401a80370f56276c2c186bb0bc11eae0c38171141e50f443687f52832093c36ec035006e12ba0b7c60b2b8900160b7824f000905be002824307b608fc0b889f902de14b412282d511561b7448285b7125a46ac85746dd87b608fc0b889f90d6200c401a95c52c1a181c30b84f9044e14e4496416f8daa552c11f817113f200141ed8245115626fc4e686112b8a0c7c4824005847e05c436e89f900be018c130865307b60184018800b006e02a40b791552d0e0ba4501893505aa18347de8d7d079600120b7c05f047e05ba36ed15507b6017c031823f04c2018417486dd0f331c2429646dd87b650f443290f71072584432983db05aa424c48543db847e234c127805f00c6098400580a907b622fc209c0a71c010f6e0c388e307b644ea0b7c06304c201840b78f3c87b7061c37088e2878f0c64b59423f847e061c47186e1047e061c8da88e285031b748da423f830e08fc4c8823f00c6018417483c705020f6c4e8926110ca43dc41c94bb12150f6e030800d001e00d401b806307b50a0616a9847006a00dc20989fb08260b54140806100be05bc7a083270f76430441c831f11f90a0616a86b10e1e192c0198031006a00dca4494bd1f2a3fe46878d8b1cfe264c49282810d9a0f2c85783cf1ffa21ac80187ef109a150c85684892009104e16a806300ca52243e980331cfe00dc7fc8061001a0044032894d09c60dd48008477021a3b3c4b343c780c6018411f82e902e200340078035006e0f1c4eb83db8c3a25342c281b10d1a1a4c166948902190f1e11f817114060b54031806105d20f1c45986232976243c1ed924f0486491a1edc23f02e2280ca5d890f10721ebc2d083db291226a21edc7ef0d560b54b6543c7806a07cc12281890fc63e2211fc171030e00dc92183c7141e275c92b80ad0c4622cc11f831f121d0f1e0b8818724aa262c1e389390c4202b21e3c18700c6018402f8065006e490c90c81711422250c45b4287a8ea062487b828682e305c41ed806100be05bc7ab417188260f6c030805f078e05c418987e3061e00c444582451ace02444fa88e68eff47d4b5c82b3133d104e1ed806100be0f1c0b8830f001a002c09e9780878f104c1ed806100be003400580650efe1e6437088010f5627d489d845502de04f41e347ab80ca245403185d900c20ba438a89ab121622ec35482d50f5520c6393862d0629200698784128f571694803479980c601843bf82e90826003c370909304ea0c7c327949c8eff1dfc209831f26ca104a3c4c0330062496a3bfc00b001a04f4030805f07b605bc20986d500ca52bc89d84550efe0f1e0198031026e396471d8d5f078e3bf23bfc7151356239c47783451cb10f1e1e583c68827061c1ed806100be018c2098a0b0efe238c17482d502e23d1a3bfc187171e22dc1ed806100be00c401a87e30efd104e0c3898b030e24544ed89f50f561e4c1ed806100be00cc01b81712e4e39321edc3db082619d630f8b1e8a2b239470c8e1b07fa385a209c187082614440c394ab13fa19d41ed95bf12721ae402f80630e4e18b445b825d048e145233ac915030e018402f806300ca19d21edc915030e018402f806300ca0f6c33ad4ab2431183e000947887b7061c1ed94ab14151456018803713710f6e1ed87e3171e14522f0c187132114560c394ab13210f6e0c383db082752ac4c543db8a2a093c12285110d4e19d430f872700021cb41ed891508260c4444785090bc1104e3538515049e091433a861f00ca2454031860f0bb2192433880610a221c9c00082e907b6061c20987990f11104e0c380611226104ca4495ee8f3352acb9347898d4e00cc01880370f120b547588ea11ab20f3c45e4789806600dc73c95d1068a22f233ac035115619d48c488d3120a5e0c4bc460f830e19b4927864b116d145648a806300ca183c28a87890f32187c3d5864b0cda1f4e98785d88f57061c49c834513151e6603180650bba1d444bc834512591e2601b8fd48c1f24540308033006200dc031860f0c3e0f6c393800105d21e246c08e71028a3f4a3c4c78905aa22f41a288c08f1300cc0188e6d1afa3efc1e783c68c1f061c03180650bba1d444fe860f0b4a1e1e98789e28c1f00cc0188d850c1e39d23a8c5b11fcd183e0a28fe0886f1934223949a8867155c2ac89d7129a27b21edc5151cb90f1e542891a830f191421b824f030e0cb60f183da830f)) (q (ReplayFast.packedGroup 6 0xd7a362c22903d607a409e46ab9b2207e47cc468385f20c6219fc33f0cf7460c8bd467989a2152a327c64f0361197e35792808bcb184cb94423f8d5e5f4a043c087047d08d62fd82348bc3031cac6446788ce5e3a13cc2792e9116de00093388b4b00049934583800254f2151c00105450a9600082a48acb000436245578002503229cc621306512be387971a895b1ac4b0644858da24c2223ec61d28ed110e35587a48867142c9774421800a0e8c0eb922688270cd4ac3440b80025502201d0b92dc90fa632684430c420ed428990dd2d420fbc19e80a12896553c2108103119a5dd404c88c287b71d2486082672876179417640ed8da203b21e3d73524da51a2192c0470086119436c84ac854f011c02184652bad0a1677183ff1dcd09ae91594d7076a5874975920d07260e5489183f10a9a18bcad1425d88824aa420f944b288d08fe00281ed2b9908c6c1f926f088618841d8864d0abe15740509585067a1084bb794dd27d508be002983f24de075c221864d076249e420e96fb018a0e5c88e868f0d361a541d784d724f612aa115c2bd0d41082600082a683530014aba418785c2502a0b9d5f10136086caa7417193ee18b445440ad8d4242e41368318814b01ac03485da812b001434b87032b7a076498d408f858e4e24165407d8d4a1ac48cc4065805600a46a34063825223c2030c2df000209d495b82a7061a3dba02fc0052f1a5b5202ac0d12b6d00de31781eb012a089a01acfe32cea36ba019c4850cf611f2018c00500e648440eb8704804f0014069910524221c12007c61d0b8a57b2006c75f0599002e002804324710016013800b006e0014007888b266e003447e4027800a09b404782d3064e4914ba9400d84da023c16998470019003e0f9800b000a05c44d6400b801a00140008033006a43c41868187001e22dc30c800b12721434ba0878f002321b438e400b8016061c002800f000200cc01a90f1061a22dc12287e3001a018402f8031006e018c0328a7d2ede48644fe86ad0c7612bca5a400b830e003c4af800b00be02ac0028001006600d4878830d116e09143f1806102ce029c6ed400f800a017c0308001006600d4878816700221b8418687e30062003a008c005000200cc01a90f1061a52ec122824f1155003e6b38e4519b61e240a2932709d63ce2006c171001a24d40028011000200cc01a90f1061a22cc0488245001e018402f803102ce359a008c171121e0014136808f05a60c9c0b880050f26280c0068011004e01544eb86a7126a184c21989c104da023c16981e30f7a1eec3dc87ef218201f496382ed12b227b434186ef0de2168425c93951351009e0b889c1001e003449a805f00ca27e422e843108150046002826d011e0b4c0b88001002222cc122802713f218ec115867907d20c92013c171030e522c5074011800a09b40478171030e283c3708793001e004401b806300ca4cdc11589f90c96188ca44873f249e494c15985d906e24fe2007c7e3048605c400288f9061a5ab4487400d82e200140008a7d045627e40068031006e5dbc4ac800b00be02ac2098171030e283c002800114fa08ac4fc8621015a0194031800f11f20ebc32587e304124482007c171000a000453e89d7030e283c11589f90c4202b4501877f13da169401880372ede01940088373001e018c0d8864b0cda2564005805f0156155c443827f0066009c01a88f90fc6418c7d38e3320ea36cc75a8fb9061a07cc2b280a5065e100c0d4890f04d604fca8a40ad82e202b2006c031006e05c4002800114fa08ac4fc976f006a090c12288b302e61884113860307e61134a76817112b2002c02f80ab006600c4006813d2e9908ae127817113ae195c02f806300ca08ac50185dd04c21d42115c793000b05c402f800b006a018c11f83db000a02ac1158261045e168411889f912b224d438b825d049e275c4598189014e37aa118c22f0b4208ac2f08035006e08c414289250b06160434685f10e790a161158231047e24b4127822f00be018c13086dc846308bc2d0805f00c608fc1308035006e1c5c12e82311156228412784ae846308bc2d0871707b608c412381dd000a50f44368791227a4d444a4423184ba08bc2d0871700be018c11f826107b605c401a89cd048a0c74acd422f80be018c11f826104560f6c030822f125a09744558567048a2a0c1748798845f08bc02f8063047e098411583db02e20184032824f046224d412e88b30ace275c4b185bd05d21c24501425d80be018c11f826102e216dc1e34231966e50f2117c22f00be018c11f82610016001405583db02e200cc01a824f1bfe39d47c882832c223782117c05f00c608fc130822b07b605c4018803513f224b438b89cd0c22159c45585b70c5e089c482853904ce13e43589794845708fc02f8031006e018c117822b04c228d2115c005045608fc127894e845f0014115823f129e093c02f823f00c60984002823f00be01941e184571fb908ae117861b03ba0e9c2f083db047e05c4115842d13f21c3c86b886d2dae1e1a115c05f047e018c118825d00ca00141e18457001602ac1ed8031050a1f4c0fc822b1a850a1630d81dd00be08fc031823104ba191c1d38065000a0f0c22b83db02e200cc01a8d031ce63e3c680828510665a4441f886d0cbe453c4fc422f846208fc0b888ab045e) (q (ReplayFast.packedGroup 6 0x20bc40c91f10ada178c0538410876318fc017802d07622834367852b0e6621ec920843c87630ec4a4489f6890700b4017843d8ade1acc4c044338b42255c06b85c507a70f4c4fb43d78cf6212a1e9c3b1141a4fcc1ab835d0092269a1d8c63f270e237412780a726ca0c7c48688390f6244f49f643658c7a0d7429287e8847700b4017802b1cca15e474e404f805a00bc82585791f450136220961d0476040c220850f2e9e512c361404b8b8a550a024c6d906c5000e024804b009e0134017802b25ce120c265868110121f34001843d0b46162a145d14b12c905de24584930901053e017802b096613442408461134d0526016802f0b4615b206bc02d01ae27ac0a489b50a22053c4f295bf124e4b74c2589c70c5a22943a58972829f053c0bb8926829f053c4f786c901ae27ac016828b06ca278431b83b10d5245ac43c887f0f46437cb5a8ca7114a0c4c46743b1829e27bc06b89eb062251cc452436581ae27ac0a489b50a2200b4017802b0c3e1c9c4b992dd0002142482e8eb11f4a160ca9d95348517035c4f5814922d226d20bbc0d713d605244da85110c561cb40a789ef0d92035c4f5802d02ee0c4c18888cf0d52099c24b8ca682ef05244da961d132a053c4f780d713d605dc354830f119e080616a8529214d05de4528149136a58744ca814f090a27ba0a4c14909fe25ca0a4c14f13de035c4f58177124e144c100894b0a3e05243b58775214a206c4f489e5148a2784217853c829305244ca828b12e5052606b89eb02ee249c2898029005611940a490e8851708044a5814f13de00bc01584b5006656743f8420181ae27ac0bb89270a26053c4f7802f005643744ca86d10a3625cc25a80330fe242948e083e913c105de0a789ef02ee2794100894b0d920f0c29780d713d600bc0508029005a25cc14587f70ff249043ec885d276e0f4c8f089c7085210c42d086bf0c4a43b44f0957b09490806014802f085627a48a483d282ef08043b88176829304cc0a4420181ae27ac014802d005e49043ec83d3085210c421589e11296187c326866b12e617149db89c682ef00a40158150829f035c4f58029005e00aca5589b5029e2794a5786d5124e44ec281894b08560f4c0bb87dc829f035c4f594ab136a053c4938503040225cc145c02f0056028c019420181ae27aca5589b50a0600a401593e082ef1dd40a8414f81ae27ac0a789c70c4a1afca5589b5005200acc10899512e613fca9b876f02a1053e06b89eb295626d44418029005a00bc01586a702ee278430f864b239625cc4ca84ff04021fdc3fd92410eea15c49db814f0c2a249c09988a5076a144c3a8417781ae27aca5589b5005200bc35394690b6220943e792410fb6210442d96c702ee252c4ca90dd304213e4493843107a507760ef8267005200b401594750f621ebc3c787a304060a2c33b941681af035c4528619005200b4454914f10da1e3c0ee820283ef1f443d196f30d120a2a06bc0d7136a00a4015850502a21dd4438940912e5035e0fb86a903fe271c0f288cf0d62035c493961d132a25ccc1d850b08c24bb4b7940d783ee1aa40ff89c703ca233c35880d71296185c8a7886d0fb214340ed41f783fe271c1b288cf099216840cd862903c6035c4a58647005e0284014802d07ae5cb41d8886d10ca1fd425791f72832249c4f789e1089a192c3388f9903ee35e21ebca1b10e20ec6c1d897286cb00b401586b11072099c3cf41ff8c22498491d81fe83b700a4017969680231f6400840d792e60eec0ed89270c2e035c4f0864d005200b4017802b0d5e142c38f886d10d649043ec878f0fa21e8c2b883d307ae120c4e384290bda1a24101828b114a233c20e957b266d076e014802f00560d944b986af03b61ebc3d987d10ee60d040a797eb1329076e06b89e1005e02840ed8619114a205cba986a883b725cc357836501ae2784326802f014244840ed8029005a00ac38f886d10d621943c787d121ee080c2418341114a1a244ca8817216e5b4435443658a1625ca0ffc02d005e1ab42b840d781ae249c3058029005e00ac286871d10d621bc3e88773029e04cc86c897308be1abc24140d7805e02840ff86a90c160ec406b88a50c5e220c1b389ef0ca618140f381eb12e605b435781332ef2454206bc029005a035a0ffc1ff10da22a48a841ff91521e3c920860b005e00b42b889c703fe22940f288cf0c1600b4017802b12e610cc285868906c907fe014802d03fd22a6357897281af077c101878f10da4fdc4b94005800a035a3c5c0050f15209e00288268d170014345459f800a167a22cc00508b11af600286bc914f0014a6f4165800a0592450c005134915f6002857c913b0014b424899800a3de244ac0051d8d22460028fba911f0014b2b488b800a470a139c00504e52226002963e910f0014b1d4881800a48b2434c0052441218600295d490a70014ae7484d800a4842419c0052aa9200600294d88fc70014a6a47d3800a44123d5c00523191e9600290a28f3300148f64793800a21a23c8c00521951e2600292348f0f0014430477f800a49d23afc005212d1d4600292048e7f001484f4717800a467a387c005231d1c26002918a8de300148c0416d800a05b2377c00522150096002802480e70014039437dac2a0df236ec24514550df636d92b705f246d4190435f86fa) (ReplayFast.packedGroup 6 0x471c52d84d1280e4e1c8808a19149a03c418e8e8e8763293427f932c87535eccc1d436594ee0d943be80a318fd0d96c278511147e03748a585ff12ba2864a8280f10a563aba1a0c26d05be082219fce8d05063e5a167c06f26790a5e0e981d904110a368b590c527690a2e0f395ac84d7553c167426388ca035a11dc5f50bf60f7caa7957e8407029c51341ff8ab61aec35041fb8dae16f40fbc6bb0e0904be8158f9b0ac640fa013c6b90b7e4934a61970d24161c0c1cf812f004d0776466825c83b719f48a841ad838e5bfa0bbc6490c3e18120b8c1ad0b865eda0a4c6e50ca25c348cd836f272a06bc0e680d70f4a0ef498a84270742031c041807310ea47fc93b86272b1d035e9ca919b039a06bc1b786e50ca25c3445084a72fe2042c09187170f16109a056c029005a00bc0158e671a920fac731407b8db21344944404f8daa1c1a026c5c50991004603d813c800702b40018011009a13e4285850d1232035cb0e896506ba0fec016802b03fe25bc35d814913121b54915826b08da3e8c02782971d4d05260ff896f0c4e1aec06b961d12ca0d7429283d70b1e16840d3857f25a61aec1ae802f014200a401581f511261b6c24180db1aa20874742404d8a16143449e891903fe25bc313804c802302b40018715029205c44bb8177127a004448c850f076a1134310829907ea0a2c06b802d0056121c1ae81031f423a8c80b821d053a0c72008c6170022076a0bbc02d005e012c266896e82e300a4015860b0e3a21bc3b98150829300a401581510eea21c4c1d40ad800602b4285897a815b02b44978029005605443b787d12456117c4bd86af2de502b6014802b0c2e14340a8877510e21c7c357897a8007035c001814912f6035c001814902e218b430f8625115a14b405689ce82e352ac504863d0a2205c44568177125e1cb430d8029005a077448481df0752080a0eec02d005e00ac18788d50d6e14240fb87d682ef52ac504863d0d9e1444b0e923f134205dc484830f11aa14a4399887b25ba1e3cb1489ce82ef0774c1388d482e352ac50486cf29562824288872d07ba235435b802d00560c444848267097505260a481fb2b7e00b4017802b163e17d4316861f0c4a05c4446889f0d664edc2d1881d104a1444a55914b214a1ff43fc88b5112e47940bb883483f70524449814f8c5a2c7a0a4c14f0cea0524adf8029005a00bc11d892b04a607ec3c687cf0a2210f496e892284771ae4a43802d04761d2c28892dd03e656fc01489cb11f6094c187850901f236ba11dc1f305d64e1c18a41498292053e0a7867512ed053e0568a9512dd052626884b32b7e00b4017802b02921acc30a8571104a1f6c3fc84810066117c23084f9123a291486d899b07a625020a4d5bf152a5d94259802d005e00ac4918149148a13e401987d10fad052601789cb04a63f54014802d005e3e7cafa8da28007035c4428a01000612cc2688981134e1b4c0a489f7047622c40a789d5009615f44ab8a0d06ba14948a6880310fa1cda0a7c981005a00bc35986150ae24a8c0a7423b81ae13444d386d309b2136c44286230476255c1bb835d04c60a343c482550cda19ccbf4864b085224cc50683a70a4a1cec7eb8233067d0a3622882570ce5098e44284db0476255c4c084d1134e118425985a10ba21a2c1b2878729f2192c506423b8c46112c34590548293260426889a708c212cc06b802f014200b40158149116208ec43d887924821f4421e848113aa1adc46e84c903361bd40318e6a847713444d380d704760f544ab423b81ae13444d386d31302136426d84b307f60d741bb823b029e1fc43f6828c8477260401780a10d461acc35b89d511ba132437a9563047505264c089a701ae1b4c0a4895706ba098c3c68ae9051b149c8a6426384a600a401681fa8293094c014802d02920f52001ca0101ae0ec40018980829321ec3c781fa815b02b4a369498815b18240a44003940245545068263134e02b44ea80030d0e27dc31197ef24a5000e4ea86b3005a00bc45886150ae21f3c4208003293227da001c9d50d6600bc01688b10c2a15c441287f90fb620743fe89a714024554506863d07f614bc22386792c9213e449980032ded02b613189a7005e02844ae86bb2c3a1b6401780a10056012423280db2af602b47414263a2aa283431e8711005e0284015846107aa21ec43c9241105a1fd43e887a3086627dc21e89d50d760a342e585cd0b42098c8c381a7116218a436d848311ba1adcb60834104ce13e448694a3092615e48e985091265124e31489f7005e0284016802b0b0a4c44b5180db22b6093c72f44838db60b7c136819b059a5114104428d8d7600b4015972b30b62374169828c887b1acc84e4433805a00bc025864d13aa1acc9db856f12661684a5e43d5a2aa283429491e48763255c06b83b107aa269c21986db087a1aec381428d8d6e0a3221ed72b11ba1b6c4ea85a313ee1c2c169843d236a45ec506443d93aa1ad4016802b08790f5621980d712ae18fc016802b07aa27dca44870b0ffe283416986a300021b3c46e852b0e6610f643c87a305190f5621980d70b46275435d87fe87a700a401783a70c1a10b41ea43b181ae255c1e983b113aa1b6c94443b1890620743fe884b0762269a219c0d712ae18fc017802d0b4210cc4ea83b1134e0d74293884b1052)))) (q (q (ReplayFast.packedGroup 6 0xedc99944afa51a13da150c2a5095e0a8240cc2f90635203e13682a490133b247c181551e091bc601d86f090070e6caed47fd80d6019c27147fb8746176c03684e28ff301c40c684e28c9f05e432747f790160fca3eec1230fb91fc6350821f006e21823f6c3190f2645ba3f4c1d709f5086e03f809a8417082c10d86048fbb0434370944e8fb717d49a447d78be2477a3e6cd692cba39221cac39506ed087e106821e8f4704fc6b7479f8c5e0fd20d1c26d041105ee0bd81a28f3317d4b854283850639223c6cb2b2cfe31d23c5c21304b500be015802f0052353a378c03f0de11d2e3a58e350226391a3bec65715f610bcbff4775818a02a4057801d010a0dd4c3347178e2e1072016c02b005a00a46a4477182aa3b123b7c41f072a1dba38ec71d1bc51dbe32984230ed7107c1dc83748ea301140e4807285073cfc1418f2a8e7f1cfc71d474b822e044475f44fb808213ea39fce3502a636da39dd34727990e0e39d90830706419a39dc38d06fe41d205acddb016a359a1e9c6db07a51c7676281591ee91c660aa8fe48e13223c19d43e387c65532378c0391b8502de05b80bb1a7d1b0e06a810485bb0b7400546b38c521aae35d90ec8d130e5424f812309c91a1e24889988d0304b4abc457b8af60d5233ecfab036e3f0233dcfb31c9119d638282cd11fe05e42c2422b893a08aa336c5f1254d191ea55816a8c4b18943238daf0792368a323c3cb079a4172312d0531b4e0f3c83f45e38de610041fe8e2288c71aac7e4420f841e0092176cf810282396a0efc1df0c32118c17645df89a2154a2e5c6b72761170e000855d0dca50ca013c6d7004d06a609580d1035116ae0008c5e8b1f01043c543eb8232046c72343a187d6509a1cec0d30cd20e8422b420782f244cc022839d0af23dbc10387092ab5162ea2794b88b0704b426f40ed84ce1ac4076457f80024cc22bec3bf078222622b6c4610ad907c600f801903e115c641c90c508dd15be7cd8ff105063a5a2b6c509131d158e28892aa8aaf078c306915689f7031403944cd899a36b46ab81411ac513362668f23028a38fa266c13f02863aba265c503094b04dc280443d808a0734039439187222f4c1aa428784ce0a1a1d8c449088a01ca183c6b30d6e2b7a182d0111d1a11dc81043019e163c7c32c8f28851b148428e8bd084fb148c86142319e823cb41418e4a83b70d1472641038122285202fc4a514f209f41468a2107620be4180830714ce076c53d88a3027204ec37883051432017c517961d0a1e296c294823110ee1d24a1e8a7511120a64ae986492c9e040c51f8e0714e5017e2528a79060a28641468a2103b629ec16b84cb10ca296c852805e860b076c53d828d14420ec41838a67099a28bcb0e8a5b0a520ed4451813b02721bc42528a7904fa0c04118887b0fca0c1430385df0bc64dfc3cc95d30c9210f451f4305894a29e4182850b14990c160ed8a7b060e299c2668a2f2c3a296c29486d1094a29e4182936c899b00041468a210762129453c827d05f20bfc0ed8a7b1146185c28684cb14b6221c9b586d914e64fbc53b44cb894a29e40ed8a7b0a1a185c9eb44a584fa0a3451083b105f2129450c80010e560c1c2888a66894b2934078827f051a288413e83b105f204ccb89423183b6433c53d422f845e08c4bd043b1860e299c1468a2103b629ec45184a514f21444b74873f01ba28fc1878a5b0a4a46dc50c887f21be0ca4127832714ea0b541d844a5949a076c53d850b271e219485294cf147e42dc52d84818da214a439b443d814e4e045394307860e29321b2c64d05890c1e1b28a79060e0ef643b874930750d9627f8365145e144c0ed8a7b265a296c86e83bd147e29d4bfe83b1948a29da1b2c3b106ca29e21d8c1db14f620dc96f436589f60a34510827d03b629ec9968a5b090221f43a690f5147e42dc13182f914e61b3c1de843d06c90c1e0ed90d114f50a360ed82eb064209f613e828d0636402a146c28d0d7209f436d8a4d0996286418a80f11a26036c740428d83b629ec53b86c9060e29dc1468a5b04fa28840ed8a7b026e14a4879428d8762299c0ed8a7b0d9209f451088a30dce04dc2888465309e452cad38a3f08b2190c1468a18876309f451081db14f614bc1d88a5b094a16d43dc44a5864e0b5450c871912b90ec60ed83b114f50c163578a4c84fb0c1453b827d14f2293425284ff0a121332252c6b903b629ec2528a67265a296c38c94ee899b28bcadf8a6684fb0c1453b87150996286418e8a4d04fa59b2265d12b288a12ea182c1db14f61b24182830794f219141d48a4c860b0c141878a1905aa076c53d86c92f5d0c160ed8a7b0d9209d418283072f0e21fc86f8557218e286225dd4391ede0d02240c1db14f646842408a730a3e098c51f44af84e2067a252c5112081125e2328a6e89274304ba943d380020b7c38241db83b61ba49878a730dc246d453a85d304b616ac1278fe683b729dc1e9925526ca45545338a75147e076c18f8a2083b7093c0f193510f2a43043a494ab2676076c53c4481a36e46849d7823d147e29cc53b91fb14e910f62c68a748867099c17643df8a463e121eac3bf08b10f4e53b9255012629d21dec3bd0a4613fc29e90b1101d0ef6218842f145e5c9451f405f8dce09d438a88a321a2299c867852b147e42dc02f85650e2a) (q (ReplayFast.packedGroup 6 0x509c441480ba1ba22223b8c4590cae437440646ab8dbe08aa340c6810d5619643b8428d8a460a32013c61f004d03ce08880f28d87044436147fb8e02559a0bbc55d02ed012626880488c9f1a5c03141c7838e193a233c041104d0ee61dc84668ff31b8c41047cd915e40da22cc6d908b255948f1806288b31b643e6816901ba58d4a6495272a320884c25846509de11643fbc6831ebd1f76a25885c8f9b05ac44144bb864212ea390d54f0e410d1e7b883471ed1173635d85cd0e091f1e0e981808eeb0be422b476f818e202a3b0c5ff0bf2108a3aed063116e3f523a5d6e9251a13ca390c8b522211bce840875d1fc91b1644f88a5028a22a22f7ceb3028a36c21e4c3c920fa36b41e5905a879f157c2ae85ff0bf2288a1cad44b072901e606085ef00f10f261e78da1079236921e7c3cd079e413a355cf831e7619647ba46819dea3c1432c8efc872b3dfc78181431ae50e0e72488bb1ea109867bf8f030282395a0ebc1cf02e5065eaf187cc82e70a840d240e1828222ca05cc01b02fe215a05bcf071d9605547c240998f8e3e02018d347006202dcab295690132445c4ee4099813200c409495ef0cae4c3c3fd884b016f026401887fd0252059a04cd2a7006217e436a806280634d1c32b80310ff2195c98780b701721c8401887fb0d56212a018c0b9016e00c40918721021a006432b86ab254e17e4a28884b01323d5a05cc0310f9202b6091810d01c613c2018c657016e03840b98031261e0f9ca25876f072a0f0c27c80cb0e4257d413080ad0366075c0ea874b0ec214bc3788f77070602e2018c0e10062195c3fc403181c2195c05b8031254e17c405b817301c2224c24d851682e71c840cb8173103a218a0b9c197016e038406587210cae1a0489d86530d8a1a540b985508d8b139437946818cae1b143404197816e1c848aa88308063136c065826103aa00c2070c721016e195c3ba80e1032e1f72070c7751052218caa888630ca620a41cf80b70eea1c84070930f28961fda431c0b70e4220c6a10881a90531dd43908680903b5544340419787ce065a3fbc86301351dd68aa80b70daa4a9c2fc93650e42195c3ba86ab0fee212c37d943500220bfc27593f48d570f9c35547f7a2aa02dca10872113b91dd605b88bf254e17ec277846d15620042390c169016d1bce98787748bc7178c39086f280631b5426c80310ea218e634982cc88af0c6c18c821d041102e62f187b7017237a21cdce2f1dde056484641ab817202fc70040e1835603342a840b78cae02dc22b863902461b8439e913b09c60e6c07046398cae02dc3fc86390fee02dc26e85430fbb195c98787dc8fef115c31c87f70aa21104932881b9d963e140ac8de88eeb1dbc03887748d8b0e7c63944578cae02dc3fc934708ad13961cf84e488af195c05b86c5073e1ff422b47f7816e13723eec7fb10951b1698780b70cae1fec31c884a8d03154426e4639816e067609687fd02cd066e05d80bd1fb9065e1cf854309c905f64188318816f02dc95b86d5254e17e405b91550cae065c07082df068216ac19a817c832f02dc32b81970f160d020cbc0b7254e17f42f886d5261e195c558819d09b2065ca55831a832f00041138291032e066c2eb8704833b02dc95385f90be218e40ce984b09d6183a0ced0fd24fe1d8455880b7254e17f42f8930f0cae0c6c0ce822707464b1231cc7610c7202dc00092a70bf21b5498788bf0a2e2e3c13987dd05be206c414820883ef182cae1915082fb4d6ca1581f6816f4a9c05b817d0cae45543408f56816f195c8aa92a702fa038405b86c524ca511a362d155015e143c87e40e18bf617c445683f30a861fda05bc0e10cae4554953817d0d021b144ee40b5816e02d23fbd0fd1015038636a8123021a008407180e111791b169b282f930620c62340c5fb0be21b1487e86810fed1b162a28549288d05f6460817d0cae1f24038818d09be4d94af086c52d1a52ac34146c5825a3ffa355c54308a519d66f28d5b028a5a2a0bec17d2f2d080e3418f56833b4554443417d84060e8c2c185450daa230495385f90df650d432393650f9217c498786fb0e0204b432b81670d061b14b1a88ff1cfa06742c2817d0ce9080e8aa955d118256ac323812d26ca4a9c2fe85f102d6059c341854500d208a440e86ab034a080a460d2a70bf6230434884f69183230445f8545227d00c626d84d90061230e7928eb1027e36ba460d15521fa4a9c2fc88bf0a2e191c3ee80af13b91e8e77e87a31ca122fe95385fb09e522f60ff935a8407189423182031c1522ee0a08ef6916f196482943b387e218ac96e83f507660d4245ac62f042218123f6c7ed06390bb61768f06916705146b048b19de63b3432c8ee8915f196482248ad8be2601a455c2ad0e0900c6018805b04c11cae35c872a9153361c6d986591b4d22964528e7689cb0b3c27248a59d6a196475548a381360884aa748a180020a4c382489fa0fe3f8c32c908e91270864b3a488f873e1172446c24f2b69204e32b855d0ab6204c4744889910650844ee48878cae114c4254885818a00c2441c7791f01206e16f881a90bb3b146f181531df9216e32b831d06365c0c2d2826f0aba23a414b85d69097446c79e484183360d02147c28f25e120be34f82cc905306548e4481dac6a39f240dc34104da5c221dbc3f1003a) (ReplayFast.packedGroup 6 0x63412a8817062e13ec031896d1192251c053859a831b14cc92a818d04af135426b822b002614cc18d8213062e003c4e18537138a49ac4d941b3943656ca0c7c1af0049004e00981b3031e004c11584d70db2135423285a5054e08b618b831c83671ae4a77418f80260bac115805302b6534c7c2418d8db211942d2831c8027004c36c84d5031a48c435c83a8831b004c18c84650c1d004e11584d70db21354147818f0d7229141af86cb031a095412b83170642004c02181b313b10636115818f0db21ae403196d5031a08b218bc25504ae01ca147c22b0486014c18b822b051e534c36c86b900a65b541ef826516ae132c1b684ff175e144c7ad428f8456090c029828f062f309c18b8b20851f014c115824307aa12cc14743d5992a2d5418bc5b522e50a3e27e840728120a3c2da886484570c5c50b822a862f1b6411583170d7248c426a83a988ca0196238930f00ca5abc4c6431784561b6423286850b560f641ea8318845708ac36c86b908ca42e4bd6422b845611942ba86d90966063c2d28317181e30344b58abd0d62453c39c8865180e42948fd94cf17710c5e36c84650b4a0c7440b83170a460ea4282874087a314149a943bd8a0a14ea1d4c52317820ea4a67887d0e9a1dec05383d0862f30b45638bc3062e148430a853a8753148c5e08b7b299e10ac29f422b88ca08ac35c94a32f5908ae23285750db216cc1d48873077a169411585413076219485294cf23422f542df97ed07b115065ca8ad90a2e05ac03185090a8108ae1d488730b6615d46388bdd172e1abc11586170e3e21b43ec85e507b31194be843bd875221cc2d984650aea0f643b783bd161a25145b1476f8db22e5459e8bdb074e14ac32181e3014e1dbc631855923ca1f8443b86132182316c3c0933a8edf1ed456b81a706ae09043cd841087b30ea443985b318e22f745cb8b3f0d5e08ac30b83d9232517965cb88030ea6490c21485e518b90ea62d984650aea1b649378771031e1694031831d0c8a58cc324876f07520ef61de94ce87532f5436783a88edf05ac2d28bdb0ede2b623c0c26503fd1dc62ba926f0b66119436c8bdd0ee2169456d816b00c61dbe078876e8ee31b642d5c3b508ca13dc18c831b000216ac01b81b28b6716cc25985230c8a45f443e874d300116ce3b883170b651dc62ba818f0db211942d284b3076a49bc18b816b0ee24e3c437874d0ee614ec29084f72e0a2ae23b8c0630b4a2fe43ea876f814e392c6db82f524ca4fd433947538bea17ec33847418a761d349cf46ab8d622af230ac86726a5164e2fd83c10f32548c338459192ba0c522c7c2e500e515d629986b929de1b6429986b92daa099494e857500a605ac1ef8b3918122e4409b85090a02542453580f106262b522bac6d90a661ae40298c6b08ca4a74b6a8baf04ca132c85c8b568997309c27f84cb026e0bbc54487b306261dcc7fd453380a605ac0c784e785d6056c7c2440780a612cc6358c95184e0c5cc1d886f0e9a14ec0ad82eb031d0fce28593f7263e017a1d0c61100bd0d8600d977086934f3c6d7428f96422ce4a04886f0e9a148c29d42878c2a0a1a115c50709fa2e5a038c5c52bba1a2a029c05300e2534c678418d839e0a3a038c34900a6195ca698071031a08ac10c831327ba220a0c6c6d900c601c402994d3031a224c441418d8b720d22038c0530cae0d840c6807109cd0d8602983490db20d8439194d308ca22ac7af43618db213541a487250e46014c32b83612daa0e8498794b108e21e2c90482f50b0a5abc1a643a18db20d2439196d500a6534c7af836d85ea0c821b0c3490e464a721afc04111090d262329745069252c430786828693014cba294d31ebe0d1e17c832084571754aaf91ef09cd070e0ab8de8831f257418c41299f023ddc2998f8480a7014c094818f11d104a6029865713a6241c3ce405382d6070c11580530252195c1a383a32abe57e4b64942707424464ad0806d0246189c2c282110bb61a3434897c528850d1e09481c30456014c1d186572bf201b409185db0dc60d1c28b87230e4a11940d984b10b2202221a3c1290cae014c11583a32bf201b42ed812300b25b24aaf95290a26189c371914308ca0ed4131859106da50a41f987ed10b615d43f841c380a60d1c11595f90246070a1a3c053074608aca94913e865f164c32a422b80a61bec36c832f0366020440d822b1ebd0cbe02986fb0db202dc021849d2daa0aee27b83c1112108b61a083148387512c4ee41b3a86a04f417d96d480cb1aac3a040538252019432b839f00a6557c2738123101a08b440d92d1216d02ee09f830080cb014caaf927f1095014e0b584d70db2135409484871016127424f82bb0ee2195c425878107860f8405d80b51ec2019472d8f871e7a3e147b88f691bd2070c203805301de0d1a05dc84b0b1e06cc32b876f07f601946ba8e5b1e7a3dc47b48347017603bc1a442bb8a2e1ae415d920a80a700fc3a980530f0a1f141974349807e0d7a197c32f06920d82405c1290db2195c05b884b1016206c1f2876f0836020420a85e105fa12c434892d490171b64229851708ca1ae439284b1286a4dd420b94cc8ee322849ee4459a55a206a094c4590252048c3b89343104104a6405877102d611640948821abf2212a405c4592992202a40ec7650d85202e0b5955f1016))) (q (ReplayFast.packedGroup 6 0x28603a8cf10bfe1a6c27b83cf1a3e1a7418d83190142033c415911f0411028630085f30cfe076203ac075014233c203accf100ea143cb69407599e2215403a40a1823e444a03ac69b0d2a12ac2fc873d00ea1a742ae855f01d2201c3b0837911b2208c050833d0b4e2eda149c37b03aa4fea07bc1d9052603da0ecc00b0bf2156c2f9855d0ce2174c4748d110a59004e268801281ef18042f98e030fe5005608c921c801733c40b586950d361a74347800b002a559421f401581ee002c34a855b0aba1a3c3818707226e076409392c9002a220207bc0f70aa5002e2ff869b09de254400543cf8bfe15842af813b10a5002e005854701ef1a3c34a870701ee1c0a005c553079e337c34a855b0be6157434787030e0e44dc21281d92592494c22895bb0b5e002c46c85110d2a1a3c381870703b21e4c173884912d11e4e3c9831c8cff0a4411343cf8bfe1a6c277869b245622ac268888d0d2a17e439e80750a860f3ca138a432a4e01a4a7c88130cfe34ea411c8230a5632c2455c9370d2a1a3c45580c9223e1c1a455c88d2bbe154a446c68f0d2a1a7434d843e81ef04ac2fc85f31ffe059c3388906802b005402c80f68973028c25c43af80ba016c1d747db9b56223475647d78a5a4eec64a46678cc6199a33ec38b1155171e2e3867c84471f5c11187db22ca06820e5c1cb059506c616394e103612346a8288828b0b02942e9809b0b0a0074b5248cfa1ce1c9a3b8c52d275a1dc2057c0b1308202ba070c0e11a96050c71e48cd8ce219cc465c6490bb123262ae83bb2791231e02980308cb3196483d40b9817206c2462c2f90629230636c84d1271522fe36c86b90936004c383406fa20254149ee80fd00de228a45ed0031cfe05146c548bba04a36440a28e8e916f111c2a546598cb2422a089c11313e5105e20b8654916b3ec47e547c18bee1f02459c64d0e5e19c20bfc17f2ea122be2ca847e84d7033413548ad8db2041a451c465095212ac37188428a6b14d44ef45e18bfe1782375c2110442181203cc3f12ce601e4b4343899b1a228c78a43858dd65ce20a4c385029241e41c4904c870b0e2c1c243eb87d63d1408b8e52870b0e141c6905691570e041c3904682930e1c1c79050807b15740a44039807a00e46f840b982f202e215fc38b057d041e07e80fb27ba041a454c77d15f5229681084911dad1df6297877d26ed228e09f8e8a914339fc786813f1b151236092955889131224246435f8a0a0d7a44fd3831455224628184ff16dd10c64488b6108622f2a448c42f2781223609f8f20804f19240134499874e183424c41b383664cea444d50b1185221e24584951da9110e556844317410c8ebc3913906452216011837490e713644264863a62207fa38bc3b10e2d063e37296ef2aa60dac0c7485d8fde597c5e1485b889a18841fa4857817a1eda3adc5590eb51e1635c8784906312dca4b482983c6506a3f8c0010fe1209ea22913e9043366c82081451d352036ac2841e90171e34b41480383c622321c8d67107211fc617387068fdb1b4c230871304ce1adc88147e182ba31022f4c5e90fb3458c9dd475b84ce1d6a3e6c15d17c91f1e891837686675a9c99b801d00460ccc0b647c58d76320a3d5d019202a123c769479d8db64e1c03192b68eb703c43ad4699891e122c77042d18d321c1a01ac2530069072e0e582d08f37408c76c848f204d05461e581508f1716841eb478582fa1caa2e0c6490dca1704af283932b3d1e06930914f0c32017a3b8c28918111aae35786aa8edf23b4278476b80fe0fba3a0d6d70f611c8600c809b01310cfea73917c84f71cdc9e2974084e30cfc7f5419186320c6c13881910411085607888a483a3032c10a81d0830307b413d81808d9709d4a5f46b18bea17ec335468580020a9431cc6990e0915f627b857d087d185634886970e0917963e68fca87db0fb4451809e87db0fb439040bb914a02ec45445e18bea17ec1da95328b934954a2645c7837207047d444bd8b8e12f493945c7b01e30a226ac4d50b8d12e659184b91631171e5b784bd170d16ce26b8f7c8b5717242e3807288f316ac23c95e88b57193421195e90b7e1daa2cdc5bf08fd16463eb82230c465e7420582ab02f24be48cb458fa5a2107a2bac277297d150636d83d88a7f1b6c31c87068a6f178400e95928a673f1c70482331f5914c637e86f70d41135e7c285351eed135625c84b516f111e61cb841e84a3094423c427d84fa30e42938bdc89971c2c38386bb28fd11ce83b8b950a123032128c25108e611d4741442b8d1a56920cac573032a5a7a203c0cd284d0fe60359836811f1b6c04743d9800250ca1eac7c707f10ea635786ad0d622afa1d0c6190741025e04b8c03097212d4615436d8a523e121afc5031711095e12b8f8085cf0b9c2c741e783ce0092153c3211e91095e12b8f84851f0d7480c40718b9e01c212bc5311ef908c6c1a95a104c108ae7938db1027e3aca0c6ce571ae604fc78140659dda5c647914013a3d6135c26a822b031a1ae4009806529de1642032c2a7062d004e36c818d0d725b54232801300a626ec03293750f5501960c6801300a61b6435c806308ca08ac26a8b3904b60c4c10994d3046248c4032423195aa302435b80f12ba20b4cb6a836d0461063623280130456135c36c84d50a66495412b85a529a6) (q (ReplayFast.packedGroup 6 0x13aca1b860f040501f606985c880df093c5f84039a68e001600285530a1e02d2002c03900de00142a9850f019a10a4223807d1f0a14a45c48c4d0c1a1d6443d87f52ebd01f61b68c50807301bc002807d270e22b428780492af600e47c2852b2cc22f0201cd4070212143c024957b0aa60e4c9c388ad0db2121c374852f088e112485b841907621e44aef82d10e1617341f588f50fa600e203ec06f000a01f4066d28b1f0901f62a986db0a1e1114224879105a256f426581ff1f0a14a45c48c01187e0d147b4406f800a01f442a806f0faa396a03ec07d000a10fa03ec0050a1e2ed4616855300fa1144227844717f2033403d94070dd65db464194450faa076a066cc550a4e4e1c2b987d51cad01f6002850f176a30b403e84650092501cabd944510aa1f547248e4d06320d143e287d680fb00142878bb5185a154c62a93870ae61f5472b8e531c92149c2458319063a2fe47278449077655ec8938e4d22ca5b62002c0050aa601f4066813103335abc31840cd800a154c03e844d089e114423280cd10aa1b9c1c1948309561594084861d110216ac2c08199063a3d5a10fc6af0d5a305210dc52b16d104c62328447089e1b9c1b184ab06e6042434e4005819a154c03e844d088e113c228821b0c620d340028f850a5214ac5db80b7288a5982002c131000a4b0410f80c113ba0ad47af421fa27e0adc7af40058cc215dc00292650b3d001627c87e3114e499400289dd084613a4300413197ee04c493291b0843701f42a9844711a613ac40d8f5f05863d5c1ec86828263314c2938bf6819b4e1c03e8553089a113c228879111b21c2c33086650cd256f436d87070262227427b831d0b26102c06682a8826313b445f8f56819b5114066407d8a1e01f206cc7910e1501f603e8553016b119442a806f041e033201cc2c9016a1a0c01c8f3e819b44fc27b80cd043501f6287855307da04c410f855309f2036403e8573041e3e1489f8f570a5257c4a0982210632232434a82eb10ca056c85289550eb23112107c7f71ead03662a98449088a09b406c80b7288a0b742b040d9800213ac1078f5707763d7c17c881906660362098c55302620fb22b0d13f1eae082410e95f08a6f28b440d421f8aa6087c1f6d81b11aa02dca2288d6843f154c224844509f204c41dd821f0c62436405b834d0d221a7c2369445021a3d5c89f81212be20fb410e822108ae0c343288585266a15847c396611695087e1dd84eb26e65abc1a680d91eae0c64000820f875e3d7a06cd6af06c2206c29b80810836083c44c80d91eae3d7c18c831b0002087c156820891bb0be47af477fa5a2206a098c553089211149c386db0f2215cc168870b02621dfc46cc3191ead1dfeade90d90e161b6c38386bb05a24e1c1dd8139021a25fc3288a2d084e3d5c47a86830efd04c616681310879235e086913f0032504246ac8d32746206a469c0c7255900160028f328ccf0014333426b800a09aa45fc0052eed1236002848c87db00141f6479d800a1e72298c0050a61082e002820a915700148d143d9800a0f621b4c00506d1223600294cc911700149ba4875800a55ba10fc005043d162e002858a892f001424b4207800a081a11dc0050475100e00284028c9f00143274855800a2572031c00500c515de002857690970014ae446bd800a1af2424c0052da920ae00295ea81b7001406d4089800a022215bc005056d20a6002888a902f001440b4823800a58ca14dc0050535169600285a4882b001420a4815800a50d2409c0052ac50ab600282ac901b00148944809800a513a403c0052171183e002860e8fe70014a2a47d9800a4fd23ebc00527bd1f1e002887481eb001407a4605800a1812350c0050d411e4e89f8761a88a02da375c6d90fe11a760b888808d375c3ca374695a77651bc296468f8c42530a343c0a71b711a063ec93ae8cdf500c194443f887e3df2199c3332d5e5a9c1a9433386662e322a0c0050a8118c600e8023077e05b2300c001075d17fe06f912d06c60432212d527084917e69dd938f274a2de22f9c2c105151096060842488474eec4388f7d21be431c21145afa98221922d3c0c1263a445c569459f86422764ab49694854f0c6415340afa88a02bc4ee4573a88a03f407d950500ce006423690d9015627722b0c52d189e2bb461387d725da23ca2afc80913ba546c3408ebc8abb212c2adcf57112644fa253cbb3085a2fda233c0050dee0a6a211cac715a22bc2191c3bb21b2108c397846b0bfa0c8a21fcc972d2630b2212c09d013e0064033810d13b90f3e3978322875f0014ab64383800a53ba01cc02f1e963d3c798803903725c8a1bdc00529450cf600284eb26e90b4634982d084e700142fa85f10dd6549c318831d0ae609cc10443239192203216cc0050dd65cfa154c00529461bf429f4079888201e2149c645105106ce32281b283b319141914197a12a1f1a04bc52f012d03de46088be81d318ec8a040a184de167a04ac6e1239101d63488094808b065c1c14005800a24da005cb7324be2dd2002c00500b233c402b9591000a205400583af008e0114021855d1a72333415486871a5d0016678816b0cde254428886950d3615742af8cf100ea03a408f80a1000a119c2b48761094e0b641b94005800a047c2ff860126c2022a074c0750142347c005829301ed) (ReplayFast.packedGroup 6 0x191460481b50a522fec1318c070d9e0b5e1279174836b45fc604408596e219145dc852b014e0e9c0428c09085a10343f28846810b2ee4053852b010a2af40da851708e638ac96193cd072906d611c8b1b04de2ee4053830f2c8606d2042cb7117720e9c053852b0e2208e458d896b05ae30341d1887b010a301c2ac90fb14960c442d38e08810b187c5dc8239163625ac3248085195e43ec52583111c110e8e39b91e50d92301c01381ee85af2dc41d3864520ee0b5c2f4886d10ca07bc3f290a5082247941ab8ad7180d0db603182a4847308e4b768c08847308e49bc434387a64adc9c385cf28b508e6afb82388673004c9c34239981a4de411c8abd02d621545fd8529090a3d4c1898a4a847308e46078839143621fc0fb4239868630241338239181a50f419c8864868709fc175836d07460d0c1b68239181e1b040f743a386da08e460782670c8a4cec50d887f075211bc1d18bfa87535b3c0f743a38c3e25b435c80270b1a1b6407b8c0700261b3c3818e950b9e2ee4225879086db30344b595c4867343dc99d4239847207bc3709761236a302211cc6d5047244ec5dc423990721ec4389896b295e2dc41d382391812009c60381e32dad08e641c87b1227a029c40141fd8db221220fbd1a1299e301c5dc826309022fea0c7cb8f04b505beb778047031d02c60fb82391712144411c8b8901622a7c000966903f902c60b780b1170e08e45c481f70672441c5c0836d170a14448ec433986722e2c11c8b890622227a1b6c3392c8a2e2a058c0b116c20ce45c58239171207dc2888a450a5645fc5c24343862a1632123c5110f0902c605881fd153e0d0c0b7caf9048e05bc5c3434381622e1412783391716191411c8b89065245d43c187bf0d8e1b245c18b870ca2531440f8a2a848f0ce43608b8a83fb2e1411c8b89171e28ac123833904b63f241a1830f064102c611c8b8903ee02c454f8001291902c60fb823917125fcc121836d15f202c4515861f20aa16840fe8a95170102c619c8b8b03c608e45c48b6f171e2a7c21985eb01622e1a1b6c36d102e28aa1b6c23917124e3454f81f70c3e41542d08339171607dc9c18567170e012c5c0433983ee08e4a558b88847308e40f5c1eb17160ce4a5d8b8486730ce4b88435f8d4a1b24bdc41eb83d62be413a835f06da2e0419a8b870cde500c8638a9f03ca1b7219ac6db248607fc94483351cf90db60f58af906be49844328871214a437ca67832916c2205c36e435f970a0d7c33b971086bf2dbc35797b886731abc5b7432f800a153212fc5230b6a0f6c4328877219907de0fb8b87065e097c5c5433393064342197cb7f065b148c8d941f783ee2e2c5bf889116fe1b2437484d518fd07dea4581f684bf0ccc0fbc1f704be0cb45c4425f8c8e097a0fbc3392c1e0ce45c38b850c76093c5bf832f17121a940fb939d08610cbe1878a9f02d60cba19ccb852dda2be2199d25102de2be2197cb8504be2e1cbb08af92f362e1212fc16f04be2be2196cb8516fe1c541af869a82df0bac197832d170a1634013816f06662e0c5c586dd0d9e0c4c2cb8a9e865b1ae4127832d171600c49c3804f153e0b4c923432d8c76093c1964333804e2e0c0b7878317150cbe5c4823995f207ae0f1865f16dd02c632287b1143644f443f91a10472281c5c14085a63a0214058416f8dc205bc92a8b7f22762d842298431014e38949e68f7682df4954a558b8515622e240188af902de4e1c54f41e783d6079a15bc123021a1f2423684f685530014047850f0ffa0364ab487c92ca6006404d913e854f0e8c358851884e71ff406c4185858a107c328890282e31ac427b40d98efe02da030c2df00c1023e36d808f000a136c26c84d10a8612cc38a84f90a1e061455882730e021bfc16f82e106f621d42759311113a0c74359855f05d6056c06c8865214a433c0b8427389ce1c547ab86db00c601845588275063a0a9c0f488a70c62157489f87d90fe609cc06084e9059a18141e7832e82e305c461342a7a746065634186ca80c309d436d800107a601841a0887503f606520c2c6db000a136c03184d10e2a061416f831905521c5415341858db6136c03184d10e2a061415b42a9a2aa4a9c2fd82a90f924b0cb4642a98cf613dca1086910551061636d800104da0f4c0c2879d10ea0a5c1908191012b4c3c04a42b78e2a23620b8cc4f175e2bb423086af1e020b5a06cc3a90e3e185c3088b9a811f001426d808f0b7e0f4c2688ad701b2530c339817109b213ec397956b0042188c38a831d021a5a3206cc54308a2113c06c41858db6000443a912a811f001426d86db09b213442a1850f011e061413a82b70666218c9214333a22e0c5c36d880d0e2a018418e889d27465a32030c2750db6000416f806110ea0b3215bc437056e09a2154c87513b9061626d84d9062e495438a832106363d22047c6db24aa19cc3a985d10df61c0443a808f06420aa413a82cd0672166c0c2801b0162277216ecaad174258a451b42b786ea578431842a985fe13ac3ec40f58c4603d2110d039205a11dc74c420383ca2b2a0edc6d90f4a1692042c0850c090016288800481a71afc372847c816b099c0789508807335a4b3a8f34800b154c0028039016a522c238850f30361b8439e92650bf613dc3488875103502d605a8004819b1eac44388a4816b))))) (q (q (q (ReplayFast.packedGroup 6 0x2d64068944c80fb47342fd84f3026613bcb7190f70f721ebc38982d92586117c98796351f860de4102807d04ce09640188c25190e1adcb608c4c84b34ef4ade407da61e2bac55b8ae5159e00c42f1835d049e01f47ec4205a39a17ec27982d909de1a5c96181330d3e1a44987920704b20c9c1698285059a071c85f880b0ba6081471981591de50a167e182b72b5e153a12cc7bb21825b8a12ac0a73099062e147825515de062c0f794ab15e2096427095a715860a1456e983115520d4c21c418b89c20a3cad3825515de2b0c1428add09fe60c45548353068a062c82d852315e10a3e142825515de144c27088db0a2206641a98add15862aa41a281ef03162bc4291816b1ec9062e1428add09c22a5c389930f15c6078c320975303161ebc55a87d124624264566428584aa2bbc96e851103de05ac1ef8af10126522c29642598a5214ac56690dd1569095627088db04b2066412a425989c21c5418c87a684ab138454b81370e2a0c6412c873504aa459c9878a1b15c621c434a948904462b341bc8ab504cb149c14742598e2a138418c91dc84ab1384b718a96844709a4326884b24a5082e1e5885683b7055476841d584ca07f20ddc25b007d021635c8085092d06ae45f888c83372774a228efa830f1ae436c84650af90466948803e81730e2c9d940abaabe004c87e403f807e3cf203dc397115e1654442403f82d600fc0558fdf023201ec73b40ab9f9600fc0c38ecd057a02e4ab480aa817300fc0c38ecd094212743508001220202ae73b8117056a3f0201fcf3d03763f7c2a48fdd1fca061c76680ab093e3f641fe837f007e12740cd8fe30a5e075478596151cee00ac86d95ab03563f2c15a82c10b8e02e43db41d181a2447a0ddc4b31e7a066c2a580d1030e543476640b987860f3405c419b83363f7c2a28f3c8337061c7668043096600140cd84870157061c76685691e163f94a5c801901c6074406190d90155066e0c38ecd008612cc00285471fba047c0ed96150ad244b40dd8d8703364d8473b811900560e2c7f284b3030e3b34297829f1c0210047e582b50582171cacb82bf0f6e4a4cc2483c32eb9076e0c38ecd008612cc0028f0b03ab3f940c38ecd023e055c9b08e0083a3055c70041bbada658742b4407b80f6061e0c38f3c836b5abc0c2956a830f061c38c8f0a830f3f94a6d81591c0102e6b698d8680f751147664073850a371a02ec4dd0b65012643d88790fea1fbc32d832b0dd900767ff8672802f134436c80170ffe1a44408870b003a012426886d9002e1ffc34888110e160754a0381211102154a024c4d1002e1c2c2d684d1002e1c2c339844f08a206d43c8401d8ce6113c2288790802f01eca4486d909a2003c2d085bf0ba2173c00b80730092501c232805d06ae210c1b980b90266037c00e802309f21444002957f027a047c2d288071ffe09d435186fd08fe502c3418223030e0e8438f886d0f1e20b40dd883505b906ee5188aa52c522e620c3cbb5174e2dac367946082fb30b48f28c1e8173134445b85cf0ba216fc33c854f10d21c32039c00f00f6173c00b85d10b7e1684a4484d10092501c23288430266037c02e8373003a008cb1a813d09f2144400281db10d2047cad596d303420dec7ff82750dfa1f042cd940b0d062b4c299807308c6017c8af88250f9e1dcc435814b07e603c450e407388c6295c2958a3880bb501c00b84470bbe09a408f80c30d15016e15884aa802f1344192400f802e003c2e2850f0a71005e02d844d002e143c2aa401780ba005c00785c526b60a6202ec00f089a016c2e8805d0aa61bec065982f0db61714287967308260f64403817d1ead01763c4855280b71b6c00785cf0ba2113434795bf0192016c3a9805d0f1201d403987910fe2123408f82d1059614fc05c877509ed01c628a8dbd08ee41aa02ec50f001e016402d982f01921134038967280b7003c33180c90ba209641da820a801f113431097e90d62143c42d83ef001e017400b835100b61aecaca400f889a1ac4287885b2b7e5fa400783d311721b6c06586210cd617f40dd81d10d26095412c95a32dfa54840c34255afd21134358850f10b6032c00782550f12447c38541d18e0621cc382405b80b2016c02e81d0801f5fa422686b10a1e216c31083ef0aaa136c26c839500b6005c9ad81d1001d0e56bf4844d0a1e155426d84d9062e1ac442d862107de032c3c481cf2bda0d4400e94e285ef483427842d98ca6103c86d4289800a153a11cc1ef051200e20f9d27b10e906d60219282810b1a7c34991cb296217c415680f6807300e46078239163602145258245063e52ec12d82d8810b00e4607823916364ca411c8b1b181a06d452581f3225e2af404282f11811021601c8c0f03e6495c042887121be07bc0da8a4b04722c6c0f9912f2c1107ce01c8c0f04720c7c58d4085836a292c6068239163602140f29261180906d60da81f304b60914a2042d982d63cda0dac03926f102164b586ab229d00e601c8085181900e616c80390a2606d429494c917f50b6601c8239163618840428c0d0a260fa42bf8a4517722af40f781f78a564672042c239163625ac0fa81f7149621dc3a4914f24c21aac0f28c04807308e458d808507760e54326881716e2292c0488239163605ac12281f50072303430f82d90c0a0bdc6b54395810a) (ReplayFast.packedGroup 6 0xe403e94ab16f501f603e83fb009a00e4004865701ea2de4268824f007e4a6c2e480cf065d03d6bd2800880fb48c45af404d8012093c2978657246200fc5af8453086900f600480310cae2d7ca55803908a610bc26a907a8017029c3208295082216842f693550ce500265bb948b00122dd43208b7716fa1b3c01e8b7b04ca45ac57b887f21be013454e800b04ea0cd48638b78809b00245be803d16f6099457b826f00fa0134514407d80122df401e8b750c821b3c5bd916b10ee1d245bb877700160cd45bc404d83ca002a01ecb7d00122dd401e8b7903be2bdc8d088790fde013454e82d527064b1c51482f316e501365be803d03be2bdc9c68b76807b2ddc5be800916ea1b3c320858d007a2a74187831315ee0134025c6db270e018c25d403d8b1a187c01e80b101ee0b4c427859714520c4457b403d8ae211bc57b887b298a1e3c89e8a29274258a41998b5f16e6012c01c400996ee002407a8b7d007a2de4364807d153a5e1c43c87ef30ca168401e8b790d924e543fc8b5e81eb01f437191b480fb01f41408b7c80fb2a745b7803d04022de2004cb77007a00245bd828116fa077c9c68af68013000400486e300f9002601e8b790c922dbc1408b7d03be2bdc8e388770e921ddc5148623001100f601e925516f900f60138b7b15ae55ec9218b730c221ab40a78af70c8a05d401c803d0b7607aa01ec14f15ee19240d98a2901ea0e940ba864515ae0d5c8fd803d16be095486741b3804e2dec0ba87b5034e06cc058803d2c42215454e41b38da207620bac14f15ee1ed40d3802716f6005c0f581750da20764514417595ae16fc324862301ea4154a618337089e0dc20a7c027075503a60698057145218dc0ef883f107a1d2485291a122d608f45ba86770da202c401e814f22a22dea01ec039007a147c5af40578c6e015a06bc1df0c5a2c7c5bb863701a6035c5b786d108420c4c0b58f5481af00e45bb81df0d7218dc291813703aa0cfa069c5a101a62dd4367863d01ae2ddc2d1916d16e621fc86f96b51452132421040d781a62dd431e86cf03be01340058b7b0b1a035c51483130841035e0ef804d16e605d42d086db07a60a1c54e40d383be03a45b980d716ee009c06940d781d22dcc30480d706ce2dea06bc0e916e618242d081df0d72035c1e98a9c81af093c31b81df04ce584c2cb82931e8606cc16986d1080a616c05880d716bd03a62d0804d16ee0f6c5bd92b32af616740d380e90f2a44f486087bf10725ad454e84c914510f6e0268b770c160d9a1d5cb7b04cb0d9c305861116e601345bb41df87562de20bac001153a05d435c86c116f105d60268b7301a749ac5bd404d809a21dc069842316f5034e0ba91a116ea1b9423e86a300021aec54e8b7904ce1b242f3404da1821d240698b7b10a20f6c0ef8133153a28a413296a7009a0efcbc285f881a7034c5ba91a1085b124c43b442381a646845ba4421953a099c90f441f85aa1f0c41c44198d4a454cbfa441388ca037427b85430ea50dbe0ae805e81af0dbc06b40c78bfa17dc06387c6881f5bac3ed41ddaca61f2423690d880f3077403c407d84da2122020c04100f90cbe020832e830f01040c3428980820a220f3c04103cd066602081988263010409842a980820aa2002c0410009023e020808e8577010415d440d808218c20d4c04103510b9e02082e6862f010418b422d808208b21d8c041076101d60208074810f0104043440b808256221ffc04108410ff6020868a8143010405043f380821af21f7c041114d0026020800882cb01040b243ed808222721f5c04111290f3602088288797010444043a98082214a1d1c04110990e86020843a872b0104419437f808220021b9c0410fc50d4602087d2865701043d2432580821e42177c0410f0d0afe020875e857b0104387416d808205b215bc041224900960208024856317bc84642998c2a13ba02cd0890b0e41ca02bd547107a287a021cdf707fe3eda020c05700b2059c02080431035073636a938a81af4e548cd81cd0dc61944b8693cb01ae00f423484d30e2d0a3e6fe83ff1fb50a1612d965b007d0996b5b933680fb000443086a0808f01f418c850f09f2011c36f91cb08e248c40838633258604cc1328a99164a2c54078868684cb48c4a44930f04ca1c4c5728aab156e2bacb718559074e155a132c267016a307c5bd8bc109323092023c07d09f2011c5678b311802081609b80b4808f4c3c03e8319040a59f402382850d52099458a4285a61e59f41428047808e18c41bc4285826e3c4478b8ef7091615147894205a61e01f418c81332a0a0a141478299056e0ac44708005040a5abc9a38378856f261c00282052d5e59941ba42b18d6e099c38980f11d1a3a2465b84890f5e4cea14cca99164a2d6407896a8851f4c3c03e83190a1e455492a828f05322a644888b15164a2c1400280f1085a151c74342998e260a6455b8ae515565b8c1d381e30c1a1d0214cc4f904ce0bbc3d78299016a307a14cc2670e260a645e0849916f50a6635b972e850b4c3c018828524aa0a3e5aa8aeb190e30942ac87ec850b00c4987807d09f2522c5aa8aeb190e309429687130eb5096627984f10bf6103a102c5690632033203ed30f05b258d47e18379239a17ec27992c30c9601f45aa8b25162a1aa45988031049e178c96b854f007e)) (q (ReplayFast.packedGroup 6 0x1364030831705da03ee031864f0dea5fb427a4061818a291426c84db00c2046407d4061818a291426d801700c103ee06284db002e19ccbf680fb285a13ca030c6f5101a0c6c030831c82330f4c116410582d2133207dc451047a08c2062c5110a8a023c92a854309b2136c00b8105062e03ec062928b18aa149c5fc40c586ca0eec3f480c52bc20e8c30a84f6820b003c00b8545011e49542a184d909662c3c33985a10df61bd42df81031f0a023c00b928b086e0dd42068199067a3d5a081cbb5185a31542b68c8281f7136c2a1800f013e151426c8017084a3d4c0c684eb01f619cc2a0822c81f71bec37a888b0635027e031942d0c9e1bd40b8409d8726173c339409184b6046202bc05700930f0c024862d01220274b6980c9013601fc467409d809218b4c25809d013e04a411c409f8aa20276024862d0e5a024410883c3080e09ac2fd88ce81230f0c024862d0e4e4b74396831100364aacb57835306c2024434986910d1a612c441862502d603ccb32969b023a21a494b953509de12ac3cc85fb06e257cc2cc800c81230f0c00d950b2a0a03f407d80670e41012e12b8238806b4b74522861f006901261e1801b2556549c024800700a223144104049a556006ca8283c32556549c3bc804b011a3e04024801b111101267c0804b013a027c17d82f925ba006c0488a450c3e59a4024969b0d1a54341654091811a024404f82fb05f20f0c96e801b2cca0d5407981a500be040c35c812f0bae1b5c350862501a2047403a41038036024404f82f907864b74b32835501e60694003805f2d36618c2b78102813f45a40b5409d9f02006c0b5831522d1012e1e183491f010126035806901a2033c4664035abe259d404f8e050ce601ac03488ca80370004393861f30060c3c00d803507ba2894c148b0101224b745a195a706a62c841a285091ec64f3c6cf401b806a006c00087270c3e0f74024804b29562a22025c049006a0004393861f3052481c5d78c270a121292024c03500021c9c30f85f530520f740248a3322961214058404980021c9c2fa914b006a0004393861f30060c3cc1483dd25ba012402f95a706a6618c5284049806a0004393861f026e1214280850917f900d608280010e4e187cc1483dd300600d4c149803061e006cad392dd06a6000439385f52296012c31b81050c0e0f7402f809d30c6294cb2585b10d4e45b4a2c804908524f3c312409db0060c3c025873107ba067a025c0010e4e600c18783dd25ba0274903804a813b0f7496e809d00be041400087270bea481c8a58a8d14ca1b344188a56813b041400087270c3e600cc1483dd006b094c04e8035007e549c2ea8fff285a1de2082d82900021c9c2fa8105229602c2082c10530520f741279803061e0a4c58396ab146d0a4e31b82878da245d20cfd2dd00950416a55801a813b00fc2ea88931ffe026200dc28704da0004c1483dd30064b7436d82df07a64e1c0318105052e0d040cf8f6f0036007c166809d2972220a143c16b00021c9c30f982910aa08e412b84e502510a0600082ad101d09be235833a84cf1a4c31c4047a956011a130d0b70645028618680a0829f0af40a74255add20bda103c69f057506ee2a181ba8237046c1c241db87fe0d442a541d98a520162070c0e10711071680481db1e1d06e630e884b2ee9044ea2581130131031e063841481731d9405c41138e86230a082c6d900261c1a079c0690ea902f6b4d86db091901467ab805104c25dea028d44b00a2364405e901d038a081c0b5405183b2099c130879b00a23d5c13087a12ef5014602882611db2071474780d500563fb408982672046098476c81c51d1e04440dc977f098e2074402405184ce408c1308ed9038a3a3c06a811100a20e2c1c3838f04aa407480990291eae06a47f681050ed21d9c3d4876304de3f3407984bf05b509beaa683e307c222ea133cf5723ba09840e285452ef6512c45d42658c9e13c20e2c2611db209940e28f1884cb58547ab42619eae047c0b38fff0186382c805803f058208cc7d741bd823e4d820dccfed037a06e47cc42078a8e22ea0e2c155204d06e67f681b9038207147d78fc92052562c103425587020e1c80d8331202508f61cf85490b050806088802b00760e0417141eb8b5e1dda0efd81b0b51076629791dc83ab11b401241bb8a8e00120d9d3dd2a16154a0c7d7e70aa260d4203826081eb195c07a4175a7ba542c0024035812200d20a7c13b075103a60788e8c81af195441140d395fa17ac551407d8dce0f6202bd831007b002412786570376015c57b803d16fa01345bd800900fa1d64069407d80ae2bdc0268b7b062207a4316803d16fa002403e8b73272e034ea628b7880fb21fc86f805715ee002412781e5153a01f4b838b7880fb015c57b804d298a2dea02bc03d16fa0024127804d16f618dc32b81df01a603a40f180570cba28a4b0c80d716e616f45ba91a1098621dc0d38483218210cc54e404d801201341788a9c809b215401e8b7d001218dc5b786d105ad00f69a3930f16ea01f45bc804d16de00245af803d08322dea03ec009009a00c403e8b7b039a0b4c0a78af70012195c1279613007e063c54e414f8cae531407ac24f037501f6004804d0062195c03e803922aa093c01f929b289a033c154855480fb14bc38a816b0a2e14147c0404d809a) (q (ReplayFast.packedGroup 6 0x5fc166402f8db61ba406880c3016605ac297885f0a1e081c38595bd0996098427b81ff005e1d4c47f806107da0c743cc82ab046a121c14f85c71142103c31a40079ffe5994079816705d20e8406180d1000e0164a75816b0ac6035403082eb07de0ad431a822b02b602ec05e82610802027202dc69f00b502f66e481551bad018618c805080b3001c0b380d12cca03cc1d082e91ffe02f40b580d52cca13342b1802d05d609d43a382b306e60fb420684f309e209540ad831d0bf60f04236802505160f5405d402d8632038200ad03d02b23842003c0f305d205ac028810305f20bec17e82eb000e3ffc0b380d101aa1b6c37480c3016659941d08061063a01641e686ff0d761bf40d0802d137a0d540a4852f007e0a7c74d80730eba19641258477002901ce0ad904280b301447ff80f305d259941d08167018603440b5800702060be4030831d05d6008c039885f0a1e0d3406a803f004622d40bf82b9035e1cbca03837900b2093c0ad407382d6001c08180612cca008c18e810305f20bec17580d50db6152c00987fb0dfe061442c86c52ad605fc0bc815b0c5e01cc1e485e316cd01860b594c506d256fc288846b01f60182081c2470631035600187fb0ce5034ead5808121b6039c09e40598bc60162066c52d042a062a02cd2e100b22eda065cacf0a522bca04ec4f9007e1a6c037409989da06aa03bc5f70bfa01dc0b282fd1e9101de0f8888c80e750fc3cc879f069d01c6058852716d901a618e88ba80c3012401e801b2a1601140968068808b0184022406b8036234404c406980d218941f8801b25ba03cc7ff8167034a00fc061806b01e23acc7558ea11ab239ac6df81f90802093c03b406b848a284a034d3cf2afa18ac3b54061823a3fba022d0871d5a05140a08dab2b463c82021ca452cd2006c34892971536190c0c586c9085a45aa00ec0d31739000e0228003223e030c1344003808a04ac0b38069008a033c06180610a8e01ac33986fd002e1bdc0f986e90b7e000ca2485a1161e02cc92a801d001e032c02185270a56144404e8c5480871bc42d0852f20d601cc6de811500e20f5c066828f040206dc02140cd9fae41947da81b70716565a038c52f20d651fc038867d180648741ae82491fad032e02280cf00c2151c33985a1161e495400780cb0a22027c5fc40cb808a01842a380cf0ce61684587800f002e032c294851101622f1c5e7815d176d032e03486cf008a033c03085470ce61bf400b86f703e616fca2485a1161e1f04064800f00b202c45e3827b0e6e184c51d887b0c4608a47f4924103060a442b586b5155d01a602280cf018601842a3806b0ce61bf400b86f703e61ba42df800328922c3c059806924aa04ac00e800f0a5e032c5f681d91791032e06595b11891032e37886e90a5641ac0398dbd01aa045406582df055a5514038867d243a128c2488fd7036e3ed2065c52b206101ae02280610a8e033c00b80c900d5027e5e187cd16d9027605887e1180501ae33982af0a621bf437b81f3161e1f0416f82b305563fa4275830b062a0712030c06108a2152a030d11f008b0464197401d803a0cbc228844f05ce53aa00ec12729d6119c17283cb0039002e02284f9001e00f400587b515ae16fcabd806b0e16136c26c80610ea21144065406b89f2002c56b87b50dae027408c94c30c461f7c134809f00d6033c90685550dfe0abc350409f8232530c311968e813b002c2df8ad70ce60274081400b808a13e452280cd00164954616400b89f2027c27c8a45008a033460f801718022f043c584f9148a005c02280cd18021494007803d074e1c44094800b183e1b4c2ac86730e16136c26c831714aa1cdc30d90fb10f504a627c8a45002e01140668c01183e003c01e8429088e2f041d3835d0c7e4954616852508121f9443d817c801713e45228045019a005c6008c1f0da6495404f8c2d178214941ae811902fa21ec89e87e5105a002a08cc451089e0c92065c0cb0c4903360078104813f005c223864d086e22dcb1a82a706e90186bf68298808b033404f806109b2136c18b8fff001e13e45228119008a04bc37d86f50ba2204c1508173025104be00784f9148a136c7ff804509b20c5c1338615025e0bbc0e784f1054650b4094412f8c2a3ffc00784f9148a046435884f5285a1a140eb8129850660b2022c4db09b20c5c27c86f90536011204fc09f1eae0184066410388a20c9204fc00f09f2291492a80170232033426c84db096615240798167013e19cc3a987c10816030c2d095810dea13bc23c869f00c20db4569982d2902142c081928b04e1047623a981e819b4e1c36d84f9148a003c00b854b0a9e22dc228844f064a01d438587070b7e1744a248869305610ac278868301990466007924309f258d407dce7d069a0e642a54061818a136426d800f00c23ffc18b967501f609944414061818a136c030811908a20ff4bf684f2823303143a984f280c3018407d84db02ce030c06296350a9219cc2df80172b0a16840078e7d24861f2492a8a45096610dc1cd81052516040a082c50d0a1600f207dc0c5002e1f24ab2800f0aa2111c46984070ce90186062806101f655940c784db002e1f2426c83170c464934062800f0a925b4c33987530f823fa4ac086f509de06b441740fb89b613640308317018a03ec08280c509b6) (ReplayFast.packedGroup 6 0x4d1c28985b301ea0b3c07c8651082e106c2ff881a81f3006c03b83bb0e4a22fc00e816b268e524207ac01b00ee00740b583bb0e4a4d1c32688bf292101de00e91dc8093137404987711ef9006e1dd82d90036012427984ef08da004400e816b06423d7403b83dd04b63cdcbdf85232cb501dea828ea48093006c1dd861f0c9a13cc277846d1119006e00d83bb0c3e193430282bf2c6a021a00dc01d02d6437407a82d921ba01dc00d85b90092069455640f5803a13740254077877601dc30f864d0c0a00740b5827f07d203d440b81ed02ca0dcc0a79505117e0c0c235860504fe441c394839102f61a341dc833b05060dac26081ca81eb03e4a45807780ee010c296915501ea03e600e97ac81eb01dc175815b014700748d9407780ee00740b5949101ea531403b801d008607bc0b5827f07be15cc3f58e5a80ef00748aa8093047101ae078803880af1f743d14053831e594a021c6e9003a08e400e816b0dd209fc02182d51e8e5444a8992cb0dc205a48da913b08b5010e02184ff09f2015a021c01d02d63e0400e827f0dd205ac16a8f472a26544402192cb0b6600740b582eb00a6144c30f84550776205c326860500ee0dca021c41f022e03e4021862d003a1ba413f95132a2205ac03586bf0f96451c15b80a3164d045e00e816b05aa3d1a021c27f008503e6291919c80d7107c03540a381e2028c729406b85aa01ac00e816b047206648d98f4730620d4ca7592cb2cc2148c5934053803a05ac11c91b300a23d1cc18815b2a22544c22e80530b6501ae00e823902d601ac8d9809302b501ae00e948909725f1a022c4cf2cca001200ed4ab0039010e18a8050806b1b6c43a401d822e010c288801d306200d42b1861f0a225eec02284512c6a152488f813123b259a4349868d0ad2006c46282ca808b15442a587530d6204b40ed4035806a01aa021c117152a60c400e80430a22006c02281270a22006c7ab831505d6015c078804901f228cc5cd815b233a0624441852d1c8606dc9be40f98a22006c12780f91105011654a9831003a144400d96652a160d5400d8057005204b40224043b062144400d804303162914c2585f5229601240d2c1a5154d010e00e98310d92144400d804908f6284a00ed8310a22006c54a862d0e4e612c39686910622436c02b81b503160124364801d15222a6c09b80430a563a5455383c7165e211443b84770e9d06d6288983100ae144431687270e5a0c4434890db036a612c0248b0304361eb45b441b58bd601240fb8af4822f144400d8a950092015c18381170c5a612c396831130622ab458397831765045e54a8511009260c45d080570a22012400d9831155a28dc0788189036a14440249831146e006c54a83bb2dd24a5c09391692f76231430f93db0886045c73081b7a98e520430a41b58a2201245b685110092006c54a8a3705ba1d5c9d041af82aa38e2030c11f00c106ae2e280c50199063e0c78142834b18dc12782870161068636d82b503e620ec1d740d38882587428796e92632034c12e81b50a95067e9618112832b599407985da831f1a7c13b80e507d5060e42a91a7008d05fe012832b0e1105f606e8545114505de06195ab095d05d6755905308ee41ea0b8d63521ba1194bed84a92b72152a0b4c52f02d616ca0a4c4eb0a81050e3738848828317f40e38797044d04be1228a50825305540ab8dc4824f4f740ba950b0a9d04762fe85f10cfe08a203ec49d00f9014e02984dc8233542c2b94117a9562eca08ad4230345040e282930710ce4eea02acf5701a2447c02a85b681fb00148a540638db6018a070c31b00a1001e095800681ab58741dd850f0c4e474c22083f50696512c7b340cd80061c2a059c2a50b6e0a84072861d1119027608f8d5d02aa36c2034d3e32a36188c4154029800e3ffcb32816b01e6059c1d0802d01fa00a4034851101a259941d992dd00920fe401e86c5019a2a9c16a88bc80d300a4016816701a25994079816b1ffe1d4c33987c102ee2a542ec402981fa00b40b3966501e60e840038fff013a00a402886831fe500a604e802900a21a0c82140298186035402883190d060bf470a8051063a034481b803f0382030c14f80d102d614bc2008e9b022e00a4410838b10be40ea014c029016648f410586570bca01a481740d580a21a0c6cd409d8186228404e80bb8176055c11540bd828605046ac40bb9b7e04fc6a2409d807e0704068863501860a7c059816b0a5e39046eb8d650056045c0a2805111860c6418e885f03d208ac7908401071648f4105865701763c74034c3f9286218a411340618dce4fc416540599baa056475c402d82ce599407983a1000e00b432380fd00b2217c9b282590d0622ea02cc04f0e161aec92a930f11fd00b60b580070db600b435c88c10e0e162c42f872b0f0a1b2c17c8562805b03f436d81672cca03cc1d08007005a0164030885f05a21c2cade84cb09da07fc03488ff013a17fc47a82c90d06014204ec70b05a21b6c29f82cb11ea06bc190826f029d01a60b580170ad201a4028406182d6001cb3280f3074200b403084d10f9222ec034c195020501860b380d10a9605aa02cc16b01a20ed4287879f00d100b60b3966501e60e840038fff005900be4318354805b1b6c017802d01ba09d41f6831d081a13cc27885f507821a44236858b004a)))) (q (q (ReplayFast.packedGroup 6 0x294a007c0bf00ca003c02f806b0066117c5248a532c9614a48e386a506be5f0c33781d90d0221dc528824315d204143a4844d0f025dd406a8a4f14720f5c1ae92ae801f017c035803314921b4429491c7004e21dc3a49869009a003c09740bf80a202fc34b922b00be01ac0198a49238e21dc3a49869009902fe0be816b11ba025c00e817c80cb0714028405f8066019452b4033b0760194437874d0066017c27e890114ca04a4028405f80a204a4019806514e201940198a6500be291c2938051012e142c7c2908d0a8a422425b93871519017e019806510e2437c1948243050a111c3268671045e19cc30e8a370b420dba019c865214a533c8d091c7106e07c40358a3b14ba1944b878a5f0066111c13481b900be59241c892d9016100ce43290a5238e533c8d0883703e201ac51d8a5d0ca210a416288971136297c0dc805f2c9202c41a2850702ba0eb40df838d10e2437c43587d1064e0ca405f923d023603bc01941f194b228f41318a6883df21c443f90cc838b05f42d280968253215404b40659562012202dc09700a10166032812900b100760b58189003a08e40e38697000207ba00ec18902d600740f884dd038a0fbc7bd831f00b50076196818902d614141f79689063e00748d78a6483e300040c481c70d2e05ac0f7c1f3016d04be127812e83db14dc05b41538a96054c227837683b74c74961830a83b31b244358879260255220ebc0a300a1054e0a98eeb0d323bb20a9c153210a125483441538d3241ba064ce1d02b23b7a048cf271de2054c718407f81220bb4064809b00fe13ca0eacebb02b2375a048c091118506a638381a90e05063698f97911875032e3d18535031901060ea80408027004c065406f802601ba0e7c0132515073600987e68397004c4054191802606420e3c0130edd071600984bc8387004c23941b78026115a0dac0130f1906b60098818834b004c34141a1802623b20c7c0130fa9062e00998248313004cba24187802627da0bec013063505ee0098c6882d3004c5754165802630b20a2c013189904c60098c7a824f004c5f8411780262fe2089c013176903e60098c9481eb004c5aa40e58026321a070c013159d036e0098bac81b3004c54340c780263092060c013180102f60098ac48157004c2b240a380260c62031c0130a2d010e16f80a3101e0c34021806324aa0c82031c6db000249ec8954043a70e018c16f80a3101e084c36d826d0002137c2e080430db606b416640a380c60a741a14063a70e0b7c13680630411025e009831c8127044c9384091817a39040a28d6480d7004c23288550dce0214107806a810b00a4269895a80d72154b0e80dd008a01ac014811f02f901ae7c287931e0e03040e1405b8026016c638851d18a9016e00985230a5230da02bc2f900a1012600980e080872024b29403580260242013d0e10e6d00860639264803b14747c2401b896a6002009c013003a05ac010801b004e00d435c81fd115a028c2908523010a2ae45e184ff2cd603c41028e4b05ea2c5a01ac01d2366009c009801b0a42148c01a8bf72912024c29640358026148c2908027003a05ac010801b00862ae4c10948908a61df47bb40278026008400d8027014614742908aaf00862f32013c013003a05ac00d80491ea6006c0098049003a05ac01a8021004e15cc0c686b9003a05aca2581a113b9009e00d801d02d600d417c802680930074044851d0a4249540498bca806b00749b280891eb9009e35c929d002600740b5801b004e114c2d9803501561162013c01d02d6006c04b4013803a05ac00d82390d7201242c6802724aa015c07a81fd0db2004c1b182fb0e060e5c10b4057803a08e40248039148a144c01092550b1a05ac00d81870ae602240c68e571e061094078813706222a4a024c01d02d6008400d80d908a6016c02b8049011222a42b9806b1cad015e072805b003a006c06c845304721ae40b580210daa07cc01c80db00ae22a4078873f01ef512c89f40e580b6007411c801b0042036407280f70daa1ae40f9845302d64b0ca8280392d161c7407888a881ef00740b580f581120d1c7ae40e580b6007400d816b01f2007411c866d0935016e00e801b01b2114c11c86b902d6008436c805b01b600e47a6966b1151016e00e82390db21ae40fe801301ca1c9402d80f681cb007411c86b908ca039427983c1077e0fca072c6b903fa1b6423280e511160d841f540d9803a52bc11c404981123dd2010c85501ea0004370860f04da11b4010936505be036495381a1059a071c1a0402181ea0074010816b009208e207ac855003a006c07a830f02d603e60448f5281eb0c8400e816b00363d7442a808881b31b54a9c829b0399008606c801d02d608e4a45801d07be006c42a84dd051a008206cc01b003a16349c6833902d6025e92a808906423d72044c28d04f901de28184ff0079008604b8f7a8037006c9a380770e46008406c84eb0112007497e40d9803601dc86c8021216e1c8c34b81f3003a02660b580b6806b048c01a408986f60c82010c01d0036008485b84dd047201dc391872502d64d1c28983bb21b216cc34b80890c0a19341678875016d02261b994908043006c00e80770e461c940b5851309d603d405584dd01b2022404c802107e5036600e864d111e163c34480d881eb006c00e823902d6) (q (ReplayFast.packedGroup 6 0x5a6c01481090595037e55880c7014e2fdc5e88ab905aa431c42e87bc814f09d40ed80a71c29032e8a88865214a182c39c94cf06be2fa202ac0d3025d014e17c80548097037c34884eb00a6012a052c15702b23ada04dc12d00510086a258883004219ea00fc54329ae032c232849f023613dc160855d227e17ec2f093f901490066b29801f003205b404d80f90ffa1fcc2ae40ef820a03ba05fc0bf0a1605065db8529178503762138a2d0839032e06580dc80bf195c0ef400980be0022030c061001104f60a98008826f522c00440438086002209ac6572cf104c632b8194825f2334004412983560022005c00b0011000e0018008816702cc00440cd819a0022062c0c50011049e32b9650823b3fa4004411b8826002208bc2230011005e00b800880df195c03741138cce0022081cad3001104062c8800881f31d4c00440f591560022076c4370011029632b80a481d30df400440e795ae0022072c2690011036e32b951a81b3490c00440d78b7e002206ac64d0011034e3118008816b187400440a18b9e0022042c6570ca901e6226800880ef195c2ee4073888e0022023c6e710aa119404280fc807301dc0e140358a9206a200dc1bb0399003e1df826e8013003c00d800910aa2b0401a8c2700d600e4291825f03de2c8486f8383064e0b5429686bb1826498492f88651836429413194cf177900d60078855158200d45588b20806b006c7e184f9095900260078009184e2ac40078b21184e1b845fe913b01b22ef2004c009001e29440fa801a8013003c00d805117fa00d439891c710ee21fc3a490df24c2304c023830d15820f44193986900720b4c00480d503f6035a023c00f17fa00d4398801b164203b40518ac0806b003c00d852d00a214a401a8b21026e42f201ac00f003607ac528830d233a2b02007c0350036003c27e86af0e36219487b975302b500d6007852f02d6006c27e86af0e3621bc3a6853d0852135c29d400f806a003c03980a102b6011c59690cf10ee1d2400d850b0d5e4aec52f818d24ce080a023c00f00e6120443b87493076006a01bc50f01aa01e2007cab10142003c023930f1886006c28586af165a2c7409b8b4514be1e540f1823f0c0e185c30880b11876143c1da94d72456034c0cf819706c2039c3488bcb232e04f400880a726a237d41fb8e1f0486162401b85791c59003e558934701420664987837900364d1c28580b516222c74ba98137047e081400787b314361844559877310e22f7c0a5869501d6210205ac527014e1eb4293930f0d520d747b6873b1c4101ce05a8073050a031e186805080e72bb4078801b0a16028405a82eb02b6011c03982a92a163aca039c0732a163ac205ac01b16ae078c32f40a380020c8405140a180d6011e0238035803600d409b86af2f45011e0238b3902b605ac7a9830d15aa03c408c8e5680e73954a8291010125011e00d8a6b0c3208fc0ad8b39006a011c56a80f10232025c74640478472150400e816b09d63dfa01ac50b003701cc07c803502b60bac00d885502d2011c0bd8521024e42dc86e813309f202d40634035806a03e4039c01b00d60cb40bd4035803600d40c1817a806b006c01a812721ba13e485b8133018e21549ce8169016a03d201ac52f00360fec01a80db30a205ac961818a806b0fec29783c30989006e08080730036455407c401b803600d407a81450da204cc5cf4073828a14b4366803501ea040400d8133014244ec03940a1828a14b4366803501ea006c09986e100e72e7c07c4035803604cc0a282eb027604e40ad8073063e03e4368848110f621e443e882d0fde1dec0af80e90a5a467401a81690142079437281310396039459a86a7253103a600d813902761b6c07480a1006903a6063801b00e60be4175815b02d25414074407385d601ca080c145024e040407c86d12f52006a080cab101ea049c06c81448037051400d80f90dc22ac407a913b024e036629387ac8037051436880d90a361cdc43e874d0036031a06cc1450a5205ec08081450da25ba486c84f90376143c22f80db018e1cdc13d887910ee03643e890c10eda5d4c07a968902d206cc07885cb02a23aa2080c127020203d432181450a4a1b4421687328203190c0a285250da21ccc43e877b10f644f40c38275014e4e8406c968902d24674296816102c61b6c09a80ff018e03c408081a7059a53ac0038e568203029c32185250da21ccc43d913d2bf6090411b835906b607841268249020103f626880fc8197134400240a38db644ac9c3807d03e500b6268802d051100867af81a12896018c23686970d22062401080a32ad2594c06581f30471028e03181a128960ed4206846d0d2e1a7c08181130c0a05f40518321261e44ec0a09117023a0b32089c1e702f9040e031862f02f900861f2802081df044c2848164819f074c0c040718a5201c205fc1cf022d0206040816b09a22154b4d4081833a0b7c003406181a20182032cabb18062edc295827080c3033c06188b280bf11941348223216e1b9c040861d0156100a026c855039d00b60038061005900ce2fd86030dce12c425584cf21f21d141e24015802a3b6a013c0010d22069427b400f817e0194007805f0066119401c8a490a46471c43e887f0e9a437c19382d3004e56f425983bc804f017c01984651492003c01c85230206) (ReplayFast.packedGroup 6 0x2c07480148023008401180110146075a010c02303ae0004008806b286e00c4010804e80470024035801d0ad2001cad58057003f410c70a81591db900460358009003a15a401181d700020044079801f00430074004911f055a0344275802e803f075c136801d06c20254190401180d6002400e8569004600440eb96af000e03ccb32805f0092001c00495ab06e2178cb6994372c2a0d34b538077004e151427585c3003e27c45a581b5004205d200fc01f044200f2013c625003e0ac2008c1d704da00741b080092d5e48ac287869708da010416580112cca07441db402380120014093807e8013002401184d10511008e00980098012001c961801c8013002440d401f80e202c2004c08d0039001e00f80070012021407c401f800e004e42a800d803e075a004c073001a0cbc0308167004e016c00e80d5000e009c039800d065e5854036812b002600242b48117016a02cc17c81148027075c0be80b2801b039400e800700121ff49684007803a001c01483d2800f00ac01a80c509d6001c047803309b60eec07e81d7274604e409d80290db609d41bd816f0dfe0b3400988b10392036c0068023030900d601980070aa100ce014802b03760e5486d82e10c2900a601584d909b600cc0eb8035037600a4b1a814e806b001c015803303ae154427587d905fe3d7a019c02b2aca001c01981490aa100ce01581bb072a436c34f82968057001c144402988920ec421e80ce800f001c01981d6800f0eec023801d006a13ac01480f32cca09d42b48541000e1c2c01b802b01d900d600e8029027258d486d90dd06fe1a4434b803500761c0a014c4d10a8a58d4014403ba9b60f3a01bc2750db60eec38595bd03fe089413186510ad200ac06e4033803a21542b4801d2c2a45548958347256d00be040854a802700bc00e8013006e06947af401381fe02f40198012806f455407f9407006e059406085291ea500deb3d801c805f00740eb80ff000e1b2c0d280508027455400e9505280e004c0178e568067455407f9407031e00cc2948f85005f075c13a86db006e0074a82809b000e5994365802f034a0c12019c0c101e20382015c6db00f60b32014c23d025a4d840c2402781a6045a010c0210196129cb2c809e80431a9410f401d8042009c0aa801d0052512c0de87430186059c04e813f1c7100a6010802702aa055c6e4801d023e599407983a1288a02ec0104027803a009c08f94452cca03cc1d0822a804f024400e944b0e8608aa010cf27003a008408f8fff037a375c01f8f1b058208cc784402183aa007400c80210a8a06ec079944b01861d0c3d0806902ce043c790803f1d7635947868f1f1c82123c01d86c3038202e2010c01d0042030c3a540218042016400c94d7020a0964b74804d01dd00860eb8021004e001436d801d091a00a40ac8eba80531ba400e80191b8236d40148059001604d41278dcc8053044429781bb0a8a37446e9838b091e48da013c097014a373a010c1d704ea007406187a10152059c041812d0612025c00295bd21b205da00ec0190512006400e8f5f13ba009c0eb8021003a2774056801d1ebe277401381d707da006428781bb033603ac04b80050fe6157406240278246000403e82c310e90086268801f800a016a00ec76101ed006600c84f708da119404c810d003a026400c84f708da11940868121288a05ac34f840d03ae203c0d1802102fa06440db820d0116009200ec4f70d2e1a441f6801d012e49ec002401982d602dc00f9445076a009c0eb8855021a52e403385e10031009e20683c1004a0ed41f782c1030200740b583ed288a025c10e8018803f038c0e3401980c6220a002c051018e00ac02e8045034a0014014811f024a026c0799665279a00cc558840d29ae228c1b880df069a06ec2f180190fb608ac064814108ee06bc72040198476087410c8027266a0152002c0af05da44fc0dd850f000a086405b801f0031011602e802b1562031c0b5804500a100ce0288033018e05ac02e802b156201160d28f8503120222019c05d0056031c019804500ae143c0dd81b3081a029c0378289016e1e4c2ad801880df4f34b32813506e200fc2f1806e814f0aa4042c13500ff093c01f4045818e02fca6b811900fd00ce02e802b156209d406386e7020e050c232961d015600ccb1a84f1029e0be40c94033ac3a119413a8143008a021427683bf078209e401285f3006502163148465004e13dc8b291bd03261bbc09c80850af605fa02ec02b00ba015c85b405d83d203d402e83bb005609d406380f92d3604d402881a5004e4364b7486970376162c16680a700f65f7409840f98512077413940df80520494033807f284e0be445d40a78de60c040aa88b080bb029c06f816b00ba08e2053c3bb02d607b405396e9009613ba053c06302d607b41f380a7104d037e85b80bf80ae00aa053c02b02d64dc2015c02b25f902363e4828880573d7c015827503d20c2c063969b2cca03cc01480f900ce047ca7082cb03621a5c01190db06ea06ec2c7402ba5fa031c0f482750616037c5588109014e1914099852f1ebe5a6cb3280f3005215a40d8810f058e0b2c0bc87450d8e5e1c8ba887710fa090c12782490eda1dec08e808d2da6051c0a68079005602fc81b81611bde40ca084c2750211037e13a80c701be04267af80f98dce))) (q (ReplayFast.packedGroup 3 0x52400c40038012001c008800b0a8a003400b80032b7a00740bb8569001e03a400f400f801a0044004800b0a8a03340508017000e035c1bb8003003a15a428796d309da04a4a3f800f026e075c0a78087022615d429f83470202016a006c00d0012004409b801d001613acb0a80072b5621542b4801f068e0a02005d635002204dc0048007003a03ccb3295ab2c2a0084068854900f2101c434911f01f605c41b8802301b2002c06680e700ea04f400a839d09de03a430181a5020605cc12880648047007409b801f06420014029805a80430084004809b0a9500860038009003a56acb32801110aa15a42a5812d09c6) (q (ReplayFast.packedGroup 2 0xbe497e400983ae4e1c02188c70145001e19c81d7000e007417c802c800f0ce40eb816b25fa0be400490b7000e02bc7bb801b227d0026232816b03ae0be487484f507820efc0048039012500260eb910102160b044418025043a0602003c16b0852001c11c85b300261372003c01902d6001c9b981d6800f) (ReplayFast.packedGroup 1 0x51000605ac000801d035a3d7a000c0510006001c002816b00021b84a484001803a075c000881507b261ac025881a800f001c0018009003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37296 : (runProg 6 (evenMask 217) (s37296,get4 s37296 0) p37296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h23 h30 h32 h64 h78 h79 h87 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u31 := (R u32 (R u23 (R u15 Z1561 15) 23) 32)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s37296 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R (R Z7726 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z1100 u30 30),Z4721,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1986,(R Z5759 u106 106),Z1986,Z1986⟩,⟨(R u117 Z2748 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3911,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u65 Z212 65)⟩,⟨Z1296,Z5185,Z1296,Z1296⟩,⟨Z2160,Z5861,Z2160,Z2160⟩,⟨(R u57 Z2921 57),(R (R Z7128 u30 30) u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4402,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1487,Z5528,Z1487,Z1487⟩,⟨Z2362,Z6469,Z2362,Z2362⟩,⟨Z3098,(R Z7303 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z859,(R Z4581 u106 106),Z859,Z859⟩,⟨(R u4 Z1827 4),Z5674,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,Z6821,Z2609,Z2609⟩,⟨Z3491,(R (R (R Z7485 u16 16) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R (R Z7760 u30 30) u111 111),(R u65 Z32 65)⟩,⟨Z1122,Z5109,Z1122,Z1122⟩,⟨Z2026,(R Z5782 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2782 117),(R Z7019 u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z281,Z4166,Z281,Z281⟩,⟨Z1335,Z5356,Z1335,Z1335⟩,⟨Z2225,Z6010,Z2225,Z2225⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7151 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z580 68),Z4486,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5547 u106 106),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u15 Z2410 15),(R Z6577 u31 31),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7391 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z914,Z4609,Z914,Z914⟩,⟨(R u68 Z1863 68),Z5697,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,(R Z6860 u111 111),Z2666,Z2666⟩,⟨Z3564,Z7548,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3828,(R (R (R Z7793 u31 31) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u23 Z1155 23) u31 31),Z5144,(R (R u23 Z1155 23) u31 31),(R (R u23 Z1155 23) u31 31)⟩,⟨Z2058,Z5806,Z2058,Z2058⟩,⟨(R u53 (R u23 Z2819 23) 53),(R (R Z7067 u64 64) u128 128),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4274 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1384 91),(R Z5378 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2258,(R Z6158 u111 111),Z2258,Z2258⟩,⟨(R u121 Z2979 121),(R (R Z7192 u16 16) u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4517,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1724,Z5572,Z1724,Z1724⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6722 u31 31),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7435 u16 16) u31 31),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z987 4),Z4666,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5715 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2698,Z6901,Z2698,Z2698⟩,⟨Z3619,(R (R Z7642 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u68 Z165 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5162,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u57 Z2086 57),Z5844,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2891,(R Z7086 u31 31),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z427 65),Z4308,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1429 91),Z5408,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2291 u106 106),(R (R Z6314 u16 16) u31 31),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7274,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u31 31),Z4551,(R (R (R u15 Z729 15) u16 16) u31 31),(R (R (R u15 Z729 15) u16 16) u31 31)⟩,⟨Z1789,Z5654,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6769 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3375,(R Z7461 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u53 (R u23 Z1036 23) 53),Z4693,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1961,Z5740,Z1961,Z1961⟩,⟨(R u53 Z2722 53),(R Z6938 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3682,Z7683,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R (R (R Z7738 u30 30) u31 31) u111 111),(R u1 Z18 1)⟩,⟨Z1104,Z4725,Z1104,Z1104⟩,⟨Z1998,(R Z5770 u106 106),Z1998,Z1998⟩,⟨(R u53 Z2754 53),(R (R Z6998 u30 30) u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4126,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u65 Z219 65)⟩,⟨(R Z1311 u30 30),Z5189,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2190,Z5865,Z2190,Z2190⟩,⟨(R u57 Z2928 57),(R Z7132 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4409,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1498 u125 125),(R Z5532 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u14 Z2366 14),(R Z6494 u30 30),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3102,(R (R Z7331 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z882,(R Z4585 u106 106),Z882,Z882⟩,⟨(R u4 Z1834 4),Z5678,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z6833,Z2623,Z2623⟩,⟨Z3527,Z7501,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1126,(R Z5128 u106 106),Z1126,Z1126⟩,⟨Z2030,(R Z5786 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2786 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4173,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1339,Z5360,Z1339,Z1339⟩,⟨(R Z2237 u111 111),(R Z6062 u30 30),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2949 57),(R Z7160 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4494,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),Z5552,(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R u15 Z2420 15),Z6630,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7397 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u23 Z924 23),Z4614,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u53 Z1877 53),Z5701,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2670,Z6874,Z2670,Z2670⟩,⟨Z3586,(R (R Z7577 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3832,(R Z7800 u111 111),(R u4 Z148 4)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z5148 u106 106),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2065,Z5810,Z2065,Z2065⟩,⟨(R u117 Z2833 117),(R (R Z7072 u16 16) u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4288,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1389 91),Z5383,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2266,Z6214,Z2266,Z2266⟩,⟨(R u57 Z3000 57),(R Z7200 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u14 Z674 14) u16 16),Z4530,(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,⟨Z1735,Z5576,Z1735,Z1735⟩,⟨Z2498,Z6734,Z2498,Z2498⟩,⟨Z3331,(R (R (R Z7444 u16 16) u30 30) u31 31),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z1002 68),Z4674,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,Z5720,Z1935,Z1935⟩,⟨Z2705,(R (R Z6916 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3644,(R (R (R Z7651 u30 30) u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,Z7823,(R u68 Z169 68)⟩,⟨(R u57 Z1253 57),Z5173,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),Z5848,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2904,Z7093,Z2904,Z2904⟩⟩,⟨⟨Z436,Z4376,Z436,Z436⟩,⟨(R Z1446 u96 96),Z5412,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u109 Z2326 109),(R Z6330 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3052,(R (R Z7282 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4556 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1802,Z5660,Z1802,Z1802⟩,⟨Z2581,(R (R Z6783 u16 16) u30 30),Z2581,Z2581⟩,⟨Z3428,(R (R (R Z7467 u16 16) u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u117 Z1058 117),Z4699,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,Z5744,Z1966,Z1966⟩,⟨(R u53 Z2729 53),(R (R (R Z6945 u16 16) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3690,(R Z7689 u30 30),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R (R Z7745 u30 30) u111 111),(R u65 Z23 65)⟩,⟨Z1110,Z4732,Z1110,Z1110⟩,⟨Z2003,(R Z5774 u106 106),Z2003,Z2003⟩,⟨(R u53 Z2758 53),(R Z7005 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z248 14),Z4146,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u14 Z248 14)⟩,⟨Z1325,Z5328,Z1325,Z1325⟩,⟨Z2198,Z5869,Z2198,Z2198⟩,⟨(R u121 Z2933 121),(R Z7137 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4416,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1535,Z5538,Z1535,Z1535⟩,⟨(R u109 Z2377 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7355 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z895,Z4594,Z895,Z895⟩,⟨(R u68 Z1848 68),Z5689,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2645,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2645,Z2645⟩,⟨Z3534,Z7510,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R (R Z7779 u31 31) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u23 Z1132 23),Z5133,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z2044,Z5797,Z2044,Z2044⟩,⟨Z2805,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4181,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u91 Z1370 91),Z5366,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2241 u111 111),(R Z6090 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2953 57),(R (R Z7169 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z595,Z4502,Z595,Z595⟩,⟨(R u65 Z1689 65),Z5557,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2455,(R Z6662 u111 111),Z2455,Z2455⟩,⟨Z3211,(R (R Z7413 u16 16) u30 30),Z3211,Z3211⟩⟩,⟨⟨(R Z966 u87 87),Z4650,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1900 117),Z5705,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2677,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2677,Z2677⟩,⟨Z3594,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3854,Z7806,(R u4 Z157 4)⟩,⟨(R u23 Z1192 23),(R Z5153 u106 106),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z2076,Z5814,Z2076,Z2076⟩,⟨(R u117 Z2844 117),(R Z7076 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4294,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1393 91),Z5389,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2274,Z6266,Z2274,Z2274⟩,⟨(R u57 Z3011 57),(R (R Z7248 u30 30) u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4541,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R Z1762 u106 106),Z5580,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6741,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3341,(R (R Z7449 u16 16) u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1010 68),Z4682,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,Z5724,Z1945,Z1945⟩,⟨Z2710,Z6926,Z2710,Z2710⟩,⟨Z3663,Z7662,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R (R Z7829 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u121 Z1270 121),Z5177,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,Z5852,Z2140,Z2140⟩,⟨(R Z2909 u128 128),Z7110,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4384 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5416,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R Z6346 u16 16) u64 64) u128 128),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R Z3075 u64 64),(R (R (R Z7291 u64 64) u111 111) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4566 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1813,(R Z5665 u106 106),Z1813,Z1813⟩,⟨Z2585,(R Z6788 u16 16),Z2585,Z2585⟩,⟨Z3455,(R (R (R Z7473 u16 16) u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R Z1070 u87 87),Z4706,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1972,Z5748,Z1972,Z1972⟩,⟨(R u117 Z2737 117),(R Z6961 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3707,(R Z7701 u31 31),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R Z7751 u30 30) u111 111),(R u65 Z28 65)⟩,⟨Z1116,Z5082,Z1116,Z1116⟩,⟨Z2010,(R Z5778 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2762 53),Z7010,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4154,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1329,Z5338,Z1329,Z1329⟩,⟨Z2213,(R Z5970 u16 16),Z2213,Z2213⟩,⟨(R u121 Z2938 121),(R (R Z7142 u31 31) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4473 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5542 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2406,(R Z6550 u30 30),Z2406,Z2406⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7361 u30 30) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z903,Z4604,Z903,Z903⟩,⟨(R u68 Z1857 68),Z5693,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2660,(R (R Z6853 u31 31) u111 111),Z2660,Z2660⟩,⟨Z3540,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3809,(R (R Z7788 u31 31) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R u23 Z1151 23) u31 31),(R Z5138 u106 106),(R (R u23 Z1151 23) u31 31),(R (R u23 Z1151 23) u31 31)⟩,⟨Z2052,Z5801,Z2052,Z2052⟩,⟨(R u53 Z2809 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4188,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1375 91),Z5372,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2248,Z6142,Z2248,Z2248⟩,⟨(R u121 Z2973 121),Z7184,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4510,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1700 65),Z5568,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2475 u64 64),(R (R Z6686 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7430 u16 16),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z978 4),Z4658,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),(R Z5710 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2681,(R Z6891 u30 30),Z2681,Z2681⟩,⟨Z3614,(R (R Z7632 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R (R Z7811 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5158,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2080,Z5840,Z2080,Z2080⟩,⟨Z2878,(R Z7080 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4303,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1413 32),Z5401,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2285,(R Z6294 u16 16),Z2285,Z2285⟩,⟨(R u121 Z3028 121),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4546,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1770,Z5584,Z1770,Z1770⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6747 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R (R Z7453 u16 16) u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z1016 68),Z4689,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1950,Z5735,Z1950,Z1950⟩,⟨Z2716,(R Z6932 u16 16),Z2716,Z2716⟩,⟨Z3675,(R (R Z7672 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3883,Z7835,(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5181,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2154,Z5857,Z2154,Z2154⟩,⟨(R u57 Z2916 57),Z7120,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4396,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1476,Z5523,Z1476,Z1476⟩,⟨Z2348,(R (R Z6398 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3088,(R (R Z7298 u16 16) u31 31),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z840 65),(R Z4574 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R Z5669 u106 106),Z1817,Z1817⟩,⟨Z2602,(R (R Z6805 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3462,(R Z7479 u16 16),Z3462,Z3462⟩⟩,⟨⟨Z1088,Z4714,Z1088,Z1088⟩,⟨Z1976,Z5752,Z1976,Z1976⟩,⟨(R u117 Z2742 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3713,(R (R Z7711 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R (R Z7729 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z1101 u30 30),Z4722,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1990,(R Z5760 u106 106),Z1990,Z1990⟩,⟨(R u117 Z2751 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3954,(R (R Z7842 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1302,Z5186,Z1302,Z1302⟩,⟨Z2161,Z5862,Z2161,Z2161⟩,⟨(R u57 Z2922 57),(R Z7129 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4403,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1490,Z5529,Z1490,Z1490⟩,⟨(R u14 Z2363 14),Z6471,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3099 u128 128),(R (R Z7304 u16 16) u111 111),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z864,(R Z4582 u106 106),Z864,Z864⟩,⟨(R u4 Z1828 4),Z5675,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2610,Z6823,Z2610,Z2610⟩,⟨Z3495,(R (R Z7486 u16 16) u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1123,Z5110,Z1123,Z1123⟩,⟨(R Z2027 u111 111),(R Z5783 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2783 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),Z4168,(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1336,Z5357,Z1336,Z1336⟩,⟨Z2230,(R Z6018 u111 111),Z2230,Z2230⟩,⟨Z2946,Z7154,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),Z4489,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R Z5548 u106 106),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32)⟩,⟨(R u15 Z2411 15),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3203,(R Z7392 u111 111),Z3203,Z3203⟩⟩,⟨⟨Z915,Z4610,Z915,Z915⟩,⟨(R u68 Z1864 68),Z5698,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,(R (R Z6862 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3566,(R (R Z7551 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3829,(R (R (R (R Z7795 u31 31) u64 64) u111 111) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,Z5145,Z1182,Z1182⟩,⟨Z2059,Z5807,Z2059,Z2059⟩,⟨(R u53 Z2820 53),(R Z7068 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4275 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1386 91),(R Z5379 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2259,(R (R Z6166 u64 64) u128 128),Z2259,Z2259⟩,⟨(R u121 Z2981 121),(R (R Z7193 u16 16) u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z661 14),Z4518,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1726,Z5573,Z1726,Z1726⟩,⟨Z2491,Z6725,Z2491,Z2491⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7436 u16 16),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z989 4),Z4668,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,(R Z5716 u106 106),Z1924,Z1924⟩,⟨Z2699,Z6910,Z2699,Z2699⟩,⟨Z3620,(R (R Z7643 u30 30) u31 31),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R (R Z7817 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R Z1234 u96 96),Z5163,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2093 57),Z5845,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2892,Z7087,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z428 65),Z4310,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1430 91),Z5409,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2292 u106 106),(R Z6319 u16 16),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3039 121),(R Z7275 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u31 31),Z4552,(R (R (R u15 Z730 15) u16 16) u31 31),(R (R (R u15 Z730 15) u16 16) u31 31)⟩,⟨Z1790,Z5656,Z1790,Z1790⟩,⟨Z2576,(R Z6776 u111 111),Z2576,Z2576⟩,⟨Z3413,(R Z7464 u16 16),Z3413,Z3413⟩⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),Z4694,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1963,Z5741,Z1963,Z1963⟩,⟨(R u53 Z2724 53),(R Z6940 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3683,(R (R Z7684 u64 64) u128 128),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R (R (R (R Z7740 u30 30) u31 31) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1105,Z4726,Z1105,Z1105⟩,⟨Z2000,(R Z5771 u106 106),Z2000,Z2000⟩,⟨(R u53 Z2755 53),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,Z4134,(R (R Z7848 u64 64) u128 128),Z225⟩,⟨(R Z1313 u30 30),Z5190,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2194,Z5866,Z2194,Z2194⟩,⟨(R u57 Z2929 57),(R Z7133 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4410,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1499 u125 125),Z5533,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u14 Z2367 14),Z6509,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3103 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z885,(R Z4586 u106 106),Z885,Z885⟩,⟨(R u4 Z1836 4),Z5679,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,(R (R Z6838 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3528,(R Z7502 u30 30),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,(R Z7772 u31 31),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1127,Z5129,Z1127,Z1127⟩,⟨Z2032,(R Z5787 u106 106),Z2032,Z2032⟩,⟨(R u117 Z2787 117),(R Z7031 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4174,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1340,Z5361,Z1340,Z1340⟩,⟨(R Z2238 u111 111),Z6074,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2950 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4497,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z5554,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,⟨(R u15 Z2421 15),Z6634,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7401 u16 16) u30 30),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z941 u27 27),Z4618,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1881 53),Z5702,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2671,(R (R Z6877 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3589,(R (R Z7587 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3833,(R (R Z7802 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u23 Z1189 23),(R Z5150 u106 106),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z2066,Z5811,Z2066,Z2066⟩,⟨(R u117 Z2834 117),(R (R Z7073 u16 16) u31 31),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4290,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1390 91),Z5386,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2267,(R Z6222 u111 111),Z2267,Z2267⟩,⟨(R u57 Z3001 57),(R (R (R Z7201 u16 16) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4533,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1750,Z5577,Z1750,Z1750⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6738 u30 30),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3333,(R (R Z7445 u16 16) u30 30),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z1004 68),Z4677,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z5721,Z1937,Z1937⟩,⟨Z2706,(R Z6917 u16 16),Z2706,Z2706⟩,⟨Z3645,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3876,(R Z7824 u111 111),(R u68 Z170 68)⟩,⟨(R u57 Z1254 57),Z5174,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5849,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2906 u128 128),(R (R Z7094 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z440,Z4378,Z440,Z440⟩,⟨Z1447,Z5413,Z1447,Z1447⟩,⟨(R u109 Z2328 109),(R Z6334 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3072,Z7283,Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4562 u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1803,Z5661,Z1803,Z1803⟩,⟨Z2582,(R (R Z6784 u16 16) u31 31),Z2582,Z2582⟩,⟨Z3451,(R Z7468 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u117 Z1059 117),Z4701,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z5745,Z1968,Z1968⟩,⟨(R u53 Z2732 53),Z6947,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3691,(R (R Z7694 u30 30) u111 111),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1113,Z5076,Z1113,Z1113⟩,⟨Z2004,(R Z5775 u106 106),Z2004,Z2004⟩,⟨(R u53 Z2759 53),(R (R Z7006 u31 31) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z251,(R Z4149 u106 106),Z251,Z251⟩,⟨Z1326,Z5333,Z1326,Z1326⟩,⟨Z2200,Z5870,Z2200,Z2200⟩,⟨(R u121 Z2934 121),(R Z7139 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4418,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1544,Z5539,Z1544,Z1544⟩,⟨(R u109 Z2382 109),(R (R Z6534 u30 30) u31 31),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7357 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z897,Z4598,Z897,Z897⟩,⟨(R u68 Z1851 68),Z5690,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2646,(R Z6848 u31 31),Z2646,Z2646⟩,⟨Z3536,(R (R Z7511 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R (R (R Z7781 u31 31) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u23 Z1135 23),Z5134,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2046,Z5798,Z2046,Z2046⟩,⟨Z2806,(R (R Z7036 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z334,Z4182,Z334,Z334⟩,⟨(R u91 Z1372 91),Z5369,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2242,(R (R Z6098 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 Z2954 57),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z599,Z4505,Z599,Z599⟩,⟨(R u65 Z1692 65),Z5558,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2456,(R (R Z6670 u64 64) u128 128),Z2456,Z2456⟩,⟨(R Z3232 u64 64),(R (R (R Z7422 u16 16) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z970,Z4652,Z970,Z970⟩,⟨(R u117 Z1903 117),Z5706,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,(R (R Z6883 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3595,(R (R Z7611 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R (R Z7807 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u32 Z1197 32),(R Z5154 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2077,Z5815,Z2077,Z2077⟩,⟨(R u117 Z2846 117),(R Z7077 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4298,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,Z5397,Z1394,Z1394⟩,⟨Z2275,Z6270,Z2275,Z2275⟩,⟨(R u57 Z3013 57),(R Z7250 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4542,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1763 u106 106),Z5581,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6742,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3351,(R (R (R Z7450 u16 16) u30 30) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z1012 68),Z4683,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1946,Z5732,Z1946,Z1946⟩,⟨Z2713,Z6927,Z2713,Z2713⟩,⟨Z3671,Z7663,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3880,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u68 Z174 68)⟩,⟨(R u121 Z1271 121),Z5178,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2147,Z5854,Z2147,Z2147⟩,⟨(R Z2910 u128 128),Z7112,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z464,Z4386,Z464,Z464⟩,⟨(R Z1472 u30 30),Z5417,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6362 u30 30),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R Z3078 u64 64),(R (R Z7292 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4569 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5666 u106 106),Z1814,Z1814⟩,⟨Z2599,(R (R Z6790 u16 16) u111 111),Z2599,Z2599⟩,⟨Z3456,(R Z7475 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z1076,Z4707,Z1076,Z1076⟩,⟨Z1973,Z5749,Z1973,Z1973⟩,⟨(R u117 Z2738 117),Z6965,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3708,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R (R (R Z7753 u30 30) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1118,Z5085,Z1118,Z1118⟩,⟨Z2013,(R Z5779 u106 106),Z2013,Z2013⟩,⟨(R u53 Z2763 53),(R Z7013 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4155,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1330,Z5352,Z1330,Z1330⟩,⟨Z2214,(R Z5990 u30 30),Z2214,Z2214⟩,⟨(R u121 Z2942 121),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4474 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5544 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2407,(R (R Z6558 u30 30) u111 111),Z2407,Z2407⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7369 u31 31) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z908,Z4605,Z908,Z908⟩,⟨(R u68 Z1859 68),Z5694,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2661,Z2661⟩,⟨Z3542,(R Z7535 u31 31),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3823,(R (R (R Z7790 u31 31) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u23 Z1152 23),Z5139,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2053,Z5803,Z2053,Z2053⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7053 u16 16),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4258,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1377 91),(R Z5373 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2252,Z6145,Z2252,Z2252⟩,⟨(R u121 Z2974 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u109 Z645 109),Z4512,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1706,Z5569,Z1706,Z1706⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R (R Z6706 u64 64) u111 111) u128 128),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨(R Z3237 u31 31),(R (R Z7431 u16 16) u111 111),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u4 Z982 4),Z4660,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5711 u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2693,Z6893,Z2693,Z2693⟩,⟨Z3615,(R Z7633 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,(R Z7812 u111 111),(R u68 Z162 68)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5159,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2081,Z5841,Z2081,Z2081⟩,⟨(R Z2880 u64 64),(R (R (R Z7081 u16 16) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4304,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1418 u27 27),Z5402,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2287,(R Z6302 u16 16),Z2287,Z2287⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7261 u31 31),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R u15 Z726 15) u16 16) u31 31),Z4547,(R (R (R u15 Z726 15) u16 16) u31 31),(R (R (R u15 Z726 15) u16 16) u31 31)⟩,⟨Z1776,Z5585,Z1776,Z1776⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6749 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R (R Z7457 u16 16) u31 31),Z3357,Z3357⟩⟩,⟨⟨Z1023,Z4690,Z1023,Z1023⟩,⟨Z1952,Z5736,Z1952,Z1952⟩,⟨Z2717,(R Z6934 u16 16),Z2717,Z2717⟩,⟨Z3677,(R Z7675 u111 111),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3884,(R (R Z7836 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),Z5182,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2157,Z5858,Z2157,Z2157⟩,⟨(R u57 Z2917 57),Z7123,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4397,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1479,Z5525,Z1479,Z1479⟩,⟨Z2359,Z6425,Z2359,Z2359⟩,⟨Z3092,(R Z7299 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z843 65),(R Z4577 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5670 u106 106),Z1818,Z1818⟩,⟨Z2606,Z6812,Z2606,Z2606⟩,⟨Z3465,(R (R Z7480 u16 16) u111 111),Z3465,Z3465⟩⟩,⟨⟨(R Z1097 u30 30),Z4716,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,(R Z5754 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2744 117),Z6974,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3715,(R (R Z7717 u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u1 Z9 1)⟩,⟨(R Z1102 u30 30),Z4723,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1992,(R Z5768 u106 106),Z1992,Z1992⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6993 u30 30),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z214 65),Z3966,(R Z7843 u111 111),(R u65 Z214 65)⟩,⟨Z1308,Z5187,Z1308,Z1308⟩,⟨Z2162,Z5863,Z2162,Z2162⟩,⟨(R u57 Z2926 57),(R Z7130 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4406,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1495 u125 125),Z5530,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u14 Z2364 14),(R (R Z6489 u64 64) u128 128),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3100 u128 128),(R Z7305 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z871,(R Z4583 u106 106),Z871,Z871⟩,⟨(R u4 Z1831 4),Z5676,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,Z6827,Z2611,Z2611⟩,⟨Z3498,(R (R (R (R Z7487 u16 16) u64 64) u111 111) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R (R (R Z7765 u30 30) u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1124,Z5111,Z1124,Z1124⟩,⟨(R Z2028 u111 111),(R Z5784 u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2784 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u23 Z297 23),Z4169,(R u23 Z297 23),(R u23 Z297 23)⟩,⟨Z1337,Z5358,Z1337,Z1337⟩,⟨Z2235,(R Z6042 u16 16),Z2235,Z2235⟩,⟨(R u57 Z2947 57),(R Z7155 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4490,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5549 u106 106),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2418,(R (R Z6626 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3204,(R (R Z7394 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z916,Z4612,Z916,Z916⟩,⟨Z1871,Z5699,Z1871,Z1871⟩,⟨Z2668,(R Z6871 u111 111),Z2668,Z2668⟩,⟨Z3568,(R (R Z7563 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R (R (R Z7796 u31 31) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5146,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2061,Z5808,Z2061,Z2061⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7070 u16 16),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4278,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1387 91),(R Z5380 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2261,(R Z6194 u30 30),Z2261,Z2261⟩,⟨(R Z2998 u106 106),(R Z7196 u16 16),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z670 14),Z4526,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1729,Z5574,Z1729,Z1729⟩,⟨Z2493,(R (R Z6730 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3317,(R Z7439 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z990 4),Z4672,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1925,Z5718,Z1925,Z1925⟩,⟨Z2703,Z6913,Z2703,Z2703⟩,⟨Z3633,(R Z7644 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,(R Z7820 u111 111),(R u68 Z167 68)⟩,⟨Z1235,Z5164,Z1235,Z1235⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5846,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2897,Z7088,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),Z4312,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1435,Z5410,Z1435,Z1435⟩,⟨Z2293,(R Z6322 u16 16),Z2293,Z2293⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7279,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z4553 u106 106),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1796,Z5658,Z1796,Z1796⟩,⟨Z2579,(R (R Z6778 u64 64) u128 128),Z2579,Z2579⟩,⟨Z3422,(R (R Z7465 u16 16) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u53 Z1041 53),Z4697,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1964,Z5742,Z1964,Z1964⟩,⟨(R u53 Z2725 53),(R Z6942 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3684,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7743 u30 30),(R u65 Z21 65)⟩,⟨Z1107,Z4729,Z1107,Z1107⟩,⟨Z2001,(R Z5772 u106 106),Z2001,Z2001⟩,⟨(R u53 Z2756 53),(R Z7001 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,Z4141,(R (R (R Z7850 u64 64) u111 111) u128 128),Z228⟩,⟨(R Z1314 u30 30),Z5191,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2195,Z5867,Z2195,Z2195⟩,⟨(R u121 Z2930 121),(R (R Z7134 u30 30) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4413,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1531,Z5535,Z1531,Z1531⟩,⟨(R u14 Z2368 14),Z6514,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3104 u128 128),(R (R Z7352 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z887,(R Z4587 u106 106),Z887,Z887⟩,⟨(R u4 Z1837 4),Z5687,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,(R Z6844 u30 30),Z2635,Z2635⟩,⟨Z3530,(R Z7503 u31 31),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,(R (R Z7773 u31 31) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1128,Z5131,Z1128,Z1128⟩,⟨Z2033,(R Z5788 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2788 117),Z7032,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z330 u87 87),Z4177,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u91 Z1368 91),Z5362,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2239,Z6077,Z2239,Z2239⟩,⟨(R u57 Z2951 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4498,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5555,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2422 u45 45),(R Z6642 u111 111),(R Z2422 u45 45),(R Z2422 u45 45)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7402 u16 16) u31 31),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u91 Z952 91),Z4619,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1887 53),Z5703,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2674,(R Z6878 u111 111),Z2674,Z2674⟩,⟨Z3591,(R (R Z7594 u30 30) u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3837,Z7803,(R u4 Z150 4)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z5151 u106 106),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z2070,Z5812,Z2070,Z2070⟩,⟨(R u117 Z2835 117),(R Z7074 u16 16),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4291,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1391 91),Z5387,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2268,(R (R Z6230 u64 64) u128 128),Z2268,Z2268⟩,⟨(R u57 Z3002 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4534,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R Z1760 u106 106),Z5578,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2502 u111 111),(R Z6739 u31 31),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3337,(R (R Z7447 u16 16) u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z1006 68),Z4678,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,Z5722,Z1939,Z1939⟩,⟨Z2707,Z6920,Z2707,Z2707⟩,⟨Z3647,Z7660,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3877,(R (R Z7826 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5175,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5850,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2907 u128 128),Z7107,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z444,Z4380,Z444,Z444⟩,⟨(R (R Z1469 u30 30) u31 31),Z5414,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u109 Z2330 109),(R (R Z6338 u16 16) u111 111),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3073 u64 64),(R Z7287 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4564 u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1805,Z5662,Z1805,Z1805⟩,⟨Z2583,(R Z6785 u16 16),Z2583,Z2583⟩,⟨Z3452,(R (R Z7471 u16 16) u111 111),Z3452,Z3452⟩⟩,⟨⟨(R u117 Z1067 117),Z4702,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,Z5746,Z1970,Z1970⟩,⟨(R u53 Z2735 53),Z6953,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3692,(R (R (R Z7696 u30 30) u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z7749 u30 30),(R u65 Z25 65)⟩,⟨Z1114,(R Z5078 u106 106),Z1114,Z1114⟩,⟨Z2007,(R Z5776 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2760 53),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z264,(R Z4150 u106 106),Z264,Z264⟩,⟨Z1327,Z5335,Z1327,Z1327⟩,⟨Z2207,Z5871,Z2207,Z2207⟩,⟨(R u121 Z2936 121),(R Z7140 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4420,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5540,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2388,(R Z6538 u30 30),Z2388,Z2388⟩,⟨Z3158,(R Z7358 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z899,Z4601,Z899,Z899⟩,⟨(R u68 Z1853 68),Z5691,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,(R Z6850 u31 31),Z2649,Z2649⟩,⟨Z3538,(R (R Z7521 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R (R Z7784 u31 31) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u23 Z1141 23),Z5136,(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z2047,Z5799,Z2047,Z2047⟩,⟨(R u53 Z2807 53),(R Z7038 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4185,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1373 91),Z5370,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2243,(R Z6110 u16 16),Z2243,Z2243⟩,⟨(R u57 Z2955 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4506,(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨(R u65 Z1694 65),Z5566,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R Z6678 u111 111),Z2459,Z2459⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7424 u16 16) u30 30),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z973 4),Z4653,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5707,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2679,Z6885,Z2679,Z2679⟩,⟨Z3596,(R Z7615 u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3859,(R Z7809 u111 111),(R u68 Z159 68)⟩,⟨Z1221,(R Z5155 u106 106),Z1221,Z1221⟩,⟨Z2078,Z5816,Z2078,Z2078⟩,⟨(R Z2857 u87 87),(R Z7078 u16 16),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u1 Z389 1),Z4301,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1407 32),Z5399,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2276,Z6274,Z2276,Z2276⟩,⟨(R u121 Z3026 121),(R Z7252 u30 30),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4543,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1764 u106 106),Z5582,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2506 u128 128),Z6744,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3352,(R (R Z7451 u16 16) u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z1013 68),Z4685,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1947,Z5733,Z1947,Z1947⟩,⟨Z2714,Z6928,Z2714,Z2714⟩,⟨Z3672,(R (R Z7666 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z175,Z3881,(R (R Z7832 u64 64) u128 128),Z175⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5179,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2149,Z5855,Z2149,Z2149⟩,⟨(R Z2911 u128 128),Z7116,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4388,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1474,Z5521,Z1474,Z1474⟩,⟨(R (R u109 Z2346 109) u125 125),Z6370,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3086,(R Z7295 u16 16),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z817 1),(R Z4570 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1815,(R Z5667 u106 106),Z1815,Z1815⟩,⟨Z2600,(R (R (R Z6792 u16 16) u64 64) u128 128),Z2600,Z2600⟩,⟨Z3458,(R (R Z7476 u16 16) u111 111),Z3458,Z3458⟩⟩,⟨⟨Z1077,Z4708,Z1077,Z1077⟩,⟨Z1974,Z5750,Z1974,Z1974⟩,⟨(R u117 Z2740 117),Z6967,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3710,Z7707,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3775,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1119,Z5086,Z1119,Z1119⟩,⟨(R Z2024 u111 111),(R Z5780 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2780 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4162,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1331,(R Z5353 u106 106),Z1331,Z1331⟩,⟨Z2219,Z6002,Z2219,Z2219⟩,⟨(R u121 Z2943 121),Z7145,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4477,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5545 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u15 Z2408 15),(R Z6562 u30 30),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7376 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z911,Z4606,Z911,Z911⟩,⟨(R u68 Z1860 68),Z5695,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2663,Z6858,Z2663,Z2663⟩,⟨Z3543,Z7541,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3826,(R (R Z7791 u31 31) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R u23 Z1153 23) u31 31),Z5141,(R (R u23 Z1153 23) u31 31),(R (R u23 Z1153 23) u31 31)⟩,⟨Z2055,Z5804,Z2055,Z2055⟩,⟨(R u53 Z2817 53),(R Z7058 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4266,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1379 91),(R Z5375 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2254,Z6146,Z2254,Z2254⟩,⟨(R u121 Z2976 121),(R Z7190 u16 16),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4513 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6710 u64 64) u128 128),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z7433 u16 16) u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z984 4),Z4662,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),(R Z5713 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2694,(R Z6898 u111 111),Z2694,Z2694⟩,⟨Z3616,Z7635,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3863,(R (R Z7814 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z1231 u87 87),Z5160,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2082,Z5842,Z2082,Z2082⟩,⟨(R Z2881 u64 64),Z7082,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4305,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1422 91),Z5405,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2289 u106 106),(R Z6306 u16 16),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3036 121),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u15 Z727 15) u16 16),Z4549,(R (R u15 Z727 15) u16 16),(R (R u15 Z727 15) u16 16)⟩,⟨Z1782,Z5586,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6763 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R (R (R Z7458 u16 16) u31 31) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),Z4691,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1954,Z5737,Z1954,Z1954⟩,⟨Z2718,(R (R Z6936 u16 16) u30 30),Z2718,Z2718⟩,⟨Z3679,(R (R Z7677 u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3885,(R Z7837 u111 111),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),Z5183,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2158,Z5859,Z2158,Z2158⟩,⟨(R u57 Z2918 57),Z7124,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4398,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1481,Z5526,Z1481,Z1481⟩,⟨Z2360,(R (R Z6446 u64 64) u128 128),Z2360,Z2360⟩,⟨Z3093,(R Z7301 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z845 65),(R Z4578 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),(R Z5671 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,Z6818,Z2607,Z2607⟩,⟨Z3488,(R (R (R Z7482 u16 16) u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R Z1098 u30 30),Z4718,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1982,(R Z5757 u106 106),Z1982,Z1982⟩,⟨(R u117 Z2745 117),(R Z6979 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3716,(R (R Z7722 u64 64) u128 128),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3726,(R (R Z7732 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z1103,Z4724,Z1103,Z1103⟩,⟨Z1995,(R Z5769 u106 106),Z1995,Z1995⟩,⟨Z2753,(R Z6994 u30 30),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),Z3967,(R (R Z7845 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R Z1310 u30 30),Z5188,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R u57 Z2927 57),(R Z7131 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z523,Z4408,Z523,Z523⟩,⟨(R Z1496 u125 125),Z5531,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2365,(R (R Z6490 u64 64) u128 128),Z2365,Z2365⟩,⟨(R Z3101 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z879,(R Z4584 u106 106),Z879,Z879⟩,⟨(R u4 Z1833 4),Z5677,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,(R (R Z6828 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3501,(R (R (R Z7488 u16 16) u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3784,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),Z35⟩,⟨Z1125,Z5127,Z1125,Z1125⟩,⟨(R Z2029 u111 111),(R Z5785 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2785 117),(R Z7028 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),Z4170,(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1338,Z5359,Z1338,Z1338⟩,⟨(R Z2236 u111 111),(R Z6043 u16 16),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2948 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4493,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R Z5550 u106 106),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R u15 Z2419 15),(R (R Z6627 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R (R Z7396 u64 64) u111 111) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z917,Z4613,Z917,Z917⟩,⟨(R u53 Z1874 53),Z5700,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2669,(R (R Z6873 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3570,(R (R Z7566 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3831,Z7797,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u23 Z1186 23),Z5147,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2064,Z5809,Z2064,Z2064⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z7071 u16 16),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4286,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1388 91),(R Z5381 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2264,Z6206,Z2264,Z2264⟩,⟨Z2999,(R Z7198 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4528,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1734,Z5575,Z1734,Z1734⟩,⟨Z2495,(R Z6733 u16 16),Z2495,Z2495⟩,⟨Z3321,(R (R (R Z7443 u16 16) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z999 68),Z4673,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,Z5719,Z1931,Z1931⟩,⟨Z2704,(R Z6914 u111 111),Z2704,Z2704⟩,⟨Z3642,(R (R Z7649 u30 30) u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3874,(R (R Z7822 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u57 Z1242 57),Z5172,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z5847,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2898,Z7091,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z431 65),Z4374,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1436,Z5411,Z1436,Z1436⟩,⟨(R Z2294 u106 106),(R Z6326 u16 16),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7280 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4554 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1799,Z5659,Z1799,Z1799⟩,⟨Z2580,(R Z6781 u16 16),Z2580,Z2580⟩,⟨Z3424,(R Z7466 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u117 Z1056 117),Z4698,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,Z5743,Z1965,Z1965⟩,⟨(R u53 Z2726 53),(R (R Z6943 u16 16) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3686,(R (R Z7687 u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R Z7744 u30 30),(R u65 Z22 65)⟩,⟨Z1108,Z4730,Z1108,Z1108⟩,⟨Z2002,(R Z5773 u106 106),Z2002,Z2002⟩,⟨(R u53 Z2757 53),(R Z7003 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 Z243 14),Z4142,(R (R Z7851 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1319,Z5192,Z1319,Z1319⟩,⟨Z2196,Z5868,Z2196,Z2196⟩,⟨(R u121 Z2932 121),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,Z4414,Z546,Z546⟩,⟨Z1533,Z5537,Z1533,Z1533⟩,⟨(R u109 Z2376 109),(R (R Z6529 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7353 u30 30) u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z888,(R Z4588 u106 106),Z888,Z888⟩,⟨(R u4 Z1838 4),Z5688,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,(R (R Z6845 u30 30) u111 111),Z2639,Z2639⟩,⟨Z3531,Z7506,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3791,(R (R (R Z7775 u31 31) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u23 Z1130 23),Z5132,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2038,Z5796,Z2038,Z2038⟩,⟨(R u117 Z2789 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4178,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u91 Z1369 91),Z5364,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2240 u111 111),(R Z6089 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z2952 57),(R Z7167 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4501,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),Z5556,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R (R Z6650 u64 64) u128 128),Z2454,Z2454⟩,⟨(R Z3209 u125 125),(R (R (R Z7410 u16 16) u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u91 Z958 91),Z4620,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1893 u45 45),Z5704,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2675,(R (R Z6880 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3593,(R (R (R Z7596 u30 30) u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3841,(R Z7805 u111 111),(R u4 Z151 4)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z5152 u106 106),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2073,Z5813,Z2073,Z2073⟩,⟨(R u117 Z2843 117),(R Z7075 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4293,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1392 91),Z5388,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2273,(R Z6234 u16 16),Z2273,Z2273⟩,⟨(R u57 Z3010 57),(R (R Z7247 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4538,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1761,Z5579,Z1761,Z1761⟩,⟨(R (R Z2503 u111 111) u128 128),Z6740,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3339,(R (R Z7448 u16 16) u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z1008 68),Z4681,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,Z5723,Z1942,Z1942⟩,⟨Z2709,(R Z6922 u30 30),Z2709,Z2709⟩,⟨Z3651,Z7661,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3878,(R Z7827 u111 111),(R u68 Z172 68)⟩,⟨(R u121 Z1268 121),Z5176,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2138,Z5851,Z2138,Z2138⟩,⟨Z2908,(R Z7108 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R u14 Z453 14),(R Z4382 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5415,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6342 u16 16),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3074 u64 64),(R (R Z7289 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4565 u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1808,(R Z5663 u106 106),Z1808,Z1808⟩,⟨Z2584,(R Z6787 u16 16),Z2584,Z2584⟩,⟨Z3454,(R Z7472 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u117 Z1069 117),Z4705,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z5747,Z1971,Z1971⟩,⟨(R u53 Z2736 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3696,(R Z7700 u31 31),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7750 u30 30),(R u65 Z27 65)⟩,⟨Z1115,Z5081,Z1115,Z1115⟩,⟨Z2009,(R Z5777 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2761 53),Z7009,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z270,Z4153,Z270,Z270⟩,⟨Z1328,Z5337,Z1328,Z1328⟩,⟨Z2210,Z5872,Z2210,Z2210⟩,⟨(R u121 Z2937 121),(R Z7141 u31 31),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4470,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1548 u96 96),Z5541,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6546 u30 30),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3179 u64 64),(R (R Z7359 u30 30) u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z901,Z4602,Z901,Z901⟩,⟨(R u68 Z1854 68),Z5692,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,(R Z6852 u31 31),Z2658,Z2658⟩,⟨Z3539,(R (R Z7528 u30 30) u111 111),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,(R (R (R Z7786 u31 31) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R u23 Z1150 23) u31 31),Z5137,(R (R u23 Z1150 23) u31 31),(R (R u23 Z1150 23) u31 31)⟩,⟨Z2050,Z5800,Z2050,Z2050⟩,⟨(R u53 Z2808 53),Z7046,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4186,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1374 91),Z5371,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2245,(R Z6129 u30 30),Z2245,Z2245⟩,⟨(R u57 Z2956 57),(R Z7178 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4508,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u65 Z1698 65),Z5567,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2465,(R (R Z6685 u64 64) u128 128),Z2465,Z2465⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7425 u16 16) u31 31),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z976 4),Z4654,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),(R Z5708 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2680,(R Z6886 u16 16),Z2680,Z2680⟩,⟨Z3613,(R Z7620 u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,Z7810,(R u68 Z160 68)⟩,⟨Z1224,(R Z5156 u106 106),Z1224,Z1224⟩,⟨Z2079,Z5839,Z2079,Z2079⟩,⟨Z2859,(R (R Z7079 u16 16) u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),Z4302,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1412 32),Z5400,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2278,(R Z6282 u111 111),Z2278,Z2278⟩,⟨(R u121 Z3027 121),(R (R Z7254 u30 30) u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4545,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6745 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,(R (R (R (R Z7452 u16 16) u30 30) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z1015 68),Z4686,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1949,Z5734,Z1949,Z1949⟩,⟨Z2715,(R (R Z6931 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3674,(R Z7670 u111 111),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3882,(R Z7834 u111 111),(R u1 Z176 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5180,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2151,Z5856,Z2151,Z2151⟩,⟨(R u57 Z2914 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4394,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1475,(R Z5522 u106 106),Z1475,Z1475⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6377,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3087,(R (R Z7297 u16 16) u30 30),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z819 1),(R Z4573 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1816,(R Z5668 u106 106),Z1816,Z1816⟩,⟨Z2601,Z6800,Z2601,Z2601⟩,⟨Z3460,(R (R (R Z7478 u16 16) u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z1082,Z4713,Z1082,Z1082⟩,⟨Z1975,Z5751,Z1975,Z1975⟩,⟨(R u117 Z2741 117),(R Z6968 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3712,Z7708,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R Z7759 u30 30),(R u65 Z31 65)⟩,⟨Z1120,Z5108,Z1120,Z1120⟩,⟨(R Z2025 u111 111),(R Z5781 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2781 117),Z7018,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4165,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1334,Z5354,Z1334,Z1334⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z7148,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4478,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1592 91),(R Z5546 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2409,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2409,Z2409⟩,⟨(R Z3183 u30 30),(R (R Z7387 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z913,Z4608,Z913,Z913⟩,⟨(R u68 Z1862 68),Z5696,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,Z6859,Z2665,Z2665⟩,⟨Z3563,(R (R Z7545 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3827,(R Z7792 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R u23 Z1154 23) u31 31),Z5142,(R (R u23 Z1154 23) u31 31),(R (R u23 Z1154 23) u31 31)⟩,⟨Z2056,Z5805,Z2056,Z2056⟩,⟨(R u53 Z2818 53),(R Z7065 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4270,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1381 91),(R Z5376 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2256,Z6150,Z2256,Z2256⟩,⟨(R u121 Z2977 121),(R Z7191 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4514 u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1720,Z5571,Z1720,Z1720⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6716 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7434 u16 16) u30 30),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z986 4),Z4664,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5714 u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2697,(R (R Z6900 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3617,Z7639,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3864,(R Z7815 u111 111),(R u68 Z164 68)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5161,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,⟨(R Z2883 u64 64),Z7083,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4306,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1424 91),Z5407,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2290 u106 106),(R (R Z6310 u16 16) u30 30),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3037 121),(R (R Z7271 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u31 31),Z4550,(R (R (R u15 Z728 15) u16 16) u31 31),(R (R (R u15 Z728 15) u16 16) u31 31)⟩,⟨Z1787,(R Z5653 u106 106),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6764 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3373,(R (R (R (R Z7460 u16 16) u31 31) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u53 Z1032 53),Z4692,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,Z5739,Z1959,Z1959⟩,⟨(R u53 Z2721 53),(R (R Z6937 u16 16) u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3680,(R (R Z7681 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3886,(R (R Z7839 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1288,Z5184,Z1288,Z1288⟩,⟨Z2159,Z5860,Z2159,Z2159⟩,⟨(R u57 Z2920 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,Z4401,Z493,Z493⟩,⟨Z1485,Z5527,Z1485,Z1485⟩,⟨(R u14 Z2361 14),(R Z6454 u30 30),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3094,(R Z7302 u16 16),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z849 65),(R Z4579 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z5673,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,(R Z6819 u30 30),Z2608,Z2608⟩,⟨Z3489,(R (R Z7483 u16 16) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z1099,Z4720,Z1099,Z1099⟩,⟨Z1984,(R Z5758 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2747 117),Z6980,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3719,Z7723,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37296 ok37296)
