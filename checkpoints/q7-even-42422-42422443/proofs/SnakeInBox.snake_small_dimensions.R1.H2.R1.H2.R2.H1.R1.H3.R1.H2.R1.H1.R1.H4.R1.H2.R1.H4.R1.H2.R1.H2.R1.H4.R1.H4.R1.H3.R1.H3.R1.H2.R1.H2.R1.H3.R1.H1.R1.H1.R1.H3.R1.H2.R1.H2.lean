import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s29332 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837765197128482862) (lf 90117) (lf 90117)) (node (lf 91277957943850287122169894) (lf 14362001462) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 17180622860) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800663) (lf 828759094633889840) (lf 8523800663) (lf 8523800663))) (node (node (lf 9961448981879765196810) (lf 119855693824090) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4228309031) (lf 981902374027870294) (lf 4228309031) (lf 4228309031)) (node (lf 1126021967331868874) (lf 1153030365788028942) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9408965512754617893054) (lf 1153030369411907652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1794195) (lf 9150620975343705309214) (lf 1794195) (lf 1794195)) (node (lf 69823216607263) (lf 124805710135316) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076843046387410583718) (lf 140750776483860) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473719)) (node (node (lf 1035923583082487942) (lf 963865985285799982) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698520779) (lf 1044959923018727518) (lf 14698520779) (lf 14698520779)) (node (lf 15906676909) (lf 972891874627551264) (lf 15906676909) (lf 15906676909)) (lf 3408241))) (node (node (node (lf 1335435) (lf 12080021509) (lf 1335435) (lf 1335435)) (node (lf 7010555477762724118670) (lf 1144052852273938486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 140747017977870) (lf 1728659) (lf 1728659)) (node (lf 13872496542763149099064) (lf 1153029268558086192) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1187857) (lf 125353386180708) (lf 1187857) (lf 1187857)) (node (lf 101716906541208) (lf 1035947768579670106) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610245099679) (lf 107756703186964) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326217) (lf 8560262142076933308496) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 9371756731943835041836) (lf 6375858207) (lf 6375858207)) (node (lf 175925618933792) (lf 124807857881120) (lf 175925618933792) (lf 175925618933792)) (node (lf 136904835916005) (lf 882795691481792544) (lf 136904835916005) (lf 136904835916005)) (lf 3547567)) (node (node (lf 15637749927) (lf 98963563135028) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 101158828015628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 7674593222366639472676) (lf 17114718439) (lf 17114718439)) (lf 3375485))) (node (node (node (lf 598033) (lf 136348502523958) (lf 598033) (lf 598033)) (node (lf 97318524526761) (lf 136351925076026) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376071255) (lf 8560027918612425900046) (lf 6376071255) (lf 6376071255)) (node (lf 1040507) (lf 8191210153817619808312) (lf 1040507) (lf 1040507))) (node (node (lf 172051) (lf 9150359766565317345310) (lf 172051) (lf 172051)) (node (lf 12819325107) (lf 9298194966416557129828) (lf 12819325107) (lf 12819325107)) (node (lf 1892579) (lf 140748494503956) (lf 1892579) (lf 1892579)) (lf 3211543)) (node (node (lf 11476983971) (lf 119858310889516) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 1022424879364341808) (lf 15369543875) (lf 15369543875)) (node (lf 909355) (lf 882802288551657504) (lf 909355) (lf 909355)) (lf 3342673)) (node (node (lf 11611234467) (lf 963869283820683316) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784527) (lf 127550328406028) (lf 52232238784527) (lf 52232238784527)) (node (lf 958547) (lf 7674728330355460833316) (lf 958547) (lf 958547)) (lf 86870478733342))) (node (node (node (lf 1006739467) (lf 1026932874287022156) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 1144026463994773580) (lf 12550824083) (lf 12550824083)) (node (lf 1549287205854838808) (lf 7674674275065304383502) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14093884496544902529118) (lf 8560289150480558047288) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 204821) (lf 113260301500446) (lf 204821) (lf 204821)) (node (lf 8523341883) (lf 124807723646988) (lf 8523341883) (lf 8523341883)) (node (lf 8707908163813707907236) (lf 936849882931986452) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227943)) (node (node (lf 6641602578041397330052) (lf 810743597954924590) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 140754334236734) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 891817184522125344) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 11879686315) (lf 918836583665713206) (lf 11879686315) (lf 11879686315)) (node (lf 113813078204559) (lf 891813885987192844) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859795) (lf 1153018272770555942) (lf 1859795) (lf 1859795)) (lf 837764092583575557)))) (node (node (node (node (lf 548875) (lf 1026916381478387758) (lf 548875) (lf 548875)) (node (lf 97318524510375) (lf 1035947767908483126) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027440332) (lf 738668406630416398) (lf 14027440332) (lf 14027440332)) (node (lf 7986667575) (lf 7231979457584931782704) (lf 7986667575) (lf 7986667575))) (node (node (lf 96216999387275) (lf 15436144742) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772813353) (lf 14362214486) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232909938767) (lf 8191327224318187470862) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249059064) (lf 140750642446404) (lf 17249059064) (lf 17249059064))) (node (node (lf 14698373267) (lf 8043564137036567134252) (lf 14698373267) (lf 14698373267)) (node (lf 140200551768223) (lf 124807723646996) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500755045) (lf 140751447654420) (lf 66527500755045) (lf 66527500755045)) (lf 3359035)) (node (node (lf 3288670247) (lf 125356003328046) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 78067473170444) (lf 13893197963) (lf 13893197963)) (node (lf 1135037413527748780) (lf 140751447654432) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3359091))) (node (node (node (lf 1597603) (lf 98965107114036) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715618958) (lf 113262180548666) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 855761998686978062) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456441) (lf 1153030368069730352) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5435957263) (lf 126452763590758) (lf 5435957263) (lf 5435957263)) (node (lf 136351858360472) (lf 138553766936676) (lf 136351858360472) (lf 136351858360472)) (node (lf 140202699579599) (lf 6174277652) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293453) (lf 140751447752784) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 1135001672419295276) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 17181728800) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093924) (lf 90166127788064) (lf 136355080093924) (lf 136355080093924)) (lf 3211591)) (node (node (lf 12416589993) (lf 8043618184630142189620) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323589) (lf 127550328307724) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 7010555471708161441828) (lf 17114718383) (lf 17114718383)) (lf 3473789))) (node (node (node (lf 9740205152083657228292) (lf 12482723845) (lf 9740205152083657228292) (lf 9740205152083657228292)) (node (lf 797232803100295312) (lf 9372062984415078187066) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110882003) (lf 8191102044336818536462) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089211) (lf 7674728341350577111096) (lf 2089211) (lf 2089211))) (node (node (lf 1728659) (lf 6862999530218191224862) (lf 1728659) (lf 1728659)) (node (lf 1532077) (lf 1135033558256975974) (lf 1532077) (lf 1532077)) (node (lf 64328477483045) (lf 828759092217905172) (lf 64328477483045) (lf 64328477483045)) (lf 3178785)) (node (node (lf 1351717) (lf 11543642156) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 1044959919931719728) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133264657432618) (lf 96763197653024) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3227993)) (node (node (lf 12550791339) (lf 9298140896832749518900) (lf 12550791339) (lf 12550791339)) (node (lf 100949364581849158054887438) (lf 936838887815544844) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974899) (lf 7969885242734605287460) (lf 974899) (lf 974899)) (lf 10604290078))) (node (node (node (lf 11476787339) (lf 13825064965) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 119860592590926) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384921) (lf 1153022669206519822) (lf 14564384921) (lf 14564384921)) (node (lf 115457101795695841518534718) (lf 1153030369009254462) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214797333) (lf 119857371365406) (lf 2214797333) (lf 2214797333)) (node (lf 4228243487) (lf 124804099375118) (lf 4228243487) (lf 4228243487)) (node (lf 57731273252903) (lf 140749836845076) (lf 57731273252903) (lf 57731273252903)) (lf 3440941)) (node (node (lf 8412526040113757855876) (lf 1035923578652377134) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286981) (lf 1022439174357893188) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 999903577189629984) (lf 1941613) (lf 1941613)) (lf 3457381)) (node (node (lf 15906218149) (lf 1116994970222805046) (lf 15906218149) (lf 15906218149)) (node (lf 131406606491791) (lf 140750239547404) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389599349) (lf 1153025969352065062) (lf 8389599349) (lf 8389599349)) (lf 927836090298646572)))) (node (node (node (node (lf 1204357) (lf 95666572230702) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 15435874358) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027423888) (lf 855761998686879758) (lf 14027423888) (lf 14027423888)) (node (lf 17114783975) (lf 855780692398161968) (lf 17114783975) (lf 17114783975))) (node (node (lf 113810124955787) (lf 16644104312) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639543) (lf 9298194958719975735382) (lf 8120639543) (lf 8120639543)) (node (lf 52232909873183) (lf 8560289127390813863950) (lf 52232909873183) (lf 52232909873183)) (node (lf 3514795) (lf 8560226107782356140102) (lf 3514795) (lf 3514795))) (node (node (lf 2214846479) (lf 9150368781461153497132) (lf 2214846479) (lf 2214846479)) (node (lf 1144019321196232862) (lf 17181925396) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500755017) (lf 140751984590868) (lf 66527500755017) (lf 66527500755017)) (lf 3506491)) (node (node (lf 3825541157) (lf 138550143057966) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 855761998686830604) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 140751984590880) (lf 7584211023) (lf 7584211023)) (lf 3252619))) (node (node (node (lf 303109) (lf 113258757996598) (lf 303109) (lf 303109)) (node (lf 62125695688749) (lf 9150548933142830039098) (lf 62125695688749) (lf 62125695688749)) (node (lf 14497235140) (lf 78071499849742) (lf 14497235140) (lf 14497235140)) (node (lf 141303956054201) (lf 1153035865627951152) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3288604689) (lf 138547391594608) (lf 3288604689) (lf 3288604689)) (node (lf 1414197357364863026) (lf 138553901154406) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1144036915530088654) (lf 792723697592205332) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260687) (lf 1153043564893814872) (lf 3260687) (lf 3260687))) (node (node (lf 2214846481) (lf 9371783753541599313964) (lf 2214846481) (lf 2214846481)) (node (lf 8338874188302428700867) (lf 936838889090973732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080077480) (lf 828753594659684384) (lf 136355080077480) (lf 136355080077480)) (lf 3359055)) (node (node (lf 1400875) (lf 9371783757939645825076) (lf 1400875) (lf 1400875)) (node (lf 129756332400842) (lf 96760244731916) (lf 129756332400842) (lf 129756332400842)) (node (lf 62129454063665) (lf 8191147092427720228900) (lf 62129454063665) (lf 62129454063665)) (lf 3383707))) (node (node (node (lf 1187973) (lf 102263507779642) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 981896876469731404) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 7674638246268285353998) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347548) (lf 8191246182614638837816) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3691241497) (lf 10603642910) (lf 3691241497) (lf 3691241497)) (node (lf 16980025517) (lf 1144052852273938544) (lf 16980025517) (lf 16980025517)) (node (lf 107598382910851810972958756) (lf 936845484885409812) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3326241)) (node (node (lf 88255274414891845003001860) (lf 9371972904725949218860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151171) (lf 140754334122032) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941707) (lf 855785088431357984) (lf 1941707) (lf 1941707)) (lf 3391835)) (node (node (lf 1417261) (lf 136351522422836) (lf 1417261) (lf 1417261)) (node (lf 122609573945547) (lf 936839987327189004) (lf 122609573945547) (lf 122609573945547)) (node (lf 111830139851395718072385586) (lf 1153035864822644772) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 86870479208478))) (node (node (node (lf 9887652990688889487364) (lf 113258758275150) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416622771) (lf 126457662455886) (lf 12416622771) (lf 12416622771)) (node (lf 1794139) (lf 855762000700489742) (lf 1794139) (lf 1794139)) (node (lf 141304358887615) (lf 8560262132181328658494) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5972959257) (lf 10604118046) (lf 5972959257) (lf 5972959257)) (node (lf 34638576148511) (lf 1022425976594284558) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407277777095) (lf 140750239547412) (lf 131407277777095) (lf 131407277777095)) (lf 3408175)) (node (node (lf 10847144907794660253730) (lf 8412553062806469427246) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 7047159881) (lf 1044959921408114758) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 936856480001851424) (lf 7584194605) (lf 7584194605)) (lf 3457383)) (node (node (lf 26941189349391) (lf 112157702848566) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297806) (lf 972886377069330444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566517) (lf 1153035864956862502) (lf 8389566517) (lf 8389566517)) (lf 11543830572)))) (node (node (node (node (lf 1204359) (lf 98964972421172) (lf 1204359) (lf 1204359)) (node (lf 105015105904807) (lf 17046683702) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107586579) (lf 972855590743343118) (lf 6107586579) (lf 6107586579)) (node (lf 66527500640313) (lf 7305793455477668479024) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7600770206283894702214) (lf 17046683653) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639513) (lf 14630649946) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418591) (lf 91262015504404) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 999907975236386886) (lf 3211529) (lf 3211529))) (node (node (lf 52229017165839) (lf 7527082324569524437036) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825606689) (lf 124806918242336) (lf 3825606689) (lf 3825606689)) (node (lf 66527500738633) (lf 140752387293204) (lf 66527500738633) (lf 66527500738633)) (lf 3408193)) (node (node (lf 7046897705) (lf 837768490630168628) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 2147647500) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 1044957166320730144) (lf 7449927727) (lf 7449927727)) (lf 3449251))) (node (node (node (lf 1171591) (lf 126452897726518) (lf 1171591) (lf 1171591)) (node (lf 7583703085) (lf 9298140900131284402234) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721043) (lf 6493992582353198022670) (lf 52232775721043) (lf 52232775721043)) (node (lf 1153058410315055288) (lf 1153049059767681072) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14026940559) (lf 1144052852743716988) (lf 14026940559) (lf 14026940559)) (node (lf 12819325107) (lf 138555109113976) (lf 12819325107) (lf 12819325107)) (node (lf 1144036915261587614) (lf 936838887815544852) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3277077) (lf 1153049062854688862) (lf 3277077) (lf 3277077))) (node (node (lf 3422855203) (lf 113261241024556) (lf 3422855203) (lf 3422855203)) (node (lf 11953940559313576148996) (lf 1022424878693253158) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893003) (lf 1044926379994693664) (lf 893003) (lf 893003)) (lf 3490127)) (node (node (lf 3020251147) (lf 113261777895476) (lf 3020251147) (lf 3020251147)) (node (lf 52232238784587) (lf 108856349032460) (lf 52232238784587) (lf 52232238784587)) (node (lf 13577312605488242360368) (lf 7674674287159932289060) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3506559))) (node (node (node (lf 1384593) (lf 1144016568860000314) (lf 1384593) (lf 1384593)) (node (lf 12550840499) (lf 136353133035596) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568621101254) (lf 1153018271159943182) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 14020088513050675347548) (lf 1153035866164822072) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1252047977422454802) (lf 112160789856286) (lf 1252047977422454802) (lf 1252047977422454802)) (node (lf 1564735) (lf 124805575901196) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 1044931877552914452) (lf 128108474179749) (lf 128108474179749)) (lf 3260709)) (node (node (lf 125905692565667) (lf 9372080991117006307372) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 140752723574840) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958091) (lf 999900278654697504) (lf 1958091) (lf 1958091)) (lf 3539291)) (node (node (lf 90673421184014633310388236) (lf 9298194940028278063156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 131406606508239) (lf 936845484885409804) (lf 131406606508239) (lf 131406606508239)) (node (lf 2023603) (lf 6789194543922755797030) (lf 2023603) (lf 2023603)) (lf 783720902222528556))) (node (node (node (lf 9887797121270329483268) (lf 117656804786262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101167217918116) (lf 139651802185806) (lf 101167217918116) (lf 101167217918116)) (node (lf 12765696388745191374922) (lf 7305793436785970806798) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445881521099734106334) (lf 1153043563148984382) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302667) (lf 8486529181489698734110) (lf 1302667) (lf 1302667)) (node (lf 69823216705567) (lf 140754333843470) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407143297191) (lf 936857579513495572) (lf 131407143297191) (lf 131407143297191)) (lf 3473717)) (node (node (lf 127005338427555) (lf 927837188266770478) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107553867) (lf 140751447810128) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 972886377069330464) (lf 8389500973) (lf 8389500973)) (lf 3391851)) (node (node (lf 34637770743847) (lf 113257214492726) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843434573) (lf 1044949469739221004) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147495) (lf 7231952435987167510576) (lf 8121147495) (lf 8121147495)) (lf 94567060602924))))) (node (node (node (node (node (lf 155653) (lf 837765197262700590) (lf 155653) (lf 155653)) (node (lf 91277957943850287122169870) (lf 1035945568885194806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396576851988690042896) (lf 140752387293196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 8191183127821809025072) (lf 8523800631) (lf 8523800631))) (node (node (lf 9961593097067841052682) (lf 15301910628) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 93696104730989123407855654) (lf 9298140915524447191126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605901) (lf 8191291195521168441358) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304359002361) (lf 8191291225207982391364) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1532043) (lf 9298275992726942973982) (lf 1532043) (lf 1532043)) (node (lf 105015911243935) (lf 124806381305876) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870067985174806694) (lf 972891874627551252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178809)) (node (node (lf 1035923583015338118) (lf 119858445107246) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 140754334498910) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 114355383959584) (lf 16980484301) (lf 16980484301)) (lf 3441009))) (node (node (node (lf 1597579) (lf 12080685108) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 112162668904506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 738668406630514702) (lf 14698602707) (lf 14698602707)) (node (lf 141303956300009) (lf 7674737344151785357360) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1140973581) (lf 1135032459349426276) (lf 1140973581) (lf 1140973581)) (node (lf 136351858458792) (lf 126459138850916) (lf 136351858458792) (lf 136351858458792)) (node (lf 140202699612367) (lf 108856349032468) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195149) (lf 1153040265822011472) (lf 3195149) (lf 3195149))) (node (node (lf 52231030431759) (lf 918828887084285996) (lf 52231030431759) (lf 52231030431759)) (node (lf 1597507) (lf 124808529051680) (lf 1597507) (lf 1597507)) (node (lf 128108608659625) (lf 891802890870751264) (lf 128108608659625) (lf 128108608659625)) (lf 3195205)) (node (node (lf 11879653541) (lf 1135006070465806388) (lf 11879653541) (lf 11879653541)) (node (lf 100344827885064449117683724) (lf 108856348934156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911055) (lf 8560036937906308562980) (lf 16040911055) (lf 16040911055)) (lf 3391869))) (node (node (node (lf 335897) (lf 138547391594550) (lf 335897) (lf 335897)) (node (lf 97318524526737) (lf 138550948364346) (lf 97318524526737) (lf 97318524526737)) (node (lf 5973401671) (lf 1153011674090078222) (lf 5973401671) (lf 5973401671)) (node (lf 1007707) (lf 8560145035292481929272) (lf 1007707) (lf 1007707))) (node (node (lf 5570207763) (lf 9371720695450234617886) (lf 5570207763) (lf 5570207763)) (node (lf 12819325099) (lf 1135032458745348196) (lf 12819325099) (lf 12819325099)) (node (lf 1859779) (lf 828753594659684372) (lf 1859779) (lf 1859779)) (lf 3227927)) (node (node (lf 12013854883) (lf 981879284283686956) (lf 12013854883) (lf 12013854883)) (node (lf 15369609413) (lf 1022425978875985968) (lf 15369609413) (lf 15369609413)) (node (lf 811083) (lf 891809487940616224) (lf 811083) (lf 811083)) (lf 3424599)) (node (node (lf 12550774955) (lf 9298122882434240004148) (lf 12550774955) (lf 12550774955)) (node (lf 52232104534031) (lf 17180131340) (lf 52232104534031) (lf 52232104534031)) (node (lf 958515) (lf 8560172045895129923620) (lf 958515) (lf 958515)) (lf 837756401169678366))) (node (node (node (lf 2885787659) (lf 112159112429644) (lf 2885787659) (lf 2885787659)) (node (lf 837768498751226002) (lf 9372081008709192351820) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12691900403601495359512) (lf 828740402936217614) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 1153043562746331192) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 270361) (lf 8486430102297896402974) (lf 270361) (lf 270361)) (node (lf 4228309039) (lf 124807857881100) (lf 4228309039) (lf 4228309039)) (node (lf 1044961022799544484) (lf 101161244229652) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3309863)) (node (node (lf 8412490009117514285188) (lf 9297969756748374245422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 1022425980218163268) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 936853181466918944) (lf 2056363) (lf 2056363)) (lf 3375461)) (node (node (lf 11611234469) (lf 981886979388424246) (lf 11611234469) (lf 11611234469)) (node (lf 122609439694991) (lf 936849882931986444) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859763) (lf 8560118003799113007142) (lf 1859763) (lf 1859763)) (lf 837764097616855084)))) (node (node (node (node (lf 286739) (lf 1035923580733145134) (lf 286739) (lf 286739)) (node (lf 105015240155307) (lf 1117012562409111606) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912791199888) (lf 747675606019375118) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114800375) (lf 7305766433879904206896) (lf 17114800375) (lf 17114800375))) (node (node (lf 96217938927759) (lf 1089648) (lf 96217938927759) (lf 96217938927759)) (node (lf 66524279136309) (lf 136353804124246) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451415) (lf 1153040261392826382) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249042680) (lf 1153043563551637572) (lf 17249042680) (lf 17249042680))) (node (node (lf 14698373259) (lf 95669054717996) (lf 14698373259) (lf 14698373259)) (node (lf 105015844126878) (lf 124807857881108) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731273498697) (lf 118753430536212) (lf 57731273498697) (lf 57731273498697)) (lf 3391803)) (node (node (lf 3825541159) (lf 126455514972206) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 738668406630367244) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 118753430536224) (lf 1957999) (lf 1957999)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 1116991672560844852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 927843785336537146) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352197) (lf 882783596853854222) (lf 14564352197) (lf 14564352197)) (node (lf 136905775325369) (lf 936845485690978352) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731789) (lf 126452897808486) (lf 2214731789) (lf 2214731789)) (node (lf 1116994424494424216) (lf 139653278580836) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122609976598687) (lf 122052099178516) (lf 122609976598687) (lf 122609976598687)) (node (lf 3162383) (lf 1153043564356943952) (lf 3162383) (lf 3162383))) (node (node (lf 122608365592719) (lf 102266124582956) (lf 122608365592719) (lf 122608365592719)) (node (lf 13624729795) (lf 17181925408) (lf 13624729795) (lf 13624729795)) (node (lf 128108541542568) (lf 1044925280483049504) (lf 128108541542568) (lf 128108541542568)) (lf 3260743)) (node (node (lf 15637815465) (lf 102266661453876) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027697860) (lf 17180033036) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040714415) (lf 7231916400593078714404) (lf 16040714415) (lf 16040714415)) (lf 3506557))) (node (node (node (lf 1187975) (lf 12483354682) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 113263388508236) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311441748167) (lf 1153012773601722382) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056411) (lf 8560172056890246201400) (lf 2056411) (lf 2056411))) (node (node (lf 1243006692703223812) (lf 7527082316872943042590) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16980074669) (lf 9298276032309361573990) (lf 16980074669) (lf 16980074669)) (node (lf 57731139018789) (lf 855780690384781332) (lf 57731139018789) (lf 57731139018789)) (lf 3211553)) (node (node (lf 55528894341157) (lf 136350985551916) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 140749300326448) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 999895880608120864) (lf 1958125) (lf 1958125)) (lf 3277145)) (node (node (lf 11745452171) (lf 125356405981236) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465358) (lf 999889283538255884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811091) (lf 8560181053094384680996) (lf 811091) (lf 811091)) (lf 10604306462))) (node (node (node (lf 13624270987) (lf 13825515598) (lf 13624270987) (lf 13624270987)) (node (lf 11363716797751741530148) (lf 981897975981359182) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 136903762043033) (lf 7305766415188206534670) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304358953183) (lf 8191291221909447508030) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3825410069) (lf 981871587702292510) (lf 3825410069) (lf 3825410069)) (node (lf 8523341871) (lf 124804099473422) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798918) (lf 891817184522125332) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457325)) (node (node (lf 1368103) (lf 95665028251694) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1044959921273897028) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 1044939574134423584) (lf 7584194661) (lf 7584194661)) (lf 3359079)) (node (node (lf 1062946280693907620) (lf 1135009369000722486) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125297862) (lf 936856480001851404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131109) (lf 7674728331454972461094) (lf 8121131109) (lf 8121131109)) (lf 981879285827190828)))) (node (node (node (node (lf 1335429) (lf 1116988374025961518) (lf 1335429) (lf 1335429)) (node (lf 105015240155279) (lf 917558) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 882783596853755918) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 8191210149419573297200) (lf 17114783959) (lf 17114783959))) (node (node (lf 113811198697611) (lf 16912449541) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825639465) (lf 1144031961552912470) (lf 3825639465) (lf 3825639465)) (node (lf 69825364451359) (lf 1153043559927758862) (lf 69825364451359) (lf 69825364451359)) (node (lf 3547567) (lf 1153035867104346182) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 9297942734051098345516) (lf 4228128799) (lf 4228128799)) (node (lf 4228325425) (lf 124805575901216) (lf 4228325425) (lf 4228325425)) (node (lf 66528037642341) (lf 127550328897556) (lf 66528037642341) (lf 66528037642341)) (lf 3522875)) (node (node (lf 7046766629) (lf 139649654702126) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 936826793187459084) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 122052099670048) (lf 7584210991) (lf 7584210991)) (lf 3375481))) (node (node (node (lf 565253) (lf 1089590) (lf 565253) (lf 565253)) (node (lf 7583703087) (lf 9298122885732774887482) (lf 7583703087) (lf 7583703087)) (node (lf 1720516) (lf 999877188910317582) (lf 1720516) (lf 1720516)) (node (lf 136904835801273) (lf 1153040263674527792) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5436088337) (lf 138547525812336) (lf 5436088337) (lf 5436088337)) (node (lf 1414197357364863018) (lf 16643981424) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 1004422578034032798) (lf 828752495148040212) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178773) (lf 1153049062452035672) (lf 3178773) (lf 3178773))) (node (node (lf 1297054836638023696) (lf 112161729380396) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1613893) (lf 936838890701586468) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 855775192826560544) (lf 909421) (lf 909421)) (lf 3408207)) (node (node (lf 3154485291) (lf 112162266251316) (lf 3154485291) (lf 3154485291)) (node (lf 129756131049668) (lf 101158828113932) (lf 129756131049668) (lf 129756131049668)) (node (lf 13577312605488510992464) (lf 8560081973902582349860) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408255))) (node (node (node (lf 1253509) (lf 102263641997370) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 999917878962176198) (lf 7969786151448175050766) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1711436586065756268) (lf 936849883737489464) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3691241491) (lf 102265185058846) (lf 3691241491) (lf 3691241491)) (node (lf 2072757) (lf 124804099325964) (lf 2072757) (lf 2072757)) (node (lf 107598678076771388835266596) (lf 972874282441244692) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178789)) (node (node (lf 88255274414894044026257412) (lf 1035922479812231212) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023044291) (lf 1022424879901212728) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 882806686598234144) (lf 1941675) (lf 1941675)) (lf 3440987)) (node (node (lf 26941055082509) (lf 138550545711156) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945543) (lf 828759092217905164) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056439) (lf 1044925280483508260) (lf 2056439) (lf 2056439)) (lf 1134993976442454046))) (node (node (node (lf 9887797105876965343236) (lf 14362386518) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973740197) (lf 13825343566) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357961290) (lf 8191210130727875624974) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304358756543) (lf 1153040264614051902) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5973155865) (lf 136350046027806) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705591) (lf 936826794463068174) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777063) (lf 936856480001851412) (lf 131407277777063) (lf 131407277777063)) (lf 3457327)) (node (node (lf 10847144912192706764834) (lf 837765195719196718) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1663051) (lf 140750776721478) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 999906875724562464) (lf 8389501029) (lf 8389501029)) (lf 3506535)) (node (node (lf 34637904994343) (lf 1135019264605519926) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125265038) (lf 1044943972181000204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852564533) (lf 1153040263003439142) (lf 7852564533) (lf 7852564533)) (lf 1026915279751708677)))) (node (node (node (node (lf 1335431) (lf 837768495663366196) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 1035953265466703926) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 78071499751438) (lf 1761491) (lf 1761491)) (node (lf 13872496543863466164312) (lf 7674728336952530599984) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7600842263877932630150) (lf 17046741118) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94300641405253634983526424) (lf 136354072559706) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364353055) (lf 96760244731924) (lf 69825364353055) (lf 69825364353055)) (node (lf 3227913) (lf 140750776664134) (lf 3227913) (lf 3227913))) (node (node (lf 52231030448159) (lf 8043591158634331406380) (lf 52231030448159) (lf 52231030448159)) (node (lf 175926021652528) (lf 124807320944672) (lf 175926021652528) (lf 175926021652528)) (node (lf 66528037642313) (lf 140753058463764) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 11342766245) (lf 981883680853508148) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 90162369560588) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 140752387293216) (lf 8523735119) (lf 8523735119)) (lf 3473785))) (node (node (node (lf 1368199) (lf 8926396470) (lf 1368199) (lf 1368199)) (node (lf 62125695672337) (lf 125356808634426) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106587207) (lf 6789140487533087719438) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531562716496056) (lf 7305766438277950718008) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14027202705) (lf 6641602572536254922782) (lf 14027202705) (lf 14027202705)) (node (lf 1564859) (lf 139654620758136) (lf 1564859) (lf 1564859)) (node (lf 827491) (lf 90166127788052) (lf 827491) (lf 827491)) (lf 3293461)) (node (node (lf 11208532131) (lf 9150512896649229615148) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 936839988602601510) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 892971) (lf 140748628738080) (lf 892971) (lf 892971)) (lf 3211601)) (node (node (lf 3959808043) (lf 9298086853637220974644) (lf 3959808043) (lf 3959808043)) (node (lf 44535523139599) (lf 114354578259980) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312604388730732592) (lf 8560118002699601379364) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3539327))) (node (node (node (lf 1384601) (lf 13690830853) (lf 1384601) (lf 1384601)) (node (lf 12148170915) (lf 138552156323916) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553951430) (lf 7010591488410552565774) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050861) (lf 999900278654992440) (lf 17249050861) (lf 17249050861))) (node (node (lf 1252047979033067538) (lf 918821192918990878) (lf 1252047979033067538) (lf 1252047979033067538)) (node (lf 4228341815) (lf 124805710135308) (lf 4228341815) (lf 4228341815)) (node (lf 130307497435301) (lf 140749299908628) (lf 130307497435301) (lf 130307497435301)) (lf 3309861)) (node (node (lf 125906229436579) (lf 810743594062610478) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575395639430) (lf 140754334187576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958059) (lf 1044936275599491104) (lf 1958059) (lf 1958059)) (lf 3277149)) (node (node (lf 11068532859376786292748) (lf 1144013269855240244) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122609573945487) (lf 96763197653004) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056419) (lf 7674638259462424887334) (lf 2056419) (lf 2056419)) (lf 810742494416699397))) (node (node (node (lf 1171471) (lf 1135024762902249558) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 1026933972255146062) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696389844703002698) (lf 7674728318260832927758) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445881521099734106302) (lf 1153049060707205182) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1532063) (lf 9150611968144450551838) (lf 1532063) (lf 1532063)) (node (lf 34638307647519) (lf 15233974292) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076870068535266394310) (lf 972886377069330452) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522869)) (node (node (lf 783718705347707014) (lf 9371873826633658515502) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107521091) (lf 140752723771472) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 999907975236206624) (lf 7315497005) (lf 7315497005)) (lf 3457387)) (node (node (lf 34637770743823) (lf 1135020364117164086) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434569) (lf 140751447654412) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147479) (lf 7305739412282139934768) (lf 8121147479) (lf 8121147479)) (lf 1135001673023848492))))) (node (node (node (node (node (lf 155659) (lf 11678031918) (lf 155659) (lf 155659)) (node (lf 91277957943850287122137102) (lf 1135024762163740726) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716465226405969936) (lf 140753058463756) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986798679) (lf 8560118009296671146032) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961593105863934074890) (lf 15301927012) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1515577) (lf 125358687682646) (lf 1515577) (lf 1515577)) (node (lf 191323345494106) (lf 8560226076996030562318) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304291885304) (lf 8560226106682844512324) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1794187) (lf 6641611587432091074604) (lf 1794187) (lf 1794187)) (node (lf 140200551866543) (lf 124806918242324) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908841) (lf 114355383959572) (lf 1908841) (lf 1908841)) (lf 3277113)) (node (node (lf 1384489) (lf 8486484154289517969454) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 140753059471464) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 999913472794427424) (lf 16980484269) (lf 16980484269)) (lf 3457393))) (node (node (node (lf 1335443) (lf 12080701492) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 918836586081779770) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 792711602964267022) (lf 14430134467) (lf 14430134467)) (node (lf 141303956299993) (lf 7969885249331675054128) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2214731791) (lf 1135032459483644004) (lf 2214731791) (lf 2214731791)) (node (lf 136351858458776) (lf 15301738596) (lf 136351858458776) (lf 136351858458776)) (node (lf 122610245034143) (lf 114354578259988) (lf 122610245034143) (lf 122610245034143)) (node (lf 3244301) (lf 999913472794525776) (lf 3244301) (lf 3244301))) (node (node (lf 12819095695) (lf 11543167020) (lf 12819095695) (lf 12819095695)) (node (lf 4765294659) (lf 138002668584992) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915945) (lf 936838887815544864) (lf 136904835915945) (lf 136904835915945)) (lf 3260741)) (node (node (lf 12416524453) (lf 1144013269854765108) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 114354578161676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 1153012775078117412) (lf 16040911023) (lf 16040911023)) (lf 3416479))) (node (node (node (lf 598041) (lf 138547525812278) (lf 598041) (lf 598041)) (node (lf 797232803100295312) (lf 139650460008506) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6376054855) (lf 7010510423617259749390) (lf 6376054855) (lf 6376054855)) (node (lf 1007675) (lf 1153025970560024632) (lf 1007675) (lf 1007675))) (node (node (lf 679955) (lf 783713200205316126) (lf 679955) (lf 679955)) (node (lf 1532085) (lf 1144039658134306916) (lf 1532085) (lf 1532085)) (node (lf 1859747) (lf 855775192826560532) (lf 1859747) (lf 1859747)) (lf 3277079)) (node (node (lf 12013887651) (lf 125355869110316) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 936845486160740400) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811051) (lf 936845484885409824) (lf 811051) (lf 811051)) (lf 3178841)) (node (node (lf 11611234443) (lf 119858847760436) (lf 11611234443) (lf 11611234443)) (node (lf 52232104501263) (lf 792723697592205324) (lf 52232104501263) (lf 52232104501263)) (node (lf 974947) (lf 1153029267752779812) (lf 974947) (lf 974947)) (lf 927828393717252126))) (node (node (node (lf 5033271307) (lf 1135019265209892940) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 117661569302606) (lf 1482805) (lf 1482805)) (node (lf 1549304248486395928) (lf 8191183109130111352846) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 14093884496544902398014) (lf 1153049060304551992) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 466969) (lf 117658348077086) (lf 466969) (lf 466969)) (node (lf 4228309023) (lf 127558583386124) (lf 4228309023) (lf 4228309023)) (node (lf 1062975421309026468) (lf 999900278654697492) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375405)) (node (node (lf 8412526037914533249156) (lf 981880382318624814) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 1022431477776384068) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 972881979022753824) (lf 1663147) (lf 1663147)) (lf 3391845)) (node (node (lf 11879686309) (lf 12482723894) (lf 11879686309) (lf 11879686309)) (node (lf 122609439662223) (lf 1044936275599491084) (lf 122609439662223) (lf 122609439662223)) (node (lf 1728691) (lf 1153022670817132582) (lf 1728691) (lf 1728691)) (lf 837764097751072812)))) (node (node (node (node (lf 9518817198302440800260) (lf 1035923580867362862) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 97318524510351) (lf 1135026961187029046) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912791199888) (lf 792711602964168718) (lf 114912791199888) (lf 114912791199888)) (node (lf 16712130791) (lf 7674701315354766327856) (lf 16712130791) (lf 16712130791))) (node (node (lf 113810124972175) (lf 1106032) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655849) (lf 138552827412566) (lf 3825655849) (lf 3825655849)) (node (lf 52232909938719) (lf 999877188910809102) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260675) (lf 7969930297422576746566) (lf 3260675) (lf 3260675))) (node (node (lf 981886983952547978) (lf 8486285994806401679404) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 139650796044462) (lf 127558583386132) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642343) (lf 999917870841004052) (lf 66528037642343) (lf 66528037642343)) (lf 3440955)) (node (node (lf 7046766631) (lf 11677859886) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 792711602964119564) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 999917870841004064) (lf 7584211047) (lf 7584211047)) (lf 3424627))) (node (node (node (lf 106501) (lf 1135006071070359604) (lf 106501) (lf 106501)) (node (lf 1450033) (lf 9298086856935755857978) (lf 1450033) (lf 1450033)) (node (lf 14497235140) (lf 936826793187606542) (lf 14497235140) (lf 14497235140)) (node (lf 141303956185305) (lf 8191291214212866113584) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3288473613) (lf 1135033558861054054) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 15435956326) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 127550328406036) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211535) (lf 1153049061915164752) (lf 3211535) (lf 3211535))) (node (node (lf 122058542669966) (lf 837764096207568940) (lf 122058542669966) (lf 122058542669966)) (node (lf 14161600707) (lf 1022408385884373028) (lf 14161600707) (lf 14161600707)) (node (lf 1117020816129425576) (lf 140748494503968) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375437)) (node (node (lf 15637881001) (lf 837768494254080052) (lf 15637881001) (lf 15637881001)) (node (lf 114362968260804) (lf 90162369658892) (lf 114362968260804) (lf 114362968260804)) (node (lf 1144045712428351662) (lf 7674638258362913259556) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3539325))) (node (node (node (lf 1253511) (lf 1026922978548154426) (lf 1253511) (lf 1253511)) (node (lf 97318457376912) (lf 117661435084876) (lf 97318457376912) (lf 97318457376912)) (node (lf 122610110881991) (lf 6789194530728616263694) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056379) (lf 7674737348549831868472) (lf 2056379) (lf 2056379))) (node (node (lf 10182836929063844724740) (lf 98966650126366) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 2072763) (lf 9372081023002843512934) (lf 2072763) (lf 2072763)) (node (lf 107598678076773038304280644) (lf 882802288551657492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244321)) (node (node (lf 88253503491431971867082756) (lf 138550008840236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 140752723509296) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 1044931877552914464) (lf 1941731) (lf 1941731)) (lf 3342681)) (node (node (lf 12550758563) (lf 126455917625396) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 1044925280483049484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811059) (lf 1153030367264423972) (lf 811059) (lf 811059)) (lf 1035914784774340638))) (node (node (node (lf 1400971) (lf 13825531982) (lf 1400971) (lf 1400971)) (node (lf 11363716797751741530132) (lf 9298140911126400680014) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711884953) (lf 7674701296663068655630) (lf 16711884953) (lf 16711884953)) (node (lf 141304358953151) (lf 8560226103384309628990) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5972893717) (lf 125354929586206) (lf 5972893717) (lf 5972893717)) (node (lf 8523341855) (lf 1022407284896333838) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118798886) (lf 936853181466918932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522861)) (node (node (lf 56628540203047) (lf 1135002771930923054) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 140752723673156) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 140750239547424) (lf 8389533805) (lf 8389533805)) (lf 3408231)) (node (node (lf 1433647) (lf 13690830902) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 140750642249740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121131061) (lf 1153030367398641702) (lf 8121131061) (lf 8121131061)) (lf 11543085061)))) (node (node (node (node (lf 1597573) (lf 1135002772535476270) (lf 1597573) (lf 1597573)) (node (lf 131404458762415) (lf 16643981366) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 891790796242714638) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 8560145030894435418160) (lf 16577781975) (lf 16577781975))) (node (node (lf 113811198828687) (lf 16912523388) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 125358956118106) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418639) (lf 1153049057485979662) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 8560262136579375169606) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 810742494550982700) (lf 6375612447) (lf 6375612447)) (node (lf 4228325409) (lf 124805710135328) (lf 4228325409) (lf 4228325409)) (node (lf 62129454227529) (lf 17180622868) (lf 62129454227529) (lf 62129454227529)) (lf 3350935)) (node (node (lf 3825606697) (lf 1035923579323858990) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 999877188910170124) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 127550328897568) (lf 8523735143) (lf 8523735143)) (lf 3408249))) (node (node (node (lf 1351813) (lf 1105974) (lf 1351813) (lf 1351813)) (node (lf 3288703017) (lf 119859250413626) (lf 3288703017) (lf 3288703017)) (node (lf 1769668) (lf 1044913185855111182) (lf 1769668) (lf 1769668)) (node (lf 1153058410315186392) (lf 140749300269104) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5436219409) (lf 139646903238768) (lf 5436219409) (lf 5436219409)) (node (lf 1414197357163462698) (lf 16912449648) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1144036915530088606) (lf 855774093314916372) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3195157) (lf 140752387293276) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 918828889500385324) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1044959919126413348) (lf 55530505183301) (lf 55530505183301)) (node (lf 893027) (lf 882796790993436704) (lf 893027) (lf 893027)) (lf 3440975)) (node (node (lf 3020251171) (lf 918833287546896436) (lf 3020251171) (lf 3020251171)) (node (lf 129756332400836) (lf 104457765650444) (lf 129756332400836) (lf 129756332400836)) (node (lf 13577312605488510992432) (lf 1153018272636338212) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3441023))) (node (node (node (lf 1384581) (lf 1135009369605242938) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568621101266) (lf 8191147080333092323342) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1711436586065756252) (lf 8191291218610912624696) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 5838921759) (lf 837756399626174494) (lf 5838921759) (lf 5838921759)) (node (lf 2072749) (lf 15233875980) (lf 2072749) (lf 2072749)) (node (lf 130307766132933) (lf 96763197653012) (lf 130307766132933) (lf 130307766132933)) (lf 3195173)) (node (node (lf 88255274414894044227608580) (lf 1135001672419770412) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 1022425979412856888) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 936849882931986464) (lf 1958115) (lf 1958115)) (lf 3473755)) (node (node (lf 11068262641749675245580) (lf 139650057355316) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131405666967751) (lf 855780690384781324) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023651) (lf 140748494962724) (lf 2023651) (lf 2023651)) (lf 1134993976576671774))) (node (node (node (lf 81000834017446539126980612) (lf 14362402902) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170917) (lf 136353267253326) (lf 12148170917) (lf 12148170917)) (node (lf 12765696389844770185298) (lf 8560145012202737745934) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 140204310257855) (lf 140750239793214) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14564139161) (lf 138549069316126) (lf 14564139161) (lf 14564139161)) (node (lf 34638576082975) (lf 1022439170734014478) (lf 34638576082975) (lf 34638576082975)) (node (lf 135805324288199) (lf 1044942872669356052) (lf 135805324288199) (lf 135805324288199)) (lf 3375413)) (node (node (lf 96218610196643) (lf 112161863598126) (lf 96218610196643) (lf 96218610196643)) (node (lf 5302231115) (lf 140752723689542) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 1044942872669356064) (lf 7315693613) (lf 7315693613)) (lf 3260777)) (node (node (lf 26941189316623) (lf 981897974504865846) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 140750776483852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 1153049059096592422) (lf 2023543) (lf 2023543)) (lf 1026915281966759980)))) (node (node (node (node (lf 1597575) (lf 918833289090400308) (lf 1597575) (lf 1597575)) (node (lf 105015105904783) (lf 1135033558256894006) (lf 105015105904783) (lf 105015105904783)) (node (lf 1794259) (lf 999877188910219278) (lf 1794259) (lf 1794259)) (node (lf 13872496543863466164280) (lf 882802290162434096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7600842271574581174406) (lf 17046757502) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 136901614280873) (lf 138553095848026) (lf 136901614280873) (lf 136901614280873)) (node (lf 122610245099727) (lf 101158828113940) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260681) (lf 1153043563685855302) (lf 3260681) (lf 3260681))) (node (node (lf 4228112399) (lf 98967589650476) (lf 4228112399) (lf 4228112399)) (node (lf 175926021652512) (lf 138001460477984) (lf 175926021652512) (lf 175926021652512)) (node (lf 66528037642281) (lf 792723697592205344) (lf 66528037642281) (lf 66528037642281)) (lf 3473729)) (node (node (lf 11879653543) (lf 12080037940) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 91262015406092) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 140753058463776) (lf 8523735087) (lf 8523735087)) (lf 3187075))) (node (node (node (lf 1630343) (lf 9060614198) (lf 1630343) (lf 1630343)) (node (lf 7583703081) (lf 126456320278586) (lf 7583703081) (lf 7583703081)) (node (lf 5973401683) (lf 7010501416418004992014) (lf 5973401683) (lf 5973401683)) (node (lf 1153058409375531192) (lf 7674701319752812838968) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 114361021636750) (lf 6862963501421172195358) (lf 114361021636750) (lf 114361021636750)) (node (lf 1532083) (lf 139654889193596) (lf 1532083) (lf 1532083)) (node (lf 843875) (lf 999889283538255892) (lf 843875) (lf 843875)) (lf 3326229)) (node (node (lf 11476967587) (lf 117659287601196) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 1044959919260631078) (lf 13758931139) (lf 13758931139)) (node (lf 909411) (lf 828759092217905184) (lf 909411) (lf 909411)) (lf 3244369)) (node (node (lf 3959775267) (lf 8043744285419708792884) (lf 3959775267) (lf 3959775267)) (node (lf 52232238784583) (lf 118753161641996) (lf 52232238784583) (lf 52232238784583)) (node (lf 974965) (lf 7674701308757696561188) (lf 974965) (lf 974965)) (lf 774706006386376734))) (node (node (node (lf 756688309946728580) (lf 13691297868) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 12148170899) (lf 139651667968076) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 7231952417295469838350) (lf 1777753) (lf 1777753)) (node (lf 140754468946156) (lf 1044936275599786040) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1252047979033116696) (lf 9150503881753393463326) (lf 1252047979033116696) (lf 1252047979033116696)) (node (lf 4228341807) (lf 124806381305868) (lf 4228341807) (lf 4228341807)) (node (lf 1062977070778040516) (lf 855785088431357972) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3162407)) (node (node (lf 125905692598437) (lf 7527082325669036064814) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575865442438) (lf 1022424880303865918) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1859787) (lf 140749836845088) (lf 1859787) (lf 1859787)) (lf 3342685)) (node (node (lf 11068532857727317475340) (lf 9298276004821570879540) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 131405666967695) (lf 140749299908620) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 8191147093527231856678) (lf 2056403) (lf 2056403)) (lf 810742499986800684))) (node (node (node (lf 43432789794827) (lf 14630821978) (lf 43432789794827) (lf 43432789794827)) (node (lf 4228325431) (lf 1135020364117442638) (lf 4228325431) (lf 4228325431)) (node (lf 14967070931) (lf 8191237152325639897102) (lf 14967070931) (lf 14967070931)) (node (lf 9445881521099733975230) (lf 7674737355146901635140) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1794207) (lf 9371972897029367824414) (lf 1794207) (lf 1794207)) (node (lf 69823216672815) (lf 16844587028) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394278) (lf 999907975236206612) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408183)) (node (node (lf 8486285992611741450374) (lf 8043744282121173909550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 140754334384208) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 1044943972181000224) (lf 16980484325) (lf 16980484325)) (lf 3285391)) (node (node (lf 34637770711055) (lf 1144027563506122806) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434513) (lf 1044953867785797644) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147447) (lf 7674674293757002055728) (lf 8121147447) (lf 8121147447)) (lf 1144008872278605868))))) (node (node (node (node (node (lf 286731) (lf 11678048302) (lf 286731) (lf 286731)) (node (lf 91277957943849737030778894) (lf 14630469686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858316945) (lf 78067473219598) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798647) (lf 1153022671488221232) (lf 7986798647) (lf 7986798647))) (node (node (lf 9961593105864873607183) (lf 15436128358) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 3825655861) (lf 126458199326806) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1153035863346249742) (lf 1826911) (lf 1826911)) (node (lf 17249059068) (lf 1153035866970128452) (lf 17249059068) (lf 17249059068))) (node (node (lf 1794235) (lf 6862972516317008347180) (lf 1794235) (lf 1794235)) (node (lf 140200551866527) (lf 124807320944660) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243941) (lf 1044949469739221012) (lf 62129454243941) (lf 62129454243941)) (lf 3309881)) (node (node (lf 2751782949) (lf 981880383795314734) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 78066667864076) (lf 14698537163) (lf 14698537163)) (node (lf 15906480301) (lf 1044949469739221024) (lf 15906480301) (lf 15906480301)) (lf 3482023))) (node (node (node (lf 1597587) (lf 98964972896308) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 9298077849736501100602) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 828740400520101902) (lf 14430134419) (lf 14430134419)) (node (lf 136905775456473) (lf 8560181059691454447664) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288473615) (lf 1144039658604183652) (lf 3288473615) (lf 3288473615)) (node (lf 1116994424494424216) (lf 136354743648356) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 140202699612319) (lf 118753161642004) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260685) (lf 1044949469739319376) (lf 3260685) (lf 3260685))) (node (node (lf 14966579343) (lf 94565516623916) (lf 14966579343) (lf 14966579343)) (node (lf 13356277955) (lf 127558583386144) (lf 13356277955) (lf 13356277955)) (node (lf 136904835899561) (lf 972867685371379744) (lf 136904835899561) (lf 136904835899561)) (lf 3342661)) (node (node (lf 15637749925) (lf 7896044232040197341236) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 118753161543692) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718415) (lf 6789194542823244169252) (lf 17114718415) (lf 17114718415)) (lf 3441021))) (node (node (node (lf 598057) (lf 918836587491065914) (lf 598057) (lf 598057)) (node (lf 97318457409704) (lf 1144016568390123578) (lf 97318457409704) (lf 97318457409704)) (node (lf 103367511432038939215151174) (lf 7674593210272011567118) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072827) (lf 7305793459875714990136) (lf 2072827) (lf 2072827))) (node (node (lf 1466515) (lf 95668115193886) (lf 1466515) (lf 1466515)) (node (lf 16980074677) (lf 9298276031209849946212) (lf 16980074677) (lf 16980074677)) (node (lf 1876069) (lf 936839987327189012) (lf 1876069) (lf 1876069)) (lf 3293463)) (node (node (lf 8338730055520019054755) (lf 126455380754476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 936845487771353136) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 972874282441244704) (lf 614443) (lf 614443)) (lf 3211609)) (node (node (lf 11745452195) (lf 8412697181293080428596) (lf 11745452195) (lf 11745452195)) (node (lf 100949364644900102929465414) (lf 828752495148040204) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974931) (lf 7674737337554715590692) (lf 974931) (lf 974931)) (lf 981871589245796382))) (node (node (node (lf 1171595) (lf 981897977524863054) (lf 1171595) (lf 1171595)) (node (lf 31339638464533) (lf 963883577471844430) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885015) (lf 8560117990604973473806) (lf 16711885015) (lf 16711885015)) (node (lf 14093884496544365527102) (lf 8560181067388035842110) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 729113) (lf 963857189192777758) (lf 729113) (lf 729113)) (node (lf 8523341879) (lf 17181925388) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 1044936275599491092) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 8412526040113556504708) (lf 11677384750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 1022435875822960708) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 104459779162144) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424613)) (node (node (lf 15906250925) (lf 102262098051126) (lf 15906250925) (lf 15906250925)) (node (lf 131405532684431) (lf 140749836845068) (lf 131405532684431) (lf 131405532684431)) (node (lf 1126035161941164210) (lf 8191210143922015158310) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 918828891043889196)))) (node (node (node (node (lf 1138821) (lf 95666438012974) (lf 1138821) (lf 1138821)) (node (lf 105015240155303) (lf 15301640246) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027440272) (lf 828740400520003598) (lf 14027440272) (lf 14027440272)) (node (lf 16712130775) (lf 7969849220534656024624) (lf 16712130775) (lf 16712130775))) (node (node (lf 113811198713999) (lf 16644087928) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 139652339056726) (lf 3825655833) (lf 3825655833)) (node (lf 69825364451407) (lf 140747018567694) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 8191291226307494019142) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 783720900679024684) (lf 1302559) (lf 1302559)) (node (lf 139650796044446) (lf 138004279394324) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243913) (lf 1044953867785797652) (lf 62129454243913) (lf 62129454243913)) (lf 3473723)) (node (node (lf 3288670245) (lf 136351119769646) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 828740400519954444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523751535) (lf 1044953867785797664) (lf 8523751535) (lf 8523751535)) (lf 3539315))) (node (node (node (lf 172037) (lf 102263507337270) (lf 172037) (lf 172037)) (node (lf 3288719405) (lf 117660227125306) (lf 3288719405) (lf 3288719405)) (node (lf 1769682) (lf 972855590743441422) (lf 1769682) (lf 1769682)) (node (lf 141303956185273) (lf 8560226095687728234544) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5435957261) (lf 1135033558995271782) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909034) (lf 136354877866086) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699514015) (lf 17180131348) (lf 140202699514015) (lf 140202699514015)) (node (lf 3244303) (lf 140751984623704) (lf 3244303) (lf 3244303))) (node (node (lf 2214846489) (lf 9150422824656682041388) (lf 2214846489) (lf 2214846489)) (node (lf 14161633475) (lf 1022424878559035428) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093864) (lf 792724797103849504) (lf 136355080093864) (lf 136355080093864)) (lf 3457357)) (node (node (lf 8560118009301034123428) (lf 9297996781644673400884) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062963875027697860) (lf 91262015504396) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129722499121) (lf 7969786163542802956324) (lf 62129722499121) (lf 62129722499121)) (lf 3359103))) (node (node (node (lf 1384583) (lf 1035930177802911802) (lf 1384583) (lf 1384583)) (node (lf 97318323159184) (lf 119860458373196) (lf 97318323159184) (lf 97318323159184)) (node (lf 135804653084887) (lf 7010555459613533536270) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072701) (lf 891813887463702584) (lf 2072701) (lf 2072701))) (node (node (lf 1243022086067363844) (lf 918821190502891550) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1482925) (lf 1135043453861691504) (lf 1482925) (lf 1482925)) (node (lf 107598678076773038304280612) (lf 891809487940616212) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277089)) (node (node (lf 88255274378863047984037892) (lf 139649520484396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512367419458) (lf 140749300523056) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2056429) (lf 140749299908640) (lf 2056429) (lf 2056429)) (lf 3359067)) (node (node (lf 6862972516324592599178) (lf 12080513076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858300615) (lf 140748494503948) (lf 114912858300615) (lf 114912858300615)) (node (lf 679987) (lf 8560226089090658467876) (lf 679987) (lf 679987)) (lf 86870344990750))) (node (node (node (lf 1663115) (lf 113258624057422) (lf 1663115) (lf 1663115)) (node (lf 11363716796102272647188) (lf 125358150811726) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354006220952) (lf 7969849201842958352398) (lf 136354006220952) (lf 136354006220952)) (node (lf 141304358887647) (lf 1153035866567475262) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3825475609) (lf 126454441230366) (lf 3825475609) (lf 3825475609)) (node (lf 34638576148527) (lf 1022424877082640398) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563297027211302) (lf 1044939574134423572) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359023)) (node (node (lf 10846928735012546469922) (lf 102266258800686) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7047094345) (lf 1022439174492110918) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 891820483057057824) (lf 7584194637) (lf 7584194637)) (lf 3424615)) (node (node (lf 26941189349415) (lf 1026932871938015286) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781587041621250719886) (lf 936857579513495564) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566565) (lf 8191291208715307974694) (lf 8389566565) (lf 8389566565)) (lf 11543814188)))) (node (node (node (node (lf 1138823) (lf 1144009971790233646) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 16912449590) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 936826793187508238) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 1153025970023153712) (lf 2039929) (lf 2039929))) (node (node (lf 6420178585566483398790) (lf 16912539772) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639541) (lf 126458467762266) (lf 8120639541) (lf 8120639541)) (node (lf 52232641437727) (lf 90162369658900) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178761) (lf 1153040265150922822) (lf 3178761) (lf 3178761))) (node (node (lf 34636831121423) (lf 6862999537914772619308) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228259873) (lf 124806381305888) (lf 4228259873) (lf 4228259873)) (node (lf 62129454227497) (lf 1044957166320730132) (lf 62129454227497) (lf 62129454227497)) (lf 3375425)) (node (node (lf 7046832169) (lf 1135002771931398190) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688525) (lf 140747017928716) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927759) (lf 17180622880) (lf 7449927759) (lf 7449927759)) (lf 3424633))) (node (node (node (lf 1613957) (lf 125353251864630) (lf 1613957) (lf 1613957)) (node (lf 3288702993) (lf 981886980865081402) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 140747018076174) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 1153043562209460272) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11879456911) (lf 1135043454599921784) (lf 11879456911) (lf 11879456911)) (node (lf 11585104751532957909034) (lf 17046683760) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1144036915530023070) (lf 882795691481792532) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227925) (lf 140753058463836) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 9150503889449974857772) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 1022413883576811558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1007725) (lf 891803990382395424) (lf 1007725) (lf 1007725)) (lf 3457359)) (node (node (lf 3959791659) (lf 8043708256622689763380) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 107756703186956) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 7010591500505180471332) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3473791))) (node (node (node (lf 1253521) (lf 1135009369739460666) (lf 1253521) (lf 1253521)) (node (lf 3959873587) (lf 13691125836) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270019068102) (lf 8560081961807954444302) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1711436586065690716) (lf 8560226100085774745656) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1252030385236410386) (lf 7600977379558972555294) (lf 1252030385236410386) (lf 1252030385236410386)) (node (lf 138550948823212) (lf 15233974284) (lf 138550948823212) (lf 138550948823212)) (node (lf 130307766132901) (lf 999895880608120852) (lf 130307766132901) (lf 130307766132901)) (lf 3227941)) (node (node (lf 99517145063587) (lf 1144008871808729132) (lf 99517145063587) (lf 99517145063587)) (node (lf 963883583311200390) (lf 1044959920468590648) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2056431) (lf 101161244229664) (lf 2056431) (lf 2056431)) (lf 3490139)) (node (node (lf 11068532859376786292772) (lf 9298185932829023305780) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912858267791) (lf 882802288551657484) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023635) (lf 1153049058962374692) (lf 2023635) (lf 2023635)) (lf 783720902088310828))) (node (node (node (lf 9887797121270128132100) (lf 117656670568534) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416622757) (lf 138552290541646) (lf 12416622757) (lf 12416622757)) (node (lf 12765696389844770185290) (lf 1153025967741452302) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140203773386943) (lf 8560289153779092930622) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302675) (lf 139648580960286) (lf 1302675) (lf 1302675)) (node (lf 69823216705583) (lf 1044959917650018318) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 140750642249748) (lf 128108608413863) (lf 128108608413863)) (lf 3424565)) (node (node (lf 127005338443943) (lf 113261375242286) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107537483) (lf 1044959922079203408) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 936857579513495584) (lf 8389501005) (lf 8389501005)) (lf 3359083)) (node (node (lf 34637904994319) (lf 13825065014) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 999913472794427404) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 7010591507102250238000) (lf 8523817079) (lf 8523817079)) (lf 94566926385196)))) (node (node (node (node (lf 1204363) (lf 981883683873701940) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 1135043453861691446) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 1044913185855012878) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466033208) (lf 8560172052492199690288) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7600842271574514024582) (lf 125353251962980) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 136901614280857) (lf 139652607492186) (lf 136901614280857) (lf 136901614280857)) (node (lf 140202699612375) (lf 104457765650452) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 1153049061244076102) (lf 3293449) (lf 3293449))) (node (node (lf 6375596047) (lf 810742498443296812) (lf 6375596047) (lf 6375596047)) (node (lf 175926021586976) (lf 124807723647008) (lf 175926021586976) (lf 175926021586976)) (node (lf 108807751456828358694338600) (lf 855774093314916384) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522881)) (node (node (lf 12416524455) (lf 1035926877187260468) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 96760244633612) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 6789149506826970382372) (lf 7449731119) (lf 7449731119)) (lf 3219847))) (node (node (node (lf 335889) (lf 136348368306230) (lf 335889) (lf 335889)) (node (lf 7583703057) (lf 12483166266) (lf 7583703057) (lf 7583703057)) (node (lf 52232775721031) (lf 7674584203072756809742) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024123) (lf 855785090444673080) (lf 1024123) (lf 1024123))) (node (node (lf 1204243) (lf 94568603549726) (lf 1204243) (lf 1204243)) (node (lf 1532075) (lf 9150621013826612281444) (lf 1532075) (lf 1532075)) (node (lf 1876195) (lf 1044925280483049492) (lf 1876195) (lf 1876195)) (lf 3162391)) (node (node (lf 12013838499) (lf 9298122878036193493036) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1022418282294476848) (lf 125907840311491) (lf 125907840311491)) (node (lf 909387) (lf 855780690384781344) (lf 909387) (lf 909387)) (lf 3260753)) (node (node (lf 11745468587) (lf 117659824472116) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 122052099178508) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 1153025969217847332) (lf 958563) (lf 958563)) (lf 810734803405406238))) (node (node (node (lf 1138699) (lf 13691314252) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 9298185946023162839116) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 7305739393590442262542) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089087) (lf 140749837140024) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 9298077834343338311710) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 124806918242316) (lf 4228341791) (lf 4228341791)) (node (lf 1062977070778040484) (lf 882806686598234132) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211559)) (node (node (lf 125906229502117) (lf 98967723868206) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 936853182742134846) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 882809985133166624) (lf 1859755) (lf 1859755)) (lf 3318163)) (node (node (lf 11068532859376786243596) (lf 9372080995515052818484) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 122609439695047) (lf 882806686598234124) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056371) (lf 8560081975002093977638) (lf 2056371) (lf 2056371)) (lf 94566925910060))) (node (node (node (lf 43433863667727) (lf 14630838362) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655847) (lf 119861129461846) (lf 3825655847) (lf 3825655847)) (node (lf 14967070923) (lf 8191246159524894654478) (lf 14967070923) (lf 14967070923)) (node (lf 9445881521099197104318) (lf 8191246189211708604484) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1532051) (lf 1035914783230836766) (lf 1532051) (lf 1532051)) (node (lf 69823216672799) (lf 124805575901204) (lf 69823216672799) (lf 69823216672799)) (node (lf 8781695141208057757862) (lf 1044943972181000212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424567)) (node (node (lf 1035920284480454790) (lf 117659421818926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 17181925468) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 140750776483872) (lf 15906676941) (lf 15906676941)) (lf 3375473)) (node (node (lf 91276186993368266130636814) (lf 981902372551442486) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843418185) (lf 140751984590860) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800679) (lf 7969822198936891752496) (lf 8523800679) (lf 8523800679)) (lf 95666437537838))))))
set_option maxRecDepth 524288 in
private def p29332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e9a802c5f3097615d411781b3099e075c374c7670f321ba27fcc22f1ff1400e129828705054006379870e8ddf1ec43774fff830e2cf27f2cfe500913ff60248fe500f13fee77287169ff306cc100476f883a10ca39ac76f0f321cd27fbc7870ed13fd6324864d04260c4234dc7910d360122368c74102661c543684f2b80923cac0a64ff38bde15cc25d82790292133c3298ff18ece1e643d34b61862a2d82355c6ab0f3a1b240994fef841e05f27f6c44d02591d163a286bf8f3a1afa3c5c7a50f16174234ec69d00913fae3a386b58f3e1ad27f4c48314b93f9e02480711fcb1a8c34c4fe396b63f7c5a84fe18906217a7efc31916553f7606080d89fb73f6c53c8489151d3f6e245848f14c93f6654f8a69092a29fa7ebc35b07e93f562ff860714411bfe3cc86fe9fa717cc3c6c7990f1a17423a4c7910e913f463ce86aa9f9f1d243c886cc9f9b1dc438746a38f3e1a8a7e5c46d0c713f26441888500b93f1e024814f1e571b5434c469d8d3a032c3be86b88e970124795874a9f8b012434e877d1f871d2c23246d78f221b5a7e0c0b900b93efe760831a9f7b03d402e4fbb836e0aca389c2b30e2611ea7dcc64b0b4e0e1c34085d709013dc632485a91ee11c4e38987210eb13ede32486110b4219ea7dac64505e63dfa32ec64b0cb906f60db81bd02991d86323865c8e871e643a14733883a12022a4c59107f2152439983c68e731d8439c4fb3817601727d8c7210e253ebe38087718f0e1dc279ec5491e7a1c3a79dc64505e63cea7d6c22f04050abe322825705e20aba3d7c7af0e12198e32086630b920aba7d5cee50f413e9e32282db1e753bb632282df1f4e0ac42a38eec9f5302ec2084fa785be3b127b2cf650acd1cc63d8873089df12f42774fa58bfe16543304fa3816e02627d0c34d09d53e7e19e802a9f3b141c2da4f9b9d763e660d482aa9f2f08bc18f4f959e5601223bcc1a70a5d1cce3bc87a50e651c1e3af87069f271934182867e8d2b1a543724f918b1e19823bdc77b0a911e8e30986788d1f1a3c3d14f8f87f216da7aac64306ee15dc7aa4f8d8d2a1e843294f8b8392159a7c4c09507e13e1e1a183aa9f0b1174217474f8f621d3a333c6410ccd3e0e2cd86669f031e8c3d287189eff180c33246518c7e1ebc3d986950d1e1e843a8847708ea14e42e086509efb0b241234f6b883e3daa125c64d060e1a02123c24b00b2091a22cc07b07e1114e22c85d708a50bf62ce86410c060bf43314f7b87120e140154f799e923dde32085ff0b2a198a7bac4c10b460d5430a85029ee70df40e14f71860a19ea7b7c1a10336137a7b6c4c1098a05f23bbc6950eee15223abc54904021de43d286f08d231a443ab471f8aee120c24786411eda19443d086950e9e1ebc38f4f6d891e0de42cd86410b7a17043308ee308e50e0e3d2875086ff0e0c1bf802a9dc73b8c3a8432f80de0cbc7b5c0c900553da62b887af0d2a1dfc7b3c2390b693d9626184c500553d8e30084950cc11cbe3c3872e9ec30fdc1f84f5f8b6a3d763d187a50f0136de0cc81931b6d3d6e75f877e9eb315c47a185b50dde1ec43bf41c38b0e070a7abc3770c823d563d9868f0ea21ebc34a87a1090619442e084729ea7163c7a8c6410cc53d3e11c85b69e9b12fc2be84de9e9707241134f499e621eba7a3c7990edd3d160dd82009e8706cc1188200854b0a942a444ef869a13ba7a0c3f70b6d3cfe2a487551e7b1e1c3bd4f3b84ae0ada330c6410cc13ce61fb85b29e6f03d41554f35837608cc1004f338e9e3cc63d887a08de71e1c3794f2f8de61e1c3db4f2d807605ec2d28ef29e571df434e4f29864e0d62793c035033604ec0b24f2580760674107817a9e471ad43cf86ca8893112422785e69e433c8469e81991a993c860ca81971ab53c7e78f8d8f06de360278fc37106da361a780c4f71e0113e626084f90acd3c7609d81629e3700f4195837d06ad3c6625f84c306893c5e6b083651ad53c560e185670c960432786cf0d1aea0d9c6c34f138afe14aa788cf111afa0d7c6ba4f1186ca0dac6b743df87be0cac1ab4f0f84320b0c0a081ce9e1b0dbc1b58d70838719340e185669e0300ec7804f0b832e064c68e4f098076067c02e4f07861616a41874f05800e00040c8814c9e0706fc2c383810acd3c060bf802906b53bfe1e9840e9dfb00f402e4efb9b3a3be62d88d889def32bc3398caa9deb130432486110bcd1b563cf86d49de300ec7784ef3833600ec09d817e9de305fc009805c9ddf00ec0ce81809ddb173c23c4eeb8c82180c17f86689dd314d432c87898f421a543848789055e15142e845358a6a14ec2e882af0f1a1e643864ee78b560fd2772c7b10e113b8e34787b29d9b12ec2f985751d993b86143831c89bb12fc26e4edf8d861e44357471f8c82166c1bc86610b8e11ca349c6930e3d3b7632b853b055d3b6e3258423093a0e1c2404ed982be3b5e25f834309c93b462f885790ca51c2e3208ed10d2a1e84765870b0d1e1ecc33286670b7a14cc3294ecb8562170c7654ed58f663b4e3d2870a9da3190438487af056217243324ecf84aa0aba766c14b09a53b2e159853b0ca50a963d2877885470a9402d82a29d9317a42bb86529d8f17b414b861e9d8b190c1594ec3845e1674175831b0cc63b0638b8ebf8f621eba75ec5790cad3aee02b805b049d) (ReplayFast.packedGroup 6 0x5b43d78faf9f5e0a0a74bc59f1d2d434628284fca19f1d3430f50cd82da37a2865c27f0c3d432612b82b08df709ac37d85d0a18f0df42594f65833e0602085c50509bd0426085810905863d92862c54708f5430e20d842ea1830cf421650bf80ae104285ec6130d0142ee0888c88a17307a42b350b78d6a1a5a0afc15f216b160427250b38702427a858c5ab0acd42be3a6870ca15b0aec18750ab84b2179a854c29704d91ee634887b90cc9429e034809ea123183484850a587021cca851c5211f41197639985510cb9428630885a10cf1427e2c383b0a13b15e4329421b8436159a84dc5050c69426620d846708ad425e282834709f5424629084fb0a02152c2d28f6f212205ea84acf490ca5424e09f8160a12304ec26f508f84aa421a846c32706ad422e20e9089868610ca7cfc25b1f3e10ca843c6531f560ac2842c111191d420e2d086110a0613ec840c1a10a6141fe0e58089044d41f66c4907b9afe0efc61b50798836179a83bc1a102f541d61c18472a0e70cdc3938048a0e317ac26647938ece1e4a837c57d09b941b60338096a0d71a3c3ca5069835a14aa833c5eb0a121872832c1a90541418e1138229038e05fa738cd8f022639c2830c14b1db9417e033809ea0bb40a471b505b870e1cca82cc2cd06153e1e2bf8f869f47019c7d1505780ce026282ac5a920a7182c33c505187021202827c57d0ec141362d487a2a09716a433f50498aee19627d0c57f1f41411e2f490458aee120c7fe8f330cb140ee39b8754a057169c3d1501f889a11ba80dc5830ec13ff620a84831fe70ddc2394fef822630da7ebc1ab0a553eee1bc84729f430d0c26e4f7f835614ba7acc60b1eaf169c33c4f43816e027274bc1b30ebd0fb62ac83ec9be737cc2748e969dd30c9c1ad4edd8be6406a767c02d1ff93b2e31f8ff28e271914389454986ea1522761c63f1dd13af631f8edc8f6300e481d47a5802e3f5a29bc2311eb114d629b85348f3f18fc765479d8c823b0a3ccc6051f411e5e2b68f568f231904815478f8c96407a3c3c6451d9d1e1601d8fee88eb190423a41bd806206f23bec6451f751dee31f8ebc8eeb164c7a1476b8c823dfa159c6450565133625d84cc89d712f427541538062054a0a7c031029d05460188150829b00c40a6433780660cda19cc033067101d6016807480ef00b403b4071805a01c2039c02d00e501e60168078819b00bc06640cf805e033a19dc033067505560188154819700bc06546658c821992276c4bd09d91b9e3d286e68ecb1e943b247678f621daa006c77d00191c963be87248db31df436c46a78efa1a9a39fc77d0ee91ac63be86b08e571df439f47218efa1caa370c7910dc11b0e3c886c28d6f1e4435b46fb8e421bea376c7210dd91d7e3c3877a8ebb1e1c3c2474d8f321e5a37bc7990ded1d063cc87668e2b1c543ae47278e2a1c9a391c7150e991b8e38a87408dbb1d7c37146db8ebe1b6a350c79f0e451a7e3ce86dc8ba31e3c2e840498d42012234cc69f00911a5e34c80488d1b1a5c024400d8d1a0032821c7bb0cd1410624982f90562173c32082b30a8e17242a086690ea31ecc3d2875108f53e0e3208f82856f191415b42b18c8a0ac215ac6450569196631f86588caf18fc32b4ec98c7e3b22334c6410cd111de321847688f7190c23d44738c8611ca23cc64308f1133e25d84ce89a312ec26844d38976134a81ac03d206940de01e9036a06700e48194fa380723e8a7dcc4a31f713e4e2d48f928f4719243d14f2d83363cb27b7c4bf1edd3ca601e8f289ec7166c7b143df807a0f7a78ec19b1e393c3e0368f0e9e030684780417b807605ea0bec03b02f905fe01d817e830700ec0c1435b807a0d6a1acc03d06b10d5e01e835686bb00f41ae467d8c9219f233dc6490cf519fe324867e8cf3192433c46818c921a020c0c03b0301058e01a81628903192c24047338c961cca0a3c4c5028d0cc62618330813700e404d409f8072027a281c4c10a05027601c809c812f00e404b40998072026226fc4bf09bd138e25f84e28a03130428044ff898213fa27ec4c109f913ee26084fa82c300d40b04169806a05a20b2c03502c9059e01a8166868b00dc1a24ed18c7e3b42270c4bf09c1139625f84e4a05f18fc817501d806a40727b6c03b1ed93c6601b8f18a07f02c405a8d54a07b0c646ce48c583ea231281dc09700d2265e035856692ab38e471986191c0d244e4aa82330472244a4aac997045e255281cc35b09860cb42f34427884a109c0155037879e40d61958358a06701ac04c5031807200ec112502f8c86191451c502d8aea052c0eb502b8b3217fc33450299cc60c646cd4a918bfe180454850278c1e119c31c4fd780460e247eb502588ce114a811c41b0861408631a863701ea0a8280fc41d0bcd4076027801b02c933ae6088ced077e33aa7c6c63f1f191ebe25e85990c0e05b427647098c7e1eba34ac6950e11406e25d87630dea133c1358505050a18da80cc5ef0ae6194e31f8652a02f182c7b846f98df21bae3c386eaa02b06ec7d346558c7e1952767c1bb1d9d3cc60f0856688eb105424584748f5f194c79887ae8e6f1e1c39b5013891619827c6cf8d0e1140463d6869306353de631f8f790ca5403e22585e6a00b052c802500d84aa09aa805c2630bcd402613587698ed21e1c37c5007836e)) (q (ReplayFast.packedGroup 6 0xafc0e7507f803e006405c83d7013601748468f290b4a05dc22884fc8897037468f822d089635ac78b836f1ac641fc02c819b228e30a41eb840ea28f34cc6b5836b1abe3c5c64f8045008201846b481f5211a0edc04291670d5d41fe78b8d6b06d6357c193836f1ac600f464f803500ea359489b8b1b163a017405c8c29228e0d1426d8d691dd242342d183cf0ace11bc09e860d005613f483f817a9ad301d46b28045086e11346b480c122a9451e05c8c29193e030489d444b81ba347c0d380751aca44dc58d8b1d089635841af8d5f085613648a385e7027e09d40b251478c4e14b430a846e889701d46b291370896189c228846e8897037468f913700ea359458d8b1d22d209948b78d5f228e112c8b885e6889700f42f2844b20721484237514781ba347c0d39137006a3bf41b38d63017230a48a38c9f22c6058c27384f703a234cc6b3839f001645628b8c0dd04ea347a8b7c03d034e327c01a80751aca01140208b1b163a10ac26c83270bce033c09f86b902c600ac35381d122db017c038516981ba347c0d380751aca2c6c58e91691abe10ac26c85e722d704fc0b2516981ba347c0d39137006a3bf464f83671ac602e4614914702c207440308045008201c48abd1670d49451e03080dd1a3e01d46b28041008e2c6c58e8029026a04ec09f8d330bce07d42258d6706b60e7c273807322ae05c2462c4d90a61037606e8c9e8d5301140208047029a1b6c35d86a9066b0334002807081bb45a48a381d3226e45ac00583351ac20d7c6af9127007230a406080610d85002e0228041000e002c06e4335a28e45a489b803d03a645ac8938d5f00ea359402283350d72231219ac041008e1a9c36c8079066a053a8b5c045008e06840d68d331aa204dc13380cf228a05328b4c1d3008a01040238d6b1e2e0dac6af8327193e45a4352807100f20014003839101960d1435c84c70db2053a8b4cc9f008a459e35b91658182032a8a3c1d3228e35ac1b78d63017230a403086c30182327a8b1c0590a55451e0e99147000a018461480b922be358a8b0c10f0219457e0228041193e359c065839d0d721a9c03c514780b2074c03a8d65226e01140208c9f00e21a9435b88c5819e09941338d51054f18cc15346c3808a010464f80dd80e244240654075808a0104023837106da0d8c1b48d6b1ac635846af832700ea02e405d8c29176a34fc03080dd068a451c26384d9076e0f4c68f8d6903a6110408f80830d5e1b0c36b80d90016053a06ec36d1ac601d45da80b9185202ec69f805906d2357c01b83631ac20c9c01e83711ad62c6c58e8391074e0ea4203835706b2185427384f109ee159c69980dd22b204d409b8d1f09b2058c0e2841b00561b1e06385e681bb07440e98d1f09b204f40b1407586d2357c1b18d61064e00f41b68d6306e235ac89b8045008e2c6c58e91270342069c0d681ab1a66347c6a88d3f026e09fc4628391074e0ea45da81d300ea30a41eb835706b210dc27384f102e6159c36e80690d8e026408780dc80eb010402381f500c201d40b748c5834234cc0d68d5104fe06ac69f840d07a60f5c1ea8d69185204b4114811f118945761eb915b817210328a3c3711ad60da46af83631ac20c9c1a284d91a3e131c1b68d63008e0d6420684e709ee02ec6998bb51a7e04dc0fa81d302e2451c0a751598082011c0fa806102e201d603a91578d461b7a8a6d157193d44de89b8d6506da358c02b8411226e35941b48d5f06da358c1b18d61193e030489d8c2907ae45328abc2672291455608f91539fba4546360914f8d6a032a8a6c32721860d5a8a5c00500e54526022804702a2451406751478d3e1b4a89bc469226e358c1b38d5f06c23584774836f1ad613dc6998c9f018203d46a8805b008a011c2368531098e136468f8267026e03340a891458db61aea8a1c27f026e05ca89ac061226944f635186aca26f44f464f80c100ae44dc78b83d718524506208913b993e01140208391176a0184065910900e544de236913d076e11a464f80f51aa2015c026805300b62c6c58e84110a5e14c41be85a30afe0d0c27285671abe44ec09e835f185235841e98d69226e10cc02f8f6aa27b11a402b913d081e358a89fc0cd2222036289ec36106ce35848468d5ea2770f5c6b08f1706be14c426c8d5ea27301840425137808a010408f80c101061abc36180d704fe3c04699513581061ab435180728cc73afc7728662a2671c6438b8ed31d7e198a898c645225e1d7c38787b70cc544be2e285cd225b3d44895ced5056d44a6129828704d5449e01b805ca24b0c3404a830ea2471d3430e4ec38c12095c7614ff19fe21332890c5c9056d447e05380a51a89447605980a9184932de0178033006232da88dc6db0d3144660dd8202a22f1d343da5115826e0532889c0cd22231ad4360510f8b46159a886c2671765442e0c98f94a2131a9c35c510784aa0ac2882c0570499440e4e78aa502962522880c6010cc943fe2bb8656a1fb168c30a835509f543ee0a585f3099d43e617f876aa1ef151c15b50f58b9219a2879c5f90f1943c617a90ef83760ada876c1bf044d43ae0df8566a1d302ac03c50e7829609aa872c5a9060a1a02871c0d515114386148861ea1bf0af42f350dd8be215e432c50db8aee295a86cc60b0cf9435e3068502a1ab166c77550d38c0e) (ReplayFast.packedGroup 6 0x1840518082a4af42fc237525581ea3c22929c3b7080549460609212866f1a8c3508336a49f169c33f4337873e0cdc0048072a49b004400c805ca49704fc1315249801e005c02e524780ae463a922c05700b209c4150524386520d12920c3d3089a0d5a066c73d0e761adc351914b019948fe19290728daf011c0e9800b029e1b5c36c86a50d7201c400280ca84e709cc0b2523d835a14b28fec11523f948ee1938ee906ae48e62d184fca46f13641a2523583fa02028efc19b23bd1a76017869ca4670494836523183ce091a917c41b08b51ca61af8325069e0cdc3508728a45b169c340522b85ba1e1a914c30902f5489e2f48652a44b12a4872502b85c206dc33143e7895240aa1f0c60305ce0a1c7df8f50842f0f841f3856683bf083410b856683ab075429d81de9f9f04cc7e78460a4470d9427486990dba05ca910c03101ce0dc4885521f81da032c7f58460a43b061c09b8150a43706b40d284dea4330f9482b52178836119c218521580d2083404d521382663c8c065521187ca4232907c21102fa008404d520d85c20b9c4f24fff81c22dde06080d6966b48245b5836716ed2cb65968fff1669482e35c80ca965b064c0c68b2ca237446c0aa520986de0dac5b24f2b826e3caa19ac69b0d2e1a9435a8334969300bc0198b08967b02dc109824c966f2cdc5a4818916792cde0cb818d166d1b1636280d8a40f016402b82aaa2ff15ac8bf474581b21d14230520585222672901d2011546144c55652018a12143455251ff9dca1bd28fec0e301b147ee2ea85e10982130c22b845507a60d628fcc4bf098a069c0b251f78982130c226835a8e4f0124393833a96af2d5c18c8b48a3eb05fc11151f3892a23828f8c49b14c92d6658c8b1304ce2bea594cb2916b20c645a651ef820a04040154ffb85b6401c7fd831ea3db163c2fb8f50a3d7122c517474b8e9611828f4c54b0aa6089a8f3c14304c5479679391df23c7160426e51e1833e05fa8efc13b02c147760ce81ab0a01476e0b28f27034e13f283bc50320ee13ea8ecc4e5034e13728c6c5eb2319475e20a847aa19f0b9c3b58291219e1ed28eac6031ea1474e84a86608f3312f43cc51d18b4e12bc12551cfa13a3d747b346d383261b4a8e6c6832035472e6a28d63062635528e4c7670f41471e3d4875d0b65404e3009012a38b1a3c32951c38a26186a8e0cfb10f763d428dfc2e71ea146f68c5861aa3773d442a082b6a37318748dbc74d0f05075e11c81d6a36b0a5c80651b38c2a13ea7b3c5711ecd0e5e1cb81daa363445c7a851af834e05a28d6c41f068946ae2c782e1226146a6290863aa34f1cdc1e351a585220b6c80391a39ff60c6a8d0c2390635467e0db82b6a33b06b4154517f8b1e17dc289917f1ea13b662c38ed8a3370e041c58344a3330ccc1d95181a3021eda8cbc7650f01448e89187b4a32b144c267918b0c39464e1a19191886a10cc8c7c41b08dd463628984cca3171d943ca51899d7e3d428c3c57f0765461620e842ea307141c26651818eba16d28bfcf5b0b6545f6204841101720fd28bdc6270bcd45de0228047053645dc066516984ce0532887c35b06ae3c6c8874fc786fa16ac7e350d7a2d21a321dac52b21ae14c21d6c3b50aa20eb2368c0b30da2100a8bcc25b054145de38386baa2eb0d7c19280cb1e2e0cda0b8c4e902e145ce2c084dea2e302ac01680e922df42dc06751698d7e1a7c06b816f021e07b404b516789aa0ea41a2515f815600b4060869ca2b3154c2b283b087e718bc15543ed87da0fca6afc5a10d011b4e01881371abe05c434f86d30d1a14540a7444b88961b4a8abc52f22ab016c2374eb380ae11ba6f9cdf31d65441602d9104a29b169c2b35149847201c28a3c24d035206ac31e51418352093289dc6a500e544de2eb842ea1d716a4184867ea0ff152c2ac83b09f8f161c8754f178e4e1af26b4cee51acb1c5c18e4d618b623ae26afc0310a1e141c7e34d3380b2103a68fc3650d3530a605d840e963b15b458dc5f10ca51b0e0c8803101ca3e52285c46f0c1a179a27ac42b0bcd0f5607080c1023e032c06e808280eb010402280751a7e0f5405d80b71ac630a45da8061193e359c1ce915700e50f5603a8d3f09ea357c1b5835f06ce35ac6b08d630356142c20783d507ae0f3c1d985531e26161c27b822b0491142e27a8d5f06ce10446b144f580ea34fc89b803709ea358c1b0836f1ac235ac0d58efc89eb00dc03a8d3f226e13d40d5805d007230a464f80c1228113d678b84f5072201d469f8037226e00f402e81a31a3e06746998137035235445da8d6b008a01040238c9f04ce4524067850b0d661ae434f86a702e201cc0f6805f00c230a41eb809a89eb01d469f8037226e00f402e81a31a3e06746998137035235441938345098e453203ac0751769112e34f817081bb1adc357407581ba347c01a91370896009400c80bf0d86069c02e8075185202e46b183671abe13648af81d102c501d605f802700ea35841af8d5f09b244ec1a240758842327c03a8d65226e2c6c58e8d69034e0094013835b09ea11bc29085e704ba0592361c44b017e007c0128027193e037468f803500ea359489b804500822c6c58e8d6b1e2e0dbc1b58d631abe032c3598fd120fe30a40308d6922761b0c774908d068a07442d183b7079e136c042856703da))) (q (q (ReplayFast.packedGroup 6 0xada9b2c58726c744a418d8149045a07aa9b0c36f0d354d7e0d981d689bb141419984dca6bb0dbc201535b850e3e029acc5d90c754d5e7d5909ca6ab0dd43af53538b3e1d7a9a8c28704d9468601d803d0a05287e2b281ea89c3138440449618b1a287a48fc961045e247a4a1c943045e261a276c58d0a1a17e42764f81a13a3e048d0534fa0d62c72270c58109c14d360888132a2271aac04140d7a226035a9a5cf2302654d2628685f90c394d1e2bf84e08ecf1d9c2da453782d614da9a2c5910b694cd625e9334a017009c014900aa5070fe494142b385ba06ec1595343a00e42bc959534185b643228ecc4230bcd0cfe014833f23b14cfe23c854705654ce62c89338a67b16ac1c38566a67716ac1f551958ae2052c2899195099e1724804533987f216ca8d1d1a3233d3d067a083b0a65f06c47d353099d764c223bac5930de61d743ba932f1ecd4cde2c6850d236d4cd6302878ca6671c3c998c6f30eba08042da932f82d64342996c1bb0466468c15b47598b42184427e47538c8a1d4c3ac878d1f62151415b532ba3463e9a994cd99023e30d2993c23923494c960e38179028d4c8e0b584fca6430fc41b9875e87270e4c2db531f8232313a52fc56f0ad6297a98ec37d07614c6e013810ca633032408653178af61d7a98ac11f18554c4e08f8c2e871f0ca41c74d939862047c6c94d59a56e356408f8c26a62305ac801530f99564c3608f8c06a6172efc08f8b889f1f16447c74793852205b43c952f180b2015c1544a1f8a1a16d24eed2f113ba0a1c50f52f185224bc2567c11118a92b2608a8e0295872b3c561850915912b2e2898acaa32b15ac8ca530983520aa2983c33307554c162c985b4a6071484371c60d09f9012602486e308054c06282814909bd0d4e01e835300554bfe78e822304564bf60d192e88ecf1d9c3bf52fb844608842d59056a5f316940bc8147235e13f2037c06f07614bde01c812ca5eb02ec12747938bf2163428684ed0f261872979c57103b546de7b391b725654bc614b89a2a5df14bc26f52ed8b0207947bf84dea5d70c5464d52e9816e093a8ecc4e523b205827c4c5ab1f114b9e17391d4a0eb404c20a848b20ea1eca972c5eb25ae42bc86452e39ece4b863bb877ea5bf06ec12b816d0e030a0c10086f30e014b7628285b4a5b7180c75f8ee51ea215047d352d9a0321e847728ebf0bde15cc84382b30b9215047a852d78a264aca93fc59324fd4b568f7842988520e2c24052d387024b462c383b2a56717f495942af8ca63eac15752cf8a26448e89191eca59b06b429851818b1e15ac8f68513230147fe0a5919f236b47fc8da52cb8ad64b0c34a919ea593163c11c83e0a58f08bc0d9902ca58b06ec80c8fab1f4d4b0e0a581b703ad4b0632987a11dca0b843018fa70a824252957c7a10a824aba8dcc4930cce19942a0853f0b8e1c4a7cec2331f39445e8dc85b49da3445c8f646ed836608c4768902d0dda1eb284ad0951ea11e1e58d8fab0f0d467e12a919ea5770a2c2fe861c8a17130428541098c9a042295ac561257549462b692b49f9f03c47e7446381c64942076c0ed08c548fe1af923ea447063491150cf8bee433a81cc03d207115262b785489e77180c79d46d781461b5a945c0ab25154a062b69280a4ff15b493f433781560cda8afd1eb146944be071915e8a7b14f489745378b2614da95fc257257d4af62d092bca3ab163c8ea508381d6420a279c1a109e5483e05b920e819703a40655135814644d20b8c18d02e145a60c89168a0cf17e48334273834a09ca462c1a711890a9e0d682a6a44b184c9125115830e44528c6c56b2319486609392188f33165c3cc5139814644e288fc0a9223d447605a911ca1ab126c86a4fdd81c23f723c2c19d0f09357e3088d5e9e5b04ec7964f1d806a3c728e0c5ab012a08aa79dc2f323823cea95fc1b705e60ada95ec61120ed4aee064806f02194ae611992b0a56f044408a8c64a02308cc8088b1ca51b097494652b5a12a4752959c2910c3946d62f691b4a5630b748d1922aa55f3b9415b52ad891e11da955c5330a7644b27dec1a91f794aa60d58530a54f1e2c37e8282a54b0f4c1ae5215816e026c90a8996a54702e4950c3db253f049c82b529d8b560fba94dc0330d354a6605b906ca52f156c2b283f4a52b002c354508384ce033a36bc39f2269011684185288083011402086d6a52718b4298529183563eca947c06f00da159a946c25b00554a2e1e0811922694a260148162a2b70f6c8ad43a18aee0ddc24183a0a157193485552878b520c2433d528583be1ec605b87b0a5070dd41d05281847242747aecf5d0b6d49fe11985b48453175c31c42218452156c11042038b26080a93ec7bb0ccd49ee3d98ed3219149e67db852aa30715ac8c152778846127c2405239894e19f25bbc0c116ed459607091648d8f0d5c91c835a819303243635275873a49c60309270a4e714a476bc57f1dad49c60518072a4df04dc0b7526d80660d9c7ca5201a4022ab2935c2190acd49a67ca86cf0265499e1ed80b90131484e03083d4a29f131c298474781c2484a279c4f30a5d118e231914f0e8d49962218460854f03d4153526381ea0aa2930c0f508dd454e06080e1086e454a92fc39d00e54976074811524a1454630984a924592dde070915116ed496e0cf82a0a4b3) (ReplayFast.packedGroup 6 0x1ccaa25c4af1eb1512611c8f8ea88f18047c8504589124112a22c5f70cc146fe30191bea887106c2338454a8830fac1f78095096950fe30586809e57061c795543d80c20202a1dc0b7049950e601b8039016e3ef2a12c13724454c062f686f70e9a44a498091b8a8170c5c72250dda1ba052ca0587a6a78f123482250b1839242c29dac69127694d5e20a84891f750da61b4836d07414b961a1843489bb1d74387400389ba000c3a551ada35a10d2833c0c10d392b469ab9006924324842f4825705b650e40628ab692b3105429a49519e9a477c27e4921a8762b4406289510bda24844ed4951a8762b448338959018a0a4430b92e5264e50944a852e5818a095c562895713b64d0c80385050e1a3d3437b93c6a0cf4b94833543b818a0b5455e52e585b64b92568c2cf05a625660628ad1264e2562a1cc56d210d50de2f490e10f2a50d6769868f1f4e14ec3294921a64e2482820c2f92081112e0c3844aa7e312fc9f8433f8afe0cfa99ec64b2679297e2b68a5ea1f715d487d4273827e09ca9c1cefd00ba00e41f6518b80b21042833c0c513b64e0c4ab50098aea43ec0a590088a1315d428490fb2316419aa19c0e90d3950c630b8688a7f7095c9fd9014a85f152c3d14f3d83763cf480a53818c224e0237dc4bb0df549de1fb83b08cfb19e4783867ca06b49dc76d9034a85b15f49ba542b8d2a0adaa14c0951dcd509e2c685b2a84b1a2482746fb82961bea89fc0c1227d508e76990ee9f1f15bc7c754198c2a5062a10c1c102f5507e1938344a1ef3b4c1c190f68e8b163c2d944dd81ce1d121d1c5b309ba0e8a87bd0f708f54d562bb9354a83b0324131541b868a10ca95dc5590765470e322859d03761d7a8dcc5ed25753cee2f591c28a8b1d342a2493f81aa24fa21cc3330865031606284391e76274c8dc80c51e764c9c55a51b9859e2532820d0411daa46e29d9cfb10f761c443488415091619a429f847aa5b7115430a8f289f6b15941124f3b8bfa17a47a744398bda506a062c2d3087206dc79d858f018a17b47c2c2d3139d112e09b844b02a110e606285ed2765031617982570bfa15143a6853d082603141458f84818b03142fe82f304ae14f42a2874d0dfe3ed416887ed08713ed62fe82f304ae14f42a2874d0dfe208421cc29125b6438495982830e2e0dc40c6843d01ce0c6c18e80b10e95031695f8fb11dca1eec38b8fb50bfa0bcc12b853d0a8a1d3414890e125660c741b8843901c6045406287449f0b3e1430f541b8bfa0bcc12b853d0a8a1d3437b828b257609b430f80c106e210f490f53f3a7e61c3aa0cc35508b550560db9414a82f166c24786689e9f095c1798f4ea82b163c79d54138c2a169427e5411a5564252084c47f021107660d9823103b146ce2d291b2a81f1434477540d8f0e2752928c58f24a14c8e2d086112645502e37b826aa8130c9c94e54078ada1962a02c40f20fd500e1a88330a803163c2cd8a72a7ff00dc1d943538c2a0d4a9fec1b71e754fee0b6870d0dfe0a0a84bc3750b66425c1e353f980b2022c8314fcd8a1a40547e687aea7ef08840d09062a7eb06ec9f35335a66a1e9a8dec513237a46329f9c645036e4c5e1ba9316a02706840c04ee39dc6404a9f8c4c10a522e12374c6e920591da63b4826ea7df0be48cf512d85ee16740dd912ca7db121c33253eb812a16ac7c48565044d1d8e7728762a7d33b4c8cf53e78b3e0dd43bb535386f24d4a9f2c67b0cfa169c25951bb9d7e3b948dd53e3891623929f0c3b114954f7e2898aa2a7bb0e0493b53db8ad61d7a9ecc16125dd483e0ce920ea7af0bd43c353d594b629dc1fc8ab4a79b4f344d9539d8c264a1c9ce53d381fa4e729e8c2e10e154f3e93b8559272d4f364e783f913714f2e30985e6a73b4e747839396a79340ac37253c7829209aa9e2c2970bee1e729dec57b27794f0e13a85e6a7833b4c9b382a4a77f1a2c33e53bd8b360dd489853bb85b628629dccee5233d4ede69f8111189d4ed63d590488eaf12f42cc816d0ead4ece16a891ca763025411053af893229fa9d6d37912e94b069c58949045e263229ec6410a793d3e95592c08f7315c47a7478b8c8a3b4c3c5447589161ee423a53ab9fa2021a8f9c59d1ea147c68f8849923e547c68f888e48ba30bb446945458e1a151229ec53d0ba21e347d885458f6a46ea29ec5450a794e7e9cf8a4527530bac4b753a5a74a4ea424d849314d14ea654f849114f14e9e096806701353f7e7ef8b5aa74b23dc474848f11c14e8e2478a28a74315e484a4e5f9b2e397c18c8e34a73f0b8416e8992848b06741224f8b8c9216a47c5539d8c26127c33e4f038c9216a4781539b89463d5a9ccc0fb09654e5e24f87a2a72b0afc2b3478ba6ce1e2a9c9c2df220d4e4616f82b6a71f184c256824aa71b31c40888d66a71708e4119890a81af030407080d6a7130c249c3c4af24590d4e1a99076a70b08bc958538385b647fa8cac29723294e062d084faa6ff08cc98253718c2616a49b8537d8afa13929bdc4af1abd4dde1199376a6f30a5c95c5371895a4dc29bbc5930b6d4dd601b803509c9481614b9204a6e716a49b8c3090d0143862fe90e0a6df356417286731aa2044462d536d87020ec2879c4bd21e51e260cb92688a6b18fc16d82570c1214d43c48652a6d73b949b35369a51a179a9b3c5450b9a)) (q (ReplayFast.packedGroup 6 0x2d240c5816b165e04dc133816f0dbe1a7c36a870329520a6ca6294c70d1a14645b554c78c2e12fc2608528a98b530458f54c384fe0a6aa60c0ab15c152fe81c8b62a97b062c13f816ea97700e401d822aa973175425f84c11fae18daa5ac0cf29670d9485b52df8c0e166417792dea95b2c8458a84e9164d52a6597921d1671478626084c523c11d8e87d8763233d058e25f84c502c5529e25f84c12479528e7f48abca93b2b5c58b81d3162511de1bc8476a93317842194fe99fd22a7aa49c4c5098647baa44c2cd14792d362d88b4ca85712fc26281e502c7068c0b146f9836e095418c8315285640b2135c2550be606dc0a5902d0df209aa002c005019552166968bc303a6353aa3dc2eb0466385aa22ce311ba2074c5fd5403811a04b29ffc22f0472203a752c4670c693a667528c8d077e3a629fdcc87078a3a4a9edceab1d3a0efc64953b3a6021ed29b4c613084621c24a5c38712954b8e2d3837d07e94a9e309841b10e1444e2cd9444a1ef168430891a0a1ab15b42f49489244d40ee2bc948497a32f445f1819f02f5305660a8f2918253eb60d98faca007180c173900290e300f422d486f90e221bc0154fab860e28fa775c107147d0dee1bd847a957701848894ab9873a0f0489a4ab382da13bc3b68ed320292abe2b2855327fd2a9e1be833d28052a6e170919e840b48ac34a92c683ff08142a081fe95170a1c9534a758b32529a520c59d0e11285630093b2931f0de49ab903b0799252e2d383f491e7122c20a93b321ee0adc3d985410cd113be30284ee840f2acc3458206871b192c2ae838d26d1223e1c384a30e65081e4478a9b293229047d588f325c6081c55c82d5209e252c5538575131e17cc8cf814b0e1e3fdc26983330edd263e1038ab905a62742103d3db131e3eac4798a15293229040dd92e3111e2a6c80a870f1f621bcc3dd8eeb15764fec53a807f0b3e081c0b68aaf2142127c5454eeb911e2a6c2ce90d5296a3baaa38c5d708fa19e29fdd45f0bae51c29edcfab11e6223c54d949929664e749ed4a8b81aa2a2a9edca8b01aa2852971d49929262902157c579055d3eae44780fd15350e2630393fa81230e2404883f488ef124423b4ec389764f6a447c88f15722acea4c8a4115660b54169894b13a208e4a5494a3234529660db857125c5224634a82b4911f224444794b31d8629647d585f10bde2744553857f06863b5c219815b277f10841bf83b29f573eac50a536b8c8a194c3d487a126d651f27d5cfab11e652cc7618a59293229044ac8a8b26e2106c4c792c521122a9a7d5d49914820b7ca598ec314b23eac4a582cf13a209542f89107210e1c342b986f7154e3b5c0a4949c9f57526452082df29663b0c52c81b70af21df47d5870f154e1bac76b814903ae2aca7c6cf8d05693b0e241857706ee52b4348949914823b0c479847708f251ec2e085cf05b2421a761cec3090615dca4c8a410b8617c44e882cf129606dca5482b71f621eb432b4ec3890615dca4c8a410c9e19643d08ee51d86173c20a8a8b095a184c9b893bf131e0b648774ec38aee526452084830cb21e847728ec315164dc44c7901514293b0ea4c8a4129523b0c50a54b789a61d043d390188a5b130425f852ca96b126453a8edb151552cea598ab2a25706dc17087098e1252d42e1912aa96b3d442de8708a9672aec50a94991482163c30182f31ea21ecc3478b1d13a23b4c95f82cf129552be17991d4a95b1c44a4c8a41295e52b44a554afa95e2ae43d58ab3163a0b3c4e854b18ada194aa57c2d50e22252ca4c8a41295b401c50a432b8a060cac1ab54ab8afa1a2aa54d49914820b6c50a54a785de40540b69001040152960d38162a9370b3434551898b7a4622a4cd49b0592252c16282cd13a22ae42f88ab329463e02a3dd4990c2651eaa51c287142952867b88246a93f0d04219549da2522852277c59709dd526e50a82e501f623ca085c65b021616d28e9c5ff23a54ab61bc92aca933121c248922d14e9525e16a868aa0230b8c8085495a4c610ba8ecc64b23b150462e785c70b824abe17092ab28224abc329549385e22852a48c03504f1523e256948d8d164282a45cc6902223572878c64521e14fd634583e69f571df47d59018a1e312441bc947d0e1e1d5487885cf08f53a5e25d8e969f1319149fa4f458de63d1279dce21099636d2122c0b704220912768c5f71da13ce679c8f889da33b4479d54898b1e17dc3d487a70f421d743a68ebf0b6a187418991eca90f17dca434e978aea3a5aa43d0190f423afc1708664a2430b9c3b54f4985c24482333cf490ccd52160d982a4a9073ddc51e51218cce19942a09120a90308b4113547f894e4dcaa3ec1bb26a551ee2468a8a8ea71d4c23d54798e0e0a6aa3bc48f1f0543d6320859b06ea1d7c38787b721ea0ada480c50712014b6617092d8a8eb163c33354738462080aa38d39b15350abe0db82aea8df141c3cc546d81761032a35c48d1ff9509e28394269e9f180c7a751c98ada13b48e4865892f716442c9897aa8d33d6c7a854678f5251963ae927e958f14342838ac6a8c7169c1f5546184663e3aa2fc38709461202a2ec60f0c75516e19e92d2a8b30f642b35319a51e4c62a2bd10922c95156033810ca8a7126c7c154518222324aa27c2970bda1872a26c60b0d063d5a252c387094a) (ReplayFast.packedGroup 6 0x157e1ac845a8a5b1ba487d4519837e093a288c03b007215942ac822a86970d2c249849b10cd0d2e3e2848f0f8d0a6e108824c82e308440ce943a82c7058c74183bf1cfd058e1e283c11cf904ae03b8333293101de0b8852d00ee05c40748b5d02c62c4c095829b0a0a00bc25f84c10696478459b869706ca2dd431882070a321444551412b853604ac5ae84c115e90d2e03b817101d204ac5ae816316260a6c01784c10696157c2338ee90baa066418c869706ca2d0a2eac17102c601dc59f8b55032e0d94897455f8f0a0a6a2a6c36522e10d2e0b18077162a2b7214dcb5d02c612fc260829b06962bbc594434b853601dc0b18b56853701dc0958b5d15f6058c589817101d23c641c885d50bc203d41a58ae505360d1c00286cb026604445c28af70c624a8c22d846e800b1a8c35a8004853705c45ae807716e247dc576417182c604ac5ae807709822c0c0b88ee908ce1534a53829a8a9b04ac5ae84c102e23ba423382070d822c320b8c12b1e322c2c56b807702c62d745818171161a0d2c14dc319160905c60b18b030aaa157c260829b160a47840b88b01017213a41128ae903ea262a14dc16316060c6403b417186ca058c0958b5d1606065c56a807701623c641c8803701ea05c457480391f82069457f81d301c63b3a0b8c12b16ba03d401b8f09160213a456a816316063c641c885550abe130403d927103ea0894352880d0dc201740b881a5026e2bfa0b1c12b16ba3c6401b855d0a9a0ec405d8b3502c62c3456c8b0b053606640c68b0524aa2c0256cc12b02c62b542a68f190aba0ec41c8807709823ca45b183b715d22b4e0889134853701dc0b1812b05362c140778ad5015600b42a68f190aba0ec459a8b0d01760e4468f86a5062a49c4583923315d10a6e03b812b16ba058c56a80ab005a153478c855d07622cd458680bb072200dca1c8fbd15d200f49388b0b0d4a038c68f416382562d742a68f190aba0ec459a80770bc613040b180ab014a2b945698b63053650e45718adb285609e456f84e915b2099c4e64163a8ae04ac5ae84c1165a058c5788ae315eb3ba4233878495e32cb40b180770256153478c855d07620e44938925d16ba04ac5978af123ee2bd2597c4c116c64a8c5b74b2d8256153478c855d07622cd41c8807715ca49c457b92a315db49745c0416386ca2ce42a6812b16ba3c642ae83b1017600dc0cc8193031a058c56f925515b5058e0958f19166a0e4403b927121d207440b18b2d05362bb2593c11108c52c8e1b08f9496430d947ca4b1f9dbe3ffa58cc0b7253d00160028072962f06b48934b1586322b7a589c0b101562b72575c4430e951ade13e8b7680ef2cbc09585e115d601dc35b842e95f704ac26184bf068a2b5e2ae854d076101de58a8ad700ee0a6c2608b63295a17842f1842f28722d6413c89cc80ef2c5458985e1293a01dc2174ad796462b5c0578afb164e0dbc58a8b1303262ce258acb270aba153458a83b11e312c5601c80370bc202e458a81a500ba03d42174b1589822d8c590836515ae00b425f84c516322c7c0e8816302ce3c7458b8265162a02b457d80eb019e1ad4a624b1f963206642608b6316420d9425f84c3068a0e4456b8afb285603ac58b80ad1d9d01de57d84bf09860d141c88ad7163e1ae435386d900f201dc0568007162e45a4a1c8b188d6f2cd45b28ad7162e02b425f84c3068a0e441a58afb163203ac03c86a50d6e033c13291f916b12d9625f84c503a25294a4e4b6387ae3ca25aec5e1085d2d4e13f8b76969b038489f4b418d4e49c2597cb2f02552ce60709066966b12fc2608fd6965f12fc261834515ae0e4403080a300e61a9435b8b1fa2ca2bea584cb85169a2dea577c62d0a512b860cc8f9491c744f4038412b82562c223c2c6c1040d1c0e54b8a5509062ac2360c4bf0982480a2edc0e302650a6e0ce82111ed904ae58f94c102562d4c075802f0982131418a831916ba2d04a158785165e2b8459c8267026e0a6c0f6824703a21aa4795412b825614b635a916486930e7403c416f816e06a4127412ba3c204ac0f68b3901c22db401786c102de1a5c0508ae1015a45045a0412b82562b820b7c4c1098605bc1a4834b16d60d945b1835906b60f4c1eb843716d22bbc08f8fdc869706b4319852c869317542f185db09820d2c5b3412b967203845b6802f0baa178c2ed84c1069204ac07a8b67163e02ac34b816f06970d8c8fd94be86931ab4050869702de02e49048aee82df12fc2608b3516c904ae59c80e116da0304360802f0aaa157c0b78b41247a2bbc0958b5d04460a047ff810f20d904ae91e8aef015a1a5c36085d50bc6176c260870301b210dca65903916d22d8c095836106960d245b283db11c51c0e3818b69022a2c7a91ec0ad0d5a50f408f870316d105be356816f15de028c904d4c7287905be0b7923316b905be59c80e116da1b7c360802f050205bc7ff813702422cbc5b4803524124a8ca548696966b0db459a8b670c6648f25b6c18d16da2daa381c703298e2bba381cb1f01621a5c9518b6524321c0aa65c4370982130c222835b16c5532605b9233842648caa63c111163d53160c6869696db12fc2608b6d0c5e14a2904c4bf034a1304904906916d54826904836501763bf45b154a9815e2d925a4c00700e11c0e1b08b62853750ac13f8b0901d6)))) (q (q (q (ReplayFast.packedGroup 6 0x21441838dbc8fa701443e48391081a0814007825901360e54009803500aa0fe40f787fd16622ccc61f807f0fa6205c6de92291b4209340fa8dac902f15bc0fb81fb1f1e4f9c3bf47fd8ffa09640288055049a08cc66847fd90460964028805504ce1ff412682331bf91ff63fe839504b2014c0288055049a0aac11985951c62228c31784cb1c5d1ff612c8051006e015412682331c3507be2b788230c7e17c40f7865283e300dc63d839f172507be1fc856f0b3e0dd402887c907221034102800f04b2026c00980550f521e8439b875d0b6e16cc28281f107922bcc1a393e7270207bc0be8c4683e30fe42b78259002601540f881f527ce05ec59d47c98f92081610288b5072a22e412c881710462c743d4875d24fe141401a80370ffa138c45347fd840a096440b839511722c743d08ee5245621643d486eb258e0b243fe47c984b220cc3e48233100921ce2b693d690671f24116825910e64ffc3fb883310460e544588259101e00d43c385690aee07ac557886290e7096440782e3107520ce16488508f931f2440cc39511291f26411888b163a1eb434987c906360a1c41947c99032182c16c938704b2201417487c89033015402982ab04b20144126839510321a2c703482d82f61d62413c0611fcd206e8cf814b1dca3b721cac2d307291fd612c93ff04661f5a3efc1bb14e90e5657282cd07291ba62c993328dcb17cc8734395858e182c341942d04b201548108395061649e21cac2c70d06182c02a8053054218e481080130022098ca16944b0a560b1c30586830c8e0964009801509821684850907708920d5a17ec259037606dc3eb42c7840a226a0b1c16318f631f41de8c78840b20b416a82c7055a2bc4102823305d609640288055049a20b4a16859d10e6197c01a8037061a36a470482fd0efe0e543fa93fd0dc90e562b584cb26fd0bf61638af10b3a3afc81587de858f2bc4102823305d609640288055049a20b42ce88730cbe00d401b8395058e0b4437487e3061a20bc6d48e0905fa132c7b44395905a0b543f7882d10e6206c1ca82cd0dd1206e40d882c872b08142b88af1036608cc12c805100aa0934416859d0c8200d401b90050296188479d8bc51b560dcc32d839507662172102c25900a20154126882d285a2bc42ce8641006a00dc44f820510a20b1c16588270fee06cc2ba900502964ffc79d8bc51b56188432d839506e60ecc4314205905a50b444f8af115fe209c10282d50fed2bfe4168af10b3a0b443fb93fd10752b6e2b582eb0b3a3e747ad8f76905b20b412c8051006a015457f824d15b636d257fc873116208cc578482d90e622c4578823315b621cc4588af104b2014401a803700aa09341758cdb160220b457f82670ff60c6c2ca871d11461d742b58f3b10ed2c0612c805100aa09345788873116251ec32f82c506192bfe56d887311622bc42ce864104b2014401b805503a206cc2b8814b0492228c7108bdd16962bdc574878110ca0e541524af7806a00dc9ba84e30ad24b7257ac39d1c352b6e32f868694830954896488784ce336a43ec035006e4d1a3efc2590fbe1f5a17bc2f7148121ce5728887006e222c90b8433083a2bd44398f5510f9221e42e8037110e121c8528af5242e2b92443c037075a0fdc445856d15ca485c56d87450a0a221a56dc88b0efe3afc439d44710e5221e01b80511116096402a83ad081e0df41d985870492152c01a8ed715b62bdc44185150a0e145c44384fb1dfe2f2c6d88cbd15f702b459c4af79116193c32f80511106141c265888709f63bfc01b86871d151f7e17e87de95e309644024a418376290256ac25315a92bbe17382391f7e4b9a574c035006e15fc2724ad787ee1d1243bc58f0b6920fe75f86f48cc3163c7b34595806a00dc85a42598cc220cc12c942d110509663308ae915ae22c4441883f0c062b9401b9217006a12fc2718ed709ca148443b88630a9e22a4173859527424ff457885f110a222044138259083a45ec2184ae995d22bbc4414ae9907e00d401b8ae90edd2bbe01b803509ca16043f74ad7806a00dc44f84e50b021fda3b7c58f1ece3d6c97346618cc220cc01b8ae5242e20fc3018433083a2bd43b787b315dd1dbe3b7901911291dbe1c1803715ca10cc20e887d107e485c57a841315ae21741bb847a8cc320fc419860315ca00dc90b87a11d7e222c2c786610ede2bd6439848b10f9206e166881a95e30ddc241907495df1994173883295d31414271888295af014401b8583075a20de41b83b2907f20fc44d4ad589763f4a41fcad50f9220fc029803726e211bc21a483f8c162b5c41f928727124dcc341889510fa121c01b921715d12bb62b485730ada4dd444f4ae980a2103c01b8ae9075a2172574c5770906195c3d0874f1ffa21ca41fcad50f9120ae2b68656903320644158287107d2b5656a8ae580a600dc8c8481985220a5c40c4ae3806e524456fc5e508652b7624f810c95b700dc56cc5d708652b560298051021e182c56a8f71060a43940e480370b52015421a862d0592093c97d82271de248649c04ad7806e1dba56ac0370ede043c008800f0219219e0c9885586d644ba421c58703d520de1be840e901b025494b91c08dd32134a1688548dcb20dca1688428dc315cc2bc87f48d83018405188e32879188625d87770dca40b22ead06b0c41) (ReplayFast.packedGroup 6 0x20d2180cc8f0222365a165c3ab069622743e5885f111a3b6c43f8039007a108c1f684870b1e0b2c2d5929d0a220b6418088890bfe19a43cb841b112e1e943448760860318548d042cb801e3b6c43f8019002e006c40382cb1112168c1a942cb860215bc2c783770c8212f43c887b70f2e470c3af8897109606cc16587f087570d2c01e803906fa0fbc2d1842307560ccc94e889d07da121c3e5888d100e222418087910f6e3fdc026804b009e106c7c387a51f92463410347cf8836119c21747c9807a183c84c44238a9615441f7434b869622721c1c0e122e90d2e1a5886d070612e421187a5040e20d406287af820e212a3d2c03d08ce183c22b473581e203bc30f43838f96126c39a87a5093600e40888c83214a217c1ce8b94869712dc44e834b0f9621fc43683790f4a044c7c187b50f661d341c1811110fe00f401d8039189211ec2e085c7082a21d4229902508ba081c86588348f4b00f401c8d8518660efc6bd4735807a00e474c41e983c607a4390c3e907c6159a376c3b10dcf02e420746199a22346c30c8ce8869f2f9c602861917fd0ce63588721010600241a74325864a0d7c19c46e5823204ca346c02d01461a32370c0ab01662fea32cc0590a5d0f1e2fd8591069a14342758735078d109e0078ebb2521024600785ab0c2a0d54281809102f2109c22d462186320c54705459f805e00b45cc45958b221d7439b83f9212d14b63a686ff0bfa0a2c8dc82830a0a4c8a270c3750b220f1a1f9c0670f490ebe3078ea4872f15c49af43958be606dc296900906261d8a17ec1b727210b1e8cf82971ad10966129828b0dc908161028d6d06263572102c3192815058e47b88d105e6234a0afc031221501561fc8a2880a7141428386350c1a28f2028c7111f621a443d684790a72195a01bc74f1dca3bb201ac00f00ba3ef40d58636802b003c05d92911f7a18da009c0a9077e021a008c03307360d9c839400f802a003c12c8035006e004c40087ff00a62024271815f00a200443eb8813101e401c290870f10161d742c68af680a7005412c801310021ffc40c800f0bde2b4416787d680a32064028801504b2004c400800f006a00dc272815f0ad2004417e8395244d014600a82590026200416d87fe8027206400780370026014411980111076057c962889e80a30b7440c81bb001e2bb41ca86530b8643bc772871700a60c6a009c013002a003c16787e28027005400982dd05c620ba009c05104b22064163801500260154102884d0bde05ec4288593239e14143ac8162840b01440d9822f103208141ca9019113d0e5600787a10f5a3b9434982b7063609441429490840b06cc40c8579001e08147c08653050a1e84a488ee504a20ada102c00f0b864cb4029c28515c5014602982dd00a1014e01a803709c6141457481b3045e20642bc80150c7e2144423859315ee473c3c085bf0d1e1b9c81d83970cad014640c805100a62b4441d4053806a00dc27185051032170c2f490ef040e1c3c290877110761ebc4544051806a00dc2718505045e20642c98af7239e1e042e19422802b0b14007401184b24ffc3fa87f6801f0e5412c801300aa081402983f30a0a003c458886510fa228c283882d1159003e029885d075e1fbc12c88050c7e0ebc1f9850510fa1b84411800f0dda220a007c1b307e6141443e825900a20154126800f0f92026c41180110026005401a886f113e167c9ff814b0c4230e41bc807f110203f43e743f380a6208c01a8af107e6218c1d787f7200a3b5c44f43f395e2014c4118395006a09a443283af0ff6401476b88a2875f09640288055049a1f2401a80370b0e07ac2b2840f075d09a6a338b1c83f7315c70a81fd1bbd07be0f78c9483e3152c33d41ef9cf607f46fa4163909e141c42640538f9221ac0f78259101e16444118395102a17c41fc805325021f5a029c25903de203c1fc8591072a20542bb837500a21f241c8840d040a208c009803500aa058c243805303f61ea439b875d078e16cc1a3850503e24e040be880b09d23682029c205104600d401b80551b8233cc1338e4904d213840298fb70b2a14aa029c05300aa0fca270c20504b200dc3e4801300aa3a1441682590026005401b805502fa0d644058deb09d239f2134c0370ce63a1a0b1c20502c609640f7880f07f216441ca88150aee208c009805503f61ea43ae85b30a0a20b20fdc577163507c612c8035006e141426584e082c709640f7880f07f216441ca88150aee208c2f880510f920e44206800f0136004c00a803700aa05f41ac880b02c607ec0f883c517ee37bc1cf826883e309640f7880f07f216441ca88150aee208c2f880510f920e44206800f013607c462382698cb213a48e341fb872a096440a85770be200d45f78dc7073e19643d4875d0b2a16cc265880883df07bc40b805104b201543e982490f920e44206800f0136208c134823103f6074c3fe8b9284d315ec0d9805104b201543e982490b3e0dd43e48391081a208c1ca8035168e33446d68b4504d20a9498b87810f5216dc32988b083df1f4c1ca87f703de1fea40bc3f911151ff612c8013006a2e945e48bd904ce07d45e847d38fa6222a0fdc395116215dc41185f10c7e167c02887c907221034102800f04b2026c01a80371662370461f8bc900fe0e7c3e790490f521e849aa8f8903f6)) (q (ReplayFast.packedGroup 6 0x36441b8894a9c3b1a8c8a446d3847e0c646f18caf05a61a1c345860b0c7632a40cb86d3085632841b58b99073e039457ec2391d9d1b4e18c8de3195e16c465282d30d0e1a2c3058afd02564f0c2f38c971732074c072823306261b4c64f8c990ce23bdc01d8e09082202e4603930d0d81382612e843302560ea494788509beb223c0864c11822630426f1c2d31bc6356c67380b11cca0c5c72186870ce649747304def9cba2f9492e839b21d23984030839d18ce4a8c72b4de3832a08e4119823f06260c646ec8d6b195a36548b286b90d4e1acc34f8bc100e201e4005805f00c20e74a5e8c351b0e34e4092821f0172025a6efc1110d5501b633c8129021a0c2c033806d0449376659c8cac9b7b0dfc8c34b23964627526d8d15308dd36ae7ee911122c936a632486470d0d36866d08da9032e06246f14da99b4237640c68e049b43062c0cc81951bbd35ee6f281891c0d34c60c681991a6135a669c818b1ab532f62b3847f263131f60678f17064931e60cc9360987f380c72a85b11cc130ce30a845697ff144c3b145d58bd20a5c2ea922697ef0ddc389421d843a429a1c4c9f707120a1c4dc4bdb81c6038464d438994e228a44bb838913ed10fe21f83bd14c90e6ea2b807086730f1419c439997b60e6c600839917d90e6e1cd839d1d112f6e7438bfb073e3aa25ebd3db07820ef46404bd1972e0efc5fa4bcb86ce00425e2c6450376164c97093768d2b06dc803869503ad22b60dd88ac970b0cf40154b818682138a5bdc5d90c6e149c02e4b758e9e3b948628ec496e342847db812906152dbe0db8708801f00e4007433981460ce25a4c62b09e9054e0d181e5049d00fe20b86b90d4e1b640aa8153007e2d225b6c13d02c115762ae855507dd2dae033806d044d2da61b880f10e952d9e0558b6706ca0dac1b78e0b1c1238341939241199649747094b67a25e332a19ac02f06692d9626c9289246d2d8e0598115073a176c36486cb0d7e1a8c8a591fc96bb0d5c846841f086103b622180c101d90d4e12a85f106a5007e010801e96b3050c0bf4b57924a035449e4b55941e03545424b47919a234c45f876311d92d0e9fc8410967f038c3554b3b8286140a2ffc6030bfe18045014b3786da119258ac0b700b9123658a88f7151e123454f4b35966a2e940598b98966b02bc0558ca4839f05140e7801f803e098a57fc5a315fd2cce76a9474966300ec0d0805c965f04941f84b2d827e059a594c25510352c8e4e2848b137d2c5658a93af11d12c5624993e2962726341fc8976961b0fe449c42f182c60be417847678ece13aa585c60f28852c1e51f805580aa288a582c09523d10bc650c82f114892c0e2a9854b29752c062ba906095ff1834290895095ef3f6c7ec4af58036073a013c0270052098a579ccef04ce390a578c5f11e9d0e3612a82b687170e2c1c64aed8c9e1a2a575c33300ed2ba68d3875495cb49eca574ae38c1651fa568c0570541186e76390af220d0e5612a8394887717ec7a3874d21e613ac21d861a85170a2c2fe861e915b164c3bb43938b1e06dc11c82e1205622b4898877f07252abe3d08656954f08e42b6858f10ee473c8c4877e9537182c7db852b0c6d29d60d381ad04f1263e233820692f706fca10494b805a02b47ca48f381ce0d8c93248b98ade1d741c9875e8a9312f41a68548916b12fc2f348b18782021a355c0a30d561fea2e7c5cf056122b60db858f04724f2497948a985ba4daa453c1bb0b2608cc2b693310e1e1ea487785c32961228e76f92588df317cc0a586f904d6403418b93b90de90ace2b686570f423b94159489f9dd20fba44dc231260907662b881d8912b00b4018823903a9222e0d282a08cab0b847a887b31da61a3c32a85c31d791fce214838c8fc30b7499647db8c164a1a3b4cfb52539134e018802f0fb61fcc3f085f304aa1da4269426f836e09540168031005e2a6c170870f0e1a1bac37b81dd04de16f495544d3806200cc2f984d283b300b401881d8910709fc06b400f801e3f02440c00f29250e36007838c90fb003c77e486f801e4e0a084c00f021121ae00792d490cb003c9464863801e3ef242ec00f23dd2166007929090a3003c7cf432f801e0cba427c00f1ef50dfe007837e909b003c7b54847801e3c22015c00f00550176007805c9077039c5754833906620ec715839b1c3920ee1cf8af490672f6c5ec839917ad20be32493ca8c7b06047b281a10c7920b633394b082fb16a42d0817c9047003c7d94819823a3fba002c0ab0009176e05585da902f12244c748158c0223ca409c0311e55203e321947c901717c486e48098aea4b0a048c4ab012113861fc84e0900b1934858432b8ab20caa400c5e923910e2617783888f9717ac3e5441781c2033a0c3c18724dd0dee20b837a884b109455347ff8946252a3fec58f12f51fee051943c8fef127c9b447f5838e4be23f7c5eb23791f8e32193528faf17b48ca41d78ae2075a3e9c5f722451f2e2fb92ce8f4b17ac96b47978aba4ad23c8c033247d1b162b7928280230e6c94d86a500e60024008466981662c8a19cc11f01c2030422283390d89046608c8d6d1b36048c61b4119823239e408b8c928233046c08c8c768a771a3c7698255163614ec15b43ab8b020d0c76b81590866003c1a193be86a7180495742cb85961f2c43a834b81aa) (ReplayFast.packedGroup 6 0x65c58880e91076033c35c8e8d2442371a046c03d211a017405e8067011a0432588cba51a06038c01683711f892c3e05888e31dbe08e45ab4af58b6234246c18ea2929702c476f8d1a91c71cfc6838cad1a1e32fc071836d0062063c7e2483b805e065c05880e929691d2e09394548e7f02c405a8d86880f074c03c40418da609dc169822d04ca010477c8407195e33f40cb8d2d1786521407080ad007e147e28a8334880f1b4c169874b008203d477c827704ca02c428f802f01d2033c35c84070172003c1ed83d70e7e0614590925d1d39209e20a8bf6880f147c13280e9019e1ae401780b10da60b4c3a580411df20edc1388277059e04ac413819717e63e541b585151076101c978862b11c6138c5f68ea51b89238e27a941f0a9e137a41dc4111f423bf2413c0e9019e1acc7e880b11dee2ff239fc26501d2033c35c86a708220e446028dd703a643a228fc6d305a61d2c02080f51df20edc1388277058a147c007829d08de04ac20d882f224a3c2228fc0b1198230845d5811100c2074c47140418e961b4c13b826515ea028405c84070a3e1cfc67e80e1019e1ae44a584350082131ca0f473f8b3e325c6538b99195a301c0c981d306e2039c413451f8a3e09943a58af5080e02e405091850da609dc162842f086a107c2108345098e20ea28fc6d304ee1d2c1db8af501722c3c0cb80e3080e028413882cf05a609942179137086a177420f841b068a131c28f8bab1a223304016837103a6446a28fc4df0aa2152c26383b7161e065c07186870d16185c686917d2072139c58883710a3e1cfc7e14b1196223062686c4df045a19cc67bd1e927152ff6119808719292bd6369874b230a09dc16282cf05a60994208837d085e04ac89b84350bba0ea457a8cf717fa038406786b919fa36446968bc3015a488267ecbc1015a2e2a5fec41106fa177457a8fa1072209945fe4cf7884210441be8391076e32bc67b806725460f5c086942927152bd6343868b0b4e0a7414f856726324a3c02e938915e933de5d58ad318412fd605380ad171101065c5819716720dc45de80411a4d2c4607180b1022204cc11993ab0d912c3e0588ba9197e307c76281d30222238e47192588d631ac40428c19244230223a5c6d304e209dc16782d3045a102469983910e9603d4007840f01423be45878b11290a2f0c7768c3696232c445fa832c81b7030406d4b1184ca03a406786b50d961ae477c80a117e62c425fac7cf25e12fce017819716423e546e68bf50a2a0102588cef70bb63012587cef916222c3c6574b1182560cb420d87cf08a21a2c58885e6961f02840958b0f032e4bc4318862b1a022c4427a80e30f2233da587c0f5161e33fc65f8bf301c611240c7879108de2d2467a4bf3975233fc65f8c1f1a2e074c1e289388e9710247d083910da609dc1678265085e10d420d83a70752423420786ed01422fcc36980a104ee1d2c64b8ca7173232b40c981d306e2039c767474b8da60b3c8c2842f083610d484682771e0a028420d822d0e9612cc258812927024e2c2d493f8971734ac5e0818f03a64a5459c494b81c200bc0cb8b211de235e241dc0e91dbe033c11c823d021e1ae408686a70db2017c0aa807102222e2a3a5c0e319f6065c3a58ba71a1a30644a58f188e973c5c016883b0e96110467e4f198d9e1b9278bcb9b174600c441d4f09862e33c26c7c36516712ff605880e917fa033c11c86b9180a1a9c874432da11a0d5c196843297e72fcc5fec1970472251428a8b3897e72fcc6958d7d1b1e063c7844bf381d2033c11c823d0d721a9c8748bfd17e63c261b18b389e0b32b46878ba919fe32fc05880e3005a0d8c221818f0e953bf611c89449df318c43454ef782223252778c37116713bb6030839a9dbf03a49a580ce9dbb50fc3454cfb86e20d9467d4ec5983e01845d44ebd9b62346a3ecc23904661f62752c1d31289378e353916d0219251e1cd806118c11b4e6f185b10da6251c6708e59045a09946aa903f01d2033c35a86cb05a61a1c099925d022638f43398c3e9d1322142838888928f1b4c13289471aba33a405880e9019e1ae4353823917ce43a4038839100c2104405c8c689b0703a406786b5005e02c40cb83710d2d251e36982cf05a61a1c744868b0c92378c74c8ea504722c940cb826527161fc44a689410b52251c6ab8d83090617947048932928f00bc343868b01d2033c35c86b51f2a1b2c28785150266251c4a290911f4224948ae936e9d4b08e464e831719ba19cc672811527160c2445f4d8382561a1c324868b0c16360a74cc12b0c92182c064841d0f1e0414a2f8409081e012c4284d8389ea308e73f8d52964b02c40568bb28da71b4c0758265019e1ae436c86a70632378c2d8812b18463be46c18b251d122eec16980ad0d161a1c305823900e201e4782839f1a4a35c421593c29d1344dc31d8e5d85a61a2a611c6d30632378c169823f04ca03ac06786b91cba308c215826501d6033c35c86a7032e08e4741807100f201841c8894b08220dac05c8c2a9d072edc73fc36b1671308e0758265019e1ae43538c23178608e4038807900c20e447418c36984704ac0758265019e1ae436c86a7032e1a2c343860b0c924f0c11c8e7f00e201e40308f050722308c741c0b9082139fe5d68b391cfb14540aa4e5d832e44dc31d868b1786))) (q (q (ReplayFast.packedGroup 6 0x13dc0e58089061e0884115885d084e16ac24684b51d563ad49ed8c0302320e7446b45bb8072012c12784f289ef03e443244f1885e179413c843509b2529409e802114ea14ac78e841f246e10842ee9137045218e48c282d3058a1f3c09586870b42140c8468f1b221e0ea4086937b095e2cba114c2cf0bc6106c114824709e2010413282771cba49842dd81ad229e353c66d8db51c6603a406786b90d7a1b64391921d1bc213dc4798e288b7706b429745b98b7614cc2dc45e389e206b4a4a44f1845204ac020826505a6091c2f185dd0bca107c2108a7504f22314298852f098e135c0ad86230d0a381c66d8e2101d6033c35c8725064a38a401e84f10bfd188e87b85a10bff4a3c01545e38452091c311805b085e11bc169868b00b2013c21988c504f20b1402082650bfe0f9c2f185290682219407c809d09e5178e21988c504f2096c21792bd089a178a2ffc68b0bfd1b4e5ea8e13199634fc70680af24b9178e21988c504f2096c1628523257a357ca0f85e30615188e11482d3058a0104297868b048e2dc42ffc30d0bc3381c6a783151c2d13ce62c8d4f19b602940888ede8453178411485e514ea14c429784f324c609e2279c4d702b61b4a114c5e1045210cc462827916220b142ff805b034206ac279862301f23c1a311c5d90bbe0b4c219812b132e2c4c31145ff918a09e42ef8b11025614c429784d50b4a4a3a2f0c42f086a17944628a750a6214bc26a8b648a3f08e41198908811b2d5c45f406d97860e6c6574041859e4e2c162806d008221bc31984350bfe2dac20d8421083e17842ee91850c520a7c0d6851f045a4a1c2d4905515ea12cc04693190e96108a57ad167263117fe167938b0a3e0b4c036886f008218cc5b58435053e106c2f085dd230a18a430b81ad045a0b1413b8bed1dd214ac97284d50bfe24ec2d58b0f28822bd458b45ff8a0a08b41fb84110812028405c83b70b564c649fb82d902521d142ff8239129917fe2b685ff1fd11d1668a8c8f1802484c75a45ff8b1e1d142ff946897db107c2f28bf7264a2d9402e884d22ce022405e493b89622bdc49d4359864e507c290835896d701b443780410c6610ba49dce9d1a323ac4755836101d921be4378435008201b496684d5059e06b429788c512764e2c5b2c5e5264a1b4a49dc42f10df0104036822981ea4672036c2cf271608a449d846d00da1794167804114ea09e4215841d084217842ee82c5045a21bc08680670042005c92480bd294a36f426b84090b564a3a437c51f045224ec03685e508da0b3c0208a7504f210ac11680f910de012c045884d027a056c09d82250b4a458a437c22d1662017401c801b0442529409484d7106e0eb44378bec906f20dc208493b80da179413c804114ea14c40ad84d70a5e0b3c2f085dd058a147c36987d9109a4a3c2d08bf28da717842eb85dd0b4a2fdc369450b84f2142c5b283b18a9e15841d848c1a03217bc7f8406d859e01b49c545e381f224ea0bfc239118101b6036851f16d616a40208229204e11b41698fdf0a16178c313817f059e08b42198b130c4608a402086270a3e16a47ef82cf058a4c649cd8e9917d9343e6528111182d2fb611c8b8b161a24ca589c25d1626005c0e580671c12089405e8b3096d7147c0bf82c516d52c3e04780bc80db05fc020851f045a01b45874b6b861e0812036c25d0bc617642ef82cf058a0b4c2198b1109e60c3c783806d0c464a3a036d0890a620684082806c89e7019c5b584f304412c3e0208279118a10ca285c62714ea142c45a852a82ff0b3c0208229058a147c169822d025610cc07e80f901ee2c4423690270c4e4a1c7ef917b1626188c0bf941f24862c3c02c81a108222fb49d8912525392c3e7ef852b0b4a140c2b38f0f040905fe12d9027045a1484293834102fe219401c804b04421044094886f161d2c4e8448b1310a12c464628b1104f1343693583b49627013c5fb852a96232c442948b130a5d2c462d28b10927709748448d0d10a124de49b83f9127534360278530928f33844a38be2998333a45f38eed18d12ff664e8111181d2fde2d291a097e70c341024bed95ee12c481442298a3e2fb4114842e97db010421785e504f2231421a4b8b9cb20c646c44b13809e0d044324b118bb246844328327068242042814b0f95ee40a228fc0410a3e18bc72e46d3a51e213228fc2d300821b4c28f4af58aca40c2311c4d50b11147e167938b161e09d457a864900823974311851f0842107c2f082cf05a6141411685a9162608e43f88b1109ae056c4cb802a96273c742908ef296232514765894c961f09e42f2842e932f072c4cb822495eb0b4c3434aeb962625d24a5c0a7185920ee29790f700b91b4e316868a8a3f10c457585e688c30d8474a4335885e10d4687841b01ce0db4230840308860edc8468cfe8083010441d8efb01621b4c1168265066a16c40cb8d0917f603a406786b90db209dc6e894450a3e055219acefb04ca09dc0588c051a3603a411c823d066a4a546eb483b90761b4c1698ef891c70dc4897483ba30a0104132842f08420b1441d8efb15ea02c46028d1b1296105c08786b90472378a41dc6d304ee0b1416782d3085e106c2108435230a010411682650d16185c14e829f011a20ec78f88e30b6235dc65280ed1b01238e39f8b8b11c520ee0588b0f0b62) (ReplayFast.packedGroup 6 0x32bc5d580e31bbd13660178c27185a30d4075841703320dbc85b44d781ba105c3598fd10ff622c45df40dd97761fec06e8416887f3b7c6ac8111087e04545ca8c9103320dbc8b8443fa4ba320a213cc07195232ac1a7c11f15710cd6088811518390a7e6078c79182d02060408b87182e497c60d429d861204b2114c4450e51086688f911d18a103b628693de810b02248c2842f226e179421082190c7618d414e82d3058a09dc34380850072019c3a5810d109a04949b9943f1abe06042ad8146810b09940208089085e108410c8617226e18ec14e829f058a09dc8c2808501da351c6128bb119363534785837101462ce2076c0ed035a043c0869249014208a2076ccd919a62e7c65880e306e200b405584d6810b022410c91370c7618d414e82c504ee0b4c343824725ea093c050842f0836108489b8617086a46141328335084e16a40f686350c2e099476f810f021a1e5c02f808507e24234088811518fe32240768c90810b19cc25983b701090cd630b83351e3e167c64b8cad194e039c26b43358b5207b4217841b084244dc31a8617086a0ccc8c284d9021a1e5c02f8335287e0fc4107908d0a020d3c6878111182a306421f8c1c866b10bc20d91850ce612cc1db833489b310bc20d9137086a043c9c4908d069d03b61b880ec845303a41148111019e011c62b8c3902be1ae226bc1931f89021626b8f1f01c2033c35986bd1fa21c8c0428465185d135e0748edf019e1acc35c86bd1fa21c8c04284d7022630f49108c6e89af321459b8e70866b0cd45cc8ca5193e301c654839d091b047489a4335866a111e0888c10866b038c09986cf0d620cd2213cf1f01c2033c35c86bd0d4e1c8c2328d8b185e2ef493a8d80869f038c09986cb0d9a1a8c3a4833519f611946818d0b174e49d460c43358d9e1cac36687491a0e2ea4689839d0669086621785e501120104132821905a606a43458d4f19b638e407480cf040e1ae44aa85130db209dc0cf84271b6908a60d6811118ae314c4718b8c8353068c0d48278843302240208e5d043208a410382a912a908a672e808904320b14217841b0bba44dc21a91850256091c97a824f016e012c05082290b524a1c33c867b263212cc107923b084508a6103841b230a08a425a848d1d7234646018d9b0a3a146c8974229883e1794132810f01f221340e38229028e09dc0ad834f0c320d1420b8edf07221ae45a08c36845304ec1548278843339742178421230a010413282c51d76353c66d8bdd015613cc76f806722c106b607480cf1e4606b2104cc25023e352a0e5c115159d06b609980f1815602945c640d799924bac6654089859e0222047ccdb17ba0e6c0308c58811308a4044829f0c6610d431786170082099406b82470452022413280410c2e18bc14f8633086a1f3c21780d706661774209918505a618a4142850502560b140479055250e16a4243867b26320b642b484d50432290c54e831b16ea1c5a06bce331a9e336c078841709e61af401c8723162e2cdc05c8e30811f099411480890c5e06b431991850f9e0b1412780b70142023c18781ca811f08a40448633085e17942ee81ad049e012c97a862f230a1f3c162827705a618a414286170a0a03e44269325038e3f5c81c814725ca24ec1079403090e023c4a68abd15de285a047c08f01ae05ce17093ba81af39d43858fe8811f2914495876f13c9022611484f10c5a185c0208265011206140d081ab1c0e353c66d8de101de033c35d827f28f10226044822909e218b402082650a56139c06b84330bca09e4a528f1d026a023c1238e071a9e336c6f080ef019e062c359869f04fe05ca047c22909e211b404480d70866179413c94a500360174050813d00423c7420e84210a56189c31682d3058a1f3c28285a50a064bfc19682d9076e023c11292f5075a0e64086928702521d141048a6313e62534a0a8a26841310cc20e85e51d963fa4553894481af13c4044852b09ce08a4236862d0f9e04ac02082650856135c12d827501ae05ec1238de11c0e353c66d8db50316450c07780cf0d6a1b7a06bc2290f9e010409584f108da10ac26b825d04b609442ef80890a56189c316845d05a60b1428282650b4a2fdc02e80d7041219f47db844716261624921941f1a19111e16c848717ee1694199820b041e140c65e8347064e15a442e82191552290c158870f0e1a3fdc3ae8743099a16d42e085bd0a8214fc2238713150508664608b5511d9082618785e101424bd405b81cb233621ac42e94090971072e25a848d1b36046476f8d1881af14ac2d2810f03960cf419383290b120ed42b382090432381c66d8e1704fa035a26bc62d22f62d4497a850a811308a427886270c5a1f3c02085210a4e022412384c7025609945a88e0719b603ac06786b90db21c9426b84331c42179419290391c51135e5a884c704ca136427a8db516b2109e90e8de0811308a42938521098e13c4313862d058a1f3c095804104ca022421985dd0bca107c210841d207209e426b815b084e4a1c2d49318884f072c24684b51cc6346474e8e8b01d631f20e5c10f039603e401541cb8076012c1278e0719b6220c6f040898452149c278846d0c5a0b143e7812b008209941a084d50686136413c85df011216a494785bb10c9022626c82790a42149c5ac825b1dd209942dd886516f6)) (q (ReplayFast.packedGroup 6 0x6641b58010810b32947868c9d173232b465080e5010906be1ef938080030b3c00041ada35a10ba078c6870d16182c9c3408981123ab41b28e9281130dbc1b08e9e810b0664008404198b244d45ee4013865a4e02003c40107fa292a000c089010a001c169800100ce004c02080f083530f5c1964041a5460614044804104ca34cc1ee83d7035238a45ee8d4f19b6153471c41a985a6397434386250c9250fc09285fe82af055c05580b317b1055e5d880af1a8903c6044800705a600040338013010a010422382d30026013c09586871df236a41d785e504ba096c13a885110ca10cc0d78b8106520c9c2c49381030616a410d4013809e04ac12381a30352177c2f2825d10a221942198b81065216240ef4001800e0214020800101e2004c02c84111a660e4462c8bdd1a9e0edc5694013800e000412381a90bbe016402784111a6616ac00940f185a6016402780890256010413284111cba1a1c77c8d3307221f3c3128649076e169c00981a904f2179c0cd81570eb221341f9867301e218a42ee40f1984a2ec42468d3e81bb03c461280a31761004e2f28e088003001c04280890082000400940d78c421864372401380b60164027826509e606a42ec803509e2099433e86e1069d00061698007030a0214044804104ca39743438ef90f9e000410c80d70dbe18a433981ac800304ac16986870c92021472e862501921f3c77c82c5000e0224123819d035207b42f28433247610fc3398013166a0002009c08904ca14fc08780130c423b7a009c0130c320372009c01309b114fe1628007030a022402082650a7d037606e8c2c8a7f00bc29f80e90116033c35c81110da219a40898c6a8a7f14fc385869f8d3e30b2385c61909b2047403a8b388c3302bc0548b88887f07b41628089008209949b98427087e188430c46e59776028c6164621815602cc0528b928c3314fc98580a3015e30b229fc8d3117e3fec46844d79bfa0c5470643af85a6013c72e8ef91b52189413c85e702ae2132045cedf01660294623888318c1001e04280890082001c04583af25d2111e66d82651c62353c0598619082d0ebe97a92a31a9e336c5ee8e3701564972045c03905a602240208e5d1df21a1c3e7846d001e017405080b701ae022c6a28d4d1e42135a045c265008202243e7846d001e00e402e80a1016e035c017812b0c9218940648067058a03a406786b901163b7c0878df520bd022e05b80a10256192406487cf00ce0b14044804101162c3c08685ff065a1e3c339938116b236841d786690c4237ea1d7ce2f1642388a06bccd9193633242f186730d61001e16280890082099400380d70dca13cc1328247049e02841d7867d075e099476f826501d2033c35c802f1dee13dc1b78f950332522c13b853e875f32bc1d7812b0e16043c22382150416083c18787590c92182c82a8cbd0c6e09c43c79039084612ca385c1ed18422cfc5d546e584ca13cc12780a109e20d3c33ecd891786365c61b8417221249d21a7c02f04ca03a406786b91dbe13dc77b836f1f2a0664984948a81af001c97a804101ae353c020826501d2033c35986b91fa21a9c62c8bdd014a018493881110722020c1db840881af010466d400785a60214044804104ca397477c86870cfa001c06b85bb035a0d3a06bc46d017a017401d8da10432099433980d70c521b7e6a28d4d09af0dbc59c40078cfa022416980851df239743438625058a0994123824f03da16a40508007053a50fc1078427087f10fc26c84d72616364c6ac80eb019e1ae43539275023e3612213c6df1732109c65246df866a1b7c6078c0b04fe234236fc0e30d5623445d0827f1739001e0f6812b0c9203243e782650ce60004017800709b2004c0708417023a1ae46a88d6b00ea2b8234fc11d1ac5004e06e84170d663f4404387fb00260edc1968bb8800f099407480cf0d661ae434f86a71dbe044400386df022631b2003c10f0256192406487cf00be001c086878f1f720cb49c0811316b2316ca5e8c448dbf044c638925f17211b46630831518d90006000859f1732329464e8c07195a32a414fd27506de03940cc8fe4800307b43e780e3088e00045718fb911a2234c19688e105b633aa040cce1062a33b2000c1330d921b2c3668fd10d46020402f80011d8a0434257832d053e04cc3648fd10d56021c5d283bf174519f604482d3010a3be472e87cf08da04ac34386490c4a032430b82c50082099497a8e990bba19f433986d1014206b46128bb11a9601841ea83b7078a0cb46a141ad839606b2368c41110fa4b8c207467d8cfa02843148f211a7a34fc0608b3904fa45da358c199062a2d9c5ea46859c0a0c5470a467da492103c9c3810c8c5306b40888c4d062a313a2eec7cf0d0e33645cf8c9b181a332401680ab00c2038c0cc81110c5219cc66b86e50d921b347e88d1f0bba020a314c3151995186635c80e91c6238e45ee836f225e057c0cc8db504ee381a2ffc06700720b1409580c9021a10743f984808bc7336466a8cd1173e326c66b836f16c60e745ed8115088a1b442eecccf076e0cb21a7cc251a922ec46a2834f1a9516ee66a8cd1173e326c6068cd7073a4a2a29fc0e91dbe033c77b86b90d4e13dc1b7815f179e310c93a8dd48a3b06641b2869c8a170384060819906de1a7227bc111190d13c612381ed1842) (ReplayFast.packedGroup 6 0x13c409280dc8a3b028405c839b00c23092274c3f7015e1b7a262cb2d02ce13142f34463830a47946d043af86ce0dbc70f4383832206646d9429f993616c465641e18166030492e8747187e044c3398df6826b33242d88ce6819f34f42d88d5a810b0c6466840479a8a3c846528d871a4a099c84186b9047e08e436c8e7d0d85009e341846d0002021402380cf004e18b4312846d0d06033c318864903c20a7c219812b0192179420f8134853f338472b8e491b72219c5f141e188da033c2338649066601dc27a82bd05ae45cc0f081e7064a0a7c7268ce11cae36e45f18365032644ba19bc01f0219055619b8696810300c4265836b0e4d009e02380ef010a1a0c23686250c62119c3168649000204ac06480270866138c65b85e5083e107409a808119722f246e08dcf018202ac1b581990d3904d67d480bb106e02a42a98587028e4bd416b804f020600aa040c08103a206440778135033a0d3c1948155174a3414679839f1d9e0dac683415584ce0eba09ac6c7026a3a9c6838bf91d0a3a44060839f070504d609a8b35198e33e413f9424826b064413390830d721b640aa9115099637aa040c3ad0c920004123858905ae0afc07d82bb21ca12cc39080d70102099c76f81110da1009e312812b0c92032402380ef010a1a0c23684670c5a000427a8251057a0b5c8b981e103ce0a7c1928027026a32e45e48dcf1b8e0304055851c826b4e0400082d703ce07441c8907f2166427c037810d08c6012c050813488c70df41c8938103a21924231824d242a013c06b813586fe04d40c884e91a0e2fe413386a9167113a60c884e905123b3c1b28cf889d32e946c78bee88c70904184851100b9009e0138344864f1a347e89138808f0004042868308da011c067c1a3069e142a023c3270c5a033c02343278c622ecc6aa8c9d1f5202ec20791650722169c35c86a724e2309ca6492a3287d011e095868308da1894233862d0c2e0c9c21984e3083e011c01d819d0152208c0508ca507bf3c3459c40478eb21b1c023432788ce192427a8251057a0b5c0e8917303c2079c14f8ca51b0e34945dd832527020a22192d41f064e443a14fc0bb0c923ea420783a722990a261339165007e1ae42b584c90a0e1b644ec8a3d037a3e32023c0e5008e0a2464b8d251a4603047d4839122e90a261448cad1932328c265827f09d2286a144c0e504ce459435c86bb0e4a1c1ca618d391a6e132c1924047994235d46908d351ade099c13f84e9133d010e0238043016606440cc8dd31b862f3462083370bfd061e08a811302222e443398b94819f06440cc8d2a815300ec0ce805c810b1a0c23686250c62119c3168617000202a41a781850346067406780850166038c14494c9053e061c5d08cdd005a044c934418781c653241ef80b30d861b3c01886990dba53240998287062a043c662929903da061a14fc0e3053e330c66e828113390a7e059829f07bf0c5465a429f8d861c1418a94c319890a261b3836f06c233d491d8cfe810b0fdc64e8cad192e3264072803104fe04dc59a8085244648ec65140cf869e06740d181850002038414480b3019e532414f836706de0d841ef8dc32476372a1efcaf30226118a14fc0b31671033e059802f016e033c30286b885130a2414f83df09b344345d6429f81c2033c35d8707053e0f7e0578b38853f2ecca618bae85130fdc786836f06c248ec6be40a982561a0c31286310c5a192400082890152142c14f80e309b218a41ef80310cfa306c5c3839d00223b3c60981d109ea0af416b467d8d361b349a646298c52339c0c98cb28c5306440cc8cbe89b30ffc1b783fb183e2b4c5d443df997630245cd802d1fca49d214fc0a91952167c6038b99193a0a7c65640a9815202cc603428987ee1a0c318862d000203841ef80d709b2142c144836f07f619f41338be50c52319a33ecbcd188218a60888aba85132ce414491650d7218a4633815f187518a635a85ff8d964d32144c19103320a242ff8c408a17068c0f28161048e0b5c8ef81c70b520aec11544d987ee035c8b286b90d4e13642858d57176649d461344d99b2a30d493a8bc087bf18c407083f70d0618b400080d707be033c35c802f13a63b7c2b684d91f2a49b41ff836f118226cc7d089ca89b313640888621062a066463a46218226316a26cc67305764adc16b8191033207940888c4087bf0fdc06b80e1019e1ae435384d90c422ce41ef80010c5219f41c88fa124e2272c28b8bc08cfb274c4d993cd01e2223c46689c5023a120c6b3462982d608b416c82bb041e0c7c4d5895f0e3a164c7a2462187fe0dbc9388bc08c0b08b441289d3137e01742b68185033a3e54334875906de27342c686050ecd18666a7811118b117fe0888b768bbf1a1c345860b0812169c208805901e212bc914923b22f9177630584a928851536924810c8a7f206463b81111ad913ce57386c115f113c62d3938726311236017916e888f326c6978d4d031a1b7a21fc1a700b910060338125021903b6076820687bf34c46b4425d99a238bc70d825d1bf901b661b8bc300c201b21d7c0ef019e1ae435383af00e201846428c7b033221521d7cbf904ba2faa1a7c03916290ca605080d70072017210dccd119b22e7c664821b199909d60ab8d451a823c3469e8c9b1e422ec4075801084bb066473f421b81de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2401994ab09c900ce33686711dae12fc0048649068213d416080c70d160b547a6857d251e00cc02d804d08d23aec85f852f0056140c0a2908d111e085c0868225021e00fe9c585bb01160c4a019c671097e1924004868b0afa4a3c7a682d50cda13d406382c104a20d0421582d91dae1174000846f10e248bc01581450ace0fc42738523283221f41c780fd20b207b4019817f007e081c9028ac9047224ac492891d0bfa186a01fc409098e111411c8447177635546928ca504ce00fa223c055161a24dc158891912464c0438644459a7a326c68e84471a5d05fe05b8d59010b48141034033889600cc2048db102fe0214670417f81061112019c409062600cc0bf444b881202dc6d88426888f099c225444580aa081c46891a5117d0fc6324856708de4a3c7948f7f206a40dc10b8225021a043c22e83d507bf36c42dd43d5847208cc482890d1222241c2fc861a878b0f1447d850d11f10f4e28a851b0a1e2afa1c1c8d9070623a21e2c51312010096012810c8707120c47a436b91b2233446988c711ea15bc3c3435f87fe236219dc4c320150c9e75d846e864702c43a34229845237e2189cd3d1a5e2d4c64d42c781ca3c841ef429f8a5e14a40d3937c8513169c1f883ed070a0d6a10cc3c51c99061e058821882ab357c09ac5a920c5039614f8ca48023004410c40cf819e08fc10c40cf804e111a045c0c116ee022c3a382870166029463040a7a2ca030435987470d7e02cc7ee8e23088a38b2040d1510c26357c0404083847222fa040cf2908b501d6324866d0572179a013c0271aee32946c78d86806700cc6d88ca4806701549e682c7117d009e2d8851c802302d44a54009800218b423386310c4a1a0c01380cf026a029c04380110722002418c807500660dac5f28239062e01e472186a30ce61b2c73081150bb500ce7d083910066038c57e403380662f94071808120e61e445e3832301ca2f8203acfa11c9601d41b2851502aa391a03acb3919bd002605380091ab6308c64e40099f420e44053808300123c4478d83b30b0e0c4c1d7807481cb3c9c3634009806603943c8907325361a5c19180090d4a1a84039833b17822ee426586c71e4e2eb2041c3911aea020c788851502ab3c6c1d985871df9020e0728afd176d0046000862d0c62009c0678135010e029c0088082810f065c0c7819508c636ea008c6310c5a00440aa836706d6061c20880b906322f940438c66830f0c6472b41558512104405c831917be3174043c11100e308e411986c08023055401980e316720044208840901720edc04380710632303a043c0e30d361abc0c383190466021c5c740119672038c193801106323382193c31917c616c45f2415582aa038c1448411081202e41db807106323172144c3191c9208a62d88e4a82ab0c645ef4083819e04d405380270c6218b4790808302aa3c34788836b081245741e98bc1186a0edc6cc806107aa32b20aac62d0c62033c09a80a7004e3c84041815502bf3c8459c815f0353039464e415f967200446528411081202e41db8071180d05565e08e831731020e5db8d751aa603942d88d710822102405c83b7185601840388f1107a635cc98a80831c3a1ab2038c061005a1a6c19386a5046201c2053c0a1016202d405380ad17122edc5dd8411081e0e441db83db07ae2efc1148bb8826b033c01386830c62119c316800102be0eb42ff81351a7a332470281a90326177a09ac135051203bc0d48cd919aa2e7c666802d06d605520d4cb3906be0cb40d483828bff0eb405080dd081e20dc1ee83db0b0e50fc1d7c2bb05ad057e06780270c6218b400085ff075e33246fc8e0501c245941b586b91672057c2efc4631b4d0ebe01385ff019e18c43168001026a0a2410d825d081210441db80b9070633545cf8c0d199a044436b438381822ce41af83d303961d1a1afc3831c3e0d7c713438386d60d9470c421b87ee0ebc59c821a8513326c6a08e7f1a9904d62318382819f009c34186250c62119c316864900020ccc03b84f5057a032416b81d10c0a0a243148b25019e04d42ef924b22e5177e1a2941f2486008c01485df17c6395c6708e4d005a038c8b28197296504d664e8bb31aaa0e6c20880610172309a067c0cf0b6204d4a2b8dee8c53000415e924b057a1a0c00082d70c5245cc1a29243004600a42ef8319008d18a60ca833300ee192405a85b10cfa0d048b9858102b2188c77486288cfb16c405a8195283e18a618c851d9bb20d846be4289800218c401386250c920ccc03b84f5057a032434182d70c0a074428e85ff05122f4c6648dfd0736104403080b918991816925858703d6070413142898a3a18b431280270c920ccc03b84f5057a1a0c00082d704a20324233924b03a21a0c0009173068a507c921802300524e0414485df8812177c6fa4289870633447178bd9051236b22ffc0a10822055a28ec62d0c6218940138649066601dc27a82bd0d06000416b851d01920fdc0f085ff1f4245642c3909f03d604fc80e837e83c30fdc0f081348bff1a0c3128649066601dc27a82bd05ae189419980770c92032427a924b08ce18b41c19173283e02cc2ff8cd91c4e0d8459c45ff81660fdc1b786b1167219cc2f1451d83a20ccc03b864917623c8464d91650d721a9c2748d450a3a103c20885a7111e0e442c380792632) (ReplayFast.packedGroup 6 0x41fc33d44e9850209fc72244e3a81e081a26bc2872561131e103850d14a9131642f8897090621fa261c2131e8512fe5ee8c050b622fea240c0ed012d118e026846e8897112c66d445b840e23b445f88cd17fe234a225cd1b0b62342213ac2752125111e7548e350b623ada222c5e70c6e09c48104429898212fc2958b08806b02dc01a439b81122ce2047cd0907362fea036c06d011d085e05e8217108e18da036c06d063233021c4c3f907110fce77d8d4e87e30474618417d822205f21efc1072731085e598821f017901a60348098838f071c10b43d586fe2e140bf42678256099a1e9c5fb0bfa17e450143a791b20fe4470438f841e09320bec115192104ee09d817c8683079c798433ba3ee1572198c37d25a10c5e0ce8b588627107421490a528350b1e53783f914a508a64268228808f038c023429f8b0225ec0f5429d8be2274213ac1e32171099e27a83ac84774414237416783564ba209ec13d02cd08a6a4f802a844f49342a642178b520892034c02100d247d20fdc9d31366081c4e29047137d078611c82331209073e262924b116906a62a88a1e82af10ac0ab41a5a83e10ca0bfc02b109a0cc20b0c22101da2bac9c581fa82a7472c03ac07509ad0206316877880eb0c6418b8e3c8027004c65240438ada471c58e4027958e2b2c56040139aaa099c692400980020024009802701ea06941554027800219240048013004e19ac0a980430d150096010802480872b7c095866f0cd619cc32482d50102196c166844923be01d4021832d0a05054e199842b00ee05842f3403f83ca091a013c02700260024000803f0d16020616a81690866016c8c7403f804e004c004803f1abe1de4837868a80eb0a7c837403f8012004c01380750cda19c4324800102560aec34582d50cb610cc06491df042e4a3c20e810d0802043c184803e80eb068c0bf92470865009e0098009000210ac03a8081004e11bc02d949702d1009e0098009118a00040a980751abe10ac0408ee90686495c0134161819204fc15e826280eb0ccc03b842b00261924000866d00ea13d4064924a82a70ccc03b864902a607940d180b723be05841239093038e16a427a866d045502fe0cf8b588027000400482a3002502d605f80b482ff1a2c16a824e82bf044c0888c6c828b028495080dc813b11347598efe808f03840d44033a79a015457582550b2606ec2da84dd0569004e019866f0cd619cc004868b0cb60b3402384e5010e085c00940978d0a0c5c18c8e42810f14c4022805b203d004e00480330ce619ac345865b059a004c021c88f0c9204ac2784013813a00cc00486730cd619bc345865b059a011c2728033075a051405f866b00121924000812b15be10cc0648449083a1d2c0218087002602fc0f080e3017e03b404b409d80660024345865b0ce619ac33782cd008e0b54324809c81cb34cc97a409d9d7604ac56f844908dd011e16a864900020ccc21580770bce0324947809d1d6611bc02d8ebb01ca423420780470a62455c1a08b3b0c45011e324833300ee0324947809d211a3d349c08047066601dc064815726da45643a5822701da4e2c342415786760d12072c649111e13c204ec4ad15b900ce0008009054600ca04bc31904522f2c5f2406b816e0d3c1208097013a008c035835b28c5033e0648400817f02c40ab40b582ae02d40568bba808f039413a85b1008e3552019c38f0012033c0af81cf0066357c294865b042e02fc076868501620c5c0bf42178866491c41b40bf871e0b3416a8009019e057c0e780331abe00042158081042e3acc774925708de103c971839100b6037c2d383f3017d00c60178031005a2e6a10dc8ed0ad61fbc4608902817f14a42cf8f2104ea0f4c05f810f012a0604189823b0d362ce43528b99080e325a05fc52904ea043405f821a84eb34ac6ad8d4d195a099c67e421b8a523c841e983c5043608ec34e8c9f024232aa11dc0ad164a08ec5d68b99176a09f41338914843734fc0908d4a839f1a2c16a821a82bf00cc0678009071e0b5410d829d05aa000456c82cd0d0216a40e741459e1a051413a85b11ae22eec056815e853b0b5410d842b0102357c7748529004d086e75d821a84bb008c98d421b848e16a4340861308dd033e0198009071e0b3406785310a52016402d81ab098211bc20d9419081e192433682cd05aa19c400484330cb6085c98c810f024a4dcc9c583de83c30c6411c8946839f4e2c1d688331366288c9d68206828b3c346a68d7517821cfc0af40cf871e0b54336867100660024324812b0cb603249478145019e10cc20e9247021a04949b9883701ae0b1c9c5804384ba086c02181e0819f05140958649251e032416c845d000210ac27a8217021a043c0929373039e0cec1318567068a050c1be83a70eb23ca41ea80a79b42033c05385ba842f466c240414582561924a64824704160a742b39319083a42949218432804f051410b823f004d085e0a280e50226085a013c23d062e009a10bc0e5014e178a0a2c1450da500ce0198d5f0012085c2158081071e455c7a6438f80121a2a10bcd5f09c613948ab854b217905160a280b102fe16c4735925d19d905fe73b925d19dd05166b585b11ac5039679080e51a8a13a45d8408b8ada1752019c66d097e0024324800100661a2c166857d09ca13d40a1941c8067)) (q (ReplayFast.packedGroup 6 0x49c1d6825d08560b0477a40778042021c9518075075a0ccc03b81270c923acc82b84a3013a19d415d80ce813b0024043812700423acc82b8075254641fc1d68fa124224e04199867b0bea002480d80770c92117428d821b07e603b40898e7a810f01d401080090c9206bc0b0817b09823edc2d086110576097404e80870a06000484581e923be3b5a12ec17b0c2216842608649010e15fc9b6931882c3008403a81af0012192422e825d02c202747599381203604ac000840f0b4e128c19d867505760d6c19882d686b70ea498c433ba03619ec2fa8ad9066614fc10dc3c50435058603a81af0012153480d8001213e0ebc12e802108de03d40048fb70a7e058212ecfa100e907ee77b8d9c835f01d40108009021e04a47db915522ae3e840008f3702c303b473d8d1b0d6e399209acb6d09b6159a03ac0750042495c0048649000204d40b082d524c20c9c095904f010e06bc16c8675019207ec2518401038e116a0fdc6490cea12cc23e836a835f413c04383f31f6e12020b0c1610cea00848aa807524ae002432481fb094606bca648401085203220d7c1fb0042495c19d84a302c219dc33a8135000201d432482d7035e021c0f4c581263106be010925701ae002403a800105ae07440fd833b24c2058433b81350c9209740d781e884bb0cec25186770cea19241ad41fb8042000493081610cee04d42318eb300ea495c00486490966415c23f888101ae0b5c0e881e9868201b20b0c02100123edc8ab813500023acc03a92571f6e192409582d703a205842d384a30cf6097456c834522e64bb40f48447038e0e0a0b0d05701ae14fc1d3859e826b00848aa9257001212bc09481271f6e455c0fd82d524c20c9c8278135030205840a941fb8042495c09380d70012129c0008075090e49840fd83df83a20b5a0fdccc1040e0a5c0fd436b82ae10ca194c0ed1b3908760898e16812f2f0c6cb839d1b1101d6010915500ea000479b40758042495c00482bb05923edc1939157097e0fcc2238075012e0e7426341c787e63bdc30c85b1038d051610f905e821302940558b96808326444c1848312e9008610e81450042182c004864906520dac33b843f008211f425184330812103c699812b065a0ea402583b502123c3c65e40418012182c010821d065218cc0a292a30c9212cc1db83df202e02f4000812b09ea0b5c80d84111f5202840208619088b08e4036404180da08e471080411c6a0e7c5ee43df80420ca4004860b043a0dac82c814507be00243058021043a0ca415d836a887f00840a2821d0c160024194836b209e0aec1efc00105ad0dae7db93e50cf6128c204840f030e0d0c8b14329843a18cc010860b001212bc09484091a663edc33d8a9b1e260daa10ec21d0042002430581450576000416b901b0651087610e80210012182c31b846d0c924f9433d847d094615542f38409081e34cc0c3917900960cf442e421d80420024305863708da192425781290812103c6998fb70cf6012c9528555019208748bc80f907a908762aa8b49030d051610e8633004200241ef81451f5202ec0d5851d049905160108009043a18cc0e892a3028a01b21efc60b095e04a42048d330cf62a6c2c3836b8ab209de1a183b2843b04ac004860b0042192410e847d094634cc222421d804200243058637043a09dc15d86490cee4c6400085870653157420842778c924f9433d847d0946152c2ad85550bce10cc2048c2903d60d0c139421d8c1618dc2578129081230a4699867b0b0e156c0f58277204102f606384f080430f7c1b5800900020aec010854d2036427c16b40218c920f7c15d80010c1602f423e843302ae182c01080bd09460cb41ef86770c9204ac06482bb00021e3c8f3850308fa10cc236836b090e00248278527293e135416b8329197a074410e81bf0382177c42e40bd8c160084324812b01920f7c15d80010cee0b64236836b0c6614140048401087e097498c85210a4a0d1411380bd03ce2d1c27b8399291626cc14389ef0ec6278227bc39929162464143892289e3000419b443f89660d6e12e931906b6108a1efc36b0042182c00493e50cf613c42a585a90ec200242518fb707be417c06b8505087e000416b81d10b3d10fe000843e86d7182c00481290cf6152c3b0907f0042156c09380d71f6e4a1c257850508da03ec1b5824703a200042cf843f95d60e249e6826914b50dae06b8487017a000416b81d103d6177c21f42179b2e323c088836a8043002430585db004213c42a686492036099c84f8637058209c416b41c789ee3622010c0090c1618dc23685bb0bb6192415d80010256032401084a30f1e49148f3830b20ca098c82b81c68043182c2368677096610043cb825d021a0fbc01086c706b63c9410b8b708b7700243058637050a176c9f2867b0aaa1e3c25185a920be035c2a58761057a09c42dd45df9096167c32285de8bb7176c00481290c1613c22efcaeb111206ec42f886d0a9221d22edc0090c1618dc094867b0a96049c94384af0ec203ec000828501ae00242ddc2d703a2167c575805525724f322cfcc8717f60184047455d80b240820bdc52f034e49ca09acfb7026905060a0817a8a9b0e04863452386fa4a7228ec6492972093c7e38f030965146e11d8fc7064d05160a2850f81622fd20c3c54b257500460c3801089e3) (ReplayFast.packedGroup 6 0x41fc8c985310a520684281407184763622036c11528a1003e226844f08d23e841e290fd0a024e0427d84b70aae061c082810102fa13d2005c071001e119c0ac81a500020a9c19d8e5f086e1174036833b054e022c282800b011e025c0d78d4e811f1174103808f03ce3b6c1f38401063208a20f3c2972799023e5f38e07073a06ba005c0b5054e38c472c8bfb1b1234240898195047603048b2912f1cde113435c82bb011e1b6416b88c503a2374400591688117011c05a85050116025c1cc88c500620e245c5835f047a49a20d7c5af040e296c2ea89b28117237446f808b11950696233800f02b2000420d833b07e6111c05a84bf089603048b2925d0d72079c353844f089a0224a1982a3064e0b5c0e883491c62065472c415980e2003c233833b209e05642988529034218543b0854b034a140a0acc33b016a106c1f9904f05a60b34323844b086649740f38079889e055a038c00f08ce0cec038901b0002106c1d681af06860b5c2948615064d01c6007833b2036000420d83f3072202d425f844b22ca497435c81e70d4e113c03c832707bd003e233833b00da003c20484111db6016492380b900023cdc0388fe302b2130432c904f0c2a168c7ba94190706179c1e8853f04ea0ae414f82d682b301c476d90fd02b2130c0f483828987413c076400f88ce003c260818588364222007c467067601b420d84692112131c87e83c503f64a8c00783d7098606146bf8d9d1786353c657836515f507ee07681fa878b0f1475e44c7800211a4233833b081e1b9c90384c703d307a430c44c783d236c466d44c381da045475c44c18a5214c469981a11ee9101e2c7882c869302bc1a4438f833a0e3a056c0ad080d12062b988c0872715c444d419b8ade0e4a0a2c1250289036e07080da8277066c09d43a38ade0e8a231c5932661000e073800288b712aca0c444594f20fe452e443f9a760444625442ba76e04740898c2488530be421440719b2e421403843899b6a0e244438e06884f109c709442996660ac2213d31f1a7d01b6233806d00020a8a038cc011c6a01c4647440d9242285a200c98f2946435452d43eb8a9e15841d94229873a2f7210bc4ad0f45083e82787610866490c2a5941f07d508160d3814680db01b419d8125021e0814107406d867601b480d904f0ec2152c2a881a5042e12ac1fa41a58836069210bc33b00da413c80d841b0866507c3b08585042e043c20480550451085e07d8001021e04a410b820e8453011c0f4822880db03ec000833b00d90f566008d15191e228c7ee43af840a17821c4cb4d19b50d6e25583ec8677119c19cc0090d110c9e32690de84bb161c0d483b284773aac92e8d08845303745ee8c591576353a104c0970411086e89a8c94842f0b5c67b8760841f381c66d86b71c2d082661b9135178507a606e844483cf3aac6b08e36839703a435541c79ea63d6c43b41af8b0e0eb48ac88c503d5060e121824100b905f601d814307a905760ae917282f728d42418a42823f15ac2b88944819f0df483f889f075901ae0d1901d104501565eb93fb27b5008608f80cf00d6015400480210c9204ac0bd851b030505ee004812b00d6015401090a102f6406c08f80cf0c923acc8aa823b0a360c9c0f6904b041e0d7420781d10002498c044842701ae330428581af1671047e06780550012008403586491d66406c095811f0cfe05f4000906d20ae0aec7e382d682fb0024010805500d63acc08f867f2036000493082bb00db0b5c0e8806c823f169ca0240cf8012008487580550476015403580f901f6002401090eb1d66455480d800124c60b5c0e8806d024a493c04d40a782fa4ca203bcd9b023e30da035c0cf014e002401090a100ee493c7d482890426091c882806a8307130c8258f4280ef033c0538055001200848509155081208ec193904b04260b54000850b03ce4bbc8ab8076819f015492b80ce82b3399481e8e38819f002402a80212142455c8aa8eb302b2029c82b906d1eae493c10f8ad924c6368477480ce82b3002401090a100aa455c004802121420a241ae80a7038e0e9c0e540cf897e112c0448b39015a02bc71840a780aa002401090a1014e493c0929257051101b606e806c814f00040108009014e2b6433c854b0ec2033a053c00100120084850835d21d6043c02a82a3019e413c3b083450a961614014867f0306056420482470a524e2c05340cf8012015415180f901f60b5c0e880cf081a51b405c80a100d9033e004802121420d7487580551d6608ec04d93a7016a033a0e5c08917f634247498eab0672321a0d7c191031636920b0c56d1eba52c20acc12520bd049e0e5820881bb143c06e40eb81d203bc674408f873239646848e931d0e03ac8ba405fa002446202ac009004242843058f5920a60154324805f0ab2152c1d99405068649148b1863680bf155427a818680ab0004010800920a6152c86c81270ec241547ac860b0aaa1924064855921420d7482f82d905760b5c399810d03a2017c20480d7042e023c1c18055279a2bac5eb887314ed049e010800920a6152c3b08f590812436409280d7214241541ae80cf860e0b5c0e884092142167c1c48bd7149502765b68566810f1c5435e4077865203b477b83a71d5901d609580c922e6056411440218042002403a808700ee05ec7db817b2546))) (q (q (ReplayFast.packedGroup 6 0xd3e0a48ed6868317a4103433b82d613ba19cd08d23c50ca62f885ef13950c5e30691a88087163c0214303a41a03da178c48914e507360e6825f028d0a9e0fb81fd1bb903b610380ed2401038607180e1194d0a7e0c581951bc105be1a0816e85372134217405780ae103a0f4d1df03d109d62b690da84df044c73c4267909a4304015423ba3e22a3c47b849714f1023e04783f1271908a64998b0d1291086e5118a5d018a27b210bc2f10ba2291210ac3a928b1083e2b985ef296d083675784431d35082e2eb842c8413160c9b64205927e24a20fdc50d147907a65b6822480cb0d94746406380ca018c3af41e7840a0ed20efc8911011074e2c78ee308f5072e12a878a838315b42c7912a835f111455b41ab8be2421a0d1c5f1080d05fe2bc912a82fb175c31a417b838200aa0aed10520c90566000894882670de43a89416825b1a4423d411985ce278a07fc001147d03e62068a4281ef291406cc9211431035e5558a3b018a283a05ecab7147e031450940bba74628d2054c70f1fee10e4766409b8bee0b8412a85451d8d025e34594a0812705ec511408f82260444638408b852e468c8cf81d3236901e67d8927c80eb00e401e83ec80e30b74877406da0822a6202dc575165100fe2cd857b036e467c87a8fb10b8a410a005c09700150056a178760801f40cc0ef400b801e191c00582cd05aa091c01f805b1db6025400a80bd08910056007805b08ce0ce480d841b002a083a02dc00f00160b5412384670672413c954803f048a504c80d82d31f36005400584672552119c4c780ed1d5a079c732403f801e119c19c904f20360b4c20d82cd0c8e10cc03c800b001e0b5423383392036413c20d84332552091ca0f91b31d760ca4076806d1d7900d644c88490fda09bc4104033a4e244f43fd4023807200d2007c00b004600fc8a8868700b6113c22684690002003c01c80b707d20f8c1a780a9034601c4106809303060b5c32680ff057a051c27a817e801f008c02d849d007e45443438033076e10dc29f800f07060f52038c0b70072091c11d834080b7008c01f91510d0e002c019801508d2000402d8039016e0d3c05481a300ce4a64106818305ae03fc15e8147035e0d44015405b88d2119c00583ed02320d547bf84e31d7900fe00580330046005401f84a908d20004165809a807f002c0198023002a119c23480010d160f9c104821307da00f404d40338046002c0198095016e09340ce8f75048e0b240d5803f22a203c4233815d025900fe005802300660254233868b07ce086a019c023095600540ac8023002a0d6c1aa8451007a12ac087800b086e03e4233846900020cec7bf80f71d7a023c03a80ec804700540058023007e3e8c0058015004600fc227846708d200047cc868b01ae003c01981d1048e0b5c0f682bb020e3dc429f817c801f1134227846708d2005483f91930116003c27d81fa807f002c58c810f089a119c234800b00023e64345843701f6035c05d804705ae04cc0e880d9072200ce660859f03ce081a011c00108ce1a2c00a800b045a008c7d1805b209a1e8c850803f048e15647bf82c9213e45cc52f80ed00663ab202dc00b0046119c23480011f321a2c00a80710596263c04d8119074e016c72c409b857608a2038c00b0046119c23480011f321a2c20d9051131e4e94731805b0232072c104405b852e2332011c46708d2002c0008f990d16106c00a805b0c26085c9b881e90ab2091c0e8909f004601c44c74023816e026c011855e80b7119c234800b00023e64345801500b603ec07c82d7131e0744105807181ae33040f3807081ef091c18182d680b70004234800b01f603e407b82d700b6082e01c80b70306026a02dc467001611a48c992a907221a2c00a805b08a2185402a829e80b7005408784670d1611a420d800b10e2016c0c1821b1fd9082612382c90621072e1098076834316a40e48317045505f625b93a51b36324c60181cb1a3104b69cf80ed1cf502ee6c4907b041101ae2b68f5f1055016e1d8907f0722119c133808b1f4205f427e8055034100560058c291f520df400a858300b6454480d84670d11016e3238275041608542b34015825a002c614805b22a21a1c7d480bb002a4a8c29f846708d202a47ba835e802b002c6148fa9025a016c8a8868706fa02ec153803907ae0f7414d80151efe3e842348001084a48bc054806b0ba6176494283410aa6091c16b8147012603fc01540158c1e11ac00a429b8c2a3dd48ee829a854f4544343837d001614fc153846708d20d7e7bf8fa107890a9e1aa85a307e904b60058c2900b63ea41be84ab025a0f5c1ee8095048e48bc2e9834080b7002c61483b71f520e441af82a700b63aec8828b3d1f8e2cac5738ad315f10d7e00486868633364c08a811119190a9e0058c291f5202ec1c78f75054e119c7bf8fa1063207ec1e2431984263fd41ee92310f610ae62b68f5d10550a9e0058c2901760e3c7ba83b71f520e442338f7f1f42532414fc10f034303b40d0427585aa091a11dc86316562d845ad422985ae060c188421b9efa0c320f4c4ad2141036636486bf01b23f745d541af909e4cea0d2cf1d059e3c9a0d0c21b1809036636486cb0d7e1a8c8a580d882b33fb41f6400b8016025e19d84670f0a4fc2047cb8316fe2b9c5958b6316f901de03680768117) (ReplayFast.packedGroup 6 0xdb40798698800b353c66d800501821d1c0558bdc800b38d466d80c117ba03341428619022a38dc9518e3106c2043c033846302262d3c5a5831b0e3a0e7400280cb0e761ae420184050d4e16441a480730ae2018a066cbdd022a38dc30c810f043a336c0608e351c0e4a8c718836100ce118c074839d28660a7c1498145019a494a1b0c36d06c20d9c7198e291c420f94226908c88c70284059809907b638c2074c0e919b50ef62208fce843308646328e55077e394210cc21918be0ef4630421987820862043c08722c908c60d9823108c501a603490628c2b023c16182268c0f119ca2e46058b5219ea140c11d05022c7c91a45ff94260b6c51f427f84fe312a2f3c5a728e2517a14cc73505320c722ddc41b0b750e9e8a882d90b4e15b49c7896f0cae1e843a78ee5074d0e664bf8ffd28d6105424388c712ce0e64576860b23a225bc29a85f10002257a1ccc96728964284103839913150b063058561058203f4185405f85ba017c03845cf85b20b7433d85a9118d142e77282df0b9e2dd2247cee51d7e123c7a443f1837622a42df85c30fc60fc2275c60f0a42424422686348943000448e427d800226e210dc5ef2961026e04d80f8821715c411c86eb0eba042a07cc7cf040d03663228f3c813712b406c821b095a128425580f9021e17dc169827d13720b8404d427d85a610dc24380c50c2e0ab42758a0704fa0de488987b50e9a1edc39b859b0bee0a5c24b85e70a1515962b79338843712b415680f7018a12ac4fb80c5083612842568487055a444c50b8a071eaa086c844948701ad03e625682ad0bd203e42f68617095a0ab416984ea8a17142c2b2861c8bcf029405983ca8bc70b8457245338f4a25121c4c2cd0711132600089b287c313243c6438994460bfc0a78a4d0c020e242f182d10a660f843324533926a1ecc76985328bc70bfc0a78a4d0c02294424586650f663b4c16889350a67401c4f843e1893203f446d43899446000417fc2ff149a053c4da86011ea61ecc769877d05aa246217fc14f05aa295c52686011ea61ecc769919f1265026e04d845d04aa17b41c4853c829f0b9c17082ed13c203ec46740d385fe180c2f88253050e0f842f1909d2032194c2998f510f6a1eec06986f70dfe1a4c894826d20063b840c78137029e451406545e385fe1e843d68ebf0d2643e408a8ee087c30a1c2f883e1063614cc8e287188aeb183c2ba45e18b221dda085c1d70292042a0e2c10128b605ee0e2817a8bbf39e408a8d6c8bb70a44129826d01a6487a2b2c3711f9d0466170811888b306c42ad856508b2080a2ecd2e713c516be07492688a3f147c4a1454989121522095c60f0c7209c42d7409d82560272228c12b08a1039e09580e682df04ac0b7421582560852193c12b064d04d60958134864b04ac19245d582561c822e8c12b100916ee095882e8b5f04ac8ec459f82564c622cec12b1ee51666095928e8b2f04ac7c5459582563f1a2c2c12b267915e609590aa819304ac0644575825641e22b3c12b221d13d609584f48ac304ac3c741c38256070a2afc12b1e29157609585668aab04ac2f3404981660122232c36d08ca3fac8b2454f85fe4752239c49308e50e662f494070f4e1d3431f858d0a1a0e64400454d8b1e199c4154037806e2aba007cf43025602dc00745458a8a04549894545a1763632298c291040d074e24581d288971674225452d883e4302293c5930a4d05de2d2817688e7120c7aa8f910b7a0ddc2e393b508e50cde2ba881a818f031c19b45298af22dba293c2dd1e6914960d3852a89ef16ac3b444df80961042181d36d09be0d1213ec303040d064613e84f6831706640c581911b450a7e14f8d7a8a3b234417188c687df15341f744e989d237a228dd21b1e6d112622490c288c30dbc1b684608a1f002c010450b8bee46c430f44cb89962a921acd21706b2409227dc18d164113de1408de489e3203c38744ef805e00b45d04189831e06540c48d9e88a319349ca444982561122073c451201d038607380e089db43b4796822089d7081c4ea899d018a26aa271c2e1275107860f0891e89b7485c7949024898f2c2c34544c380b22b4204ed1af034e15fc04e44c1894e43ac571868a897f12bc24ec0f1249d07760a5857503b9111e3038599088d0e3e1298287071d125e2fb829704aa0b848dd8d6488770bac21d8ec123e5009e2828026851717b4145446b86860cc2234c5250c75074e20a81d2889f143414882e30f26170c869444b85d647cc7978ff8888f05b41718253050e1c02222c60915a9009e7d08026887b121c7fe433b8912190c2cb833a88770bac7cb4439815e01220edc571046206cc0ed442d836e06ec4874425a35616dc1b99276881b441442c4027804e2b0a200cfd515222b321f9c601140905de0bb85250dc50f7e2c6850d09da13ac0b5834710190d7e2f483de86770d3425e84151f76205c1af875500f606c43b8833b04550146a0882e100a21e7c79983a687e31c3c03843df87be50da19cc521067242420bcc5a502f2140a1efc43d0a690f7616e88a687af17b499b43d5a7e6401a1e2c3510ea90ed612b82910fc10ea6129852c874f173c99f4399a69209ec21d438f8c1205b41718faf09dd0e26209842e87070a1c80843658d221eac87f435f86f23cfc9ab4355907e44821a8c56f0b29)) (q (ReplayFast.packedGroup 6 0x448a882d90b4e4e3c9b880a1028625cc51b892d144a06cc32183770af6106c3ab845b1479049614891a5121e4b7c4a9841b08b5028611692c100b312bc184809502aa462c9f54011895e00441f3841b0c26002422a401180b20284100937b004212bc078944d05a60a8c1848247021e004496080851c0637f46ff8d3d06da0ef2050c201024a4dea02cc4af03ae08040788411289a016428292f101420fdc9bd8309048e0b640a1810f2582081c2dc80010f0602141d48cc91dbe34f202cc4af01e2075c10090a1082201649bd83090c22169c32484fd270205041e7865b09f108060eb85a704020c241018fa91685080e04a84af0511080600084af01e25134151802101f6091c0a192c1040e02147018dff08822a1c4bf8fcd145d075e0eb8613004244da0ebc1430406169c07885830c920df42ae81b1095e092c916938905b209dc1009327052208e418d871d0e361bac3a681d70f4a052476b897084ef12bc91682d901e24e242d3824b040619240a1858306fa15740d882d30402241c482838d0e1a02743a685328403113c1198593052206c41da831b147a1c74379875d08b208041fb816b21a216e2101c4af01e25134103419f85b6468a0a1c143142603c425793890c1618442fa83090b4e03ec4f282071422191416a83df0ae224920a1c4af01e251340cf814312d6081c4d0829701f6279c9c282d5124d050e0cf80f1095e513407d896713ca050c103419f8002284a0a1d379133903c625780f100be2ad4202805f147e017c0a180fd14262a6496290151f621eb40cf877b21fe2a9452b846b1291067e962848314ae0df40358aa48287017c4c6406b8afe09da02fc4af0b4e105c14c806b00be080c0a18f590582259c4c489830bde25641b0897e8287067c2578142833f080c2d384af082e0a6402f819e840712bc078d0eb061203c202fc23300bd01ae035822d095e080c1848095160a05547b793b0840701ac1198299040612bc2d38649058202741cc42c18b4e0b04a1f439992ea260c02083a710563ccc1cc420380d608cc14c8417097e0b640cfc967040e095c2b685e9210d01ae257806b02870b6424e406b882e0a6403581430f5a1a4c18d85a7095e017c1038291052e067c000895a833f12bc34590ea828715b4913820680bf15b4322859303760b7402f406b8532105c2b68645095e169ca1f82d900d6164c0dd805f8286194c2df85c300be01c403d870f0eba1d7c9bb83731ec1050e0dd85930c8a1ea43d086f30eba3b94101937726ce01ec1fb932080d7105c14c8143095e169ca1f82d90c164dcc0cf83dd01e618ec282806b111e0102035c82b00d61e842a0858d1dca3e9c4b443dd8b4e192404e419f850a0c6c38c8ed30d1e1e7a0a1c4af0b4e50fc16c860b26e615b41ee93030a4210947d08285033e0c6c914871902861a3c2b080410cad02761be800108d6027214cc4af08c60a64305937313210a6623184af0d1643ac4c841cb83961c643ca831d06360a64145823d047e117c934446383da105c50b8991000208cc26b89d288a717b42f5800113ad113601c803d00ea4b8c26f409d9f42027476b44258c1643f4010863a882f00042028a43080a12bc2128417291a28f220bc40513ca109420b8206884b12bc30589e513564dcc1c1896e882f14344d5934f23710f7e1ef8f470f06025420b89610362520220bc4bd0b1a14341ef876d1e8e0a943c183731e71101618384be86cf16441ba83f907950d961c3905b0c964b4c85981c504290d8625584c6866f26bc4b189a3138626ec55989d8855351ac2418364825b0de4096429f8b1e15c411c81b720561dfc212412d8a160b7c3d0879f29621c442e0812c8333114c20d92db2045057e0af869e802b005400490c2832b06540cc85b484ff17b485442719ac619cc6c441f1852e14220e9c2e505b623520b1c1f10ec104ae233812a821706cc08540f388ce0082071c5a91f260c1476e408391e203cc0e980e311a6020c47b860b0d060b540008163209e22fc466805b11d9020e04180f301c6234c170858f1ea21ecc769827105aa22fa138c2e10ef9020e13888f701e623c42c780e311a609fc45f8083036e066c2b8902b235623643bf83730b063d0213fc2d501e509c62fa81630b9203cc0e980e311a61a0c16a82d3209e22fc466833711d9058e0e980f301c6234c0b186830b9d074e07980e311a6081c16a88bf11e24c9c46840f391e2000446680e311a623d458e87a11dca4d0446840e3859203cc46681d3040e17b445f82a311a223c4964933711ee23bc30882cd01c61a2c04b83ae83a722fc46880f3119a041c47481d311ca23c496488f70c1609c416688f484e3234496488f70c12105414382530c8617c47c08b1d0a3a1e9c3d090e50f1a1d3c243854323ad074e20d860f064d04261bb81d281e7000447840e391ea038c00088cd05b203cc47b830511a20e0c46340f3a4a22342071c5f10002233203bcc2100ee038c29f82bb1095038e61b810901c501de61b807702123084071c0e3005e03cc634803d190200ec625804d009e0a841548265082e2d3435c844309f6322c3198c9480ef0ab40798c69009a012c0278af9021e01dc29f822708fa0a84154830f04e2182c2aa421d922600120a2c04b08220b2a079c03b04fe20d2074c24d00090336319846e8197) (ReplayFast.packedGroup 6 0x136019801d009600f401d803905c2013441291071f621eec7bb88890822103c1be85a30a060fd42fa93ec809b0134169803305c2006c01e8039112e4f4424387f1028214a4436858b20b60fd41be84c4809b014400d803327a24b6424382d1009a131476c888480a30b4400088b2809b007402590a520b6102a00dc04d01f603f4019801b10fe212c02888968037013407d80fd0066006c43f884b10ea0b84051401b80360272026c0e9013a121c019865f009a012c01d804f021a089c3e381430f9a3e9432882cd0fa904362438033020e1f0c17093d10faa04347d887bb28ea1f42086d1070efa1efc16887bc81d3043c019865f007203a4083830f011d03a6087809d009a012c0278227009e012c087804d0072185432680330cbe007425b83d907a20c042ae81450b061a1a04ec09d00720c6204ec08301f6212c07e92f705b20274019887f1f621eec388869100762854956887510da3dd47bb8888813b4bdc16c803301d2027488382d31049027616c8051108a031405188b70f920272074d1070efa207c16787ea8147180423a409d80a221ea019c033113901de9f48780806700cc00e804b007a006400b8039081e11343ff84af021900ce019804f00ee012c00e8411081e169c2ce8249089a12bc3398039258210ac0414077860a080203ac8530466200a02ac03b0072013c110822b037e4bd2019c89d21ee192400e804b009e00cc03a85a707ce104480d88af116621ec010809d00aa229203ac04b081e0072019c01d009600cc1f3840e806700740258033081d01863058634806721d487b88890c9200f401c804f0b4e1ffc43f80331fc2223404e8021110a01562958507049500ce43a803300422232019c03d04190076051889d007a00e40bf80610a4621b4030801d014622340f88039007a05fc291839101d201dc02a81d7096e043c019406183de018416a889680c305fc0f8888d0c9e1314030886d00ea057c24382d90a9905fe00e817f111907c600e888d01d200f401c806110da0e1c94e880680c3007401c888d03de0744074806100ed07be00e888d01d200e403b804b007a00ec027824f000a1f6411c84f70fd201860eb80610d81075e01e803917a22fea0d1c04b007600e4027824f000a08840eb82d90345057e01e80390a224a72051c01d014607c40f7804d009600f401c804f021e057c11340a3803a018400e81ef014600f401c807702aa00f401c805521ee098c45588530fa212b4184821910f1098e04180e90612201a125c03d00763a7c2218df284332044559883c83df07bc100880721ee22240f78835014600ec86641ef906a43dc183830503de22ac408816d0fa200ec01c843e83df0c140bfc0e9100d028e10c80a305c620f2051c21905b205fc87b804f014614bc17190f7007600e442081ef1071028e16c80390c1619ec2d380a305f620c403f807681470b64305867b01f6169c87b87cd0f8a1f040b680a284330b640bf880704031444581859682ff05fc40382dd109507c64368083095e01d20f7c50d03dd05fe16c8649009600ec01c804f0442144458185a90a3215720afc7ff10d9055673783bf1cd1028e01c8077007a00ec6f683bf1be1018601c803d20fa044403b401d803a193c3438155009600f401c804f21ee19cc03084a70ffe127c446886d010621d4444815f069a0fe4083885f109642cc16f824f0fe208e4705406182aa19bc339801d00c2028c32780390f9205fc262808f010505fe01e803907de12ca051c155003a12b441a90f7111221fc43a84150c7e22340008825163a17c4129933480c32bb400ec061003a225a00dc2cd05a6191c00c801b04c6112200ec61702aa012c01d801d0072013c051817f286243dc33982d505a60804127834504421f6441987e7103a1f5c430417f8c2e1a24169858302aa028c30b804d009600ec01c804f21ee19cc41d817f05560b5412782210fb23a2441a82911c09028ea1890f71156185c16a82d304021fe441481f11141018644b888d02aa086444e80a310da01841fc885f0b060b3416a884b053e1fc2051c039007a108c44e82d3059a0b54165884b0fe20d6c0cd829f05fd018644e848710da196c16682d510961fc414f885f0096013c3f8824f007600e4a2482390efe31446ed8bd91d7e028c03094750502334210cc683040d057e01c815e840740ac3bf866082ab00e401e83ed10da0554101887f0fee21d407e834b0105080e0aa803d0406122410c88748407055487b803d11124a9c43a834d04063a3c42f83f911190866309922e840743dc444837923ae1d543b887990a0a080c7d08884840743dc444946f111905560aa8686840315f40bfc01b009e0b5416993d882ab0b4c0aa817f1049075e3ee8239105105fe41a8265009a00f401c804f050e0a8410c4155807200f41f6886c828712dc7ba84b481d3012c02781ed046603a20a0c59b02fd049624f8b0a8143197420e8009085d0166079860b0d0618e2008c0fb00b203c42c184af00225134103814305a6252451f85ff139e401c8ff870d26022a9202cc0a1024a4e2430880591f52080a050c011028202847d5937a8143050407880a10022050c07d8a3d12e624b40d9844705a626b20a0c14305b612bc078944d01420044103842d05224caa092c4af01e25134050801102864dc4103812501fa)))) (q (q (q (ReplayFast.packedGroup 6 0xd3403f8c6a832f0b7c9654121824209bc6cd41159aa2045472040038bd20b6c148835f286e50d438c8795063a0c6c95980b1032e0dc400141cb8bda17f414882db082a072a113c01512dd08964bc899504430de41a6848915d2475a109c55b0276483c0f541ef842607ba10ec5a91e95045e21381170246046c612411798aa045c6a541118222188210cc60d0a01033607a80cc842b4664766420d840e031649280c5125506a62d58598824f06a484f40a781c2083405381270a8a065c1b8848c84270a9c62481f318a9083619a930e840729f453d92c513f1080625d85f304a62a2a0aac15518ed07ee8ef81f083eb091c10e41f186ae140a0f7cde71c2607d4639418b9b6e062c72141d78c8a22b2096c491025902960528b26838b0df410a40ad86c602b2034c64d00d1068618281a0826b04d40b4401d88da00720c8c19109d1050e0e88142838715fc1a1837d0765068e17682e51431060e2828536800f001c0c182cf139d060e0038a5714e6060c13a82d50be22c6c3d08ebf03462adca0091bf1425068e9b884c11512411454c4007845a060c13a81a3149616440e187a90eba001c2db41c3963a1322003c00714960fec2c880fb1446216c13a810f13da0b6c0f787190a7613220d1c22d01f6060c13a82d5021e068c4348a2903861ea43d087ad0eba1d3c7728693038a001c1ff81d703de0b6c4fb41ef86360c7c077819524d1075e2c7858d035e29c49b883090982357c532843d14d107162db85411f4e27da0e1cb1d04f9068e116859107f23e3c15c878109061a3c58e800101fa27120c1c0fb05aa10241168a5b156a290c9ea8a771f1e19143c1877f0e62060c55a8a5b0d0e1a2c305937109824dcc5468a9d090e10542708347069a000455889d321222aa42228a16830708b416a8ab51f1e1dfc39880fb1486043c0f681d1030601ec10983671cde121c17090eb1579060e5fd86c1190d05fe2c6911682f717b417082970fa5057e17081b72779055e17a8379092243c42e585bf0b8a17343a941458c860de42f040c785b60a1c9b14079818611e2006c00d241501a621082610aa900f61be85d080774fbc17c8078803f0df4789855c802b00f403485a90c92290c3418207147e0054335803b05aa000400f892b13561f5c51d857d0b3d00ee0348391007a290c00a866b090e1a0c1038a3f0b524dc42578a2f14522c1c16a80010bf60dd401d892b13560f1c3cd944f0fae28f42828951147500563418207147e279400a817b0612357c16a8001147a24ac1eb89aa81270354041403d80d2031c517803d0c9e131a01ec0c7145e4dc4041864f072212a424f8a29146a024c20d803d131e28fc0ab85f10289055e82487a90e5e1b141998430807b17a401e40c78c9e055c103801f146a031c823848901e228a20abc15701060aa400f8a3482af28fc30585770c9e16a41c8830915c603c49b98a35012628a4243833b26ae0f1451e4145800226aa034c069028a0f9c305928702f5051600f8069028a28f42d4860b250e414c1c884b309d6106c2338c33283e485a0a2c5a900d2414c305928709ce0514259841b08ce115c7949216828b05142d49397145d0516034860b250e057a034c0691486081c16a904f05a624ac51d89ab0fae28fa034c64f003e28d41038145148628a42f4904500d105161038a43146a03c403480c78bd24f1c0414069945e4e749b8806914860b4c04cc0c70b7501a6103864f072217a45179371273a0f9c0498a35010628a401ed0490f421d3c23b403b8ade1d741a881fb2671007e1c8803b007a051452182d3093e01a43358649083a155444780fd003e0a8c20e842f00423acc46a8a130a6202649b7406985aa127c447841d01fa16a4324904f085e10cc196846f22aa3acc0ab804527023aec33a8068828b107432483910c16051434182d3209e0dac8c241458076290a01eca4301423baa01dc0fd02fe051404189e50076127c06a8a2e807710748c2873300760c4c01e825b02b6184c9308278828b051407e8082828b05fc0a28207135617a44f28ec90f4e1bdc3a6828b23720dc42ed417f81fa04940bdca2f02bf020c0a2c0d513c9050e11c80e882830e2453041298b1e080a086c6830fb503a61238004815b0db41b88e90814738946e480ad17e1027612b82b6812308cc0024017802e0d9203ac01704cd017600b81c480ab005c0bd4051802e1032027c0170535013600b81828097005c1d54043802e024201ec017071500ee00b886a8073005c1974033802e0dfa015c0170055007600b805c803715aca1340198b060a7a00bc03b0036013402182d300ea00cc32f801d009600f400c80170072013c207868706fa0144126824f037e16ac77380550252157a028c37d000a0b3c02885d110a608e43f2403b8036013402182d300ea00cc32f801d007600e4027854b0aa6161c34392f5000a08940284043904a013442582cd008501d63d784c4808700cc026865f003a012c01e803b0072013c208840f0d0e0df402192f5000a014411085ab1dce40c424382c310ae068c42940518fb21fe41178810808700cc32f8687003a012c2078411009a013c02180510b5609341648075000901461be803d0072070c1fa885710a628f424385f10b1e15b48e9404386fa00cc00e83f7007a00ec2d181c309fe215c42985050085) (ReplayFast.packedGroup 6 0x65c0438aaa8197031416a88c3036e00941038255020e099404381df11f9031616a801904aa020c49e84990851028634185e680e7041c0508073004a0314083896f04660b5412380050d062912039c96f0b2608cc16a824704ca193c32f82eb000a1a24065807302162bfc3db94828143035c08382d5004a0284498892f0d06128c82a40a1820e009405080c5911e2922050c0a10189035e08380d701b74b244f240d7820e032e16a892a818b041c52240bba0be14fa039c0cb00e602ec06281ed02862b6c32d8a55053e5222039c0c50196036c30185c903da050c0d982eb0176196c039870f056e035a039c0db0bea01cc0d982eb0ae2163c320875d1d8608c43dc83730b460fdc9f040db85d6163c7a887b70dd6076403982eb047215c42c78f51038e10ec3ce87b70a2e145407786eb0eba076c21c87b88177031456d858f0176287496493fd13b20b1451e40bb83da050c345807305d6163c30680bb01b6168c3ba87b7237e0fcc7a940db80e60bac25d82390ae2163c32089fb25924b9c30193fd15de26ec3db87b5038e112c516827b0af21bac20983e1072d02ee0f681430d160bac11c857101b627ec3018aef0176071a065c0c500e62b6c17584bb0472163c320819b01961edc8df8f530c02035c50e89fb140a036e7ba818321f9035e16689e4819706cc37588b903b501ce0d982eb097615c42c7864100e64ddc3c0877f054a3afc3779475078651ca039c1b305d612ec2b8858f0c8201cc3db947507720f0415286f11f5901ce0d986f31d2e0eeca3940638ae208e430182e7038e163c97387b70eba1ee41b787bb0d261bac9648063112a2bbc18f81b9036a0a3c14680b30d2e1a8c36a807302a1031650792c90002272a061c239025206f400c80bb8a0a0a143034063847215c42c786410ede2bbc973860305ce0a3c3db90950dd61d742df889525e61ee405788b900c631e489d40a5850e067a050c68303a2099411c80051d76419402c408b84aa0be415840878afa1d8416a8647083a04048c286250c5a073c7a6404785e64afc76a876a804b009407d82970102011c13280250bda28fc16a8011125628a411c85710fae16440ea8a3b147a168430889510a0a46dc4f24081852e011c012808703a202049b892c1256246944b34081804a185c07e8297010e095432285ed0116406c0508081032a03b40528395047215c40ea8aa281033b5c7d08343010210d2050c08b04ca0094023808703a200442d0861100de0282045c265008e021c0e881b704aa17b404585a10c2202844a88505268628042fd944f0f2a3b4c15a40a1804a185c07e8297010e09543228195014202962f68a89154a17ec20a86fa8143021c3eb9327141d022e0238025010e074400882650c2e0d7407e8297036e191415685ed270a022c18482a307a602845568a73151217fc1a68e3a814308e42b8932702722842045c98312ee26344bf89750a92262a043c047004a043c16a80fd0fda25044a4937912164dc449e81cb124901be76b833f03f5011e012810f0bda01bc2fb8297008e095424b82e1237614f437a871704da0c6c0618322808f0b5402382cd018a01ba023c2cd008e01bc04580bb010e279406b91210afa4eca045c06f278a25bc0238025021e022c4f2915f04a60b9c21b8043147a3ddc3da8dab0dee09fa045c06f052e17dc2f689e504a60b9c8679121045e1ed411b82350dee1d3413f8ef1289d021e03793c512de0a5c0238025146a142451e808b008647ac04389e4811701bc0238a3513ca4e8c043c35504b101be16680f6808f03f4012c5ed004a185c0378107083a10bc22e8265052e0284065808701060a8c02384ef08fe10cc16a810508e2193c0528ba119c632745fe84850226499c3ad820919c21a9c1ce83490116288a052c0830c9e191c8b286b30d721af435f871501b6121421b8d5709723acc8aa80a50226318c71f83e907b60f948368b3d043e04d47298e4f1c02062433440cba19e03da043c41d085e11c4327865d0626196c28d8e5b19ca021c24240a1820e020c24382a3061e085c08a406f80de185c012868880df0094041861704ca0b54166904f032a01bc555894f0fae05fa037c083208228ec0658a3e804b0b3401282d51292020c51f825505be47fc17e8aa50e1a15f49808a12804b01bc012850f230a430c2178435226e107c0508673209e0d12050c4b30b4e0b3432393e50cb6167a012c06f004a15f4033c50f03590096050850f05aa020c3238761059a009489b804f0b3e019c2d486712716091c08b406f8a1e0b5404186470b06461480d82cd047a009489b804f0b3e01bc03385a90b4e19c4072938b022d08f6166850f203646142c186470cd619bc2cf411d8836143c21741118222309c08e8d5083ab17e409c41bd85c2468a0caca95040e0b544a087d7153105fe1038a4705be276c4ab8ac523fe291a0bdc2e100b5032e12480ca829b091c28f80048123091c04841398a1a05fa08fd3c10f010126170858f2266198c8d5831f06361dfc1bc819501de16d42db8515009100660cd80190711032e4a2811f0bd6144c269817b05da47b48c0917f1da21f2c3db87b3047e08f414b8ff71da6245c26780cb0db606f40a68139056d05ee45d817b117905460a881d4849308e43eb8513230204a417688c8845f3efc332407f85ea)) (q (ReplayFast.packedGroup 6 0x182c0a082bb0c1606c416282a283630b140428d5d022639120d7c0fb010506b6129935083472bdc010819f95320bc4544419ba5820012074c14701d1049e2c88ff70eba133c2d9934502920fdc1168126832f2a944a4880b022900464bc801104050656008870283130044229405f8022017a0c1c011066d05fe008840081c70044071417b80221302013c011004d05ce008820482d300449ea40978022025a020c0110081058e00893f482bf0044a4741518022297a0a5c01113b9051e008891282870044817414180221a2a09ec011155104e600889ea826b0044506413380222812094c01112c5047e0088a2c823b00444dd411580222ad2086c0111539042e00888928213004451940ff802226ba07bc011147103c60088a1681db00444e940e580222ac206dc0111579035e008896c819700444fd40c580222882061c011148502ce0088a8c8163004452d40a9802229da052c011132102860088a6c813300444d1408f8022277a045c0111385021e00889c8810300444a6407780221622036ce0d02263512033c88b24b6051a032c0b100a61e22015c2610055016e318918480b30044343405386de0dc4032403f8576023a01dc001006b004416b4025802203c200cc0110d0e07d2008c01100320b544a44011806a009410387cf002100d616a801909410046008801905aa24f200cc2d30022006401a803f0075011e2788070807f01dc4ea403b951e0b4c3e78046806b0b4c00880350076014c1038025023a273a01dc2d300a60b4c1668080806b004401a803b05a603144df403b85a6004401a82ad00760264103802505aa4dc401f91a5133900d616987cf0c161a0c0b182d9209e00d411c8059050a26fc1358a84806b02844e0401980320044169803500b61f3c544405b859a035a01ac0350106273c01282071512012604d8b0a806b00ec036401980020b3400c8035004a030c10340358002197c01a40198cbe006411c8571007626ac4e281b7033646ac1bc8049136626e40e189ca808f0b34023403585aa291449589ab01b628fa00cc2d50069004616982d500320044166892a8023006400882cd147d004604580a50032004421b803b047215c402d80670c02163c7a981c70f6e1eec375875d0d2622543dc831b063e0a5405982cd146a457c20a8c7902121cf4099935c80cf0b34522405b8022029402d8a4501f6021a02dd2c905da020c07d89e48033022c00881730116004405282d5007600644a48a99156e28548cf401981160294008843700b6006403b405b84aa0b5401d894f102a2502008c0a505aa182c341901b0ec2413c0b1854b0ad20b64829848700a602a40418011021a016c0338aa480b70b5401d84bb00b624e44858941129224941bc859101b102a6305868302c60b6482782d5015203544924053859a1a0c827901b05aa28fc0658a3b0a1e014a054c03b036e016c54a882714a502964e780a50a1e1a0c80d904f035902964e782d5123a10dc4ea8019059a26aa045c207004a0b540458001123a0b3406b93271339022e10380251f0902064d38025146100ee07e803a80ef2adc11c80a51431011e4d88025149100fe06281e0807700fc01d93dd239a0b4c8c2858305aa011c8aa8eb3083a406c2198343067a4a4c2078169060500ee01f804704120fdc08382d505a6022c01d89d5156e29144a78a790b2201da01dc03f008e160c10483f7020e0b541698083280202040548a3f129229cc24d803a810326ac48e829f139d00fe08382d505a6020401f89cf135626cc48e819b13a900fe040810705aa011c01f894914ae2adc51f815f14e500fe023808b05aa041c01f80810152291452e894f14f2467c26e94488153041c041808b008e163c05487b90efe3afc8159453145102a608382d51256178c492408185a602a40408207004a273a040c0a9020e0b4c04080d7840e00944d5408181520b4c04580470c8a035c0db82390ae2081c04089b9136616447c78375023d035e05482d505a6081c040891c8153041c16a82d301161a0c9e780a900424612065c9ab144628ec4959005044d02a651f8683209e25244e780a18c161a0c02d8aa4807f041c16a82d30116011c9e68b070452009412a919f040e3b9401f86830c16413c58082c7154900fe16a80470452022c16993cd020e2c1c0128207035e1f3c8cf8fb10f7608ec1c49475007e4404533407780ee1ee2045c2cd042e0b6404586830c16058a045c2d301060b3416f82e5133200944f440878346020a039c1d31425011e023810700e626ac023810701fd011e2528edb008e0b540464047911e3b6c0398047003200044ea40479db6129404180471526035450940479db61294041804709322a22023c047142501ce2528083018a041c1328087020e01cc51f80c501423b6c039838704aa0b7c04581410b0602a40db82b70e1e3fdc10a8aa481530b540398948811703140508107094a01cc054808b05be095416a8311085a0adc3878ff70dd62a944a486f91d9a07741cf8d668117022c32d858481530b7c12a82d504ca06c409e82b70e1e3fdc3758aa512921be476681dd02960e7c694408b818a028408382d5094a01cc8278a3f01062adc4a48aa50196022c2eb80a881972adc4a4817b15490316012820680e7223c2528edb00e6031408382d5004a09940658207129e) (ReplayFast.packedGroup 6 0x7c012804f008208e40ac8172809f00c40d780230282185c18280250a1e038c008806b22b60384089806d007a0b9466584651c1d00f64f68a07090603c2018c2c9009d007e08781ae80230094008814100460b24123938b00ad004608380fb0106004407d80bb244a169c0128021060a038c0d882c50b3a072401e857f25fe0edc30b83910c9a009403482bd0206038421a803100ea07143fa81cd019e40e40ba8171003e02d4029807b017a100c39e873b0e921a8c59b80a31ce216c468f81931b5d02f611c806c817700442d3859d009f03ec0278083004a000405289671216257c172809680230aec0d7810f008212cc008404185920104019c7cf006501ee04680808083010405e8022808303ec8a880bb08120b240278aeb00f6054c02b800f00b6010471540bb836202ec33d80bd8f9e050205dd151059216a412385590a960b1407d94050dda01ec26181170cde0eba05cc2111e024a7204bc5f126b501ee012814704720232027c1ed1efa009411982bb035e10ac04881af021e025c0f681b1004a01ec82f906d22a2169c91683e507c6008408180250b26526c15f82bd08a2130c21a8569009e18ec26a850503ce16d40b5877f0dde0ba40ff4097804a0b2403c40918002009203cc1ed012101ce0e780ec80df17a40c4406b860a0872030c02327390036017800c806706c404b402580de28fc162802500660b945094033939e01bc08a85f100c21e9c37b80b900e61eb434987a10e9e1d343d4872f004a01ac51f8a13050e094c89481ad1dc20c6c0978131031e00cc52b837700f21a741b490e101f100ce01982c9032d02e608a85f100d6120c52b8a3f00660b2450991032251018608a80610ca501ce50990e3004901be0358025055a043c08a8a1300e643247d880610f5a00dc03784830066295a037c11520322a92012c06f010602e49b8898d010603ec04180b9004a28fc035811500c20fc453940b9810602e410380fb017902e63e7806f810601ac08a8a8900c210540378a57090602e455b848b1fe61a443d5865681730454035806f14ae120c544841508e200940cf8ff30d221eac08a806b0906018432b406f951204540198aa50bde03ec51f8a1300d6256408a406b942601bc03590e3010501be07e8a9880d72a64509810700d601bc0a093d280df0494035c05900d60ab4775406b956e045405e8a3f040e2bc409589ce80c304542b98275154a00ce0258fa1038600cc76b81a7068601840358559086a1de4316801d075a30a405c81e9037901860e18185006601842ac806a80c30d0c56c806e80673b5c0ad83430afe422421080330765008e0d88f70801f003c06e860b0cf6169c3028fb700c20014614835d017e008c05d8a6512fe03ec0aa82dd145d02ee05d8082817f003c06e80211511018600780dd1512003c06e860b0c0a08cc4bf4023816e451a007c0dd0c1619ec2d38fb706ba3edc0118aad01ba0084305909b1f6e008c0728aad01ba0084305867b0b4e06042ac800f017e48e403094650ea902fe06e8fb700462ab4010818101060ba42218e7280c329c454b9357032a18e403590690c69003e7db80e5155a15b4305867b0b4e29c42c5854b0c922dcc73480611bda07cc0fc81fd000a16d4640877f001e051491c8a9680c33a7c7db860b0c0a404a011c18101ba182c33d85a70b16436424386051f6e008c08a80a900420d3405f8e6900c214143cc87731e8e1ce43c18393010204ec2da8539079a07f407a413b8b4e152c0f981f71bda084c64040cd8a0e04f205fc0dd0c1619ec2d38fb706b9008e06e860b0cf6169c7db835d017e0604305867b0b4e008c53980010355008e06e860b00463edc8c293e5021e0604302834d1a022ddc0b6863d1bd9008e05f818101ba182c33d85a70c0a3edc0108a73069a39a474f80cd1f96008c07ad0131bd902fe0c080dd0c1619ec2d38fb70a0a068c1a6835d1cd2066c31b80210c92182c2d3835d0a9603d40118ded017e04ec27a84e51b9a132c740402383e607f40028023190106ae13489b883471414539802100c1060606e81810042182c302867b0a9615640528fb71316169c4bb819b0f321db43b290d9090e0d343b9873909c225d42c5856d1e8e1e0c2d983f7034601ac4c441a38bde4c1c8c1419b8a0a01820c0c60b0c0a263206ed0d9095a020c86c84ad0c1619ec2d38605017502b657b84b11cc5029e07d803480ff0b14261405782820012008d0a5287e16a4305922d20be162c6af84db20fe0fdc61480571a66066c1a18f290a56004401081a30302284c0f781b70159004626d905f01ba429408b863b03560a841328001014e01fc0da801083570b24960419b830e50fa090c1210bbd00460088a2a811b0564041808d129e066c0d582c5041906ae20d860f08ce15e48c2892b208225020cdc94f123a034c4924159811a192404181590aea09440cd8949125615b400082df0355066e309841b064d0566309814102b2025c7b8819a82b3056401a41ab835624720e7c9b3090627120e5c0d5137d02be18591508027004c05784d9166906f6123819a813b0bbc374809c83730e3c51e41b7844a26020dac8ff0442239a03fca37150223ac4c38a6b00fe2a82056c1b511d5014e2308053015a3a8208bc1170105044e6a481131c2106d606a8a808367044c6ae41b1835e))) (q (q (ReplayFast.packedGroup 6 0x281a019cb1d1389005600887a90f4e1d7437f8f8f28c208b411389c5130616a41849371037e281c1118a7f05b6005200dc0110069005e2c88001002218fc1bc8017163a20ac10d94b1090616fc02789ab1396012c7d0891d0a0a296200bc001002200d43d4801b002e013a00dc1d10eba1cdc39783790b2215b408783f928c2159424183a1074a141419986c107960f2424383472702006c2d48309006643aa00dc98b0036478c4c44017800200242c387ad0d261e8477287a70dee00442b6803f26e2005a01fc001001217c42c387ad0d261e9c37b80110ada00fc51783f112fe06fc0638a00807f1e843a783790912475a00bc01712ce0fc44f24033a87e050200bc5f1070625bc99780c6802b1824988400d81b6001e00380fd01e2003404980b2800f043400680b301e2013c00b8227002a00340a080a501aa0b6c2d4810b0c160084027808300be0c249b98169081202a45af859107aa000404081bf000e088c706815324b609c431780df1cda2d74032401781e2030c11984d7007d005607880d501860054041805f014a0c2416d804c802b013c06a808300be05a420480c30b260ddc2b78b7901b1003600a840902d20034028804f0ade005c029804701060c2c01982e501862d7c5e280a4808f003405280c304660144078804725be057c072405386ea0ddc050404780a200540b4800d0812005c029804f0ade030c05480a501e2043412b8233000205745a2804680a712b432480f30aea0d649ac4017a7a6050402d80fd093e395408280830616027c00b8e3c806704d402a80ca802b003402f80ae801b00342ee8162801b003424f806116160502006c04f002a4dc407880a90106014408680530002095c16d837500664e4c285870f0e1a1c4437a87370dfe1a441b3847b06f601f42e085c7083240340d68283026e034400640558272055c06b405389220432028c0f1050e00fa027c0b100a2013c52e40038bfa0a442f4825705b650d4001835f286e1bf438c879505060c74959818d02622da2028c0250022288c028803d04ae020c16f856d00a6421a028c0fd00a2015ca5887a11dca0044511800100aa48ac4ba40578022288c2f8800100ab25740e782b280a30144029c5f1099101469b88a4d02f600445118a4f12b227b2027c025029e014404180fb009d0146027810700a251d43d9868f000202c458e89b280a3124c527404f93da288c058809115e226ca026c40902d239ba00fc01f0ca5010616f908e807f00040764033806603b201ec083004a0044078809113ca267416f856d007317c48474033938a04b44dc40318be22672014c0cd01c9007630881f0802f048c08d8c26801300a40048333066230a41d64009807200a411682c9006615ac0048505090203fc04782e110ee071c3c185bd0e821332004c031005200241208243003a00e400b80590c6900260148017006200f401f800902ba18da01ec039005208b416480330b0e1414028909f06e64c743fe803c807f00c4014801702ba18ea01ec56b097612042da80ff0252075c3bf4039806203cc164804b0f9e10bc20980ed13560ca44ce8535137d00a601c8017006615ac018804b0b0e00f40df81770b4a07ac0b2916b02920694014817909fa141401f8333041e13443a08783008219241d88ad7011d01062ba8566807f0cc41f5857503e100f601c8017006200cc0258587007a06940f1803f030e0cc41d983eb23b6140c195813f01ce408a01fc1490666083c0948233000a002401f80410a0a1b8c10c85570aea0c92020c56b09a2465c9bf403fa2d609cc2344039802e00e401ec25d10860cf42b180c900a900260048058807305240188033007203cc21a8333041e03b201cc031002e012c292803d007201640be403d8a4a10bc01cc46d00b2222c31b4017859200c42c3860b0c1a00e4116803d01fa42941c0805d2166005c08081050abe0c3c95181eb09da16b201ed1370062183c30582c900b200e411685d30c562fcc59185950962417201cc0310c1a182c164803303a2016400281e5226e11b43158627009a4e7c1868eef1bd22fa47228d6d1cf636fc07780ab0a2a204a019c04b139500c602589cb0ad62744289804b00de00cc83884cf066605241d6825d07ee08b42dc87830f021d343478030806715ac28987411fee1e9c3cd80318ca64acc04c402d8be604f2009c1d10472001475d80350022419401682d901f6020c17682e5024206cc29f89a5062a02dc0b392fd24324a8c1498013073632ba016c1d1047200140538083006a004475d9065020642b46b68be919e203ac29f81210262030401680b702ce091497e92192546062c6f481911b7e022409b90d68057051c0528081018603c40dd87df0ae20274072402393c6266c1a989fe803f17a414e4011803e3df416480fb003e00cc00f8ebb0046050400880250a1e16a408381b10c9a00ac01c8551007a05bc018403d804a004400f810700460504182850f1d763ea401581b10072154407184b3039216a4115819d0172093c03f863a807319342f280e30966072418285d10baa00e416280670106044401f8073050e00f2015c10701c612cc00f8ebb0046050400880250a1e06c4326857920ca00c402080770ba206a41c2855504be00aa020c1b10c9a22d418b81a08063059c31d401f820e00c40d783050592) (ReplayFast.packedGroup 5 0x135c52080c480570014000800b002208cc0f680150305008e26b81b90211005606184d701e1001600a81ed0016001400880070c22168401582330002002c00484d70185001600a82e303da00040028141010a0a8c03c8e4505920c32002c01505c608cc0f680010016183402c8019000a0ce40ae86370a0a008c14380fd0159008e047808b001218040a881c6802b07b4000800b0266032c04c8015018a3d8c3d98ed3245604e41648018802b002c0008011000e00842d08139002a05ac296801c802f0b740dd87b70f661d747699461071a010a00ac1bb05ba149c3788ed3071a03b2005c001006652c400b87a11d7e002c97380fb002a123c4f24015814e0054027803329621ea42b680170f423afc00592e70096283c093851301fa03ec2ec80230092282a00ac0fd002e00cc00594b10f423afc973871f140d002e01f800b021e005401994b10f4e1bdc3d68693002e16442b687a90eba16d40b083fb07fa28640d68287225200bc19081930b5d002e01f8033014e03f400a8a9f29621eb434987a70dee08cc0058483009e03ec2c38993148a06fc0638a18801703ec07e8015153e005c01994b10f421d3c9ab83b7151e2914005809b033100fe00a89d4806703ec01d80170066005400085f1007e010e004804e807f1c7c4ea40338be217bc00b801501fa043c54f8001006626a44cd92e70f6e1d74164891b2892018a019c5ef0be200044e383410b8616f42c8856d05ee070417087092376246c7a985470e5a1dfc00485810f6e013c39b83f907461b041e583c9090e12541a390251379005e00a80fd002e2a7c2c78059006616f42f880010026246c1648009135201cc32a4033809a005402c80fd002e2a7c2b694b10f521e843798ebf25ce00cc01f814d1ea6101c7bc82c90c02011c0218f7502d6259429385d88087457c17b897c806703f400a8017153e0134019801501fa005c54f80fb023100cea5887a11d7e4b9c7a986010066010c4ff404d81fa005400b8a9f009a52c43d08ebf25ce27d2026c5f1000226da023c98505ee28f201fc0fb09c500ce2b692511ef2282200bc00101f6005400b8a4513562c743d08ebf25ce279200bc01500b215b415680170002004c01a8033273e00fc17b940c807f257c4c98af112cd00ce08781ed012a006c0278483191e1b04600401b83da13cc2ca4017800226e458e87a11dca005488382e105b627f200ac0fd0022017c0008015002e26e451485f1163a09543d08ee500e225dc9b88a6512b227da00bc05f14d10056000801101fa005c00d80330f4e1e843d680150dee3b94349804f0b0e271451a85f104aa01c44c181bf018e)) (q (ReplayFast.packedGroup 4 0x1e005800f000e0034002803d01060b94076828725724e4c3868ee50dee1c5c052831b047202042c381bf009600b4063400f8016001c0618005007a003c02789ab01060b942f88b1d07060a1c04b87a70f5a25bc04686f70d2606fc9b2400f800a00f411383831355002e06d8007000a020c2b689d5148a17c40204007800a0044003805900260b2404640078022036a002c005000e017c02c800b01d2000407680a504660b2400a40078016003c07d80c30016001c07d800d002f178c078400f81f600ea003c1d1012a017c087805900350016005800501b603c407d85e301850016002800b0032001c30892870149001e00c8005002e002c052802100160044003800106124a1c007820b004e052c151835d068601147324019801600440038005002e00840a0852d01fa050c00080190b520c2406180f101da02cc08682db050e182420a80232146007409e816b0401008e05980a902820d74072834d1c7600d4317804b0052399a00cc0050016029200bc00b26e20292002c001001608cc0028011002a03b2002c00503da002c00c82c90185001600280fd046607b4000800b00b2006400b937925620a148138206802f0b74047811d010e005ca3b4005805600141198001001600bc07d81ed0306047c0118138805f05fc0f682ad0306) (q (ReplayFast.packedGroup 3 0x20c00182ed0062101a003c001001a002c00380050106000c176800f0012101c2498a06801317c4004400f801a000c00580050106013c2398a06801b000400580030ada0014041854f0f661a3c00f87cf00060014041800b01a6072a005c0030016005c061400b820e002c0018007026a178c16480f68017002c16480068017000c00280832082030a003c00b000e0202005c0030cbe00ec02c82c50025001e0028003011a197c00080590025000e00080050106002c01e82e5001e001c2b68039000a00342b6803d0106208400189d1002201cc01b89c48023020c09281ca801b00f40418009011a0abc34a834f0651) (ReplayFast.packedGroup 1 0x4a001c00680050106000c000849b093227dc76d8a0080030004006800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29332 : (runProg 6 (evenMask 217) (s29332,get4 s29332 0) p29332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h32 h48 h64 h74 h77 h78 h91 h94 h96 h100 h106 h112 h120 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u75 := (R u11 Z493 11)
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u80 := (R u94 (R u78 (R u77 Z681 77) 78) 94)
  have u70 := (R u94 (R u78 (R u77 Z686 77) 78) 94)
  have u110 := (R u94 (R u78 (R u77 Z688 77) 78) 94)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have good : Claims4 f s29332 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4198,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1151,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1151,Z1151⟩,⟨Z2046,(R (R (R Z6880 u64 64) u70 70) u110 110),Z2046,Z2046⟩,⟨(R u57 Z3011 57),(R Z7639 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z302 u3 3),(R Z4634 u120 120),(R Z302 u3 3),(R Z302 u3 3)⟩,⟨(R u11 Z1358 11),(R Z5792 u120 120),(R u11 Z1358 11),(R u11 Z1358 11)⟩,⟨(R Z2342 u110 110),(R Z7021 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3263,(R Z7802 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z5048,(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨Z1573,(R Z6118 u74 74),Z1573,Z1573⟩,⟨Z2663,(R (R Z7157 u64 64) u74 74),Z2663,Z2663⟩,Z3577⟩,⟨⟨(R Z968 u91 91),(R Z5281 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1905 117),Z6702,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2786 117),(R Z7474 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4285 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1176,(R Z5508 u91 91),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6900 u64 64) u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3078 u64 64),(R Z7666 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z334,(R Z4680 u120 120),Z334,Z334⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5828 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2440,(R (R Z7074 u74 74) u80 80),Z2440,Z2440⟩,⟨Z3359,Z7835,Z3359,Z3359⟩⟩,⟨⟨(R u11 Z724 11),Z5087,(R u11 Z724 11),(R u11 Z724 11)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6322 u80 80),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2694,(R Z7403 u80 80),Z2694,Z2694⟩,Z3620⟩,⟨⟨(R u68 Z1006 68),(R (R Z5323 u91 91) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1945,(R (R Z6737 u70 70) u74 74),Z1945,Z1945⟩,⟨(R u117 Z2843 117),Z7495,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4360 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1209,(R (R Z5569 u48 48) u112 112),Z1209,Z1209⟩,⟨(R u11 Z2196 11),Z6957,(R u11 Z2196 11),(R u11 Z2196 11)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7702,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u11 (R u1 Z389 1) 11),Z4918,(R u11 (R u1 Z389 1) 11),(R u11 (R u1 Z389 1) 11)⟩,⟨(R u77 Z1485 77),Z5855,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7094 u64 64) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3424⟩,⟨⟨(R u65 Z849 65),(R (R Z5165 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1746 106),Z6462,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2729 53),(R Z7426 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3696⟩,⟨⟨(R u117 Z1056 117),(R Z5386 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1986,(R (R Z6791 u70 70) u80 80),Z1986,Z1986⟩,⟨(R u57 Z2917 57),Z7540,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4492,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z5704 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6986,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3232 u64 64),Z7730,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u11 (R u4 Z548 4) 11),(R (R Z5005 u48 48) u112 112),(R u11 (R u4 Z548 4) 11),(R u11 (R u4 Z548 4) 11)⟩,⟨(R u32 Z1557 32),(R Z5998 u70 70),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2609,(R Z7122 u74 74),Z2609,Z2609⟩,Z3501⟩,⟨⟨Z911,(R Z5204 u120 120),Z911,Z911⟩,⟨(R u4 Z1825 4),(R Z6600 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R Z7454 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3763⟩,⟨⟨(R u94 Z1104 94),(R Z5419 u91 91),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2016,(R Z6832 u70 70),Z2016,Z2016⟩,⟨(R u121 Z2942 121),(R Z7577 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4230,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1156,(R Z5483 u91 91),Z1156,Z1156⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6887 u74 74),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3015 57),Z7652,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z310,(R (R Z4656 u48 48) u112 112),Z310,Z310⟩,⟨Z1396,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1396,Z1396⟩,⟨Z2412,Z7028,Z2412,Z2412⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z7814 u64 64) u110 110),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u77 Z644 77),Z5065,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1599,(R Z6138 u74 74),Z1599,Z1599⟩,⟨Z2668,(R (R Z7162 u64 64) u74 74),Z2668,Z2668⟩,Z3589⟩,⟨⟨(R u4 Z976 4),(R (R Z5292 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),(R (R Z6716 u70 70) u80 80),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2805 u120 120),(R (R Z7478 u64 64) u80 80),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4300 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1180,(R (R Z5535 u48 48) u112 112),Z1180,Z1180⟩,⟨(R u121 Z2126 121),(R Z6937 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3087,(R Z7672 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z341 4),(R Z4694 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5841 u48 48) u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2444,(R (R (R Z7078 u74 74) u80 80) u110 110),Z2444,Z2444⟩,⟨Z3378,(R (R Z7839 u64 64) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u77 Z747 77),(R Z5100 u91 91),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u65 Z1692 65),(R (R Z6346 u64 64) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z7407 u80 80) u110 110),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3644⟩,⟨⟨(R u68 Z1013 68),Z5332,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1962,(R (R Z6746 u70 70) u74 74),Z1962,Z1962⟩,⟨(R u117 Z2847 117),Z7503,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R Z158 u3 3) 4),(R (R Z4393 u48 48) u112 112),(R u4 (R Z158 u3 3) 4),(R u4 (R Z158 u3 3) 4)⟩,⟨(R Z1231 u120 120),Z5585,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2216,Z6968,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7706,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4938,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R Z5864 u120 120),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨Z2575,(R Z7107 u74 74),Z2575,Z2575⟩,Z3469⟩,⟨⟨Z864,(R (R (R Z5174 u48 48) u112 112) u120 120),Z864,Z864⟩,⟨Z1770,Z6486,Z1770,Z1770⟩,⟨(R u53 Z2736 53),(R (R Z7430 u80 80) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3727⟩,⟨⟨(R u117 Z1064 117),Z5395,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2000,(R Z6800 u70 70),Z2000,Z2000⟩,⟨(R u57 Z2922 57),Z7547,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4525 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1308,(R (R Z5725 u48 48) u112 112),Z1308,Z1308⟩,⟨(R u106 Z2272 106),(R Z6991 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3237,(R Z7781 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5029 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1561 32),(R Z6030 u74 74),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2623,(R (R Z7127 u64 64) u74 74),Z2623,Z2623⟩,Z3530⟩,⟨⟨Z916,(R Z5217 u91 91),Z916,Z916⟩,⟨(R u4 Z1833 4),Z6618,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z7458 u80 80),Z2753,Z2753⟩,Z3780⟩,⟨⟨(R u94 Z1120 94),(R Z5428 u91 91),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2023,(R (R Z6855 u64 64) u70 70),Z2023,Z2023⟩,⟨(R u57 Z2947 57),(R Z7604 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4240 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1161,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1161,Z1161⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6892 u74 74),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z3036 121),(R Z7656 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z322,(R (R Z4664 u48 48) u112 112),Z322,Z322⟩,⟨(R u32 Z1401 32),Z5809,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2416,Z7034,Z2416,Z2416⟩,⟨Z3337,Z7821,Z3337,Z3337⟩⟩,⟨⟨(R u11 Z710 11),Z5070,(R u11 Z710 11),(R u11 Z710 11)⟩,⟨(R Z1603 u96 96),(R (R Z6168 u64 64) u74 74),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2674,(R (R Z7166 u64 64) u74 74),Z2674,Z2674⟩,Z3595⟩,⟨⟨(R u4 Z984 4),(R (R Z5296 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R Z6722 u70 70),Z1924,Z1924⟩,⟨(R u53 Z2809 53),(R (R Z7482 u64 64) u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4328 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1186,Z5556,Z1186,Z1186⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R Z6942 u80 80) u110 110),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z3097,(R Z7677 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z351 4),(R Z4714 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R Z5845 u48 48) u112 112),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R Z2448 u112 112),(R Z7083 u74 74),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3386,(R Z7847 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u32 Z766 32),Z5114,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1706,Z6377,Z1706,Z1706⟩,⟨(R (R Z2718 u100 100) u120 120),(R Z7412 u80 80),(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩,Z3680⟩,⟨⟨Z1023,Z5339,Z1023,Z1023⟩,⟨(R (R Z1974 u70 70) u110 110),(R (R Z6781 u70 70) u80 80),(R (R Z1974 u70 70) u110 110),(R (R Z1974 u70 70) u110 110)⟩,⟨Z2878,Z7509,Z2878,Z2878⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4406 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,(R Z5683 u120 120),Z1235,Z1235⟩,⟨Z2223,Z6976,Z2223,Z2223⟩,⟨(R Z3179 u64 64),Z7715,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u11 Z499 11),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u11 Z499 11),(R u11 Z499 11)⟩,⟨(R u94 Z1544 94),(R Z5871 u120 120),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2583,(R Z7112 u74 74),Z2583,Z2583⟩,Z3475⟩,⟨⟨Z888,Z5182,Z888,Z888⟩,⟨Z1802,(R Z6492 u64 64),Z1802,Z1802⟩,⟨(R u117 Z2740 117),(R Z7435 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3735⟩,⟨⟨Z1076,(R (R Z5400 u48 48) u112 112),Z1076,Z1076⟩,⟨Z2005,(R Z6812 u70 70),Z2005,Z2005⟩,⟨(R u57 Z2929 57),(R Z7556 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z4540 u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u94 Z1315 94),(R (R Z5733 u48 48) u112 112),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2295,(R Z7005 u110 110),Z2295,Z2295⟩,⟨Z3246,Z7789,Z3246,Z3246⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5038 u48 48) u112 112) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1565,Z6074,Z1565,Z1565⟩,⟨Z2645,(R (R Z7144 u64 64) u74 74),Z2645,Z2645⟩,Z3538⟩,⟨⟨(R Z940 u3 3),Z5229,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u4 Z1838 4),Z6646,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R Z7462 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3789⟩,⟨⟨Z1132,(R (R Z5450 u91 91) u120 120),Z1132,Z1132⟩,⟨Z2027,(R Z6864 u70 70),Z2027,Z2027⟩,⟨(R u57 Z2953 57),(R Z7622 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4164 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4254 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1166,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1166,Z1166⟩,⟨(R u57 Z2102 57),(R Z6896 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3072,Z7660,Z3072,Z3072⟩⟩,⟨⟨Z329,(R (R Z4669 u48 48) u112 112),Z329,Z329⟩,⟨(R u32 Z1413 32),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2420,(R (R Z7069 u74 74) u80 80),Z2420,Z2420⟩,⟨Z3352,(R Z7827 u110 110),Z3352,Z3352⟩⟩,⟨⟨Z714,Z5076,Z714,Z714⟩,⟨(R u32 Z1623 32),(R Z6306 u80 80),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2680,(R (R Z7171 u64 64) u74 74),Z2680,Z2680⟩,Z3615⟩,⟨⟨(R u4 Z990 4),(R Z5313 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,(R (R (R Z6733 u70 70) u74 74) u80 80),Z1935,Z1935⟩,⟨(R u53 Z2819 53),(R Z7486 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4352 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1197 32),Z5564,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2190,Z6947,Z2190,Z2190⟩,⟨(R Z3101 u122 122),(R Z7687 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u68 Z367 68),Z4730,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u94 Z1474 94),(R (R Z5850 u48 48) u112 112),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R Z2452 u112 112),(R Z7089 u74 74),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3417,(R Z7852 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5141 u48 48) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1736 u42 42),Z6418,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2724 53),(R Z7421 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3686⟩,⟨⟨(R u53 Z1033 53),(R (R Z5366 u48 48) u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1979,(R (R Z6786 u70 70) u80 80),Z1979,Z1979⟩,⟨(R Z2884 u64 64),Z7516,(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4418,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),(R (R Z5690 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2240 u75 75),(R Z6981 u64 64),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3183 u30 30),(R Z7722 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u11 (R Z515 u3 3) 11),(R (R Z4995 u48 48) u112 112),(R u11 (R Z515 u3 3) 11),(R u11 (R Z515 u3 3) 11)⟩,⟨Z1553,(R Z5974 u70 70),Z1553,Z1553⟩,⟨Z2602,(R Z7116 u74 74),Z2602,Z2602⟩,Z3493⟩,⟨⟨Z897,Z5192,Z897,Z897⟩,⟨(R Z1814 u100 100),(R Z6530 u64 64),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2744 117),(R Z7441 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3741⟩,⟨⟨Z1099,Z5410,Z1099,Z1099⟩,⟨Z2011,(R Z6823 u70 70),Z2011,Z2011⟩,⟨(R u121 Z2938 121),Z7567,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4124⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z4608 u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5737 u48 48) u112 112),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R Z2320 u13 13),Z7009,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3258,(R Z7795 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 (R u77 Z627 77) 78),Z5042,(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨Z1569,(R Z6100 u64 64),Z1569,Z1569⟩,⟨Z2658,(R Z7152 u74 74),Z2658,Z2658⟩,Z3568⟩,⟨⟨Z956,(R Z5264 u120 120),Z956,Z956⟩,⟨(R u53 Z1885 53),(R Z6669 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),(R Z7469 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3803⟩,⟨⟨Z1140,(R (R Z5460 u91 91) u120 120),Z1140,Z1140⟩,⟨Z2033,(R Z6872 u70 70),Z2033,Z2033⟩,⟨(R u57 Z3001 57),Z7635,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4176 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4200,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1153,(R Z5476 u91 91),Z1153,Z1153⟩,⟨(R Z2052 u48 48),(R (R Z6882 u64 64) u70 70),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3012 57),Z7640,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z303 u3 3),(R (R Z4650 u48 48) u112 112),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1363,Z5794,Z1363,Z1363⟩,⟨Z2356,Z7024,Z2356,Z2356⟩,⟨Z3291,Z7805,Z3291,Z3291⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z5054,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨Z1593,(R Z6122 u74 74),Z1593,Z1593⟩,⟨Z2665,(R Z7158 u74 74),Z2665,Z2665⟩,Z3581⟩,⟨⟨(R Z969 u91 91),(R (R Z5285 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1907 117),(R Z6708 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),(R (R Z7475 u80 80) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4286 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,(R (R Z5525 u48 48) u112 112),Z1177,Z1177⟩,⟨(R u121 Z2121 121),(R Z6932 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3083,Z7667,Z3083,Z3083⟩⟩,⟨⟨(R u4 Z335 4),Z4686,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5838 u48 48) u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2441,(R (R Z7075 u74 74) u80 80),Z2441,Z2441⟩,⟨Z3373,(R Z7836 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z725,(R Z5090 u91 91),Z725,Z725⟩,⟨Z1659,(R Z6326 u80 80),Z1659,Z1659⟩,⟨Z2696,(R Z7404 u80 80),Z2696,Z2696⟩,Z3633⟩,⟨⟨(R u68 Z1008 68),(R Z5325 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1947,(R (R Z6741 u70 70) u74 74),Z1947,Z1947⟩,⟨(R u117 Z2844 117),Z7499,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4362 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1211,(R (R Z5570 u48 48) u112 112),Z1211,Z1211⟩,⟨(R u11 Z2198 11),(R Z6958 u64 64),(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7703,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4920,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u77 Z1487 77),(R Z5858 u120 120),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7096 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3425⟩,⟨⟨(R u65 Z851 65),(R Z5168 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1755 106),Z6466,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2731 53),(R Z7427 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3719⟩,⟨⟨(R u117 Z1058 117),Z5388,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1992,(R (R (R Z6792 u64 64) u70 70) u80 80),Z1992,Z1992⟩,⟨(R u57 Z2918 57),Z7544,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4498 u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1282 u91 91),Z5707,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2266 u42 42),(R Z6988 u110 110),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3233 u64 64),(R Z7731 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u11 (R u4 Z551 4) 11),Z5007,(R u11 (R u4 Z551 4) 11),(R u11 (R u4 Z551 4) 11)⟩,⟨(R u32 Z1558 32),(R Z6002 u70 70),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2610 u122 122),(R (R Z7124 u74 74) u110 110),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3505⟩,⟨⟨Z913,Z5206,Z913,Z913⟩,⟨(R u4 Z1827 4),Z6602,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),(R Z7455 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3775⟩,⟨⟨(R u94 Z1107 94),(R Z5423 u91 91),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2018,(R Z6833 u70 70),Z2018,Z2018⟩,⟨(R u121 Z2943 121),Z7586,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4234,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1157,(R Z5485 u91 91),Z1157,Z1157⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6888 u74 74),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u121 Z3026 121),Z7653,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z315,(R (R (R Z4658 u48 48) u112 112) u120 120),Z315,Z315⟩,⟨Z1398,(R (R Z5799 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2413,(R Z7030 u64 64),Z2413,Z2413⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7816 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z5066 u48 48) u112 112),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6142 u74 74),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2669,(R (R Z7163 u74 74) u110 110),Z2669,Z2669⟩,Z3591⟩,⟨⟨(R u4 Z978 4),(R (R Z5293 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),(R Z6717 u70 70),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,(R (R Z7479 u80 80) u110 110),Z2806,Z2806⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4302,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,(R Z5538 u120 120),Z1181,Z1181⟩,⟨(R u106 Z2164 106),(R Z6938 u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3088,(R Z7674 u110 110),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z345 4),(R Z4696 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1446 u96 96),(R (R Z5842 u48 48) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2445,(R (R Z7079 u74 74) u80 80),Z2445,Z2445⟩,⟨Z3382,(R Z7841 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z751,(R (R Z5108 u48 48) u112 112),Z751,Z751⟩,⟨(R u65 Z1698 65),(R (R Z6348 u64 64) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z7409 u80 80),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z3647⟩,⟨⟨(R u68 Z1015 68),(R (R Z5333 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1971 u110 110),(R (R (R Z6747 u64 64) u70 70) u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2848 117),Z7504,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4396 u48 48) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5656 u48 48) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2217,(R Z6970 u64 64),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7710,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4940,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u94 Z1535 94),Z5866,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2576,(R Z7109 u74 74),Z2576,Z2576⟩,Z3470⟩,⟨⟨Z882,(R (R Z5175 u48 48) u112 112),Z882,Z882⟩,⟨Z1773,(R Z6489 u64 64),Z1773,Z1773⟩,⟨(R u117 Z2737 117),(R Z7431 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3729⟩,⟨⟨(R u117 Z1065 117),(R (R Z5397 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2001,(R Z6803 u70 70),Z2001,Z2001⟩,⟨(R u57 Z2926 57),Z7550,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4526 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1310 u30 30),(R Z5728 u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2278,Z7002,Z2278,Z2278⟩,⟨Z3243,Z7784,Z3243,Z3243⟩⟩,⟨⟨(R u4 Z560 4),(R Z5032 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1562 32),(R Z6042 u80 80),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2634,(R Z7138 u74 74),Z2634,Z2634⟩,Z3531⟩,⟨⟨Z917,(R (R Z5218 u91 91) u120 120),Z917,Z917⟩,⟨(R u4 Z1834 4),Z6622,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R Z7459 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3784⟩,⟨⟨(R Z1125 u70 70),(R Z5429 u91 91),(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨Z2024,(R Z6857 u70 70),Z2024,Z2024⟩,⟨(R u57 Z2948 57),Z7606,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4242,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1163,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),Z1163,Z1163⟩,⟨Z2083,(R Z6893 u74 74),Z2083,Z2083⟩,⟨(R u121 Z3037 121),Z7657,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z323,(R (R Z4665 u48 48) u112 112),Z323,Z323⟩,⟨(R u32 Z1405 32),(R Z5813 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2417,(R Z7035 u64 64),Z2417,Z2417⟩,⟨Z3339,(R Z7822 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u11 Z711 11),Z5071,(R u11 Z711 11),(R u11 Z711 11)⟩,⟨(R u32 Z1611 32),(R Z6294 u80 80),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2677,(R (R Z7168 u74 74) u110 110),Z2677,Z2677⟩,Z3596⟩,⟨⟨(R u4 Z986 4),(R (R Z5297 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1928,(R Z6725 u70 70),Z1928,Z1928⟩,⟨(R u53 Z2810 53),(R (R Z7483 u80 80) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1191 32),Z5557,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R Z6943 u80 80),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨Z3098,(R Z7681 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z352 4),(R Z4716 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1471 u13 13) u30 30),(R (R (R Z5847 u48 48) u112 112) u120 120),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨(R Z2449 u112 112),(R Z7084 u74 74),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3412,(R Z7848 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5131 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1712,Z6379,Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R Z7414 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3682⟩,⟨⟨(R u53 Z1027 53),(R (R Z5356 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1975 u70 70) u110 110),(R (R Z6782 u70 70) u80 80),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨(R Z2880 u64 64),Z7510,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4408 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),(R (R Z5687 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2237 u75 75),Z6977,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7719 u110 110),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u11 Z505 11),(R (R Z4972 u48 48) u112 112),(R u11 Z505 11),(R u11 Z505 11)⟩,⟨(R u94 (R u78 Z1545 78) 94),(R Z5954 u70 70),(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨Z2585,(R Z7113 u74 74),Z2585,Z2585⟩,Z3488⟩,⟨⟨Z889,(R Z5183 u120 120),Z889,Z889⟩,⟨Z1805,Z6502,Z1805,Z1805⟩,⟨(R u117 Z2741 117),(R Z7436 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3737⟩,⟨⟨Z1088,(R (R Z5401 u48 48) u112 112),Z1088,Z1088⟩,⟨Z2008,(R Z6818 u70 70),Z2008,Z2008⟩,⟨(R u121 Z2935 121),(R Z7562 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4114⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z4594 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1316,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1316,Z1316⟩,⟨Z2316,Z7006,Z2316,Z2316⟩,⟨Z3247,(R Z7790 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5039 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1566,Z6077,Z1566,Z1566⟩,⟨Z2646,(R Z7146 u74 74),Z2646,Z2646⟩,Z3540⟩,⟨⟨(R Z941 u3 3),(R Z5231 u120 120),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1871,(R Z6649 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R Z7465 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3791⟩,⟨⟨Z1134,(R Z5452 u91 91),Z1134,Z1134⟩,⟨Z2028,(R Z6867 u70 70),Z2028,Z2028⟩,⟨(R u57 Z2955 57),(R Z7626 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4258,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,(R Z5494 u91 91),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6897 u74 74) u110 110),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3073 u64 64),Z7661,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z330,(R (R Z4670 u48 48) u112 112),Z330,Z330⟩,⟨Z1418,(R (R Z5820 u48 48) u112 112),Z1418,Z1418⟩,⟨Z2421,(R (R Z7070 u74 74) u80 80),Z2421,Z2421⟩,⟨Z3353,(R (R Z7829 u64 64) u110 110),Z3353,Z3353⟩⟩,⟨⟨Z715,Z5080,Z715,Z715⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6314 u80 80),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2683,(R (R Z7172 u64 64) u74 74),Z2683,Z2683⟩,Z3616⟩,⟨⟨(R u68 Z999 68),(R Z5319 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R (R Z6734 u70 70) u74 74),Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R (R Z7487 u64 64) u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4354 u91 91) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1198,(R (R Z5566 u48 48) u112 112),Z1198,Z1198⟩,⟨Z2191,Z6948,Z2191,Z2191⟩,⟨(R Z3102 u122 122),Z7698,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u68 Z379 68),Z4905,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u94 (R u77 Z1476 77) 94),(R (R Z5851 u48 48) u112 112),(R u94 (R u77 Z1476 77) 94),(R u94 (R u77 Z1476 77) 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7091 u74 74) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3418⟩,⟨⟨(R u65 Z840 65),Z5145,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),Z6425,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2725 53),(R (R Z7422 u64 64) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3690⟩,⟨⟨(R u53 Z1038 53),Z5371,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1981,(R (R Z6787 u70 70) u80 80),Z1981,Z1981⟩,⟨(R Z2885 u64 64),Z7520,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4485 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1270 121),(R (R Z5691 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u75 75),Z6983,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u94 Z3199 94),(R Z7727 u110 110),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u11 (R Z517 u3 3) 11),(R Z4998 u120 120),(R u11 (R Z517 u3 3) 11),(R u11 (R Z517 u3 3) 11)⟩,⟨(R u32 Z1554 32),(R Z5978 u70 70),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2605,(R (R Z7117 u64 64) u74 74),Z2605,Z2605⟩,Z3495⟩,⟨⟨Z899,(R Z5193 u91 91),Z899,Z899⟩,⟨(R Z1815 u100 100),(R Z6532 u64 64),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2745 117),(R Z7442 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3746⟩,⟨⟨(R Z1100 u30 30),(R Z5414 u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2012,(R (R Z6825 u70 70) u110 110),Z2012,Z2012⟩,⟨(R u121 Z2939 121),Z7572,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4125⟩⟩,⟨⟨⟨Z281,Z4616,Z281,Z281⟩,⟨Z1343,(R Z5739 u120 120),Z1343,Z1343⟩,⟨(R Z2321 u13 13),Z7010,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3259,(R Z7796 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),Z5044,(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨Z1570,(R (R Z6110 u74 74) u80 80),Z1570,Z1570⟩,⟨Z2660,(R Z7153 u74 74),Z2660,Z2660⟩,Z3570⟩,⟨⟨(R Z964 u91 91),Z5267,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1888 53),(R Z6670 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),(R Z7471 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3806⟩,⟨⟨Z1143,(R Z5462 u91 91),Z1143,Z1143⟩,⟨Z2036,(R (R Z6873 u64 64) u70 70),Z2036,Z2036⟩,⟨(R u57 Z3002 57),Z7636,(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4226 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1154,(R Z5479 u91 91),Z1154,Z1154⟩,⟨(R Z2056 u48 48),(R (R Z6883 u64 64) u70 70),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3013 57),Z7641,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z304 u3 3),(R (R Z4652 u48 48) u112 112),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1394,(R (R Z5796 u48 48) u112 112),Z1394,Z1394⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z7025,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7806,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z5057,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1594,(R Z6126 u74 74),Z1594,Z1594⟩,⟨Z2666,(R (R Z7159 u74 74) u110 110),Z2666,Z2666⟩,Z3585⟩,⟨⟨Z970,Z5287,Z970,Z970⟩,⟨(R u117 Z1909 117),(R Z6710 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),(R Z7476 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4288 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1178,(R Z5528 u120 120),Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R Z6934 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3084,Z7668,Z3084,Z3084⟩⟩,⟨⟨(R u4 Z339 4),Z4688,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z5839 u48 48) u112 112) u120 120),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2442,(R (R Z7076 u74 74) u80 80),Z2442,Z2442⟩,⟨Z3375,(R Z7837 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u77 Z745 77),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u1 Z1663 1),(R Z6328 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2701,(R Z7405 u80 80),Z2701,Z2701⟩,Z3637⟩,⟨⟨(R u68 Z1010 68),(R Z5326 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,(R (R Z6742 u70 70) u74 74),Z1948,Z1948⟩,⟨(R u117 Z2845 117),(R Z7500 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4364 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1229 u96 96),(R (R Z5571 u48 48) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u11 Z2207 11),Z6962,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7704 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u11 (R u1 Z402 1) 11),(R Z4922 u91 91),(R u11 (R u1 Z402 1) 11),(R u11 (R u1 Z402 1) 11)⟩,⟨(R u94 (R u78 Z1532 78) 94),(R Z5859 u120 120),(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7098 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3427⟩,⟨⟨(R u65 Z854 65),(R (R Z5172 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u100 100),Z6469,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u53 Z2732 53),(R Z7428 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3725⟩,⟨⟨(R u117 Z1059 117),(R (R Z5390 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1995,(R Z6794 u70 70),Z1995,Z1995⟩,⟨(R u57 Z2920 57),(R Z7545 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4506,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1288,(R (R Z5718 u48 48) u112 112),Z1288,Z1288⟩,⟨(R (R Z2268 u42 42) u48 48),Z6989,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3234 u64 64),(R Z7732 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u11 (R u4 Z554 4) 11),(R (R Z5022 u48 48) u112 112),(R u11 (R u4 Z554 4) 11),(R u11 (R u4 Z554 4) 11)⟩,⟨(R u32 Z1559 32),(R Z6022 u70 70),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2611 u122 122),(R Z7125 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3527⟩,⟨⟨Z914,(R Z5214 u91 91),Z914,Z914⟩,⟨(R u4 Z1828 4),Z6606,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R Z7456 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3776⟩,⟨⟨(R u94 Z1113 94),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2021,(R Z6837 u70 70),Z2021,Z2021⟩,⟨(R u121 Z2944 121),(R Z7587 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4236,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1158,(R Z5486 u91 91),Z1158,Z1158⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6889 u74 74),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z3027 121),Z7654,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z316,(R (R (R Z4660 u48 48) u112 112) u120 120),Z316,Z316⟩,⟨(R u32 Z1399 32),(R (R Z5800 u48 48) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2414,(R Z7031 u110 110),Z2414,Z2414⟩,⟨Z3323,Z7818,Z3323,Z3323⟩⟩,⟨⟨(R u77 Z651 77),Z5068,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6162 u74 74),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2671,(R Z7164 u74 74),Z2671,Z2671⟩,Z3593⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5294 u48 48) u112 112) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),(R Z6719 u70 70),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),(R Z7480 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4306,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1182,Z5540,Z1182,Z1182⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6940 u80 80),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3095,Z7675,Z3095,Z3095⟩⟩,⟨⟨(R u4 Z346 4),Z4702,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1447,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1447,Z1447⟩,⟨Z2446,(R (R Z7080 u74 74) u80 80),Z2446,Z2446⟩,⟨Z3384,(R Z7842 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z756 u75 75) u80 80),(R Z5111 u120 120),(R (R Z756 u75 75) u80 80),(R (R Z756 u75 75) u80 80)⟩,⟨(R u65 Z1700 65),Z6350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2716 u100 100),(R (R Z7410 u64 64) u80 80),(R Z2716 u100 100),(R Z2716 u100 100)⟩,Z3671⟩,⟨⟨(R u68 Z1016 68),(R Z5336 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1972 u70 70) u110 110),(R (R Z6779 u70 70) u80 80),(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨(R Z2857 u120 120),Z7506,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4398,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5673 u48 48) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2220,Z6971,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7712,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4945 u48 48) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u94 (R u78 Z1536 78) 94),Z5868,(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨Z2581,(R Z7110 u74 74),Z2581,Z2581⟩,Z3471⟩,⟨⟨Z885,(R (R Z5176 u48 48) u112 112),Z885,Z885⟩,⟨Z1782,(R Z6490 u64 64),Z1782,Z1782⟩,⟨(R u117 Z2738 117),(R Z7432 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3732⟩,⟨⟨(R u117 Z1067 117),(R (R Z5398 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,(R Z6804 u70 70),Z2003,Z2003⟩,⟨(R u57 Z2927 57),(R Z7551 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4104⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4528 u48 48) u112 112),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1311 u30 30),Z5730,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2284 106),Z7003,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3244,Z7785,Z3244,Z3244⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5036 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1563 32),Z6046,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2635,(R Z7139 u74 74),Z2635,Z2635⟩,Z3534⟩,⟨⟨Z935,(R Z5220 u91 91),Z935,Z935⟩,⟨(R u4 Z1836 4),(R Z6626 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),(R (R Z7460 u64 64) u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3786⟩,⟨⟨Z1129,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1129,Z1129⟩,⟨Z2025,(R (R Z6862 u64 64) u70 70),Z2025,Z2025⟩,⟨(R u57 Z2950 57),(R Z7617 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4161 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1164,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1164,Z1164⟩,⟨(R u57 Z2095 57),(R Z6894 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3039 121),Z7658,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z327,(R (R Z4666 u48 48) u112 112),Z327,Z327⟩,⟨(R u32 Z1406 32),(R (R Z5817 u48 48) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2418,(R Z7036 u64 64),Z2418,Z2418⟩,⟨Z3341,Z7825,Z3341,Z3341⟩⟩,⟨⟨(R u11 Z712 11),(R Z5073 u91 91),(R u11 Z712 11),(R u11 Z712 11)⟩,⟨(R u32 Z1612 32),(R Z6298 u80 80),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2678,(R (R (R Z7169 u64 64) u74 74) u110 110),Z2678,Z2678⟩,Z3613⟩,⟨⟨(R u4 Z987 4),(R Z5303 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,(R Z6728 u70 70),Z1931,Z1931⟩,⟨(R u53 Z2817 53),(R (R Z7484 u80 80) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1193 32),(R (R Z5559 u48 48) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R Z6944 u80 80),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨(R Z3099 u122 122),(R (R Z7684 u64 64) u110 110),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4718 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1472 u13 13) u30 30),(R (R (R Z5848 u48 48) u112 112) u120 120),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R Z2450 u112 112),(R Z7086 u74 74),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3413,(R (R Z7850 u64 64) u110 110),Z3413,Z3413⟩⟩,⟨⟨Z811,(R Z5134 u120 120),Z811,Z811⟩,⟨Z1724,Z6394,Z1724,Z1724⟩,⟨(R u53 Z2722 53),(R Z7415 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3683⟩,⟨⟨(R u53 Z1030 53),(R Z5359 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R (R Z1976 u70 70) u110 110),(R (R Z6784 u70 70) u80 80),(R (R Z1976 u70 70) u110 110),(R (R Z1976 u70 70) u110 110)⟩,⟨(R Z2881 u64 64),(R Z7511 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4414,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),(R (R Z5688 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u75 75),Z6979,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7720,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u11 Z512 11),(R Z4975 u120 120),(R u11 Z512 11),(R u11 Z512 11)⟩,⟨(R u94 (R u78 Z1546 78) 94),(R (R Z5958 u70 70) u74 74),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨Z2598,(R (R Z7114 u74 74) u110 110),Z2598,Z2598⟩,Z3489⟩,⟨⟨Z890,(R Z5188 u120 120),Z890,Z890⟩,⟨Z1808,Z6506,Z1808,Z1808⟩,⟨(R u117 Z2742 117),(R Z7438 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3738⟩,⟨⟨(R Z1097 u30 30),(R (R Z5402 u48 48) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2009,(R Z6820 u70 70),Z2009,Z2009⟩,⟨(R u121 Z2936 121),(R (R Z7563 u64 64) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4116⟩⟩,⟨⟨⟨Z251,(R (R Z4596 u48 48) u112 112),Z251,Z251⟩,⟨(R u94 Z1319 94),(R (R Z5735 u48 48) u112 112),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2318 u13 13),Z7007,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3256,(R (R Z7793 u64 64) u110 110),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5040 u48 48) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1567,Z6090,Z1567,Z1567⟩,⟨Z2647,(R Z7150 u74 74),Z2647,Z2647⟩,Z3563⟩,⟨⟨Z944,(R (R Z5251 u48 48) u112 112),Z944,Z944⟩,⟨(R u53 Z1874 53),(R Z6650 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R Z7466 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3797⟩,⟨⟨Z1135,(R Z5456 u91 91),Z1135,Z1135⟩,⟨Z2029,(R (R Z6868 u64 64) u70 70),Z2029,Z2029⟩,⟨Z2999,(R Z7632 u64 64),Z2999,Z2999⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4268,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1169,(R Z5501 u91 91),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6898 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3074 u64 64),(R Z7663 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z332,(R (R Z4672 u48 48) u112 112),Z332,Z332⟩,⟨Z1435,(R (R Z5821 u48 48) u112 112),Z1435,Z1435⟩,⟨Z2438,(R (R Z7071 u74 74) u80 80),Z2438,Z2438⟩,⟨Z3355,(R Z7831 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u11 Z722 11),(R (R Z5081 u48 48) u112 112),(R u11 Z722 11),(R u11 Z722 11)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6316 u80 80),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2684,(R Z7399 u80 80),Z2684,Z2684⟩,Z3617⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,(R (R Z6735 u70 70) u74 74),Z1939,Z1939⟩,⟨(R u53 Z2821 53),(R (R Z7488 u64 64) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4356 u91 91) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1200 32),(R (R Z5567 u48 48) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u11 Z2193 11),Z6950,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R Z3104 u122 122),Z7699,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z384 u70 70) u80 80),Z4907,(R (R Z384 u70 70) u80 80),(R (R Z384 u70 70) u80 80)⟩,⟨(R u94 (R u77 Z1479 77) 94),(R (R Z5852 u48 48) u112 112),(R u94 (R u77 Z1479 77) 94),(R u94 (R u77 Z1479 77) 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7092 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3420⟩,⟨⟨(R u65 Z843 65),(R (R Z5158 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1743 106),Z6442,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2726 53),(R Z7423 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3691⟩,⟨⟨(R u53 Z1041 53),Z5382,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1982,(R (R Z6788 u70 70) u80 80),Z1982,Z1982⟩,⟨(R u57 Z2914 57),Z7533,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4052⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R (R Z4486 u48 48) u112 112),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u121 Z1271 121),(R (R Z5692 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6984,Z2242,Z2242⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7728 u110 110),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u11 (R Z518 u3 3) 11),Z4999,(R u11 (R Z518 u3 3) 11),(R u11 (R Z518 u3 3) 11)⟩,⟨(R u32 Z1555 32),(R Z5982 u70 70),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2607 u122 122),(R Z7119 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3498⟩,⟨⟨Z903,Z5196,Z903,Z903⟩,⟨(R Z1816 u100 100),Z6570,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u117 Z2747 117),(R (R Z7443 u64 64) u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3749⟩,⟨⟨(R Z1101 u30 30),Z5415,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2013,(R (R Z6828 u64 64) u70 70),Z2013,Z2013⟩,⟨(R u121 Z2940 121),Z7575,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4128⟩⟩,⟨⟨⟨Z296,(R (R Z4622 u48 48) u112 112),Z296,Z296⟩,⟨(R u11 Z1347 11),(R Z5748 u120 120),(R u11 Z1347 11),(R u11 Z1347 11)⟩,⟨(R u77 Z2334 77),Z7013,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3260,Z7797,Z3260,Z3260⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),Z5046,(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨Z1571,(R (R Z6112 u74 74) u80 80),Z1571,Z1571⟩,⟨Z2661,(R Z7155 u74 74),Z2661,Z2661⟩,Z3574⟩,⟨⟨Z966,Z5277,Z966,Z966⟩,⟨(R u117 Z1900 117),(R Z6672 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),(R Z7472 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3823⟩,⟨⟨Z1146,(R Z5463 u91 91),Z1146,Z1146⟩,⟨Z2040,(R Z6876 u70 70),Z2040,Z2040⟩,⟨(R u57 Z3003 57),Z7637,(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4228 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1155,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1155,Z1155⟩,⟨Z2060,(R (R Z6886 u74 74) u80 80),Z2060,Z2060⟩,⟨(R u57 Z3014 57),(R Z7642 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z306 u3 3),(R (R Z4654 u48 48) u112 112),(R Z306 u3 3),(R Z306 u3 3)⟩,⟨(R u32 Z1395 32),(R (R Z5797 u48 48) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2401,(R Z7026 u64 64),Z2401,Z2401⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7807 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z5059,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1595,(R Z6134 u74 74),Z1595,Z1595⟩,⟨Z2667,(R Z7161 u74 74),Z2667,Z2667⟩,Z3586⟩,⟨⟨(R u4 Z973 4),(R Z5288 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),(R (R Z6713 u70 70) u74 74),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2789 117),(R Z7477 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4298 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1179,Z5530,Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R Z6935 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3086,Z7671,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z340 4),Z4690,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1444 u91 91),(R (R Z5840 u48 48) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2443,(R (R Z7077 u74 74) u80 80),Z2443,Z2443⟩,⟨Z3376,(R Z7838 u110 110),Z3376,Z3376⟩⟩,⟨⟨(R u77 Z746 77),(R (R Z5098 u91 91) u120 120),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u65 Z1689 65),(R Z6342 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2707,(R Z7406 u80 80),Z2707,Z2707⟩,Z3641⟩,⟨⟨(R u68 Z1012 68),Z5331,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1951,(R (R Z6743 u70 70) u74 74),Z1951,Z1951⟩,⟨(R u117 Z2846 117),Z7501,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4374,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5583 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2210,Z6965,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7705,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4930 u48 48) u112 112),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u94 Z1533 94),Z5860,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2560,(R Z7101 u74 74),Z2560,Z2560⟩,Z3428⟩,⟨⟨Z859,(R (R Z5173 u48 48) u112 112),Z859,Z859⟩,⟨Z1765,Z6471,Z1765,Z1765⟩,⟨(R u53 Z2735 53),(R Z7429 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3726⟩,⟨⟨(R u117 Z1062 117),Z5391,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1998,(R Z6795 u70 70),Z1998,Z1998⟩,⟨(R u57 Z2921 57),Z7546,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4092⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z4524,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1302,(R Z5721 u120 120),Z1302,Z1302⟩,⟨(R u106 Z2271 106),Z6990,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3235 u64 64),Z7780,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u11 (R u4 Z555 4) 11),(R Z5025 u120 120),(R u11 (R u4 Z555 4) 11),(R u11 (R u4 Z555 4) 11)⟩,⟨(R u32 Z1560 32),(R (R Z6028 u64 64) u70 70),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2613,(R Z7126 u74 74),Z2613,Z2613⟩,Z3528⟩,⟨⟨Z915,(R (R (R Z5215 u48 48) u91 91) u112 112),Z915,Z915⟩,⟨(R u4 Z1831 4),Z6610,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R (R Z7457 u80 80) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3778⟩,⟨⟨(R u94 Z1117 94),(R (R Z5427 u91 91) u120 120),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨Z2022,(R (R Z6838 u64 64) u70 70),Z2022,Z2022⟩,⟨(R (R u121 Z2945 121) u122 122),Z7602,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4238 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1160,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1160,Z1160⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6890 u74 74),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z3028 121),Z7655,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z317,(R (R Z4662 u48 48) u112 112),Z317,Z317⟩,⟨(R u32 Z1400 32),(R (R Z5801 u48 48) u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2415,(R (R Z7033 u64 64) u110 110),Z2415,Z2415⟩,⟨Z3331,Z7820,Z3331,Z3331⟩⟩,⟨⟨Z705,(R Z5069 u120 120),Z705,Z705⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6164 u74 74),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2672,(R Z7165 u74 74),Z2672,Z2672⟩,Z3594⟩,⟨⟨(R u4 Z982 4),(R (R Z5295 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1919,(R Z6720 u70 70),Z1919,Z1919⟩,⟨(R u53 Z2808 53),(R Z7481 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4314 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u32 Z1184 32),(R (R Z5552 u48 48) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R Z6941 u80 80),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨Z3096,Z7676,Z3096,Z3096⟩⟩,⟨⟨(R u4 Z347 4),Z4704,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1469 u30 30),(R (R Z5844 u48 48) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2447,(R (R (R Z7081 u64 64) u74 74) u80 80),Z2447,Z2447⟩,⟨Z3385,(R (R Z7845 u64 64) u110 110),Z3385,Z3385⟩⟩,⟨⟨(R u32 Z764 32),Z5112,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u65 Z1703 65),Z6370,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2717 u100 100) u120 120),(R Z7411 u80 80),(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩,Z3675⟩,⟨⟨Z1018,Z5338,Z1018,Z1018⟩,⟨(R Z1973 u70 70),(R (R Z6780 u70 70) u80 80),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2875,Z7507,Z2875,Z2875⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4402,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5680 u48 48) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2221,Z6973,Z2221,Z2221⟩,⟨Z3158,(R Z7714 u110 110),Z3158,Z3158⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4954 u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u94 (R u78 Z1543 78) 94),(R Z5869 u120 120),(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨Z2582,(R Z7111 u74 74),Z2582,Z2582⟩,Z3472⟩,⟨⟨Z887,(R (R Z5177 u48 48) u112 112),Z887,Z887⟩,⟨(R Z1787 u3 3),(R Z6491 u64 64),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u117 Z2739 117),(R (R Z7433 u64 64) u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3733⟩,⟨⟨Z1070,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1070,Z1070⟩,⟨Z2004,(R (R Z6805 u64 64) u70 70),Z2004,Z2004⟩,⟨(R u57 Z2928 57),Z7555,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4538 u120 120),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R Z1313 u30 30),(R (R Z5732 u48 48) u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2293 u100 100) u112 112),Z7004,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3245,(R Z7786 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5037 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1564,Z6070,Z1564,Z1564⟩,⟨Z2639,(R Z7143 u74 74),Z2639,Z2639⟩,Z3536⟩,⟨⟨(R Z938 u3 3),(R (R Z5228 u48 48) u112 112),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u4 Z1837 4),Z6642,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),(R Z7461 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3787⟩,⟨⟨Z1130,(R Z5448 u91 91),Z1130,Z1130⟩,⟨Z2026,(R Z6863 u70 70),Z2026,Z2026⟩,⟨(R u57 Z2951 57),Z7620,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4162 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4250,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1165,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1165,Z1165⟩,⟨(R u57 Z2100 57),(R Z6895 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3052,(R Z7659 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z328,(R (R Z4668 u48 48) u112 112),Z328,Z328⟩,⟨(R u32 Z1407 32),(R (R Z5818 u48 48) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2419,(R (R Z7068 u74 74) u80 80),Z2419,Z2419⟩,⟨Z3351,(R Z7826 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z713,Z5074,Z713,Z713⟩,⟨(R u32 Z1614 32),(R Z6302 u80 80),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2679,(R Z7170 u74 74),Z2679,Z2679⟩,Z3614⟩,⟨⟨(R u4 Z989 4),(R Z5308 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1933,(R (R Z6730 u64 64) u70 70),Z1933,Z1933⟩,⟨(R u53 Z2818 53),(R (R (R Z7485 u64 64) u80 80) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4346 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1196 32),(R Z5562 u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2189,(R (R Z6945 u64 64) u80 80),Z2189,Z2189⟩,⟨(R Z3100 u122 122),(R Z7686 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u68 Z366 68),Z4724,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1473 u13 13),(R (R (R Z5849 u48 48) u112 112) u120 120),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R Z2451 u112 112),(R Z7087 u74 74),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3415,(R (R Z7851 u64 64) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),Z5135,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u42 42),Z6402,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2723 53),(R Z7416 u80 80),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3684⟩,⟨⟨(R u53 Z1032 53),Z5365,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,(R (R Z6785 u70 70) u80 80),Z1977,Z1977⟩,⟨(R Z2883 u64 64),Z7513,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4416,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2239 u75 75),Z6980,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7721,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u11 (R Z514 u3 3) 11),Z4991,(R u11 (R Z514 u3 3) 11),(R u11 (R Z514 u3 3) 11)⟩,⟨(R (R u94 Z1548 94) u96 96),(R (R Z5970 u70 70) u80 80),(R (R u94 Z1548 94) u96 96),(R (R u94 Z1548 94) u96 96)⟩,⟨Z2599,(R Z7115 u74 74),Z2599,Z2599⟩,Z3491⟩,⟨⟨Z892,(R Z5189 u120 120),Z892,Z892⟩,⟨(R Z1813 u100 100),Z6526,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u117 Z2743 117),(R (R Z7440 u80 80) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3739⟩,⟨⟨(R Z1098 u30 30),Z5406,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2010,(R Z6821 u70 70),Z2010,Z2010⟩,⟨(R u121 Z2937 121),(R Z7566 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4122⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z4606 u120 120),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u94 Z1325 94),(R (R Z5736 u48 48) u112 112),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2319 u13 13),(R Z7008 u64 64),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3257,Z7794,Z3257,Z3257⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R Z5041 u48 48) u112 112),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨Z1568,Z6094,Z1568,Z1568⟩,⟨Z2649,(R (R Z7151 u64 64) u74 74),Z2649,Z2649⟩,Z3566⟩,⟨⟨Z950,(R (R Z5261 u48 48) u112 112),Z950,Z950⟩,⟨(R u53 Z1879 53),Z6666,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R Z7468 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3801⟩,⟨⟨Z1137,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1137,Z1137⟩,⟨Z2030,(R Z6871 u70 70),Z2030,Z2030⟩,⟨(R u57 Z3000 57),Z7634,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4284,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,(R Z5506 u91 91),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6899 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3075 u64 64),Z7665,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z333,(R Z4678 u120 120),Z333,Z333⟩,⟨Z1436,(R (R Z5822 u48 48) u112 112),Z1436,Z1436⟩,⟨Z2439,(R (R Z7073 u74 74) u80 80),Z2439,Z2439⟩,⟨Z3357,(R Z7832 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u11 Z723 11),(R Z5084 u120 120),(R u11 Z723 11),(R u11 Z723 11)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6318 u80 80),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2690,(R Z7402 u80 80),Z2690,Z2690⟩,Z3619⟩,⟨⟨(R u68 Z1004 68),(R Z5322 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,(R (R Z6736 u70 70) u74 74),Z1942,Z1942⟩,⟨(R u53 Z2822 53),Z7490,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4358 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1202 32),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2194,Z6953,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7701 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z387,(R (R Z4914 u48 48) u112 112),Z387,Z387⟩,⟨(R u94 (R u77 Z1481 77) 94),Z5854,(R u94 (R u77 Z1481 77) 94),(R u94 (R u77 Z1481 77) 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7093 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3422⟩,⟨⟨(R u65 Z845 65),Z5163,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z6450,Z1744,Z1744⟩,⟨(R u53 Z2728 53),(R Z7425 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3692⟩,⟨⟨(R u117 Z1053 117),(R (R Z5383 u48 48) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1984,(R (R Z6790 u70 70) u80 80),Z1984,Z1984⟩,⟨(R u57 Z2916 57),(R Z7538 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4060⟩⟩,⟨⟨⟨Z175,(R (R Z4488 u48 48) u112 112),Z175,Z175⟩,⟨(R u121 Z1279 121),Z5696,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z6985,Z2250,Z2250⟩,⟨Z3211,(R (R Z7729 u64 64) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z546,Z5000,Z546,Z546⟩,⟨(R u32 Z1556 32),(R Z5986 u70 70),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2608 u122 122),(R Z7120 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3500⟩,⟨⟨Z908,(R (R Z5201 u48 48) u112 112),Z908,Z908⟩,⟨(R u4 Z1822 4),Z6577,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),(R Z7453 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3756⟩,⟨⟨(R Z1102 u30 30),Z5417,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2014,(R Z6831 u70 70),Z2014,Z2014⟩,⟨(R u121 Z2941 121),Z7576,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨Z301,(R (R Z4624 u48 48) u112 112),Z301,Z301⟩,⟨(R u11 Z1349 11),(R (R Z5789 u48 48) u112 112),(R u11 Z1349 11),(R u11 Z1349 11)⟩,⟨(R u77 Z2336 77),Z7019,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3261,Z7800,Z3261,Z3261⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R Z5047 u120 120),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨Z1572,(R Z6114 u74 74),Z1572,Z1572⟩,⟨Z2662,(R Z7156 u74 74),Z2662,Z2662⟩,Z3575⟩,⟨⟨(R Z967 u91 91),(R (R Z5278 u48 48) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1903 117),(R (R Z6700 u64 64) u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R (R Z7473 u64 64) u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3826⟩,⟨⟨Z1150,(R Z5473 u91 91),Z1150,Z1150⟩,⟨Z2042,(R (R Z6877 u64 64) u70 70),Z2042,Z2042⟩,⟨(R u57 Z3010 57),Z7638,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4194 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29332 ok29332)
