import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s21753 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113260301500446) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 1026933972255146062) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 8117423161029972967450) (lf 130306960629901) (lf 130306960629901)) (lf 2072701)) (node (node (lf 10403045515) (lf 11677384750) (lf 10403045515) (lf 10403045515)) (node (lf 131404458746023) (lf 936825693675978764) (lf 131404458746023) (lf 131404458746023)) (node (lf 12691900403601495359512) (lf 7010555471708161441828) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3391797)) (node (node (lf 963857191810515078) (lf 17046683702) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94905178124557991190806554) (lf 1153018271159943182) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944727638820388896) (lf 1153035866567475262) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473779)) (node (node (lf 34636696870927) (lf 14362083414) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393151171) (lf 972891874627551252) (lf 118211393151171) (lf 118211393151171)) (lf 16980484301) (lf 786437))) (node (node (node (lf 1597579) (lf 9298086841542593069086) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 1035953265466703968) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 855775192826560544) (lf 131405532684431) (lf 131405532684431)) (lf 17249067247)) (node (node (lf 1171471) (lf 7896134300734210031662) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795094032) (lf 8117414146134136815628) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698496154) (lf 8560118003799113007142) (lf 14698496154) (lf 14698496154)) (lf 3227973)) (node (node (lf 6107160603) (lf 113262180548666) (lf 6107160603) (lf 6107160603)) (node (lf 8389107765) (lf 846759197344448532) (lf 8389107765) (lf 8389107765)) (node (lf 128108608413863) (lf 8560280156475442823248) (lf 128108608413863) (lf 128108608413863)) (lf 3359103)) (node (node (lf 6509830175) (lf 16643981408) (lf 6509830175) (lf 6509830175)) (node (lf 5973352521) (lf 792716001010778134) (lf 5973352521) (lf 5973352521)) (lf 17114718415) (lf 112159112429644))) (node (node (node (lf 581639) (lf 9150620975343705309214) (lf 581639) (lf 581639)) (node (lf 103915728511141) (lf 639588115048153100) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858316945) (lf 990893079265738784) (lf 114912858316945) (lf 114912858316945)) (lf 3227913)) (node (node (lf 1187857) (lf 112162266251316) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 846754799297921038) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 138553297944780) (lf 7969849220534656024624) (lf 138553297944780) (lf 138553297944780)) (lf 3342681)) (node (node (lf 6241394715) (lf 8043744288718243676218) (lf 6241394715) (lf 6241394715)) (node (lf 69823216705583) (lf 103358119804948) (lf 69823216705583) (lf 69823216705583)) (lf 1117020816129425576) (lf 1116987274514333740)) (node (node (lf 99517413531813) (lf 139654620758136) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893214411) (lf 1153024868766679062) (lf 13893214411) (lf 13893214411)) (lf 13651140117477859147826) (lf 1144031962157006934))) (node (node (node (lf 1384581) (lf 126455380754476) (lf 1384581) (lf 1384581)) (node (lf 34637904994347) (lf 7674521151578461880332) (lf 34637904994347) (lf 34637904994347)) (node (lf 5973401683) (lf 936857579513495584) (lf 5973401683) (lf 5973401683)) (lf 3490077)) (node (node (lf 14027202705) (lf 9298140896832749518900) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 7010456380421731205134) (lf 1515577) (lf 1515577)) (node (lf 8523571231) (lf 8117423177522647384120) (lf 8523571231) (lf 8523571231)) (lf 3424615)) (node (node (lf 6241624077) (lf 13690994764) (lf 6241624077) (lf 6241624077)) (node (lf 13356277955) (lf 846777889042399252) (lf 13356277955) (lf 13356277955)) (lf 1663147) (lf 1089590)) (node (node (lf 1035923583015338118) (lf 9372081008709192351820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 1044919782924877850) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1693419988130267224) (lf 1135043454465704056)))) (node (node (node (node (lf 155659) (lf 126454441230366) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 9371927891819419615318) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 1153035864151556122) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 14020088513050138345532)) (node (node (lf 13624369291) (lf 837765194645454894) (lf 13624369291) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 140746883858444) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384921) (lf 1153018272636338212) (lf 14564384921) (lf 14564384921)) (lf 3424567)) (node (node (lf 3825410071) (lf 981897974504865846) (lf 3825410071) (lf 3825410071)) (node (lf 104466222637226) (lf 1153024868229808142) (lf 104466222637226) (lf 104466222637226)) (node (lf 57731139018789) (lf 1153049060707205182) (lf 57731139018789) (lf 57731139018789)) (lf 3408249)) (node (node (lf 2080563215) (lf 136353804124246) (lf 2080563215) (lf 2080563215)) (node (lf 8486430125394151096454) (lf 140751984590868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584211047) (lf 917509))) (node (node (node (lf 7158066364012550996100) (lf 963857189192777758) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1144040757645852768) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071971074416623758) (lf 140748628738080) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 141304359002361)) (node (node (lf 81605370723245044590043142) (lf 963865984212058158) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318457409704) (lf 1153025967607234572) (lf 97318457409704) (lf 97318457409704)) (node (lf 6510321755) (lf 7969849215037097885734) (lf 6510321755) (lf 6510321755)) (lf 3227975)) (node (node (lf 102815008776331) (lf 126456320278586) (lf 102815008776331) (lf 102815008776331)) (node (lf 139100906021037) (lf 84664543035412) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500755045) (lf 1153049062452035672) (lf 66527500755045) (lf 66527500755045)) (lf 3473791)) (node (node (lf 2886000675) (lf 15301738596) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 936831191234117654) (lf 14027399367) (lf 14027399367)) (lf 62129454063665) (lf 963883578881130574))) (node (node (node (lf 1630343) (lf 7895990184446622285868) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 76967961591820) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912791199888) (lf 936852081955274784) (lf 114912791199888) (lf 114912791199888)) (lf 3195149)) (node (node (lf 5435957263) (lf 12080382004) (lf 5435957263) (lf 5435957263)) (node (lf 12617973941) (lf 675618011578810382) (lf 12617973941) (lf 12617973941)) (node (lf 6510305311) (lf 1153029268558086192) (lf 6510305311) (lf 6510305311)) (lf 3490139)) (node (node (lf 4093861901) (lf 981886979791339578) (lf 4093861901) (lf 4093861901)) (node (lf 69823216672799) (lf 120952453333012) (lf 69823216672799) (lf 69823216672799)) (lf 892971) (lf 11677319175)) (node (node (lf 8412490009117514285188) (lf 9150512914241415659596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893198019) (lf 1153035863883120662) (lf 13893198019) (lf 13893198019)) (lf 8389566565) (lf 1117012563281772634))) (node (node (node (lf 1646737) (lf 139649520484396) (lf 1646737) (lf 1646737)) (node (lf 61027123601455) (lf 6789095450437302304780) (lf 61027123601455) (lf 61027123601455)) (node (lf 5973401623) (lf 972891874627551264) (lf 5973401623) (lf 5973401623)) (lf 3195173)) (node (node (lf 1812127763) (lf 12482723894) (lf 1812127763) (lf 1812127763)) (node (lf 136901614280873) (lf 792711602964267022) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523472927) (lf 8560280143281303289912) (lf 8523472927) (lf 8523472927)) (lf 3391851)) (node (node (lf 18144022454287) (lf 138552156323916) (lf 18144022454287) (lf 18144022454287)) (node (lf 1613893) (lf 140749836845076) (lf 1613893) (lf 1613893)) (lf 8389533805) (lf 119855693643830)) (node (node (lf 3825541159) (lf 9150548944137946316878) (lf 3825541159) (lf 3825541159)) (node (lf 121509793849541) (lf 6789194537325686030362) (lf 121509793849541) (lf 121509793849541)) (lf 17249018041) (lf 98966650126366)))) (node (node (node (node (lf 548883) (lf 139648580960286) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 1135024762163822678) (lf 3959791659) (lf 3959791659)) (node (lf 5436465223) (lf 1153049058291286042) (lf 5436465223) (lf 5436465223)) (lf 141304224522429)) (node (node (lf 95117487743115) (lf 119858445107246) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 7010555458514021908492) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 1153049058962374692) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 3825475609) (lf 119854284357686) (lf 3825475609) (lf 3825475609)) (node (lf 104466155389082) (lf 8117504219226196017166) (lf 104466155389082) (lf 104466155389082)) (node (lf 129757943210180) (lf 1153035866970128452) (lf 129757943210180) (lf 129757943210180)) (lf 3187075)) (node (node (lf 105014032031895) (lf 125358956118106) (lf 105014032031895) (lf 105014032031895)) (node (lf 1646665) (lf 693636808134836246) (lf 1646665) (lf 1646665)) (lf 8523735143) (lf 16912523388))) (node (node (node (lf 303109) (lf 8412697169198452523038) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651620) (lf 9150621013826612281444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434573) (lf 936845484885409824) (lf 62127843434573) (lf 62127843434573)) (lf 17249059064)) (node (node (lf 113810124955787) (lf 95665028595758) (lf 113810124955787) (lf 113810124955787)) (node (lf 3691421747) (lf 8560226075896518934540) (lf 3691421747) (lf 3691421747)) (node (lf 68725987057741) (lf 8117504232420335550502) (lf 68725987057741) (lf 68725987057741)) (lf 3244369)) (node (node (lf 981871590588432522) (lf 139650460008506) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 138551150198956) (lf 855768595756695572) (lf 138551150198956) (lf 138551150198956)) (lf 66527500754985) (lf 927828393717252126)) (node (node (lf 93469629776035) (lf 15435956326) (lf 93469629776035) (lf 93469629776035)) (node (lf 14564270277) (lf 7305658333195195957270) (lf 14564270277) (lf 14564270277)) (lf 13577312605488242360368) (lf 113258758275150))) (node (node (node (lf 598057) (lf 102266124582956) (lf 598057) (lf 598057)) (node (lf 6936768500368374268044) (lf 855760899175251980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586627) (lf 140750105313312) (lf 6107586627) (lf 6107586627)) (lf 3195157)) (node (node (lf 3288604689) (lf 138550545711156) (lf 3288604689) (lf 3288604689)) (node (lf 31339772796967) (lf 7010438366023221690382) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523620431) (lf 8117540266714912718896) (lf 8523620431) (lf 8523620431)) (lf 3408225)) (node (node (lf 4093911061) (lf 102262098362426) (lf 4093911061) (lf 4093911061)) (node (lf 140200551768223) (lf 140748494503956) (lf 140200551768223) (lf 140200551768223)) (lf 811051) (lf 95666437881902)) (node (node (lf 56628003282983) (lf 981896875395989580) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698504331) (lf 1153049058022850582) (lf 14698504331) (lf 14698504331)) (lf 2040039) (lf 138547391594592))) (node (node (node (lf 7379454317793767374980) (lf 981879283209945132) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155307) (lf 8117261023746805940236) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311441649815) (lf 990910671452045344) (lf 119311441649815) (lf 119311441649815)) (lf 3309863)) (node (node (lf 1237015) (lf 14362001462) (lf 1237015) (lf 1237015)) (node (lf 136351858458776) (lf 936826793187606542) (lf 136351858458776) (lf 136351858458776)) (node (lf 6510321697) (lf 1153030368875036732) (lf 6510321697) (lf 6510321697)) (lf 3375473)) (node (node (lf 34636831121431) (lf 13825212494) (lf 34636831121431) (lf 34636831121431)) (node (lf 125907840344261) (lf 1044938474622779412) (lf 125907840344261) (lf 125907840344261)) (lf 7315693645) (lf 102263507648570)) (node (node (lf 7046766629) (lf 981897975981359182) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323589) (lf 6936804518712649908250) (lf 130306155323589) (lf 130306155323589)) (lf 141303956185305) (lf 86867861487646)))) (node (node (node (node (lf 1204359) (lf 927828391100006430) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 119854284406874) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967751) (lf 990882084149297184) (lf 131405666967751) (lf 131405666967751)) (lf 140754468700348)) (node (node (lf 918813498284261508) (lf 11677859886) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695688721) (lf 8117396131735627300876) (lf 62125695688721) (lf 62125695688721)) (node (lf 14765744330) (lf 8560081975002093977638) (lf 14765744330) (lf 14765744330)) (lf 3522875)) (node (node (lf 14563877015) (lf 138546787385398) (lf 14563877015) (lf 14563877015)) (node (lf 4094124077) (lf 1153049057485979662) (lf 4094124077) (lf 4094124077)) (node (lf 1892455) (lf 1153042464174211142) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 104464276209814) (lf 138553095848026) (lf 104464276209814) (lf 104464276209814)) (node (lf 7047028807) (lf 7674539171474529533974) (lf 7047028807) (lf 7047028807)) (lf 8523735087) (lf 17046757502))) (node (node (node (lf 1613957) (lf 1144001175227203614) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 972878681226281016) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 846777889042399264) (lf 62128917192777) (lf 62128917192777)) (lf 3547567)) (node (node (lf 7600770206283894702214) (lf 12080037940) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538930286629) (lf 1153049057351761932) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832853197) (lf 8117396151526836600880) (lf 14832853197) (lf 14832853197)) (lf 3211609)) (node (node (lf 8043618172539877081226) (lf 9298077849736501100602) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148527) (lf 140747823333396) (lf 34638576148527) (lf 34638576148527)) (lf 136904835916005) (lf 918828890909671468)) (node (node (lf 88255274378863047984037892) (lf 16643981424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 7010555464011580047382) (lf 15638143177) (lf 15638143177)) (lf 958515) (lf 117656804655190))) (node (node (node (lf 1384583) (lf 117659287601196) (lf 1384583) (lf 1384583)) (node (lf 8707709974640019669132) (lf 1044912086343385100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1769668) (lf 140750239547424) (lf 1769668) (lf 1769668)) (lf 3227927)) (node (node (lf 11879456911) (lf 927840485727911988) (lf 11879456911) (lf 11879456911)) (node (lf 34638307581975) (lf 693632410088325134) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523571287) (lf 7969840217733447778360) (lf 8523571287) (lf 8523571287)) (lf 3424613)) (node (node (lf 6241624097) (lf 1144016568390123578) (lf 6241624097) (lf 6241624097)) (node (lf 139650795946142) (lf 855780690384781332) (lf 139650795946142) (lf 139650795946142)) (lf 1941707) (lf 98964972765236)) (node (node (lf 127005338427555) (lf 112157703012428) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 855768595756744730) (lf 44535388872717) (lf 44535388872717)) (lf 1892567) (lf 1117018060839911524))) (node (node (node (lf 9597722763) (lf 7527082325669036064814) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 792710503452639244) (lf 131404458762415) (lf 131404458762415)) (node (lf 1777753) (lf 140753058463776) (lf 1777753) (lf 1777753)) (lf 3522863)) (node (node (lf 711652314142883974) (lf 15435874358) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550665770) (lf 1153011674090078222) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800657) (lf 8560280145480326545468) (lf 53332555800657) (lf 53332555800657)) (lf 3482023)) (node (node (lf 4228128799) (lf 136353267253326) (lf 4228128799) (lf 4228128799)) (node (lf 56630687948871) (lf 1044939574134423572) (lf 56630687948871) (lf 56630687948871)) (lf 7315497005) (lf 14362386518)) (node (node (lf 11342766245) (lf 1035941170838765646) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 7969840201240773361690) (lf 130306155323533) (lf 130306155323533)) (lf 1024123) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 548869) (lf 117658348077086) (lf 548869) (lf 548869)) (node (lf 12416524453) (lf 1135020364117442638) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 1153025968546758682) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 14020088513050675347548)) (node (node (lf 11476787339) (lf 95663954509870) (lf 11476787339) (lf 11476787339)) (node (lf 131404458745999) (lf 972854491231813644) (lf 131404458745999) (lf 131404458745999)) (node (lf 12691900407449987383320) (lf 7231916400593078714404) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3424565)) (node (node (lf 1253401) (lf 112156629106742) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 7010591488410552565774) (lf 105016045559963) (lf 105016045559963)) (node (lf 827491) (lf 1153040264614051902) (lf 827491) (lf 827491)) (lf 3539315)) (node (node (lf 2080595983) (lf 125358687682646) (lf 2080595983) (lf 2080595983)) (node (lf 127007486173379) (lf 990906273405468692) (lf 127007486173379) (lf 127007486173379)) (lf 16980484269) (lf 1089632))) (node (node (node (lf 1335443) (lf 9371873817837565493278) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 1135032458745249888) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656582) (lf 936839987327189024) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17249067199)) (node (node (lf 81604190059559036492267526) (lf 927837187193028654) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524526761) (lf 8560136003903971360780) (lf 97318524526761) (lf 97318524526761)) (node (lf 1810525) (lf 1153022670817132582) (lf 1810525) (lf 1810525)) (lf 3342661)) (node (node (lf 6107389979) (lf 117660227125306) (lf 6107389979) (lf 6107389979)) (node (lf 8389107757) (lf 936831191234035732) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 1153042464845299792) (lf 15503777959) (lf 15503777959)) (lf 3383707)) (node (node (lf 6509830169) (lf 16912449632) (lf 6509830169) (lf 6509830169)) (node (lf 7047094345) (lf 828744798566613014) (lf 7047094345) (lf 7047094345)) (lf 17114718383) (lf 1117004866700378188))) (node (node (node (lf 1171591) (lf 1134993975838375966) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 7674485122781442850828) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199944) (lf 1044936275599491104) (lf 114912791199944) (lf 114912791199944)) (lf 3260681)) (node (node (lf 1140973581) (lf 113261777895476) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 936826793187508238) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510305367) (lf 8117423173124600873008) (lf 6510305367) (lf 6510305367)) (lf 3359067)) (node (node (lf 1812111373) (lf 963872581281824826) (lf 1812111373) (lf 1812111373)) (node (lf 69823216705567) (lf 104457765650452) (lf 69823216705567) (lf 69823216705567)) (lf 1117020816129196200) (lf 1135001673023848492)) (node (node (lf 125905692598437) (lf 139654889193596) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980291) (lf 7674701301061115166742) (lf 13758980291) (lf 13758980291)) (lf 8389599349) (lf 119855693693018))) (node (node (node (lf 1646725) (lf 11543642156) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 8117243009348296425484) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106587207) (lf 972886377069330464) (lf 48934106587207) (lf 48934106587207)) (lf 3244321)) (node (node (lf 936845489248256140) (lf 98963563479092) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 66524279136309) (lf 8117261024846317568014) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523538511) (lf 1153025970560024632) (lf 8523538511) (lf 8523538511)) (lf 3457383)) (node (node (lf 10478164998020239933452) (lf 126457528238156) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 13624713411) (lf 972878680487821332) (lf 13624713411) (lf 13624713411)) (lf 130857723052202) (lf 112159112134710)) (node (node (lf 1384489) (lf 8043744299713359953998) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 140747823382554) (lf 114912724082885) (lf 114912724082885)) (lf 1693419988130267192) (lf 94568603549726)))) (node (node (node (node (lf 286731) (lf 10604118046) (lf 286731) (lf 286731)) (node (lf 15637881001) (lf 1026938369496318038) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 8117540254620284813338) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 114852565098911132447113276)) (node (node (lf 7453250302387237781643) (lf 112161863598126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 6493992581253686394892) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16711885001) (lf 8560118002699601379364) (lf 16711885001) (lf 16711885001)) (lf 3522871)) (node (node (lf 2214797333) (lf 113256140750902) (lf 2214797333) (lf 2214797333)) (node (lf 104466222637210) (lf 1153025967741452302) (lf 104466222637210) (lf 104466222637210)) (node (lf 107598678076773038304280644) (lf 8560181070686570725444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424633)) (node (node (lf 4228112407) (lf 138552827412566) (lf 4228112407) (lf 4228112407)) (node (lf 8486466154191170060422) (lf 1044956066809085972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523751535) (lf 1089648))) (node (node (node (lf 1089541) (lf 9150548917749667250206) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 138546787516512) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071970524325265550) (lf 828759092217905184) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 141304291885304)) (node (node (lf 96216999387275) (lf 8412679163596036030510) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318457409680) (lf 1153029266142167052) (lf 97318457409680) (lf 97318457409680)) (node (lf 68725718605901) (lf 1153025969352065062) (lf 68725718605901) (lf 68725718605901)) (lf 3260743)) (node (node (lf 120407194820747) (lf 12483166266) (lf 120407194820747) (lf 120407194820747)) (node (lf 139100905971885) (lf 792718200033984532) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642343) (lf 1153049062720471132) (lf 66528037642343) (lf 66528037642343)) (lf 3539327)) (node (node (lf 11208532131) (lf 136354743648356) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 990874387567869974) (lf 14564270279) (lf 14564270279)) (lf 13577312605488510992464) (lf 963883579015348302))) (node (node (node (lf 204807) (lf 98967589650476) (lf 204807) (lf 204807)) (node (lf 103915460010125) (lf 792710503452540940) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912791167120) (lf 972880879511109664) (lf 114912791167120) (lf 114912791167120)) (lf 3244303)) (node (node (lf 2214731789) (lf 126455917625396) (lf 2214731789) (lf 2214731789)) (node (lf 12349513892) (lf 6493929531958414721038) (lf 12349513892) (lf 12349513892)) (node (lf 6510272591) (lf 1153030368069730352) (lf 6510272591) (lf 6510272591)) (lf 3539291)) (node (node (lf 6241345549) (lf 981886980865081402) (lf 6241345549) (lf 6241345549)) (node (lf 105015911243935) (lf 127550328406036) (lf 105015911243935) (lf 105015911243935)) (lf 909411) (lf 918829990421299246)) (node (node (lf 8412526037914533249156) (lf 9371873843126332932172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698537163) (lf 1153040261929697302) (lf 14698537163) (lf 14698537163)) (lf 8389566517) (lf 1135026961791287386))) (node (node (node (lf 1384601) (lf 918828888426643500) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 6936669403027247153164) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839151127) (lf 990906273405468704) (lf 5839151127) (lf 5839151127)) (lf 3227941)) (node (node (lf 10403111059) (lf 102261024309302) (lf 10403111059) (lf 10403111059)) (node (lf 136901614280857) (lf 828740400520101902) (lf 136901614280857) (lf 136901614280857)) (node (lf 12913288357932333383710) (lf 1153042463234687032) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3457387)) (node (node (lf 34636831121435) (lf 139651667968076) (lf 34636831121435) (lf 34636831121435)) (node (lf 11953832472922519257092) (lf 855787287454646292) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584194637) (lf 8926265398)) (node (node (lf 7046766631) (lf 9298122896727891165262) (lf 7046766631) (lf 7046766631)) (node (lf 112713566560397) (lf 6936768489915630878746) (lf 112713566560397) (lf 112713566560397)) (lf 16712016089) (lf 7896017198347805163550)))) (node (node (node (node (lf 1138821) (lf 7600977379558972555294) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 1144031961552781398) (lf 3959808043) (lf 3959808043)) (node (lf 5436465167) (lf 828752495148040224) (lf 5436465167) (lf 5436465167)) (lf 139104127525053)) (node (node (lf 112711552835723) (lf 11677728814) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189365801) (lf 8117360102938608271372) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241869851) (lf 6789194543922755797030) (lf 6241869851) (lf 6241869851)) (lf 3440955)) (node (node (lf 5972959257) (lf 125351037239350) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 1153035863346249742) (lf 1548349) (lf 1548349)) (node (lf 129757943210148) (lf 1153049061109858372) (lf 129757943210148) (lf 129757943210148)) (lf 3219847)) (node (node (lf 105014032031887) (lf 126458467762266) (lf 105014032031887) (lf 105014032031887)) (node (lf 4899528773) (lf 6493947550754970746902) (lf 4899528773) (lf 4899528773)) (lf 7449927759) (lf 17046683653))) (node (node (node (lf 565253) (lf 9371927861033094037534) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651596) (lf 9298194966416557129828) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192783) (lf 972874282441244704) (lf 62128917192783) (lf 62128917192783)) (lf 17249042680)) (node (node (lf 113811198697611) (lf 1135002771931267118) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959857203) (lf 1153035863212032012) (lf 3959857203) (lf 3959857203)) (node (lf 6510321741) (lf 1153040263003439142) (lf 6510321741) (lf 6510321741)) (lf 3260753)) (node (node (lf 981886983952621714) (lf 7600977394952135344186) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1135011022429913260) (lf 936833390257324052) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 66528037642341) (lf 963857190736281630)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 7674593214670058078230) (lf 15638012101) (lf 15638012101)) (lf 13577312604388730732592) (lf 1144027564110495822))) (node (node (node (lf 79791760605869320014184452) (lf 837764095133827116) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 882782497342128140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832836805) (lf 936853181466918944) (lf 14832836805) (lf 14832836805)) (lf 3277077)) (node (node (lf 5436088337) (lf 139650057355316) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 8117243010447808053262) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510207007) (lf 1153040263674527792) (lf 6510207007) (lf 6510207007)) (lf 3514795)) (node (node (lf 6241394709) (lf 1135009369001033786) (lf 6241394709) (lf 6241394709)) (node (lf 105015844126878) (lf 140748628738068) (lf 105015844126878) (lf 105015844126878)) (lf 614443) (lf 1026916381478387758)) (node (node (lf 56628540203047) (lf 981896876469731404) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 792718200034033690) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2040023) (lf 139647037456480))) (node (node (node (lf 1138699) (lf 1135001672419639340) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 8559982881516640485388) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564384919) (lf 140751984590880) (lf 14564384919) (lf 14564384919)) (lf 3375405)) (node (node (lf 47832447049751) (lf 14630469686) (lf 47832447049751) (lf 47832447049751)) (node (lf 136351858360472) (lf 990869989521358862) (lf 136351858360472) (lf 136351858360472)) (node (lf 6510288977) (lf 7969930291925018607676) (lf 6510288977) (lf 6510288977)) (lf 3408241)) (node (node (lf 2214846487) (lf 125358150811726) (lf 2214846487) (lf 2214846487)) (node (lf 15369609413) (lf 140750105313300) (lf 15369609413) (lf 15369609413)) (lf 7315693613) (lf 13691297868)) (node (node (lf 3825606697) (lf 9150566958536455831630) (lf 3825606697) (lf 3825606697)) (node (lf 114912724033677) (lf 8117396139432208695322) (lf 114912724033677) (lf 114912724033677)) (lf 141303956054201) (lf 1035914782559354910)))) (node (node (node (node (lf 1335431) (lf 8486430102297896402974) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 1135026961187078234) (lf 11611234443) (lf 11611234443)) (node (lf 114912858267791) (lf 1044925280483049504) (lf 114912858267791) (lf 114912858267791)) (lf 139104060407996)) (node (node (lf 7527046280383705464964) (lf 136351119769646) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 1153022669072302092) (lf 62125695672361) (lf 62125695672361)) (node (lf 14765744282) (lf 1153018272770555942) (lf 14765744282) (lf 14765744282)) (lf 3350935)) (node (node (lf 14564139161) (lf 139646433230902) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 693636807732150292) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731273252903) (lf 1153049061244076102) (lf 57731273252903) (lf 57731273252903)) (lf 3441021)) (node (node (lf 104464276209806) (lf 139652607492186) (lf 104464276209806) (lf 104464276209806)) (node (lf 5436416069) (lf 8117261029244364079126) (lf 5436416069) (lf 5436416069)) (lf 7449731119) (lf 963882479369502796))) (node (node (node (lf 122887) (lf 8486529181489698734110) (lf 122887) (lf 122887)) (node (lf 103915460059301) (lf 972878682836893752) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192721) (lf 855785088431357984) (lf 62128917192721) (lf 62128917192721)) (lf 3383707)) (node (node (lf 7600842263877932630150) (lf 102266661453876) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 675618010907705358) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980353243) (lf 8560118009296671146032) (lf 16980353243) (lf 16980353243)) (lf 3227993)) (node (node (lf 2214813717) (lf 8043708259921224646714) (lf 2214813717) (lf 2214813717)) (node (lf 34638576148511) (lf 90162369658900) (lf 34638576148511) (lf 34638576148511)) (lf 136904835899593) (lf 94566926254124)) (node (node (lf 88255274414891845003001860) (lf 16912449648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 1153018271696814102) (lf 1663051) (lf 1663051)) (lf 811091) (lf 1026938371710943318))) (node (node (node (lf 1646727) (lf 119858310889516) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488437388) (lf 140746883760140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1802436) (lf 936856480001851424) (lf 1802436) (lf 1802436)) (lf 3277079)) (node (node (lf 14026940559) (lf 8043744285419708792884) (lf 14026940559) (lf 14026940559)) (node (lf 11437260579666835947558) (lf 6493947546356924235790) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 6107619359) (lf 8560136028093227171896) (lf 6107619359) (lf 6107619359)) (lf 3457381)) (node (node (lf 4093812749) (lf 113263388508236) (lf 4093812749) (lf 4093812749)) (node (lf 1144019321196232862) (lf 936845484885409812) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1941675) (lf 1026919680013271092)) (node (node (lf 783718705347707014) (lf 1135019264605683788) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344827939109294114947140) (lf 936833390257373210) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139654621610198) (lf 1117019160351539302))) (node (node (node (lf 10403029131) (lf 7896017207143898185774) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 828739301008474124) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769431) (lf 8117315080136474017828) (lf 66526963769431) (lf 66526963769431)) (lf 3211569)) (node (node (lf 7895918115861830975622) (lf 917558) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665754) (lf 7305658328797149446158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800609) (lf 1153042463503122492) (lf 53332555800609) (lf 53332555800609)) (lf 3359091)) (node (node (lf 17044242358287) (lf 138552290541646) (lf 17044242358287) (lf 17044242358287)) (node (lf 98530627489893313900199942) (lf 140750239547412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980484325) (lf 14362402902)) (node (node (lf 11879653543) (lf 113257214640206) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629957) (lf 8117414153830718210074) (lf 130306960629957) (lf 130306960629957)) (lf 1040507) (lf 837756398552432670))))) (node (node (node (node (node (lf 90119) (lf 119857371365406) (lf 90119) (lf 90119)) (node (lf 15637749925) (lf 981902372954128470) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 8117450182627737239578) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 14020088513050675347516)) (node (node (lf 13624270987) (lf 102266258800686) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 990868890009731084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564384969) (lf 8117360116132747804708) (lf 14564384969) (lf 14564384969)) (lf 3473717)) (node (node (lf 1677910037) (lf 1135019264605519926) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 1153022669206519822) (lf 103916399583387) (lf 103916399583387)) (node (lf 843875) (lf 8560280146579838173246) (lf 843875) (lf 843875)) (lf 3252619)) (node (node (lf 4228112411) (lf 126458199326806) (lf 4228112411) (lf 4228112411)) (node (lf 127008023109831) (lf 1044949469739221012) (lf 127008023109831) (lf 127008023109831)) (lf 15906480301) (lf 786439))) (node (node (node (lf 1597587) (lf 8043744273325080887326) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 126451354222688) (lf 12550758539) (lf 12550758539)) (node (lf 936862535504150670) (lf 990883183660941344) (lf 936862535504150670) (lf 936862535504150670)) (lf 141304358887615)) (node (node (lf 81605370651179753903570950) (lf 9371873826633658515502) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524526737) (lf 1153024868095590412) (lf 97318524526737) (lf 97318524526737)) (node (lf 53332555817037) (lf 1153024869840420902) (lf 53332555817037) (lf 53332555817037)) (lf 3162439)) (node (node (lf 102815008776339) (lf 119859250413626) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399665325) (lf 990874387567788052) (lf 103916399665325) (lf 103916399665325)) (node (lf 1908841) (lf 1153049061915164752) (lf 1908841) (lf 1908841)) (lf 3408255)) (node (node (lf 10625756950164884619280) (lf 17046683744) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7047159881) (lf 846759197344530454) (lf 7047159881) (lf 7047159881)) (lf 16040714415) (lf 1135019265209892940))) (node (node (node (lf 1237127) (lf 95669054717996) (lf 1237127) (lf 1237127)) (node (lf 103915728511117) (lf 1152999579327774732) (lf 103915728511117) (lf 103915728511117)) (node (lf 941365585509941392) (lf 140749836845088) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293449)) (node (node (lf 2214731791) (lf 117659824472116) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447589) (lf 140747017977870) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510305359) (lf 1153025970023153712) (lf 6510305359) (lf 6510305359)) (lf 3440987)) (node (node (lf 4093861909) (lf 963872582355566650) (lf 4093861909) (lf 4093861909)) (node (lf 34638307647519) (lf 114354578259988) (lf 34638307647519) (lf 34638307647519)) (lf 1117020815994978472) (lf 11677319173)) (node (node (lf 125906229502117) (lf 927853679867445324) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698520779) (lf 1153025968278323222) (lf 14698520779) (lf 14698520779)) (lf 8121131109) (lf 1026940570734198874))) (node (node (node (lf 1253521) (lf 136350985551916) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1153003977374351372) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106587159) (lf 1044943972181000224) (lf 48934106587159) (lf 48934106587159)) (lf 3277089)) (node (node (lf 1204243) (lf 1144013269855109172) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 8559982882616152113166) (lf 66524279136281) (lf 66524279136281)) (node (lf 5839118367) (lf 1153035866164822072) (lf 5839118367) (lf 5839118367)) (lf 3539303)) (node (node (lf 1302559) (lf 13691125836) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 990893079265738772) (lf 13624729795) (lf 13624729795)) (lf 1941613) (lf 117653515976709)) (node (node (lf 2751782949) (lf 963883576398102606) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301387) (lf 8117306067439661121562) (lf 121510062301387) (lf 121510062301387)) (lf 1693419988130136120) (lf 95668115193886)))) (node (node (node (node (lf 548875) (lf 136350046027806) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1035945568885276758) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 8560280126788628873242) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141304224653533)) (node (node (lf 5167751181) (lf 113261375242286) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959783715618958) (lf 6789194529629104635916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711884953) (lf 1153024869706203172) (lf 16711884953) (lf 16711884953)) (lf 3309881)) (node (node (lf 3825410069) (lf 117654187327542) (lf 3825410069) (lf 3825410069)) (node (lf 855787295844155546) (lf 1153029266276384782) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 107598678076773038304280612) (lf 1153030369411907652) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3449251)) (node (node (lf 4228112399) (lf 139652339056726) (lf 4228112399) (lf 4228112399)) (node (lf 8486466157489772093574) (lf 140752253059092) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7584211023) (lf 917511))) (node (node (node (lf 106501) (lf 9371909846634584522782) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 139646433362016) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 846773490995822624) (lf 1712209) (lf 1712209)) (lf 141304291885304)) (node (node (lf 96217938927759) (lf 981880382721572910) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318457376912) (lf 1153030365653811212) (lf 97318457376912) (lf 97318457376912)) (node (lf 6241869901) (lf 8117450189224807006246) (lf 6241869901) (lf 6241869901)) (lf 3342663)) (node (node (lf 120409073901723) (lf 136351925076026) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916332548268) (lf 828746997589819412) (lf 103916332548268) (lf 103916332548268)) (lf 62129454243913) (lf 8926265351)) (node (node (lf 11476967587) (lf 138553766936676) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 1044917583901622294) (lf 15638012103) (lf 15638012103)) (lf 13577312605488510992432) (lf 113258623926350))) (node (node (node (lf 598023) (lf 810742497369554988) (lf 598023) (lf 598023)) (node (lf 130304812884133) (lf 828739301008375820) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912656949392) (lf 990895278289027104) (lf 114912656949392) (lf 114912656949392)) (lf 3260687)) (node (node (lf 3288473613) (lf 12080513076) (lf 3288473613) (lf 3288473613)) (node (lf 12617949348) (lf 6789077437138304417806) (lf 12617949348) (lf 12617949348)) (node (lf 8523620439) (lf 8117504237917893689392) (lf 8523620439) (lf 8523620439)) (lf 3277151)) (node (node (lf 6241624091) (lf 9298140900131284402234) (lf 6241624091) (lf 6241624091)) (node (lf 140200551866543) (lf 17180131348) (lf 140200551866543) (lf 140200551866543)) (lf 909387) (lf 963865986695086126)) (node (node (lf 8412526040113757855876) (lf 8043744298613848326220) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893197963) (lf 8560280124589605617686) (lf 13893197963) (lf 13893197963)) (lf 7852564533) (lf 125353251864672))) (node (node (node (lf 1646745) (lf 918828889500385324) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 7010456379322219577356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839052823) (lf 1044949469739221024) (lf 5839052823) (lf 5839052823)) (lf 3309861)) (node (node (lf 10335994003) (lf 13690830902) (lf 10335994003) (lf 10335994003)) (node (lf 101716906541208) (lf 846754799298019342) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321753) (lf 1153025970828460092) (lf 6510321753) (lf 6510321753)) (lf 3539307)) (node (node (lf 2214846491) (lf 117661569302606) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 936852081955274772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584194605) (lf 6442893319)) (node (node (lf 3288670245) (lf 9371909873022863589454) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849485) (lf 8117360110635189665818) (lf 121509793849485) (lf 121509793849485)) (lf 16712016057) (lf 8043591150937750011934)))) (node (node (node (node (lf 1204357) (lf 7896134291938117009438) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 1026940568519573594) (lf 11745468587) (lf 11745468587)) (node (lf 5302181903) (lf 846766893925957664) (lf 5302181903) (lf 5302181903)) (lf 140754468831452)) (node (node (lf 112711552868493) (lf 125356003328046) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189365777) (lf 1153018271025725452) (lf 26941189365777) (lf 26941189365777)) (node (lf 104576584816600607743361050) (lf 6936768496512700645414) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3473723)) (node (node (lf 5973155865) (lf 126450683084854) (lf 5973155865) (lf 5973155865)) (node (lf 4094124085) (lf 1153040261392826382) (lf 4094124085) (lf 4094124085)) (node (lf 127558718357668) (lf 8560226107782356140102) (lf 127558718357668) (lf 127558718357668)) (lf 3375485)) (node (node (lf 105014031999119) (lf 14630649946) (lf 105014031999119) (lf 105014031999119)) (node (lf 5436416071) (lf 6936669408524805292054) (lf 5436416071) (lf 5436416071)) (lf 7449927727) (lf 17046741118))) (node (node (node (lf 1155205) (lf 1026907583170740254) (lf 1155205) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 9298276031209849946212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418185) (lf 990888681219162144) (lf 62127843418185) (lf 62127843418185)) (lf 3416479)) (node (node (lf 113811198828687) (lf 1144009971320225838) (lf 113811198828687) (lf 113811198828687)) (node (lf 3959873587) (lf 1153040261258608652) (lf 3959873587) (lf 3959873587)) (node (lf 8389402717) (lf 1153049059096592422) (lf 8389402717) (lf 8389402717)) (lf 3342673)) (node (node (lf 981886983952621706) (lf 918836585008037946) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 138551150149804) (lf 990876586591076372) (lf 138551150149804) (lf 138551150149804)) (lf 62129454227529) (lf 86870344859678)) (node (node (lf 55528894341157) (lf 138553901154406) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335817) (lf 8117315072439892623382) (lf 14564335817) (lf 14564335817)) (lf 958563) (lf 981902375437156438))) (node (node (node (lf 1187975) (lf 112161729380396) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 936825693675880460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14765719748) (lf 990896377800671264) (lf 14765719748) (lf 14765719748)) (lf 3162391)) (node (node (lf 5436219409) (lf 7600977391653600460852) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 8559964868217642598414) (lf 34638441930775) (lf 34638441930775)) (node (lf 8523620383) (lf 1153042462697816112) (lf 8523620383) (lf 8523620383)) (lf 3375461)) (node (node (lf 4093911053) (lf 1144016568389992506) (lf 4093911053) (lf 4093911053)) (node (lf 139650796044462) (lf 828759092217905172) (lf 139650796044462) (lf 139650796044462)) (lf 109412288176133264657432618) (lf 12080685108)) (node (node (lf 88858040197222780681601030) (lf 9298140910026889052236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 828746997589868570) (lf 1679437) (lf 1679437)) (lf 2089191) (lf 1035953267547095140))) (node (node (node (lf 1006739467) (lf 810743594062610478) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 1153006176397639692) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430036119) (lf 1044956066809085984) (lf 14430036119) (lf 14430036119)) (lf 3457325)) (node (node (lf 84022336846697872777953286) (lf 786486) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1116994424494424216) (lf 1044913185855111182) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510288929) (lf 1153035866433257532) (lf 6510288929) (lf 6510288929)) (lf 3441009)) (node (node (lf 34636831121423) (lf 126457662455886) (lf 34636831121423) (lf 34636831121423)) (node (lf 8412634141899923931268) (lf 936853181466918932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389501005) (lf 13825515598)) (node (node (lf 7046832169) (lf 9371927887421373104206) (lf 7046832169) (lf 7046832169)) (node (lf 130306960662733) (lf 1153022670011826202) (lf 130306960662733) (lf 130306960662733)) (lf 136904835801273) (lf 102265185058846)))) (node (node (node (node (lf 1204363) (lf 927828392173748254) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 1144034160576036954) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967695) (lf 140748494503968) (lf 131405666967695) (lf 131405666967695)) (lf 2089087)) (node (node (lf 918828891447050372) (lf 138550143057966) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695672337) (lf 7010609501709550452748) (lf 62125695672337) (lf 62125695672337)) (node (lf 120960977551514) (lf 7674674288259443916838) (lf 120960977551514) (lf 120960977551514)) (lf 3547567)) (node (node (lf 1269787) (lf 139646433361974) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 82465519747092) (lf 8389107771) (lf 8389107771)) (node (lf 13208364209916567371846) (lf 8117540284307098763344) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3473789)) (node (node (lf 104464276177038) (lf 15435874400) (lf 104464276177038) (lf 104464276177038)) (node (lf 5973286981) (lf 1153006177068728342) (lf 5973286981) (lf 5973286981)) (lf 16040911055) (lf 112159112298572))) (node (node (node (lf 188423) (lf 9150611968144450551838) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 936852083230507068) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 936849882931986464) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178761)) (node (node (lf 7600842271574581174406) (lf 837768493180338228) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 31339638464533) (lf 693632409685622798) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103053766861) (lf 1153022671488221232) (lf 139103053766861) (lf 139103053766861)) (lf 3277145)) (node (node (lf 2214813709) (lf 927843784262795322) (lf 2214813709) (lf 2214813709)) (node (lf 69823216705591) (lf 96760244731924) (lf 69823216705591) (lf 69823216705591)) (lf 136904835899561) (lf 1026915281966759980)) (node (node (lf 99517413499043) (lf 17046683760) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302231115) (lf 7010591492808599076886) (lf 5302231115) (lf 5302231115)) (lf 811059) (lf 117656670568534))) (node (node (node (lf 1187973) (lf 11543511084) (lf 1187973) (lf 1187973)) (node (lf 1433647) (lf 675616912067182604) (lf 1433647) (lf 1433647)) (node (lf 14765719748) (lf 990899676335603744) (lf 14765719748) (lf 14765719748)) (lf 3293463)) (node (node (lf 11879456909) (lf 8412679166894570913844) (lf 11879456909) (lf 11879456909)) (node (lf 11437260579666835947542) (lf 6789095451536813932558) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 8523571279) (lf 1153024871048380472) (lf 8523571279) (lf 8523571279)) (lf 3359079)) (node (node (lf 6241296397) (lf 117661435084876) (lf 6241296397) (lf 6241296397)) (node (lf 1597507) (lf 990888681219162132) (lf 1597507) (lf 1597507)) (lf 1958091) (lf 1116991672560844852)) (node (node (lf 1035920284480454790) (lf 1144026463994642508) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947084) (lf 972862187813208090) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2039929) (lf 138547391594608))) (node (node (node (lf 11476770955) (lf 8043591159733843034158) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 846753699786391564) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526963769417) (lf 6789194542823244169252) (lf 66526963769417) (lf 66526963769417)) (lf 3244337)) (node (node (lf 963853893275631750) (lf 16643981366) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 1153012773601722382) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555735073) (lf 1153049060572987452) (lf 53332555735073) (lf 53332555735073)) (lf 3391859)) (node (node (lf 34636696870935) (lf 139651802185806) (lf 34636696870935) (lf 34636696870935)) (node (lf 98531217785703672605851654) (lf 140750642249748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676941) (lf 14630469637)) (node (node (lf 12416524455) (lf 1135020364117311566) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 8560136011600552755226) (lf 121509793800333) (lf 121509793800333)) (lf 1007707) (lf 9150422816960100646942))))) (node (node (node (node (node (lf 155655) (lf 10603986974) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 981902374027870294) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 8117504225823265783834) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 14020088513050675216444)) (node (node (lf 11476885643) (lf 7896044228741662457902) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 1044912086343483404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711885015) (lf 8560081973902582349860) (lf 16711885015) (lf 16711885015)) (lf 3359031)) (node (node (lf 2214797335) (lf 963883575726948406) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 7010609502809062080526) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 1153042463637340222) (lf 1876069) (lf 1876069)) (lf 3375481)) (node (node (lf 34636696838159) (lf 14362214486) (lf 34636696838159) (lf 34636696838159)) (node (lf 7896134315035445444742) (lf 140751447654420) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1957999) (lf 15301910628))) (node (node (node (lf 1597603) (lf 963857188119035934) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1135033558256894048) (lf 1417261) (lf 1417261)) (node (lf 1071971074416656526) (lf 1044926379994693664) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 140754603065534)) (node (node (lf 81605370723237347941498886) (lf 8043744282121173909550) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 797232803100295312) (lf 8117423153333391573004) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 68725987057755) (lf 7674701309857208188966) (lf 68725987057755) (lf 68725987057755)) (lf 3211591)) (node (node (lf 120407194820755) (lf 12483035194) (lf 120407194820755) (lf 120407194820755)) (node (lf 139100906021045) (lf 140747554865172) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129454243941) (lf 1153042465382170712) (lf 62129454243941) (lf 62129454243941)) (lf 3441023)) (node (node (lf 2617548835) (lf 126459138850916) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 855766396733489174) (lf 13490512069) (lf 13490512069)) (lf 62129856716849) (lf 1144026464598868044))) (node (node (node (lf 1368199) (lf 7527055302971760164908) (lf 1368199) (lf 1368199)) (node (lf 130304812916909) (lf 693631310173995020) (lf 130304812916909) (lf 130304812916909)) (node (lf 941365585509941392) (lf 855787287454646304) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326217)) (node (node (lf 3288473615) (lf 119858847760436) (lf 3288473615) (lf 3288473615)) (node (lf 103366442524836) (lf 5682272792713718054926) (lf 103366442524836) (lf 103366442524836)) (node (lf 8523620443) (lf 8117450194722365145136) (lf 8523620443) (lf 8523620443)) (lf 3473755)) (node (node (lf 6241345557) (lf 9150548933142830039098) (lf 6241345557) (lf 6241345557)) (node (lf 69823216672815) (lf 118753161642004) (lf 69823216672815) (lf 69823216672815)) (lf 909421) (lf 11678031918)) (node (node (lf 6641602578041397330052) (lf 8412643151291691417676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 1153030366324899862) (lf 13758980235) (lf 13758980235)) (lf 8121131061) (lf 119855693824090))) (node (node (node (lf 1384593) (lf 138550008840236) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 693631310576697356) (lf 34637904994319) (lf 34637904994319)) (node (lf 5973401671) (lf 140750776483872) (lf 5973401671) (lf 5973401671)) (lf 3178789)) (node (node (lf 1543675923) (lf 1135006070466281524) (lf 1543675923) (lf 1543675923)) (node (lf 11511025036863824265240) (lf 1153006176531857422) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523538463) (lf 1153040264211398712) (lf 8523538463) (lf 8523538463)) (lf 3359083)) (node (node (lf 18144022454295) (lf 136353133035596) (lf 18144022454295) (lf 18144022454295)) (node (lf 111063963566275) (lf 1044936275599491092) (lf 111063963566275) (lf 111063963566275)) (lf 7584194661) (lf 117656670355510)) (node (node (lf 3288670247) (lf 963883577471844430) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082829) (lf 8117315074638915878938) (lf 114912724082829) (lf 114912724082829)) (lf 17249018073) (lf 783713203023888414)))) (node (node (node (node (lf 286739) (lf 138549069316126) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 117655261151318) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 1153042461221421082) (lf 1695823) (lf 1695823)) (lf 141304224653501)) (node (node (lf 81000834017446539126980612) (lf 117659421818926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 6936768482219049484300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1117012018962432152) (lf 1153035864822644772) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3359035)) (node (node (lf 5972893717) (lf 119853210615862) (lf 5972893717) (lf 5972893717)) (node (lf 103366643761306) (lf 1153030365788028942) (lf 103366643761306) (lf 103366643761306)) (node (lf 128108474179749) (lf 8560226106682844512324) (lf 128108474179749) (lf 128108474179749)) (lf 3473785)) (node (node (lf 87421577519247) (lf 14630518874) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486466157489704943750) (lf 140753058463764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584210991) (lf 16644087928))) (node (node (node (lf 172037) (lf 981871586628550686) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 1144052852273938528) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412365) (lf 855780690384781344) (lf 53331750412365) (lf 53331750412365)) (lf 17249059068)) (node (node (lf 113810124972175) (lf 1035923578652721198) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318323159184) (lf 8117504218126684389388) (lf 97318323159184) (lf 97318323159184)) (node (lf 8389369947) (lf 1153030367398641702) (lf 8389369947) (lf 8389369947)) (lf 3457357)) (node (node (lf 837756402512576650) (lf 138550948364346) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551150198964) (lf 846761396367736852) (lf 138551150198964) (lf 138551150198964)) (lf 62129454243881) (lf 10604306462)) (node (node (lf 11476983971) (lf 139653278580836) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 140747554947094) (lf 14027399365) (lf 14027399365)) (lf 13577312605488510795824) (lf 113258758144078))) (node (node (node (lf 335889) (lf 11543167020) (lf 335889) (lf 335889)) (node (lf 130304812884109) (lf 846753699786293260) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 1044938474622779424) (lf 6107619411) (lf 6107619411)) (lf 3326223)) (node (node (lf 5435957261) (lf 136351522422836) (lf 5435957261) (lf 5435957261)) (node (lf 103366442524836) (lf 6936651389728249266190) (lf 103366442524836) (lf 103366442524836)) (node (lf 6510272543) (lf 1153035865627951152) (lf 6510272543) (lf 6510272543)) (lf 3318163)) (node (node (lf 2214764557) (lf 1026922976333529146) (lf 2214764557) (lf 2214764557)) (node (lf 140200551866527) (lf 990882084149297172) (lf 140200551866527) (lf 140200551866527)) (lf 909355) (lf 981880385204600878)) (node (node (lf 1368103) (lf 963882476886474828) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 1153042460952985622) (lf 14698504387) (lf 14698504387)) (lf 2089209) (lf 8926396512))) (node (node (node (lf 1646761) (lf 8043744281021662281772) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 7674539165976971395084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564384967) (lf 140751447654432) (lf 14564384967) (lf 14564384967)) (lf 3162407)) (node (node (lf 10182836929063844724740) (lf 13825065014) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136351858458792) (lf 855761998686978062) (lf 136351858458792) (lf 136351858458792)) (node (lf 6510321745) (lf 1153029269363392572) (lf 6510321745) (lf 6510321745)) (lf 3285391)) (node (node (lf 18144022421519) (lf 119860592590926) (lf 18144022421519) (lf 18144022421519)) (node (lf 13758931139) (lf 990895278289027092) (lf 13758931139) (lf 13758931139)) (lf 8389501029) (lf 12483338298)) (node (node (lf 3825541157) (lf 981897974907617358) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301381) (lf 1153018271965249562) (lf 121510062301381) (lf 121510062301381)) (lf 16711884985) (lf 10603642910)))) (node (node (node (node (lf 1138823) (lf 8043708244528061857822) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 1035947767908532314) (lf 11611234467) (lf 11611234467)) (node (lf 114912858300559) (lf 936838887815544864) (lf 114912858300559) (lf 114912858300559)) (lf 140754468831420)) (node (node (lf 774698310208405636) (lf 126455514972206) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688749) (lf 6936804511016068513804) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510733373595) (lf 8117360117232259432486) (lf 121510733373595) (lf 121510733373595)) (lf 3506491)) (node (node (lf 12416393367) (lf 7516979254) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 1153042460416114702) (lf 68723570860085) (lf 68723570860085)) (node (lf 129757741613220) (lf 1153035867104346182) (lf 129757741613220) (lf 129757741613220)) (lf 3391869)) (node (node (lf 87421510402190) (lf 136354072559706) (lf 87421510402190) (lf 87421510402190)) (node (lf 5973286983) (lf 7010456384819777716246) (lf 5973286983) (lf 5973286983)) (lf 8523735119) (lf 17046683655))) (node (node (node (lf 1351813) (lf 86868935573534) (lf 1351813) (lf 1351813)) (node (lf 103915728511147) (lf 9298276032309361573990) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192781) (lf 140749299908640) (lf 62128917192781) (lf 62128917192781)) (lf 3514795)) (node (node (lf 6420178585566483398790) (lf 9298194936729743179822) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 1153042460281896972) (lf 1482805) (lf 1482805)) (node (lf 8389369933) (lf 6936804530807277813808) (lf 8389369933) (lf 8389369933)) (lf 3178841)) (node (node (lf 981886983751221386) (lf 918836586081779770) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 1044919782924828692) (lf 1564735) (lf 1564735)) (lf 66528037642313) (lf 11543814188)) (node (node (lf 88253503491431971867082756) (lf 139653412798566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638077641) (lf 1153012774138593302) (lf 15638077641) (lf 15638077641)) (lf 958547) (lf 117656670437462))) (node (node (node (lf 1253511) (lf 113261241024556) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486540) (lf 990868890009632780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1802456) (lf 1044939574134423584) (lf 1802456) (lf 1802456)) (lf 3211543)) (node (node (lf 9731956877) (lf 918833286473154612) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 1153003977508569102) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619407) (lf 1153049059767681072) (lf 6107619407) (lf 6107619407)) (lf 3391845)) (node (node (lf 6241394701) (lf 1135009369001164858) (lf 6241394701) (lf 6241394701)) (node (lf 139650796044446) (lf 846773490995822612) (lf 139650796044446) (lf 139650796044446)) (lf 1958125) (lf 918833288956182580)) (node (node (lf 88859811084653856798556166) (lf 1026932871938179148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 846761396367786010) (lf 42336231399437) (lf 42336231399437)) (lf 2089175) (lf 125353251962980))) (node (node (node (lf 1812062219) (lf 98967723868206) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 738667307118886924) (lf 105015240155279) (lf 105015240155279)) (node (lf 118761685827734) (lf 140752253059104) (lf 118761685827734) (lf 118761685827734)) (lf 3457327)) (node (node (lf 84023517438318590189256710) (lf 15301640246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 140747018076174) (lf 1531963) (lf 1531963)) (node (lf 6510223393) (lf 1153040264479834172) (lf 6510223393) (lf 6510223393)) (lf 3457393)) (node (node (lf 2214846479) (lf 13825343566) (lf 2214846479) (lf 2214846479)) (node (lf 1630279) (lf 990896377800671252) (lf 1630279) (lf 1630279)) (lf 8389500973) (lf 13825531982)) (node (node (lf 7046897705) (lf 1026933971449806926) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301325) (lf 7674692296060883664922) (lf 121510062301325) (lf 121510062301325)) (lf 1153058409375531192) (lf 7600896314765679738910)))) (node (node (node (node (lf 1335435) (lf 9150512888952648220702) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 1144034160576168026) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 828753594659684384) (lf 113813078204559) (lf 113813078204559)) (lf 1720444884832075838)) (node (node (lf 918828891648401540) (lf 139649654702126) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11215841098488869093392) (lf 7674692288364302270476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960977551514) (lf 8117396146029278461990) (lf 120960977551514) (lf 120960977551514)) (lf 3195205)) (node (node (lf 3959676955) (lf 112162668904506) (lf 3959676955) (lf 3959676955)) (node (lf 4094074925) (lf 828744798566531092) (lf 4094074925) (lf 4094074925)) (node (lf 13208364209916567371814) (lf 1153040265822011472) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3539325)) (node (node (lf 2214846489) (lf 917600) (lf 2214846489) (lf 2214846489)) (node (lf 7047028805) (lf 747680004065984534) (lf 7047028805) (lf 7047028805)) (lf 16040911023) (lf 1026932874152804428))) (node (node (node (lf 319495) (lf 9298185920734395400222) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 140751447810128) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553901350691461298454544) (lf 972878680487821344) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3211529)) (node (node (lf 7600842271574514024582) (lf 837768494254080052) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661720085) (lf 78067473219598) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353229) (lf 1153024870511509552) (lf 16980353229) (lf 16980353229)) (lf 3293529)) (node (node (lf 4093911067) (lf 927843785336537146) (lf 4093911067) (lf 4093911067)) (node (lf 34638576082975) (lf 101158828113940) (lf 34638576082975) (lf 34638576082975)) (lf 1117020816129425608) (lf 94566926385196)) (node (node (lf 125905692565667) (lf 138555109113976) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107537483) (lf 7674674279463350894614) (lf 6107537483) (lf 6107537483)) (lf 679987) (lf 117656804786262))) (node (node (node (lf 1253509) (lf 125355869110316) (lf 1253509) (lf 1253509)) (node (lf 26941189349415) (lf 6936651388628737638412) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 140750642249760) (lf 1761367) (lf 1761367)) (lf 3326231)) (node (node (lf 14026940557) (lf 981883681256456244) (lf 14026940557) (lf 14026940557)) (node (lf 11437260579116744491030) (lf 6936669404126758780942) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107553823) (lf 7674701319752812838968) (lf 6107553823) (lf 6107553823)) (lf 3408231)) (node (node (lf 6241624085) (lf 119860458373196) (lf 6241624085) (lf 6241624085)) (node (lf 4765294659) (lf 140749299908628) (lf 4765294659) (lf 4765294659)) (lf 1958059) (lf 1116991671687872519)) (node (node (lf 1035923583082487942) (lf 9298276018015710412876) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939107644646129676) (lf 990876586591125530) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 66527500640313) (lf 139647037456496))) (node (node (node (lf 13624254603) (lf 8412526041208705155118) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 855760899175350284) (lf 105015105872015) (lf 105015105872015)) (node (lf 12691792317210438467608) (lf 6936768495413189017636) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260721)) (node (node (lf 963857191877664902) (lf 16912449590) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 94905178115550791936065562) (lf 7674638246268285353998) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287299617) (lf 8117504245614475083838) (lf 53332287299617) (lf 53332287299617)) (lf 3424627)) (node (node (lf 2080595991) (lf 119861129461846) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 140750776483860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906676909) (lf 14630469639)) (node (node (lf 15637749927) (lf 1144027563506270286) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 1153024869035114522) (lf 130305886822541) (lf 130305886822541)) (lf 1007675) (lf 112160789856286))))))
set_option maxRecDepth 524288 in
private def p21753 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fe377867e8c9b1bbc32646ab8dde1aca354c6ef0d551a8638286a08cb31c1432c469d8e0a1aa2345c69d0d15198636986608dd71be437546d98df21bda367c70d0e151a0e38686828d471c3436c469b8d361a8a360c69b0d811ad634d86b48d5b1a6c35646718d9e19c2336c6cf0cd91a7e389869e8cdf1c4433745c18e061702376c7010b81191e37d85c08aab1bb42aa40538c8e014a322c64500a518fe31f80528c7b18f402942f98bfe0be2180c5ff06010bee2ff82fa85ff17fc17f46038bf2180a305c5f90c1518262fc8608892b17f424a450d8a0614326e8c0431c0136e60228dd09b57010c6dc4d738b4636aa023c0471ae5025e06e80969b2b08646ca4d7f8b4a35fa155c045055535be0fc8d6e9ab701ec6ad41db808e076a0eec04703b9078602381e0871701241c5438f80920e3a1c4c04907110e1e0248386871b01241c6436580920d920efc04703bd072601b81c8813b00d404e4099806a026205dc043017502fe02180be81f7011407d40fd808a03f2080c045020103fe02280fe817b010c05e40b7808602da05cc0430171026e01a809a813f00d404f40f9808a03e20e3c037038d073601b81cc839700dc0e5437580720dd2701c0431c0525362fc894c9c1f02dc0418e0d810a158a705c52b11f1382658c81691821381e4dd889d052e219a702ca5d163a050c5c84e0381b6105c700c085017125362fe85ff129908c62b981b5046132ae024847694232c2c1328caa93d7284426884cd13d528464fe84e3142137fe5f7813d15292fd65b4813b17e922de2cc8591116d373601083cd1b992a9e5538b77029e3152538c13b029e29c26fec3c1084d37ee53f8b4302ba31526d4c017003204c2390c80f0342268a38bc5f91b511b4628285950e41140628086d10e2d1c860e9851e8d1f17e4390463b8c761a3a6fcc5c90ade18162fc86048ceb1be433a4df7806e0b32303c5f90c0d34e61098d389beb2d340a18a889be708dc2b14df1969a37be544814317c535d615e8c1c8e4318146ba87209bdb29ac53e814317ad29ae09d814f14d536a66d4868e9bd7102c3b946db8bfe084c19c82f88d0b0b0436d86f90d0919de33b86949bd31be436d4de78fea0d2447446418e0a19040294dc5887e37140294dc780a6371c0db4de58b9215bc28182cb059206cc189850d0c0a1b64386871a9bc7045c0384de188e206726efc6b70cab1c4432a46fd8e321bf42e042a180a61904382867d0541372e6e586588ca31c4c3284ddd81ce03da6edcddb0986131426389ec9bb7376c4ff84d71425376e26c84dd13c937664f784e31409375e50484cb13e9278e26684d113c537564d28dd3931e13644c04dd1823203e26e7ca1b09b228426e6c38b08551a2638686888dff1c3437f85c08d030b0438c86808d771c1435d4dcb8e0a198a6e4c6e30d29192638986489b8f19a431f464380a6190c35e4dc58c821c14358466b8e0a19aa6e1c0db00e104d608d8070826704d400e81328d331a6434e86ca9b1712ec30a46e78aaa16ac6c586e69a9f17fc09184ad1a9d370634e86988dc71be43714d798bfe0cf46bc47218e4236126dfc4490e2936f6070844d1b7701bc15746d18e321b42548c22f152136e606c80b886f30de428e43bd896615e404683bc9b6f05040a98b309b6b15046d9c20705e936c61e284b9093d36be32180529b5b08142a1468d8d9e1a326d5c34d0c4d18ee31d86728dd71bac2aa46358c6a1c5a6d4c63b0e2a18126d3c21f0ac5369610f834d0621368e05a84269b430dcc2014d9f843e0d3418446c38e461b0a155c0eb02010aa615580670551367609684a08c3f16642fd83470c3d366e1e683c9005119e62fd86030cf236662fd85910c3d36261e08d889b2f07fc0fc85128d9318ec37385548c6f18dc36443c3878e0f0c0144d958652160c1294d938dc21c9a357c6f90d5d36462d68d8f8e2e1c643794d8d9a5e1bc26c5c7230de136262c28d6c9b0f162c6c2c5fb0c3d360e2be85629b0315ec2894b7b98b22aa65bd814f155135fe05a821f06960a2a6bec21f051519e66ba87208c7318e433c46e18e1a1b82178c2f10aa935ee2aa86c70df21baa6bcc2b505f135de10982b5060135d639187148cef1be433b4d7383b6167c0ee46438dde190a6b8c03703f206ac0e54097806a091404b4c639ae2318c1ca8c689ae30e5c1d08c609adf06ac0e44d6d8432158a6b5c59d1ad30f042b14027808e009a6b3c04703fa01c26b2c3530b460d5a000c00b000207bc0db4d63842a16141e285629aab355414f4d6180d2019c02a802783ba009c1c54d5f98f216a46374d5d848a0aba6adc24b1aad3566181812e9aaf00d404b4d558cf619a638986689aa707e402381ab03b9354602381fb03bd001600680050002014c1bd863d0d4b1c443524d4f85fe16fc24a4d4d8af6185a6a5c5a508553526093812b00511126391868e8887110c0348448877b10bc1de83dc9a8f02d414542358af208d26a2c19904ee065a6a1c6090a920be26a0c3cb093134fe0e28d3d86e6145a69ac2fb0b7234d269dc7250d231c643484235811a08d269cc2b305f134de1778c449a6b0bf42a486049a670ecc2a146e987961282178c7190dd10bbe178806b05dd34c615a82fe9a5f1c8c390436586ca0e3a696c4bb09311506032806b055d14fe29f806f0a81) (ReplayFast.packedGroup 6 0x15842504f0b88b20ff422b4f09864e185a1bcc50506f13c1e3018f059c4a1782781c02303b53c061bb842d084538c62c685050a5638c277fc6b30e293bf638e86d90b5503e603280f89df715fc12b4ef99b3a04b42b083109def14cc2f04ef5897e186a779c4bb0c353bc66e0872b1b093bbe09686e8908f211c2864eed8ae23a82775c8470bc13ba66c2854f05f13b9e2f186cf0de9191e15886469dcb15ac2d5468b8b1614cc3458d849dc70f141e783749d431ca43938e2b9bd21b3c28685e3036638aa455c0f3175d12c64498569096212d430185c311351b4e36986f2910f3a84393487f8a66143442385e28a1714cc28548478da61c22258c8471aba15a425886090b96172443b83230626225442281c50afe0b1c2f6851290fb15f4201840b0a22037c29e853b00e121ee12d8257037a086c0144879896a0c743044847908e15a443d84b50c0617242e5887f10f2384c263887c90f715a44508569096a0c8c30185c9111622544538844908f121c2b48847110d21262e583170c09211e42483370ad221ec42384b10c120c4c184832304322112423c847114312d43044847866e0c4c18483230432211a43dc4c710f6121c2b484b50c12180c18985c9114212e4772887c90f715a42e584b50c05212624388a1090e15a42c584a308a6182430183130b92172c6c287290db20c8c7738ee3086e16ac29284cd115621ec42481c50a293b9e1898ee5099a21ea772c2c90bea353c44a4ee390f234fe2f782c8910f12d430484cd063a221a453c5851a7d228626684d1098e22846a088a69cd70dcc22d4d8d8afe39aa345cd8d0b550b7e36881d30dca1a2c16f4ee18886113406d842a9dbf01e406b8d5701323aac05b8edd87821694760464f8d5a193a76dc0e701dd10362ab855d080d1016206855908093b6620083ed0ac5088e111830e9daf146c0eb4ed58afe144a769c55b0ac21022757c3b7089910a61dc8eae884b10942144ed18a863b3e035848e9d9b03842264ecb80ca123a764c0df089539fe0358e7e9d8f081c1564dcd878a37326fec5a11bf93b162d183510c4d3b0e2ab855d08113b062c28e6e9d7f01bc033844a9d7b149c1b64db981d636e26c8c5691b213aee03782ac9d73160c30d43e787ce0fe42b14eb783de00c401e81091b5d1bb637186ec9d6b106c22541f983f2076a759c50f0a893ac623880fc9d5f17d42a146cd8c9a1b32756c07b0131199e3378666847b15fc2b1823d0a253aae03c80d701713aa62de8ea79b0a3a9669d82f89b2336443014e9982de041c74c80e90c96196407b4ea386aa02d41ab4ea18d9e178a74fccf309ee312a74ec31d12513a6e06380c518613a6603b80a49cc7034c0648ae88153398c0544e9780da01bc1794e9380ce3a4a74ac11705e53a4e03282f28dbf0e9c36f41b7834e06da748c315063e2142747c965085e25da724c30f1c920c2a746c6510cad3a2e03d81309d13035c04f4e8782f62bba742c3270c2e156c1874e83857a29ea740c5c30c0d39fe03282ac87bf0efc1ef44819b5e120273ec5991161120635e84809cf7160c49fc3290c2d03ee07580fa926f24fc21789369cf3157c1884e778b06185a73ac3b90a8917360da85cd0a191bee18b86fa9ce7085412b4e71842a0a2a737c2150ac521b62ba886c9cbb39743134e3b8b3a38ea736c57513b115de2bb86029c6b172c71a4e6b838a144a436c57710d9364e6c986d09cd3141437f4e678642172c3034e658c8e1c52731c6410c9539862e18d5c9cbf158412b4957856a0bea473c11901fd22fe45f88e7062a255a45fc321063a22fa72ec55f0611396e1b784549cb301942264e57823e0bea72ac3030265093612685629ca70714728c57f0a2d393e10882fc9c9b16942b14e4b86060d5a724c21f06b1391e39286350c0539162b785c90c05390e04180be9c8308641844e3f80fa355a71ec66102c538ee1c284228a7314e46a74e399a5a15646c54e378d3a1ac2055c22101560a2a71ac3210c151a6e1b5869b00a538ce2bd86149c630de42f08e2f8d661c1a1b8c57d06e21442716c21f051d38ae17082c69c5315ec2884e27810202da712c6350e11388e10182f29c43045c07c4e1f8b8a14a42f14e1d8416150a70dc28b051a08740ee4e19810202fa70bcc7918e6177c6224e15838a0b1a709c4b906e61152708c6550c7936862be8da09c1f160430a4dab810236aa700c081017137962ac86149bbb03ac0974dcd897212626bbc5a30c4d35762588d598aea180a6a7c57d06e614426a1c213063a182c6df82fc9a73036c05e4d358b0212fc30a4d3195ee05c456b4a7181d603e2535c2090a851c8e06c80bc884b157421246df86c20e2a178c2f10dbd1c662fc8de48e2717e46a147118086383a386c0171b991c2e1df8d4e8e0b17e469a470382a629c2380c15114d51bee2ff8d388df300f46ee46f7867235da377c07b1ab11b7606e8d5c85fb17fc17e450b8a06142a28ec5050a3906e601881b8837700c40dd41b7806206da1b6c03306d90dae019836a811f00b404740f7807a03da07ac03d01e903be01780ee814700ec05140a78076029a052c03b014902a601d80a883af00fc0eb41d5807e075236bc5ff1a610df6020837c86f701041bd437f80820dfa28fc5050a3d1b4e38c86d68c8f1c8c32346b38e461b72343c7230d0d)) (q (ReplayFast.packedGroup 6 0x3fb6576818917490f4e0ad815d18990d8e1b183d29fd72bcc0c48baa959f05cc0bb8ace959b2b345d1818915d52b360b9817715992afe58e8189157d2906520818914b93fa60a28bd49fcf0864192830e9fcb0c947204fe383a638ba5f4cbe918553f8629585ac97d305b45f44a378a6628da1ffc3eb07fe158a43fc56710fd3f7e0a8815514b13f761df84949fb701f404c4fd982a205545264fd784a601ec12c4fd581ba027a6fdcfd51fae054c6fd4fc18b1e16b235ac34b1f8110f602986b5087937ee7eb814717a52a9e5538dfb02a6055c5284fd79656050459e4fd5986a2d7409d8bec9af735ec24a4fd381be3dea147cd6f050e0a3c1008fc88de31acc3784fd1808a010c0ce4fcf9e22150c2884e2f8b1214ac28f8e2f0bc53f362898d330a2d0ece2bf82410a26145c1d98a6a9f970a3c7e4c0d9055d368e2d28da28e17087c1a583108aab0efc2aa86eb1b821b1c3854fc7954a2ffc7e2c07b01393f0e36486f09f83087c1844fbf825a3c327dec3c509393eee1e784989f733cb41634fb7837a06c2111cfb50445221e29988871b0d3ca62ff8f289f5b1c542a78fac9f6b007c01181309f6317ec2cc821306821bac34a86c7060216fc24a4ee79dce16b27d4c01f042e094a37dc8491b7e1bea765c2b3062a395a723c2e30bc51a6e2b48e468c8705d4765449387261a6a001c041000501de03b84928bbf190c2ef4429841610a2768c3b91da13aa61d784448a97152c7544f7d856a3ec27a6c0cd1e993b5e0f58ed69eb303747d4450f840a143a759c3271ef93a6e1028eb28b270ecc7ac41b783ca06da285c5670a150de62c983788193032474d4e6381aa398a436c56910d91be608286f88def17fc37b46dd840e1b727d1c0d71f453d4e03c8f529e8303647a040078076001a797c0d71e5d3bd62c08ef49adf00dc6b74fb38b4a02d41474ef1867a3bc46bc4fb184220cf417c4e479c8e36127d7c14f16c13eb622482f89f570cac30b46998d320bfa2a4c5470a923a9a09ac20702693ea61008243055d3e9e1d080d50c793e9606f809e9f4701e475585a5016d3e862d28e269f3f063c700448388ce13cc7cf848308fd3e7e233841106f53e7601180fc9f3714440e44f9980de01a41574f9783d614240d381b8814f00340534f95840e39fc179450f8a1e072a7c9c0dd1ef53e4606c8e269f1f157c2b0842a9f1b037c1fb8eac9f1709f42b1467f8cfe1992044c0db0175021e04480870ac53e266cb81dc9f0f038422241f9835607e27c2c27b1f0703643884f819b1e16ba78cc5a30ac53b2e0628f18851b01a47654285851a157c1424f7f8af6186a7bec3090ab6186a7bcc7250d22255a201cf7908053dee03d8d5693d727ac5174f798b0a355c2024f778a7e34f62be8d3c9edb0d7c7b64f75873e36ba7b9c033073636ba5f5c3ab00e113ae5f584eb16ad3c761cf864084b7117c78e425184a2156c12d4f7182360bca7b7c3b9091d1b360e3804d039513ae09d8c2c8927032420984ef0926029436684ea9edb0e541bd4f6b8d1a19727b4c075018602927b3c3ab070d3d9607580fc9ec701e406b80989ec316843134f5f876a123a00ac015003201c2009c013002e01c27aec395082210f27adc36306e91a6e020835f0d3501f603e807f0ac53d6628783749eaf064c7134f55848e0aa207dc11901f53d4e06b8d569ea3105c20e85628d4f0ed4226436b87260d7c1bd836b0d3e1a9a79bc4250782108c76185a51e6d3d3e2e186048ebf0cac75c44218b421d7c313441f883e10842b1427b84e609ec2b14f4d845a023a759c3b31d653d2e322868d05cd3d26308862c9e8f008405d4f4583ca069c0dd4f43890e1162001c6a91b5e000c1bd4b1581a22c527a0c08304e602ea1cec033073a36ba380c701148e04fc527425384a6096406e80989d33031474c4de79bce24c4480833b1021379e6f3833d06861fba79fc927067a23d279ec10501ce03d279dc52b134d3ce606b8f3780f202da6e3c1a71b8d3cd606c827705593cce00b805501313cc632980ee9e5f01e405d4f2d859a0bba795c65b01ed3ca6375869505fd0bd6033806505e93c9e036806f05e91a2e2b3868a9e4b149c4dc4f238a4e26ca790c2e311e93c7e00e80989e3b041c07b4f1782360bd2057c0af084d3c560d0880a9d630ed4765844a9bb30ebc06f83f3089935c6392869105f52c563208f18960b138c40c49e589d2279257cc3f701be11324a0c61d1bb637623afc19308551ae6070844a8c87136426389428bbf25042668948800f00f40038ad68a47190c23f45218aae156c14544838d521af2003c041007e2c3c57e8523000d07f66b88f15009b15fc2884007807e2bf40208b0f000e077401184751e2e03f2025c1191d61001e01f8afd1aa62be40208b0f00de01ac0038b1508e20e2c01280fc800f00fc57e81fd160a07fc58c800708f2177c2fb875f057a2b12003c041161e11d401f8afd00822c3c0038483022e046478b8b05162a14842ef8b18800f0adc003804b0906013456286b90ca203ba241cf1f007e2bf40208f1d161d0136025804d02322bdc58a84f509053c7e0208b0f07560e9c22c4f1d81fa0094291838a9e370f2c2134f198cc6069278bc06d00d6009a78ac1ab038d3c4e06e8d569e23145c10285108a1717142854f0d9e1a0c3a787c3111e1b) (q (ReplayFast.packedGroup 6 0xbe610982f885871634219900083730b0c19e81b91b0e16464cf84c71329152e4b784c712e1143e69685590c350b0e16185910c3a177425d903c8587143c251833d0372361c2a58d850a8e0ad43448597098e1c9c1e582c31375165e19e81b91b0a165c2e0897a8e4f17044cc450f83721a24263833d1b0e143c6a089948d1317044d1454b8b8626ea287c33d037236142cb8d8712ed06e62ee81b90c3a164481e850f0e4a1a4425d8f7d10b6131c42e450f8b2206e42c185dd0c3a18c430b41b98b8206e44cc84c7134506e60dc87250d223df443385910bba143c2e289ad038a3cb470a450f83721c943488f7d10ce1c9c2c8833d0a1e0b8470a89ad0a961a22443c5d90a7d1a266e68eed12d1152e29989ba8a1f1b3c2f185251b1a26b444389ba83731c943488f7d0e4e1b3c344833d056a234417185c71c8e0b7416d81eb037111961b083748587180c38a84a11a5e11246c2811d20a506e639386cf0bca1c943488683062a3b2c75382c10a960b0c0dc84650cba1be20d5c1ab0a1d3eae1ba845a8b830c742e04ef78b8e391a6c5c5c51ded271e2198437138d235621b88d49ae30ec422d450d8b8a15c4286472b8b063eaa144c5a5051116462c88d8b098e35c22c8c5dd0b22187431683130b820cf417b872b06ae22de3908c588e5741f41e58313067a0ad46c585c10b221ba408e82fb1b821cac6c38d851b3213344c588b7016a352c1c289b0a0fb362c26883130b8216444bd504b8b4a39c20dcc1a7037122de2ec88b69b17164418985c1134535c618985c10b2226622e0c5c31af1164619e861d0bba0ad42e085c50b8e16443188d8b065635c483e885e9b17177430e86310b2217042e3833d056a35c442585831b15280629583788b2317042e283130c3a17741088ef10b1616442cb904b13621334263863114021a2c2ec8a06940328044f8907d897638ca825c31304223bc42c5899e99c3048c4ab4289816a0a2235fc4bb09351a2e25d8d408b830c4c19e82b50b821b3c34486831d4e18742ee82f70d160adc1718e4705860b0435f82ef0bca0b7416d81eb01ce04140d3847b08f2115c2518ce1065a0d5c1138165209603da345c33d056a41f43458d71862641fc19588631ae2216a83fc313119a35c4463468b897641f419e861d0bba41fc3188d351b1638cc2c1885f10c61a2c42a507fa0fa2324195885ca0fb0c4c1088ef10b2241f483f84cd098e264c2ec897ea0ff0c4c19e82b50a96263c4ce844f0bb2260283ec4bb04220c4c24c83cb1de2165c113907f099a41f283fc211208e3bc2825c65d037319c433681d71c3e06e26b8c1231ae2361a345c4370d151afe189833d056a152c2e086cf0d121a0c75382e31c8e0b0c16085e505ba0b6c0f580e7020a0e9423281a708fe1afc35b86710caa075c07b859120953ff67fe84949fbb048c2568fdca0fb215c4b682111de216442ec8974a0f717644d85077842241da6f2cde5093935e615a833d0a9218146bc9074a0f32dcc5a6813f02aa2ce47568a5aa0ef162c7784e3d9c7a1a5a376c5050dda1b4277dc2191df541d62a4868e9af31c542a784491af141ce109906aa0e31694737506f824620ba836c4a30d3541ae17c8dbf0c151b4e29986d2a0cf155c83350698ad2180a833cec308160ebc225506587020d9a7bec3191ef9418e1088ef0a0c3074c349868905b5417e29586e10d9e147c16985e2a0bb019c0568e1aa0b71c7438d86e30d9e4034169851ea0b314ac82bc6f71b921b42222c3b708891a6e2c5869a9dd7354c143450b8a663bac2855055864e0c242ad8f08a0a7153c18041ff83fe077a828c1d30a3d413e295851ca09b021c09b4ff5863208442b68ff49a7734ec6c34b058b022c12753c3410b32084c753504b823e0d0c6b88d84a0930a5c2d6486b8ada15ac435428b816a16946d185610515411e2cb8970960f05dc5835045816a0672821c55f04ad4106797819a904f13644134e6584260bfa510c533144121261598e651091238e2b386ea91b3276c4fe84311455235e46b88e30862236224fc09d1f8a01fc24f503f83660b0281ec6310c3140ee2738a0499c3338c3088ce08e1704b43854b05897a186a2a5c5fb0a9527964f284e7160927964f28826a073162c2b4868e8b831a4c81c454b8a96170437f8dc120731c9c774454b8aa2152a818d031206f40dc27484e113dd40de50e84df13fd40d60ce8199010202ea819cb0902ee3142818c839105e137440c4da78b46369a817c32f19b93aee0348eba9ac7168c6b1502d98ee2e340a78ab6a0570d3c77c5029860a158a813c3c1080d40961938d9ea047056c533502186523902737c5831cdd407e2bd8516a03b00e401b8516a0370f14204501980fa02727facff505fd405e0a18a84a02b1694213501386b23f92808c56104a93f862c48fe0a01f1c6c303451f8b1214ac28f454d8a9a0f72806c52b0bc53c7e0328f1ea0170f2c24e50098796368a803c4950aa60bf2802c5a50796158a801c07b026d1ac63588f5ca003159c29985aa8da7142c36985aa97e704ec5f94fff8a4a36327fec5ff0d8a1b2c37f8dc10aa20c027fdcaf503122eb27dbc2171f6d3fe601b803504a13fde0108025025d04e601281389feb16f43754ff382ee30ea7f8cf53033508ce046857904653fbe06e809a95432dbc550814f1899) (ReplayFast.packedGroup 6 0x38267048c7894070eac1da84229087368c71a8eca90530c8433b43878756012c2388025070d207640e84cd09b2286240eca0f098e281a33cc829125619e44de881d025a1ba435f8a2b09a2280a40ec81d079634b442184d514552076727883709a22072727c4d509d227ea71ec57f037e3ea233cc8291c7a393c40589bd09aa13a44fd8d41094617642e988fb136226e41a485c30cf237347364e4f9c7a20a44de898709ce202a71ec829137a24ac096899f09a21ba44bb4829905238f41a7892a9c7b202c4cf84cf17d7175c4c3482997d6175c71e882910161394507482989a6132c4144e3d9c9e38f440e84cf13cd3b0e30886329c9f27ec71ec5a11a82189c2e784bb0c652fae815892a8d5b01245f545958632023471e80a78632393a029c0530c821ab432580a706f909b62ca826c9c4b16647124ea585de338a54ec14f153939362d0842a9c6f0f0480a4e3587520e2a717c6331d89238e28188e29c571c5430447178e2e0bfa38cc2130e3138963478d850b723a9270fc33d1b0d19de2b4860484db0ce42e081d30cee09b270ac3cf06cd37a625b85751c69375e2a490751f5a1812057c441015d371e6ed8dd685f336fc17c4d8f8a6614a44d841e5807e079251ac31d096a41aa4faccc90a1232220d9c1b3120126de26989f4935f38947a74905869223fa43bc341068e23a2420c1b912091c6619f82fc8dff04cc756821904ad1b5606e8eac8da33db471b8f5c8d8b149c42046b3825a3f9a351c5690a563c1a34bc5690a3e3bfc30146939b1e37e2341c52b0a4e28d2340c5a1084519860408ddc8c6f0eac1c5460787963b2a2e6c3af1dc1165e82e844c8ae30874802440d9d86114c206450d86263bd2241c01f004604da0f2c1e51b8d11461228f9287c3174c07f43df86523ae2178c3bf0af202341ee839b07bd0b1e2378424846b0374157422994f6057459f41b3846a270c0b189310366266c11486ff11a60ac425d85dd058e26bc3188e32845312ec193850e836708d44e181631262177411489af0af606cc46986311e110b9617886d0844b02747e28225061d06ce11489af046a270c15882e30b8e0b9477a8d4f1a7a0c4c29281b30d02178a172c9a50bba0adc17782e3046a270c0b1893112d617744de8631086e39ec67288691f4a023454d4229846a270c0b1893104521bfc46982b1058f171428385dd0b2e0b1c43486311cf50b1e18f85cc85830234434422982c624c411a89c30bba08a408e86311d0908a611a89c302c624c41938ef512d615c42838597058226f41df84ad0b8a140c2fe849508a2113c4c685d9136e1624163887f0bc63b9c0d9870f05221bac6ca822910d10b1e2c485710b8a0b8417282c70366143436a86a31bd21acc37a870f0a3a16ac2f0839709050b062e286c71c561b1211ac5c302c624c44de8569046a0f8443482190b0a181c30182c10e3a25f43718d6b136e414476e889e8c0f12d44d242c1937a15a42e186030e361a0c38e86d9137a0f844348569058221dc4d243e186460f822dbc21f1c990f864de85690b86181438d86cf046a0f842f084790a9a26bc38d86cf046a0f8477b88d30b86178c17087188a9b0dcc22c43e18a4a353c2cb4235937a15a42e1896b096e356438e86af0cea1b644d284370b6e21a4191808d07ba0f842a6855306d214942cb8235036614522dbc5b712d515362a685aa8b6f170c25b8d590e361b3c341871d1bd2058c49882c11dee178c46982e1064a0b1c70a81b30a1a26ba160c5c30a4a165c160857f0dfe234c28982b1064240fa252c2d11cd10ef604e8f531f4a01fc2134163837226941de85dd02c618b40dc89c3063a0bdc37f901c877b06e40b189c3137a15a418e85c3096a181c38e86d90bba18b417b83bd023a048c4cd8db10dd225ac221897d086e33d443b82c106610ef60dc8163138626f418e85c3096a181c38a84490e361b3c15a86d705f6084482f8869136e0b042f0847b20a50b062928d8d0b2d058e0dc89a5058221a418c8211077a12ec25f899b12d6048c2bc808d0dae1a5434b86af0cc2058a1dec1b9058221a418c89a50b6e1a5434b86af0cc218dc4b58579011a0ef44be81631a82266a0b1c4b30246129427b81628c6f17743188d348b6f06e4160886904220c6436b811d02461afc4cd42c18372269415a8f2d1c5e1a4c34b86830d9e18dc81784bb097e266c4b584c31fba26342db90610dfe234c2f182c10a4a06cc2ec8d81136e387c4d750618bba40f2817ce2f0d261b3c0dc875f0dfe234c2e385e508f2115a717cf2d03720ad42ee8e470b82204444f902f097612fc4cd812305f60cdc81e82ef0dfe234c2e3896b133608544d285dd137a18c421b8ce508863ecc0e78e2f098626dc829c5d9131940f6318872aa05f160c2ee86310c293cb60dc86010bba18c479643df895a0f7a80ec2ef205d0f4e0a783d280ef060c03b4ea18b8a3a82342c067089912961df84a507b917362b985cd036a1a12340c6810e11400681a80d9033937262e08dc920a13df615a90610b813cb618a831911a6270c39588688dff0b8c46945518d8a1b2c37f8dc10aa20bfa0f0c1af03c13bb62bd901c9d9702d46a54e579b7e1702723c2b50676395a43bc58d086616aa393c5890b551b6e1b485251c511a264668877052e212a2e0c2b50db5165e4d785331379)))) (q (q (ReplayFast.packedGroup 6 0x17630a8583065900e6109826c800300e484980008073173c000403780c6336c15f8b66800300043ca40358c223102015c5fd0aa9000621a8517086a00ac3c5800100ba018415685990c3a17ec01a803704561cdc107829700723e3c3b7876106aa418c5488c8080733bb43c3800100ba018415680370eaa06d46448039063e31fa01cc3130c1e00e2115c4350056000402e8061055a166401a80370b063fe46ca825506261dbc1068ef10ec100e67768227000200d401b8039054e1d543c38573036a08c463f8c891516320c1dd861107ae37aa015c02b0f21018e15c908880bf0d04283402b8002018c01587151a5e017c3a5861f0ec5017e01587151a5e000402f85650ea1017e84b84b900be0004263874e80bf00ac38a8d2f0c3e425c25c84c70ed100ae031909709461e2c2b4858b006e41a472286090b960c4c01587290db2017c69e8df70eb5017e000803700721d2c3cf87570a2a394c29290490e7100ae01c80630f16425c2518e4520d2170c1158f4300563734294805e845700dc3d18d3d0fb1018e84b84a30f1615a4300861d00ba00d401b803900c60f54226822b086e148c3158c8f1566098438e8e611aba08b4304845d0fb208bc729874084c30174031878b07aa113401a822b086e180430e85230c562acc01c8d1107ae00dc6478a3f0b16425c25185770ad217ec00086d90dd616ac2d785250a1214543a982611b0d148e115878b0b16425c2518577099a000401c8f430a4515de21b8569000200dc01c87290e4a1b6431a85ab0b5e08b4304852505220c4c28a8ff90ea60a5c39e422ba12e128c3c58569007215dc4d08f430f6e13643e1805f0e4a18d46f48e450c121d643e683231ca61cea02fc7b700021d443c58d870f5208ac1a0805e8aef00043a8909709461e2c2e190690e2a34bc2b2c61f0ed514a6266879a8a471d3430f87668a2f0d1c3b045078426389222ec5c30b961d7221ac0010e8d0a7e07e819c845b17246ae422b899a139c39a402b80560a7c3db405f9dde1dc2015c4cd09b21f0a000d09d007200047a18779099a1e0a000c02b00021dca015c02b0f1e017c299878a80bf00ac2838001213a187402e806100c615142268631006a00e455c8d1307b23492015c05f0002427430e85fb00ba00d401b803900c600ac4d087d90f463bb428b862b0aca15fc4dc844d04561d02015c05f0002427430e805d006a00ac01b803900c608b439687cd0f3a3bb428b862b0fa2425c2ac857f0f9e11342e184a30e76162c6c8857705220a6c14e871b1c221b3c21884350bc2178c3d681150a46139c6d18734845b427402f80010c3a017401a80370072018c3c38eed0a2e18ac84b85650afe1134251822d0f4a1ce43d085c30aee162c6c8871b05221b3c70884f30bc108b62fd8035006e00e4116845d0fba08ae2c584371566323c6888a3f0b560f5c1158fc288bb00e42e18e610e361b3c2f0847908b10a7e26387b4845b1d0c39f8e610b1610dc77e405f806e00e429285150f0d000684e861d214218b484e800100be08b422e80371a7a017401a803900c6112c14f84b90809117684e84dd0ee908b602f80371a7a08b414f84d908ba1eec3eb85d90a561f5222ec5330a5241ec3de429f8f8e14cc3e2422d8972350202fc0371a7a017c01c806313421f6479287db0bb2123c263845d09721f22000c06100c600dc69e85452142427402e8035007200044d087e1045a1014695844b094e35043e4422d8972131c3e44001806e01840318d3d0a8a427400087cf212e12e426387c6800300dc6488b8f006a2ae4850909d00021f4484b84b9098e1f2a000d09d0b160f5412e85c30ad226bc84b84a320d2364438d822d019a07b414f86cf0cfa19ec2f1866b0c92000404749af8b860afc15e89aea14300e425f845aa1234244205509da13a1e5284fc4bb08b542762e79092a1372d1c541814317b942662b48608a12f00e422d509582fe2b22609cc13057e30e2849c05f0072018c2eb848f08b13a1e5ec8e87174d316e60b8c6d0a12316a80bcb49202e2f7a848c3c108953e3e1938df696c7293c5a0813d165d1b260888b628ce702d47c78fb28463140c364867304611ea684887a9099a1eb2848c4d109c61eda847c3c110854236846873309c61cc2846c4e709d21eaa845c0db211519fe33f81a488cb0e9c2324eb581b60ea475a508b8752106c2234f4781b60ea420d8f4707110a862d483a30541422615e8b70a10f12bc50a508586be0dea7abc0d91ead19fe33f829e8da7159c36949e3881e1344818494193c625024edc4af095212b44ed508387ee3e924eac4b3096a27527abc2771ead42061258f52a0ff0cf44424f258a523c9283ec303065d41d612282a89f5b3eb44de45f3823617cc179506b8be60bba830c1b31381414e498831d138540fe4988339120140be0d08810935f26bc2f142a780c20174153501d83f60aba7d6c89f052e21a27d4c4c313353db61da844a9e9f3d3c5f1814b15113d3e0a0815714e93cb67968b4d02ae296a796c1531e59370e1da8dc29e5b05745444f0991220a5c42d4f0798ee13dc6914eff98ee349c27f8d229c23333c647822d156513f61cf8e1089f713f427d8d1e9ab315d42e1852b1dfa3562773cb13082a345a351c5c30d4539361e58e4c9c9f16841e0842a9c6b2acc6048143170d) (q (ReplayFast.packedGroup 6 0x2eba51fc817147d2c460c48ba894bb29740ae8baa961f2c4c0b78bc895ff054c5884adb8222041c58f4ad189e213dc6664ac983920b2a3e6c8170f9903260648e6315fd28862958a20958720b429989c68b67080410382ca8b632ba40c48ba0841f083c0b78bb88a47148c4004379925224841bc89228a8f16cc2a385b0957b2d640a98c2e89572584255898e93cb424422648558de627923b4c76910a92a7614b889a95232d14591816f15852a2e74d82ca94db30246378167179128fe55e8b2902de2c6a50dc8071006130c4024a09886225c24f6c0c715e127962ea8542874f01241d3807093c7007407e49db9aa60b324eacb8502a634824e4cbd102de2c624dbc85d052e224a4d7c0db0fb1250631985cf0c5d24de08c80fc92670644155488b95f237641da845890ff1dac44f487d81d6400a43dc3ab08e221de08c848e909313244db4833898a13444cd424384863fba0f5c83303d607d40f38ca083d720cc64981eb197520ce0f481f703e63262417cca303ce32f2173c10505aa08c47b582e68e0320a40aa8700905b26e421b8433139105260a28149149120a66f68b62904f2e5c5ec816f15c105f6413818102d605f456448279d0e05a40b38ad0904b04f409d8a5a902f05b440a4729882a1ca240ac8150306425240acad903122e423f8c7e9034223223f0c39508221ca23efc41308222c3a3eec36f00511f6e0e986968fb30ebc22646db826e385401446a198ee051c5a643db8ad61b6435783db0db616aa34ec4491a5e0ad419e8ee88c3f364c30f437d890a1162000c04300010d7e1af869d0d423af41be47d78402090415747d5875e3b320d6c1ad038d1f4e0878113022a2cfa3e8c3b70895111607084448f9f17e442447cd95b62f4c0b78b928f972cc45ec814f14d91f2662a8b77027630023e3cc0909ee2f8a132caf11846099461847a98f522eba34cc44f0d311f1670d905d00de11323dbc4bb1bc91a6609186991fb91ed60a1813d16851de606c80708e772d3459c813d14b51b2e365906f0ff51b2e08f812112911b1e3db87791072284c26d8a1c8ceb1b1c36586af0cea37041ee82330b4e1cea3cdc4f7170d1cb6088872c8ef31de481d882e8ef31384413463b8c7629fc623815b168518ee3cd81510ef1117631d86d6868711741a187b4886b10d449b8950886b10d449a843312651f0e5f78c090b523042290c0b50a411e7e18c879e8f7b242c19e89fe8f77245419e8a288f6b1ed448d47b78f6e135426784c914111ede3db8833098620b23dbc4cd098e20923dac33b12a91eb627b84f51a3d1ea627b8bc88f4f1e9c4aa891b067222d23d3c7a711120d1c47547a786820cf444147a589a6133c4f647a38f42208c41c84cb10591e864f284d509a2133440a47439bb61e8200ac743098e135440b40138026005409b47a19282371c50e479f842215e4015479d84fa380c2b1479b953a2daa3cac21306820bf23c8c5a51a8d1e3e7bc8e1e8f17019417644638dc21b3c734851d08c617823c3c15115111e0e3d387df086e1f4a3bccb4302aa29422f2c2e30bc91dd60ad8a7a8ee717f46bd47719b2e076a3b7c4bb0ebd1c9e0368e588de7081410582ca8da715ac21b8726858735c422b400b8016028a07ac2d5034a372c07a422d845a1dbc44882c30d162232161c76f112208b4449858d08661b4c1b4909e845b224c44e822d111a0b0c2eb85d5111e225c261847b11221a8c2518d408587227c26384d511221f941e58d9d110a058c440422d85861bcc31a8e45045a129c4458dcd11211dbe44984c3111e131c2eb889e8ed721dc83f88808ed3259414b888a854307d41504767869e39723b1c1991d46065a180c2b502460c023b0c5bf05f51d7608a8f4a8eb70a5c7e0412f80f604ba33ec31d0cf91d662bf8219064a3f9c0e288a71fad1d1e4ed8747143500060008dc28d5b000435647578002352209ac00102691d56000887a8ea7000443e47518002366a1e1c00107851d3e0008d66805300040144071800201c2323cef70c8e1c1a3a6c28d0d4d1d2e698818702ea2eba07ac10901e90a9e1d082a6845f0acc11741e5806207923a3c4a913a91d0e30e89e28e83172c41440af878202ba178c4ad05e11a5e2e186968e7f0ce47be45af81b616ba39ec3932109022e1e6808a84c30eac130473b8bfe3fd239cc55d20cd142e2e2850a8c8f171c32347378b8a21fa39ac03309251cb60f98b148e53062408280e708da003479542a789e60a9a38cc71918b2063457b471982f205dc58546fb8df62044269897c8df7135426888008ddf0c8c190884a8d530c74723467d823e1c6233dc48708ad03e607580f91c4d19ae16583348c9b103c4f19031098a20ca2fdc16701ed003632686a9014a00341bd45e3821a0af417345af883602e22bbc0eb03221bba034c06900ce150a2b9c0b50b4a0d2c7164565876a3b322aac39b0746342a294c02f005a2922291c8030996201a28bc4b7096628ba28acb73029e2a92283c021004a04da22ec8390fe20cf43fd422187c23a52045c2210166022a21ac437086224f21ebc58304a2095c0d681ca857f2bac60f826518550a9e0878469031211fc6ef86f884db00040228de284c311c40258025071508c616a8f3c845f172c18b907284570ce437d420f82ea061c5d040638b8e3f8a030c44f0929) (ReplayFast.packedGroup 6 0x3c9c24749f7862a0c844974895986a225459e440381260254201474793ee2d6a1b2c74715fe0d923a3cdfb0b520932291c1790a4512ae3a384b5095527de0a98ccc93af3eec6e68faa938f13dc40340538b9e014a3e6ceb90c650e3e4e389f7138e10c44eb405380a60e3c7bf8632871f1754542828d1eda014c768838f023229f41e98aa100ef187403b438f80a629f4542828d1eda014c1e9828d15423b4430e8a5d00ef065c03b87cd0a6e0e3a550ca871d5929f653e83d2950f3bd43194a8580a60f4c124861b0c6529f67b18f2f0c42116c1f58ec094bb188c0cd80fe949f066c4738ba0947f28fc527815102b22e2a527ccf902a62dc251fcc4f1696057c63a4a158ab2397a505c55720850f4e50a8a0b07a629240b08b48942b28540aa815102b2295a50acaa102a6055c52743d382be0f4c5424a0b94fa0f4c5a048d7869e067241ecc4f1696056c54347f38ebe18ca1c7c38f0fe6303409d8b8a8fe7054c0a08b36871f2ddc5f0814718e90e3656d8b1c86cb065c291435398ae209c5d6424d977e2d2c543814317c108ee2d4836483d70eac1c6417d84760932081c1a11441014e029824b047e18cc1ef8623020501de40a853700ed040e1468f6d0c3a175461e8c551da206646c08eab11ae05f41c7807797c231b463a807715e9014e081862500a618cc146858318aa07ac1a98e6f1ba22b943b8852286a718cc2c1828d00a6040c62a81eb07be0d4a3b8c703147d07ae312819706a202ec10d8e0c820718cc2ea8ed100a60a347b6810318aa06640f5823b04f602f40be880d0ee214ac4044771982e0e3e518880683d706642c18255042a390c5d041038c6617547688053051a3db423c83b318aa066406785a31cde374422d817d11ae0da460b8a311801033e73f8ebb091d014e311863317260a347b6858307be11e42ea8ed1019e040c11d827b206a38640998ff71a5a406c1c782c308b63d6c24781bf0ee2046c02981eb107a148a0f5c1eb15fe0d9616c880d0a561fca0f5c82d0b5214ac568899c80a707ac41a8b7700a6308c52e8b6b05aa13bc47a427b8baa168c77541038b062bec12a8d2d042a307a067c5d50b061d7c1ef82410766033c0998d2d05863b8c22d40cf8baa089c81a819d054609d413d82c308b61de4771836506d2040c0678b791462268428589f71416135c50a40cf85de2de45438b4b18da310c6328c1b184e033c5dc4c55823235c42474c3d80f63ab46e68133026e03ac81a85a3185f0ffc22d4c2383d631540294c1fa06a04ca60bca8718ea052c5f044098b0a10225dfc70317162ece0a9815714b12e860be852296773d940ce489582ba29e2423cb7718ea057454345c58ace17144238d8a845b08b444a4a9d96760b6447e436386c6116a432ca9d10c92cee4bc843112cd23b6476843711e92bee2ac9010946715a42b389ac905b20b44d04983852e213c4308dc910a125ce49689b311fa226c19c82de8a37260c4b984d713210aee1b3802884cb04647b7848f00de0ec47ce86cc80a72bec5bb8c6d04ca30f46308af11466304c611802f021a0e6428d805285730aec59d8b3f05722d025c9c1191ec928de5c98b4494672bc420a8c608d071a0c51b8a32972730f415e8c16970b25a421b89a295f7010401f803b15f52c8e1008fcb0551294e12082a88a6b0ee46d6452d9c520ee46184033805e00cc0168a52872714b429a8d150726343a58ecb23163a042459f48d7832e05f429b48d591ae10cc46a4b7999023cec4d54abd8a822af21c5c0d90ef20a8c05b80bd004202141c5868096eb2ec45c94ae5902a148a558cb85029e2ac241ec17910792b2e617818b174104e60108138957b0a346dd848e946313dc2788d208fc71f9414b87e28f9b205c3e68ae50b522e624f2c3b513c920ee21283ab182920d641a883b107a16a45ba815319fd20f65bc81531a0920ee62b85a918a520d655e8cc28b632b2c2d846c58986223a2aac433086e256a29bc6c5107a14ac41d4535872a1552296c5350a6e14b451844a7894e20d241fc14717b50b661698cdf17860b5c65342d385b22efc1698bb285b30b5416c8c9c90630b5416c8c9e904f0b5416c8c1e894f20fc41e88311076129c351417d904e05f2362c5330d892bfe5488b1102ee2bfa588cb1115e132062998f2295cb05dc5724c7f82fe2f6a5ccc16d1731315661a85a918e92b1e0bb8ac69863150c29f8205203d204e4098806982b1684213842507920e2a5ccc17317312d9e01e8b668193034406441878baa168c70d417d9d0e05f456c818717212dde5bb8b44973f0b4c5cf4c1393da0322600c9a10a1620d256dc10b15b52b2e0bb8aca97730af41ca81e493db03544f64bb183ea07b40f981fd19152e4e0fe8b929183232421b88c083fb078c0fe81ea972707bc0fb8c8696ef2cf42d48b4a96d730ac2d48c42953f053c54f4b67808200fc5d84a779d0629da15dcc1305760af460a4b63986e2c040b78bba96b330dc0b38bba841f083c565c17315951d2e3a58b0b18b205bc5e246c98fa61b22598c0cf01a62a22561cac3144328844d04b23821a042c0828ba28ef3010c3bc482782fa209c0ba8171158d2c7e2e78632963735947c58352962b2c5469283991a2d2c561d183951a35081e1008207059d204e21b843310252c4e22d80ed0fb905ee5f18af702f6))) (q (ReplayFast.packedGroup 6 0xd8e1b1883f16890f4e1228fd4876305ec1d88ae702de2e721b1c36306c90ec60b4816715ad0dbe5af85a9171d0da65ac8bee8437086c80b4365980e2e0c09d8c6a86c7054c0a08b3285b331bc5c3813b181109963e1805302762e1a126c13b16bd0876188833083bf2d7c041c13b17dd014e6af8c368047054c0ac8141165d0086010826500a5008601080230106077c6a0813283bf014c04180210b422c7c314874d07823bd42c0902880a7008c041802100a615fc345862902660a3455e81df0c22367c713836283bf18a414685d50c4620ec76881de8107008c01085a100a62c7c314828d049a0ed43a6848f0782160425f80570232158c71f840b06de020c16c8e4e81071c44041821d162509360298b1f0c522af4341828d0046008414788e7049a0ee47b78545023609ec7bf8365065a2a2c22d43658af60a3c2d08da50e221dc43ee424d80a600841478b1f04f6014c010828f163e18a455e868b0046093213dc6110291077e2d085d508b60b0c36f84231e6e15642b08f5b0e2209ec6c0402383be008c132c9410c5212fc3a640bd9b7e21e201bc037017a292c0aa8b56806f30b453c815b1679008e0ef83b500a6008401b82650b4235044a086290e9a123c34183c11dea160408d840b0ac6021c1b98305065a04dc0118ac886c7175441d41df8042077c4a0862900a600dc30884530baa3b442968b7906a5077e01083650792077c16cc5d50c6d077e010826506ca250431486830be6014c55e83cb006e2e4c2128193016a17540ef8ed106c6211c4db8f0909ee130c16c88f086cb168421185d505a50996132802100a600de7a9828f01be00da147cf530b42109c6fe83cd013909962f382651d860522132c5e718aa188c0cc40379ef6355c00e8036847705dc0b98ad4817b053c0a88a8e8137064407d407780f6026a010c0210bce3ac4029828d013e2a1c029828d013e355c1e3801d1ef63d4c01b8ec31b4217543418e7500a6239c55e8076806f24dc0cb40218bce3ac401087f30bce00dc16180bd0592046c24740bd80423b4c2f380370586215422d83730baa188c13288e71b9a014c1468683091e046c16587d7039209ec7da80bd00ed00862ea85e70d0617cc01082c9006d00863e6802108b504e66a982ca8043179c1d8848f023600dc16480530bce2af431983b1091e046c01b826511ce114c46e828d0e9a0c9c11d8375004204e405c8364847718cc2298d810c46354c11d42658baa099401b85e700a623746a7828d1eda1a0c31984bf080a1ce476983b1091e17cc08c82cb0c460a3c81a4363912a20b40ab8153149509961b185e7006e1a0c13243638bce1a0c2f985e706c6175476843638c46179c01b874d00a62af431983270c220c4c14685d50c420b2c1618d53091e046481a8287041a15846968847153a0d8c16c8e0b13a90d8e476843509ee0ad434c435387ae20f2094c14f14e500de2f3803708f215fc25f8581051a18347b6836906e6406c542850b0a3500de2f386831e2e014c2f3874d0252175446e8633006e04647b28148806f2af42ea81eb0d0611e41e984530a5a073401b861b16f22ac201bc8d5158600dc1a941298f9a04a2107c20f159508ee41a884702f2204c4ea823b0e8d04a609486230bce014c55e874d0baa237441a8523108d04a62f3828d00a618cc307832d2056244c182812906c618842b14913869e36940cd8199017604644f148f791ee244c52a813d1665244e09d814f14dd23de5ed8a8102862d12416ca93029e2d723eec7e31bf50aee1e187dd05750fae1818330847b01341f5823c905305145ef41399f7604e2306c9e5080909661238df283e32dd45d88c7d03e232ea10dc703166a04f452b405380a609642f3828d04361fcc756421b80a6179c3f9825900a6179c146809900fe086c7b184a1098218342b186250b42293a12cc5d504b11fce25f86328e032d140ad8a8082931c04414814920462ca2366ca69029e2cb22e2c7f50342249a1ebcfdf1546053c5b8438f82a2055452a4353958620b42e2838e84b31fcc2f3868304b209962f982c884b3179c0298633097e1d343f9860d1de61a0c22988dd009a29741eb80cf042a367c12c8d530d9a0994311801f004604dc3808b7918da0d4c47648dd8be23b42341c06f1d9d14063418a210ad214043044831827604f452c47f380a61f36308857e8c372ddc30d8ac311aa2dac15e8c1a8c37316c6308a37175211b446e457f8bce18ca081c1030a6d0ece2bf8fce85a71b7c22d41bf84121de2029c5cf00a61684146861b00a6168423c85e7037e0f042c28dcd1dba280c2058563091e0dcc1b7821b042e01ac02b811b023215140148f0306d2188c2ea8aa707660b4a3a8ca63029e2c921d9cb79150a2ecc2858bcd106223da169c5d505a629f42858b7906a623da169c9a11442142c1a98912837f179c3e685e70e9a0a3402985a106261fcc31185d508b60b0c6a08ed120d61b7c2478c150d0201ac02b81190ab215847ad8fcd037e0ecc6a9875104f603b43888125106a211c5428aa1146213dc29582d311f12a864ce889311ea3724493484796ee211c44a85a915020574635469992c2263c493869913012a164d08a7d9312286e2618996849b37ec12685a914362e6463f8e048ee31dc440a461b8c66160c30d807d047e35a404c4a5d8236) (q (ReplayFast.packedGroup 6 0x3c221d8c54b12f9086e61b8b4d188a2ebc10d8c588717344c2968cc886d32df45bf8b2708da1cf2169cccf054b104466542618afe355a10dc1f305cd085e7558f391ec63d4c1e0907083870a0c13e83fe82f705ec603414d854a0a8c03840238386085c0118b49027e2cd2011c023029a2ca210bc1c30a8a054441441c383862d040118b6e83871514626813b17f505ee5f685a91819059e261885a82bb15541b4414b843615840a58a6702ba2ca20a5c14b028e292209ec1c31da903f607e816d02e62e6a07ecbdf02fe2eaa04dc09b17c605fc5d740cf81b6389a04dc16d107d01de7a78c77156e04f460740218042175403b809b0b9e3d844738261032a393c46e409b804201dc16985cf019e173c03b8119004205ec10b80fd003a026c0b386a10baa1f7c1b74167804201dc0b382d39d8a239a0b3c2d302cd085e6bb88e7172641020b3c0770232173c7af877080ef05ec010816700ee085c20083ed0f860b4e2e780ce842f059c10b80210baa0b4c2e78f610e9a0e2a169c17b02ce03747568217004227241d882d286c70ee453542d382f6085c0b380770b9e1a8401089c90baa07ac2518479157a206c12482450c2d08ee25084c080ef05ec0b380dd042e175403b82d306c6173c01085d500ee183410b8167139208ec6a78a210342062203bc3630b9e05ec0b382170042108406e80210baa27244ea8ed100ee0ec21b1c17b02ce037410b85d506c60b4c0b3802106c6085c4f144218e9a10821b1c5cf06c605ec0b3870d08a2175430682171a9e14dc51f47c39aee09c478c470d8042076a1b1c021042e059c4e485cf02f603742ea89d51da20d8c03bc07b00ee090c76a873886c7085c0b389d510260d8a381c17702e62b5a0b3c21702f6173c381870d11ae00842ea87c31d563e8c06b8f391ec209f476c8ead1d12059c22988d48f8700842ea83b10f8601ec3efc60d00d20262169c7df05a63cda381c5cf042e05ec2ea870d0e063b7c41d88d787ee1d32381c17b0e1a1a8410b8eab004217540f587029037099440d48d58a6a394429f470d8baa0b4c0bd85cf051a085c2ea8771076a23542d08edf1c9e1c3404c48d58ee20ed40bd85cf051a111c3efc3f308b51dc62e780210baa3b4441a470384ca2002350c3f70885109e0ef8c36884317541c58f6084cb1f7c773421780423b142e78265019e085a132c11b0b9e08f634182f2842f235411e802104ca05ec10b86a10baa3d842d083c103261084213863707ee3eec28346a184ca00842ea85cf0c1a3b140bd81eb1e5e056435083f707e61dc2350c70300a508f6010817b04ca17542e7860d1d8a065c79785a11ea608f45bc86a118f123560bd82650042085c69a882186620cbc12582ca842f3b141a7821711ad1dc64108b8c82b31dc40ac8b4c8ee3054c3b848219a5631dc66a8b17179e34641cc80d10e51207e4d089fd0d4627e22bdc28d1d5909960bd8f6302f6173c1468ead032d085e7b08f2e82f705ec47380210b9e207c0bd85d50c1a3b1408c8b93091e0ed406782651be105ee2e7881f0af6085c01085d50c1a37346a780cf105a35cc6bb813304ee20c40bd457b8b9e207c4768217004217543068d4f051a20b428d88311eda0fd40c48f610b42208210bc0211d8a173c06788d50086008476285cf0baa207c306851b076a3d1c06d844b1a6a3d842d083c101620d3c0c980ed0af6052415d82170661235646b81970042173c2ea881f0c1a0a346e685070c6e393c7b6851a847708ec7fd4189975e062457b481f91aa239c01088d5103e244c4f1cf610baa15941c5c83b04ee0aa475d8e7f071527561da8f8693930d946bb8722926f1c6429b491391da114c2e7874d0042175440f88d51da2033c55e8d7704ee013439c48ed80421f5a40fc5cf0e9a207a410c79d0e21207e01085cf0baa3b4428d481b9042207c351881a91ab173c2ea8ed111a9145628a8c5091bb1d3441d48d58042173c762828d019e1a9c28dc51b00a5017602e832e912b39e4313485594ca053c593484782aa054452d4751908e3fac0b98750908f211c0bb817302a62aea423ca4102ba2afa1ccc39f0732343241fc17317391b36366813d027629320b7ca911622053c0b7483d86320c744334703886a054435087030b5232fa41ac3d700a6054c21a47398f9a20d429b8ac30e7120d64e488131a4920c608187dd8fba2ae20b7ca6102de290a416c5370fe72ae463c87dd829e2e3a3ebcf2d2059146e28d814f08691f3663c8ac318dd1f0e02989c916c616a439c415982b22dca3b8c15f18a11d1e06280cb14891cee0a78a948e732c3c637470399ea05445c346a199fa05445c7469998de186e559814f170d18361dc8543040a3dda2a2c15f0046051c5eb452d8b5234420edc5450a5a2e340a08b38835f06bc0ed45f3827605445ff457f8b0a08fc2b1436f80a609963e1826502760dba2bdcf2d0ac60fd410d45618e06086c0a08157148d1516296813b02a6303a296c6a117c5102639d852d1bdd101e2c2840908a6101a296c73b0276053c53a452397a22eec2d48bc8819303246094369941225821b2c2770e450d8e1b1836482cf014c3e1816714da0da42d48bd08a372a5455c85a9156504a66f88b79106204a459c4435886a2d7a285c4ab043510d65c785a9170d05a60b48b0a87af348c66a85a91a55) (ReplayFast.packedGroup 6 0x3243bc82010086036409a8085002208747c84011802200142448485019206fc06c8085070a11bc37484870c66001409e8f3707a601da09ec4870c66114c30684c08163129c6378c29183a10e40f24097870200a2042c011070a001404287031fa2250406c80b501620ab452982a9012e07ec10482370bb2174c09e824106be06c46a083990956288469541b188a613041e481b10ead0d7e1c28011000a021438180b5055202c404b82410dd2130428542418782101a042c00500220e1404280c9016a3d5c79a82a904121764243813d0c6637c471a84f7104a288460840c980220e141634085848a41d41a58330802312242428005010a004402183651e8236ac2184011810a00142438633070a004422880c90bae1c6400a8dcd0841032618185d706ad004604283850192121c319847303120042064c085090e18cc6e680c8810b001424484850482010c06c8779026a08040428f571f3e400410ec14d0cd502160028489090a09042438633070a08741e9808508e60662042c0d904ee02ec04284a1098201da10ecf4101b2010c1af821d048a101c0a683c701750d7e06c8277055241d420680ba848310042438633000a19dc22887d7000a19dc1f58241070a121c319845106be11e425184530bb239441b187cd0c36129c561881f08262c621afcdcd06be1002206c3c7080d0d7e228840d091212141f58303048e413400c8331029a0d7a218c723029a0872133c267086210cc4e544a789ee186a249c56900bd10a63d38a211a11108638c88130d310e6678384ef09e231ba1c2c005076a3b341c285d7084234d2138c27104f2158a1c2c429000a0ed435c83990bae18bc2398ecd07820c4c1c2841b083a17642e983631f0a0fc43064385876a1ae42eb862f1d9a0f04216829108f21d2c1c284871b9a0d8c6a78937094e31e42a386930e410e161c2859d085510a600283b50d720e642398ecd0782067420e80b509250e661cc86230c5d0e6600283b50d721764239840f1d9a117c2148399090e0d8c6a781891b9a14dc72a8bd118f214046084429800a0ed435c85d908e63b341e0842904ee1074249c259055110a6002848706c6353c0cb845116f21fca1d9c8331fd50e6613b841d1eaa3e0a1b6c5691f0242621afc5d706a90b9e0c18aee85a70af46444267886e10c20f8ca1104c6099c57e4103997a2eec5af82e7198900162968005090e114c2ec83b9186210a429f8535076619aa07bc76b207e21fa052c0db0d4d023e1cd81e480eb053c54d404d809a0574637404d82ba186a008c81305b1002640b881502e62b1a002c4730a5a013403a808f0012110c20786a701b603040b28453076a2be422f846f000a0042004c04d0a5a01d4229808f1a9e059422f8473076a2be400888550012003a047c52d00ea121c02683b515f210b41898479014a1a9c06d85d901ee023c25d882d0206395438c410396f23822047c5d90946023a07bc453076a14442ab855908de3b82052c52d00ea121c02683b515f210b42518d4f097e0292064c5d708e6062400a40a5862611e42ec808f82061fca008c011175d0136239804d02ca14b4229808f090e117c03a84350a46039c08286f90cae194407782b70a363d8c0b2845f086a148c37c86550cb60414017836f1d5a019c0648523007a3c5c0f880a507150136239852d08a6023c2438ec301ee3d8c1b78fc5009a11bc2ec84250e71023e03a852d08be014c237808e81ef01d428d40a58bf618f203ac4871d8614b2002c0a5000a2a546658cc900ea2c02052cab91a36344c03a8b18800b00cc1cc81f501ee00140858a5b16fa2b1403ac73d00ea193c0524005800e1904002863d0c961a94052873d1619075e555814f16f903de5bf814f1559023e58a8435021600bc1ea851b07fa0e2c0478ccf05a6335c66580d309ee0d7c358408f87aa03440478d251a3613dc20886d0811f0f540fa85a90926345a008c529007a2a245a68c79186e317c08286f903ea033427e400f8e762d7a004caf90fba0344083803d15f20fbc01983d503ea208c52d8b7d073e191431f863d0ce2192434f865501ee00240078011011e3d341b68227052e2d442938d6f03ae2d4a411c107007a1be40a7865b1eea2aaa2fdcf73073e3492074c0e90bf51a061e086808e07378421241898e060622326c0eb1d15183620783d508be353c2ec8b790c1914b6296848707fe193441a81db0fae3ab42ec80688c9b39ac24383ff0a5a221c41a45019d322c62081c1030a0100563269031002a208a46ec5c31b21235e5678fec8d93042c3644817823a205a3d2c4d50f491d6e2b6875a8bf7041c2fd45e383de178a46ac1051db5212606889ec81f3063c07c453d8a7a04f21e4c3c920c90a8606a82a0907f16246ac443193fe10c44ee483b988a35d45a6483382e605dc569482982da206e0bb8ae28fbf40c400a884884c301f413047c398ce0dac62f452d8a5a1dc66ec845a8e1b06747e880eb00511a8618183548cef11cc0cb460d9a360dac689457f9ea608fc7a84561934a25c426e898e8aab03440698ccc8a9738cc30a845b1eb6155c23284228a8b170c33b452d87fe1f5a16accc517760b5465e4421890e18c21d5c0db1ed90e262eb85d30c6107f61d5838883e307f40f8440188e606721ffc4870bae18c21d8c83307610fb64db8fad098e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed4458405f8ea61e9c6c287250c6a37e42b484b12132017c30484af129e384c4a4449d8eae1ba20a1c6cd02850ffe4a08f6080ef1bbc03b40c9929a283c51589511432170c18e84af0192113c2ea8a251cd2403a176c27b0811086e2e18f051d0101de03b82e91ba901de6ea807704360a3425d86311a6a1272133c8251be901de10d89a1051a18ac1338dd5025a1ba46d88f6d00ee128c16c88d907fe170c32790470c061c5469782ed1b09099e1338dd4893b3ab43eb407780ee1a7c24e426784363734146807f0c56099c28b831320f2056c3c345179a82128c374811d1b9a1d3480489a10f4e06fc3bc80d884cf086c3a6862b13421c0c4f585170ed61ce42e18e810e2a34bc34c82670e46361a3e5c13b17fd1f0e4db899e84f709ec0a547b581923a9a3d0c4a32131053605a814c8c13193c304805f096e24d23a9c58b1cf9182632786088e5b268c18e8926829b16940a68e708a6b0dcc3a9421b8dde086a289c4d713f5086e10d8dd4897b1f2c3da8a7f0276294210dc21b05d31ba4174421b8436122c6e68ecd0bce38e409689a51346267c17489270ad2402418e805f11250f5e25e8fbc82872cfc53d814317a90bb619b8ef885d326044d284e312e1086e10d82e90d7e3752174cdd51b9a086c374862f088617ac1b787028437179c10d8e391ba9086e2f3811d04360e4c1748c511baa37347e3814f16e50ba610d87c30661086e3e185e704360ba40acc1590a6a33ea174cdd50bce086c229848d097234fc1758c5116e6053c55287a100fe3d8c033800702ca0bac65f8c5116e633bc67a802f07361cb41768cdc84370cbc2f3848b04361f5c03d87a10496093c1748137104200642fa8011012a0f5a174c48b13ae17ac289421b865e122c24687cd043613043a182410882004c17481c10595086e2f387cd065e059425c84970bd60adc5c985ef059605f43ee85a506aa1e9c554821a8fbb110c28d87028f9b0cbc245807b047e093c3e684c1026e0254410801900211f365c9807b08a6049c25c84971e663d8c2b1819d06aa4014140859f1f6e07ac36d47c3825a37523d6cc510be62dca3bcc5690ef218242dc87151a5e361c45a8d4312a91e8629483f70ee11de630487151a5e112417d89551b0e25423b5c9eb063a1ce64a1873912a91cee59d819a80ff3734756809900fe12821ebc4ab09820f5c31640ab930225c426b898e808f011c055450f8976143a28bc9eb0a2e12dc4e784e313891ce6271893c8e471ef46bc84e312191c862d48d1a8e0728b450784e313f51bbe010899e8da305744cf45c9895e172235cc4b713b11ac61a388f48d3f15642ae83c51fb505fe5eb817f17491a4e31e8bd903162e4233bcaed03062f5a29bc4ed0a6d19c60f481f31935030e3a380c315ed19ae0ae8e8e8caf2de44d48d8f1371194e03680650895192632987ad0c91194e3d68c728ca3108c7d084248a970e5c2a5464f8ad239b2324c4f318dd18f60bf8185174d06065f18af703023162200c401131a132c4be436786ce2be2316c81d14590eb61d684248c3f1e84509883909ca27fa30dc5331d410c8e4d1832106462132306c60d06460c74429460d90e60c644a945c98b921a6a2fdc15718a1177e49a89dd0372240a1a1c34312aa1fec1a488ea8a2f145c4ee45279456289c09a8527144517362e582b30e2d152e1d28c648a8f037c7d28e3f07cd14de66884f5186914d60ac8c7702a22e32296c3c50796110a294c0df1d59148e6ab83f3003e3e6a1b3c3af07520d9a288c4ff1815142e49c884113bd101e1f584068a0311942e644fd8862133427dc4c712fd13be25984a912bd10c67d4898c88533a4418c884a8843130c463441f93022694273880687ff099c51643d387fe3bfa1c6c38d07a50bae4d18321119100461758010863f1bbc433831f11a1103641e8851064624ba203c40709ea13dc68e440798e213cc635440189a213344b643ff89f631cc27c8c6e87d713b427884ef18d10f4e63b84f51a4d0f263168cfa8727268c191885c84e709cc1c2c4b507090e3627684f118e50e16254899887030d7c4d043698bbe255206cc0d912a50d8e0b1890e86bf23d40b18926857726e44ac816312390ab64958123132909ce4c784af134508de4dc88fb05c62332049c093057508764aa8163123507ee830892511e606e44cb40d981b228ba0dfca2d12a206e448b41b19bf2421a09ac919144e187c45941299256058c47d40ef91de0b8c46140d983722462064c2b5122d02ce0218049084902c662c84f71a01013645885c1122d00ce0ce8303032d00461748070800b0e14008804d000a0ffc0d84005800a004425f83d30c220e1424284870c26114c064804d0bb238a434c8b31006612ec244840f08be02c42d282c70086036413b827304ea1de405a80b3083e04d40a68b2303c60e4c094813114e203941c68b671b5e18f432986a506d203bc4188a7718be0f643e14129890e04a2058c4870912001400882a9065636cc194822714a612fc1e98611070a114c064804d0bb238a42eb8699166211bc23984251d463544214838d016106c669a84850a9502c634c80b109ee20ea015c213005501d603a8b68809b175c002804d0022121c3188d35027b0f4c3eb404d8022001425f83d30c220e1402640c98bb20d8a042cf3f134900460028489090a) (q (ReplayFast.packedGroup 6 0x1754031851d065a3a44158843105c60db466c42b18c0e402458283a91b7a165a031c0850baa013427d80630d160322151c253010a13ec064804d069e0cb4748868b0c46149a129c08509f603240e782ef009a160c1588f610baa0b6c05a9071042a3b7482583cb079a3ecc15184311aa60b8c1298fcd0c22195c29f8ce885b71a2c031c4c300c62242158c0850192171c026847b09f60cdc1a8846b0d1610c415882e30bca0b7438380210d0e0b6c4d881d3113111ae2ea808486db00841b64431898623ca16ec5c708f60bbc15882e30bca28ec51c87090e0e130c37e868708d60b720e7c04d0d16286a064c04d019210c40e788c48863128c6a08430839f021402684fb0192233c468847b0baa232c35188cc829b073c38740c989f60bbc064832f13ee05344c488f10a770b8c3198cdc829b03244fb832f09f601340a686330a4f0bbc66e8521898613620a6cdcd13ee0cbc37486330299032604284fb069e032227dc5cf01090dde1bb894a886312d425488e088532acc3088aae85ff3a4421488ba85f73c244ca402b8b1e00aa042c2ff05f6021427d804c85f7373417d437193ee22ec18e88d086db130c4ca42fb85f6013404284fb05ff0134266808485f71a2c04286e9025a013431782fb099a231217dc32f13ee0532169c53b06e102164c6804d1f521a2c218808485670b4c65e414d98a213dc67a85290a290216026898d1f5224c446982b3009a270c25a832f0f32414c31789bd19f6399c38a84490dd212e408e896b1cca0bec17f8437113e0cdc2a7836d029a0a440424431809a3bbc2184229845232e20a0c5210a4e054c0a08b2c8a4f2fcc5b2452197aa31040a38b3e845330ac0a98b5482af055c5b28c41029e2a620abc22902a6055c52642dd89b20b74479451f952e3ebc61c406389b2231c4ca88f3132e018c4c941358a5604d228ec34b016a35fc2a0873a89b3231c25bc8f305c6265a258c57512c90cce2b6821102460ccc25683bf011a19d2252c3bf0f3e0c6403b449d845a226224ac31910b5117614b888e845b08b444d43778372244203bc5b500ed0da655b8cfb02b62e321b3c5c30bc108ce108845d0465073e37180ab8b1214ac28f851d039e0ddc33940778b7616f41b4849480bf1c9431a84b0809b017c026807720560d3c26c80ab0baa40841b38d7f1b4a15047b2904486cf40841b3832706123acc185820d0946047477a899f130226744c78961096e21ac282844f077e1dca1b3c9a1131e232447a82b10bfa267c4c088f5133a224c464852b089e171c37640779302249c055836700be013434585ff0b9e268403b898f133e23d44ce844f024614142c4852b20b2224c1a886471192127442e879f12c212fc72d908e893b160c8388edd042a0cac1e68fb308c7354c12940ab930202ac1b384d91342267c4b8899d0b1a28042958dcd0dc205744b086f51dc90d9e2ea805e85a31d848034135a0a21bc43ad404d89b2017c026902b069e02ac064c6331ec1018680682d108c501364d1804d00be136403083510e5a268406485690b861274302871d0e361b8c367813512862524475844f0baa24a428f84a5201904d61ff89a10baa15a42e186050e2a112438e86e30e3604d41b3852720be3382030c4d9009a017c39689a10b8601844a888890ad2181438e86e30baa23ac828892880c3268406489a10b8615a4302871d0e2a1b64361844900c214842df82b5024612bc44190070baa24542a986968a4f0d9c50684d713f1013602689a28a2f1bc42d5404d924e017c6e6864f0b9e26842ea8e2f009904d648685271215013618e85c30c0a1c54224804d063a170c302871508921c7436c86e30e36145c09a8d410dd2128c08e8551056a220c48a8d430a3e154e1318fe08aa3399417d888320be22ba28bc5170b822434293ca011229145e4548a01115d018629084af0246145c38b88a90aa60182290c8ad0b82243a28bc2130b821c5c091890e89b3173c02f44b78b1e1624457449d8bf217fc4a942e9864e3bd202fcdd500be04b417443698bfe15421b3ca05142e28044f74333889e3f7214fc05d0c31017e4d28dd300be01dc0d8c4bb08ad04d645185c11215021629085710c0e0e0c24e405f934a017c19b808512a2254c2c58d850e4a18d43a088bd026a426472283130c1a253c0e282cc826b12dc25789351b9a2522042c9a3133e0c7402f83370b1615a46c3868f0e4a16e42e586910c6a0bec84c811d0246128c042900b0c1206c409a88de810b0cdc18e85691b0e1c94348858b0d1e16e417d863521320474251849b0e85017e02f8085043a26820dfc3411a761e520a6cdcd1a820f2c30390091086012439383a906ce0534199851480bf02144d081bf010a268426c89530b86017c4a9876b06d20a7c6a087a720d9017e4a980770dde017a26cc0851342036404289a100ee170c18e84d90a2e0a7c02f4135914e12aa042c5d1134a18bc396808519da0cc419785271b9e04d44f583cb0b4a02d412c8e708a4f01dc02f85270b1615a46c3868f0e4a16e434886350c5a1bbe1b4829f0e7118b63828713023a048c25184b70936274476e87428a4f1c0c14f862c88c311842e587ce826b149c7ff81348c13243c831887089b335e448684d9121d0a7e05a8dcd0dd240240938727053d145e2c585690e461a3a02fc05f12a2) (ReplayFast.packedGroup 6 0x15e62b5857910c5182614b88848c0f0c4c30b45fd8b6e0d62100c06704021bfa2e0c5c10289022604080888bf720243f781d30fc917ce71381888bcb34e4141879c8bc3033c0c4436186c218ea160c2c112d5173606d8e0085cb141410982e48ae70d2c2b98d7f1fca40722e5c31d1259171e0e98ca88b7325e409a888c86ef0ddc4dc40b9820203fc00e80650171165e0c58ba28ae316cc7e444a5824612922b0c6f31a650f3e1e784a086c3062c1b0426b8692361a08fc11f04d61fd22a9c2ab0e950dde1bb8a1e8a6f3a5c70e42d182460b42030c5c320d21c6c36785f90b1214ac03086968a4f162482741d782ee075a00fc09f1faa019c00f451587964052285c31d125511762f482c887d3062c0bc8ba884e3117442c417f82fe05b40b98b94848f0fa43498173172d011e1238270803f3d8c04e809f050a007c02344fb9522054458844eb82f21a4a173c2e7030a05e40c68ad885cf13ac1738bd889d705b40bb8ae089a33d8c00480ff1e3e04020b5c33702d50cce18c833287d711e429b40f5820e03d21f4c16d0c7905c6386819a81eb05c407a43d7885a1ea2162c06f0d090956162825483f7016c02a844c825f03ac097412183f612a41c0411f8242047c49243c9901a201c23d8802874f3a3446a433f868a0cfc475423d823608f20c0c671105d05ae0c0817502d62b9a1b4c7e310150bae3f4880d05c61fba16bcc3b05ae3082135c123100905163d6814504d62d320ebc3e915d9073628589e0827f13ac1d3813f02a22caa0d6c0050041018e0d68d830399017602e85d305de018a0dfc4fb07d501d60eb8c5e80c701742e982eb07ae01742eb8063037e34d471c8fc500e90bae02e85d30bae0f5c1c285c680eb154c03a4063837e160c1eb893f05d606fc1eb806285d701742eb85d320c2149c0fd41bf80ba174c17581bf00ba0f5c19785d70ac20da2175c05d0ba601741eb85710bae145417584d1079115c61b8805d0ba614560df83d706d21eb4628851502b215447c6859689a341841c284c7025a1362228c0d31ee50da61e485c700ea114466e416186d213440b0815f14b513462fd8aa480eb01d462243c9988a05445b441bf80ba174c0df43858aa2418426384d109b21ba407741bf80ba175c2e583d700ba06fc197907d025a41841d88d7f0aa631146718591000a339c27a8570837f172c1eb81bf19ba0f242a841bf8b9606fc09683d705d60e142dc8c4519d6055427b8a9b1f1a33922dcc2eb0bc241820dfc3d70b9604740b2837119ba32fc62881f3022203441e4899f134a249c4d188c9037e15a42e682110cfd0f2662885b909e217041e445cb80ba175c2e5832f0bca158683085510bc2154477785608bcb0f5c2e345cb8b960dc418f8219061d178626384d88b970f5c3d645c797ea31122e0cf8d0b7d05162f9814517c516fe28a815b908e2a240ad8b4c8b2f1e6c0a885968b7331442cbc4f719e9030e3a380c3151116361d7837c8b17053c5c4426b827e2ce20a9cb5f186e054c66a41f183e2331464d826b160108ce18c82328567019403f410382060acc5af45718d62224a2b0c4d101dd154e26c9061098e15464d08f211191149e26383808a3f147c7ec852689f713ec0a88fe88a4f149c61c45418d3e128229ec4f709e6426a28ec67b0c6111962a081ce88c319940d24405847e093c2b1440390ca26e204bc0b3012e10921e1c4050786100a0a3cbd9028e2d0a1d3c46117a5043636487d302190d8628e8ba481230d842328f330a7a38f41d3809100510f5e1eb86310ba60172086cc3f021a04445a3454f9f5a0fb42c845418a8213dc2798a8302b62d1a1d8c3b10ac1150613084ff1d3d14ee5cf8ba2839f073c1c7c38f0e01149e3ba8b3e8a3b2c840a78a5e89f72cb409f8b3e88d72f5c27f8bf8839f2db454f81ce88c3051459e4431886204fc0a88b3288632f6c0a28b44884319ac36840ef81de25e21f5cbf116c204ec61c43e9958204ec56f43d78bae01721d4c4c512410db64bb84c5133d0b7646a8e8d1e790b6e10c8583141628542b14035806a13b461f42b188ae0fa422c42a380ce1e2a130c26107d6073a130c42d080e18442798c4a839f31ac3088c48806b00d461c406389760a7a02ec04d039e018c02e897f098a25b2064cd3508850216437808d1399017613081cf01922624287805d0c520212130c5dd039e261c06484bb0a1e0174318802108ad017625d87b7025a01720e7c04d0996073a129c12d07ad073e0268063029a013403181cf12f211ec04280c909763734696895b0a5a25dc33584b3004234720e7c08500c60134064814d0c5238e2064c0c9118a013426580631186032603180c912da013412980c91316073c4c48321010a40ac19788f105de14ea129c4c512fd073e2e7808482bb373422140c9809a132c031897b0642018c0268085019237340a6c4c312dd03264ad8575098625bc815832f124225dc010815d088633cc51e8460810b018c200804c80c701340648063118a1a2c2104063810a032427d804d0b42053403184a3039e02d42ea8d4109de0f042c080af1c9e3bd413086df0815073e04284fb019201340a685d505b50536478898905c6171c0e7888f06a217544c28987029a40320e7c5c711e20b8c2ea89851fc6261a031c08509f60324177804d0b42073c23d82530546))) (q (ReplayFast.packedGroup 6 0x85c19382a903c2226c20181d3192900e62d080af009e16041e085631c7e173c28c81df042e226c2018038842f013c2c083c10bae02d46a586df097e102a0efc04f0d1623cc47a84c30bae23c20d2c601009f17540d2803f125623ec10b88990672084c15a89bb1362173c2eb89b9130e170c0ef822b0a4a195c6a7822910da218c18d804e84570ad42ff86ed20ae113c08e86e91329077e47d88cd046e077a114c9bb114e259402685751469085e4a08ec483ff0f040ff420b808601240598e4f03f500fe2e7803e83ff16142b14051863a395c43c403f8c6e082c1ff83510baa175c02888ff110223f401f88f880a318cc2eb80210baa0ffc1a88051113a26fc4c589b503a614ac23d8cb303fe34a2028c6330bae0ffc1a883370416069425a82b50baa085c4d98051112d085e10b89890fb6223a10bc569056a00842ea8061113608ac0e988cf041e085c32b853f12e611a469442179b1a394c29281ff0dbe25cc2368cae841f100c0a0420b834a082c2e785d50bae24bc474892d041e24a40308922841f069425a892e8417069449341f3834a24ba0efc3170e7d074633c84c3129506c62be8fce807f14ac2c785690b8612d434b906911ba1a8c01f826303a21c6c14c847b08fa08bc36787650eba40320d2c34f07fd064646288f105c626220b4c6df07de1a020aac4d91a6d054e0f981f70b59053e62c81691805022e03e808a82830aa4000411189c22692081c083100e263c26d80fb8bae260207ace7b0c463f92073c80701ce03d407d8d9f1dea154417781030c464082081c2a90f862fa46158cb71f8a055454640fb81ea039c1948611100e154417780fb1b4a175c1558acd042e055a07dc2a90f8608a207ac0e7100e34d473d8d730aa20bbc07a80fb1ec2175c44a82a90f860aac70c820e81f7201c18185d709a2050a07ac5d51a9a0aa43e1853f0cae32ea075c47311cd039e04181330d96039c25f88070bae154417784d10d9a2f52073c0830266154417781408107201c25d8dcd0932126c0d883cb01ce020c2eb857a81cf26942748970810712ec24c83cb093606c42eb80fb051a37443a8406f890e0082028c5690b860c74027c2f90c09012e25684a480832c7c6b9402f8ba61b1a007ce07000330dc1268bef005e334c000863d0c8e054c5af800f02a23e3476f8cbf199e2c0420984f71032109441b8005035a03ec30686c710722eec1818515198a1f9c32183470cb23cf2017c647000213d440340018ce600bc0258b011ec6010432f86c10cb600046698c3701d62eec083803d02a6044427a805108fd01060758bbb02ca0102017c0eb177600042348cd2800330dc027820b186e03ac5dd804b160200bc0b2800102362d7c65e806f198a0b54118865d0d1a178c0a8814f191232fc8408a9480df012c5808193084d013e0258b01005e01bc667800102362d7c65e804b1602036c61b8151197e039c02780cb152a020c075804b160205940c98d5b0205039e0758bbb01ce012c5808c3701ea04ec662819317dd01be61b80eb1776012c580802f02ca034c5af80e7084e064c66280f5197a046c03786f90cb61aac00780d70c9e19aa075cb5f186e012c580818f010501be22f804c80970a945f78c3702a601bc5dd8191198a03ac66984f5009a117c02584f502260e8423f86bb0c8503ae1528bef00de2eec61b8153001e3e3466784f708e60132037cc3702a60a945f780c50ce63e34667806f19a62d7c3f084f7199611bc026406f854a2fbc61b81530ce63e34667810702ca13fc1d0804d08be11fc35b865500831be45af402f854a2fbc0208c3702a6077c5af802f19a604540f1806702ca13d43c2806f031e2c0406281a50cc61994320839d0742332466783ef0fb101be0208cd3186e13d403781df05c20b5447a406f96be010466982a517de06440c98c371776054c58082a700950106035806f02ca2d7c0208bbb01d6123c1d1c45f073f017415b83a681d7121c61b82a517de054c02684f70097333c7c6800e80830a945f7804101d6012a152c24d186d082e27b8cce82230fdc1fe8ccf08a23322020cc37022237fc0a98041054a082c26042a58222019c2a0420b8082019c04f872b00b904460208067186e3ab4007404182a630dc1058a9507aa332c0ef81e30222032c0208ccf07de1cd46644041819600b46658041072a0a9427b843c84170f5466581df07ee0ff46678cc9186e044406981e30e69077e61b867300ce082c75681de841732f4101820b0ce6054c66b839f07fa27d21cfccbd041619cc1cf8203191200c4033806f00d61d3c64d803f186e0e8c66780d303c618f431f86690ce23d121d1c67300de2be40a9439f99ae0e8c1cf8ccf1bb23322339c00f186d19c615b805c8cd71ab4665460d809a04cc7fb860d1ecd193e3f08f5d16020f547b142838332065c797827d05060f9a323c16502ee2c0476f800e8c7b042c5af42bd81ce3adc15e8f30802b1f7c00a463b951213d455a45178b1e14ac28b9050874f0e9c37c442b808a32aa211c42b135e108a31bc5d70099186e6a68e7710bd15262e190388a67186c6c340bf9c86383405f45038a921a7471543f18a0614cc37343e387e20f8c2b140bb832e06641a880ba8c5b3d8c0c4460d9e3610942ce86368be717cc04d44eb98b205cc5e2424789d6091a179c2f30591) (q (ReplayFast.packedGroup 6 0x269203bc4bd100e3b7c173404b934a0d2447a402b824612b42bc83bf00560c64422804b1f5a3ec41a085bb0b6a16f47fe404b80560c64431884505ee103418981df0c361f0c26487e3098a0062015c02b009601dc2c783330b1209c42ec889680ef00ac0258211011a0efc2bc84ad07aa048c3c687891132166414982950b3609a47d6897705fa16540c386951e2a202c357819f07ba0bc46e2402b895a0efc09180770af2218c015884483bf084c2c783bf024617fc47186950dee213a0eac0d30822000a0e8c5a11b1103b60768028839718bc11541a983e601741858e85069e054a0d2c3a50901054e22e8630829b08647eb82230402072a0a3c3c10b6d050626384e1100d02ae02e86c6802f005c0a0892e802f05340a386290bae069421b80ab128e133c26580170ff902ae2eb814d0156054c49140ab8bae05340d2856b06a2175449485890a5616ac37a86e101560de20d2c1d1128905360a3814112a6175c0268629020505060a6814082bf1324492414d8c02249c2658921009e054a0a3c5cf1d8a051c497814108be0f540af8103029a175476880691d5e19220afc92d0282040c2ea89290a5607420a6c5c518f1051e300814d028e050422f8ec502be24f447588070dd203cc15585c5175d057e762814102a7133c3fa414d8282139476287f4828f05040a6814712763b1427287f8829b05040a38ec509ae136c3fb4147924a013c0a084db0fe905062eb8922826b239c22b411589aa23d2078c15f11ad02ce3e48db7028d02866c681c51f9a08241284097835a184410b4035987206b401a409385f60502038cfe51d49016e2af855b01b61c42009c01307850166009853480af004c04940118026004202ac0130db5012600987548053004c0144045802601c2021c043104e0b5a021c53b174d006e2e185690c061c6c367871d0db21b8c28285890a561a5c3518fe1201a006c0a985ab022a0eec7d386eb0cde097c0d481d48037162429585271e0216aa00ccb1f002f175400c8629002e01740218921124e24b401c81df0ebe160c1958045110a0d4400d9070808b14ac82886e10dea12fc369891e8087010c0ef88ee808700642c485050c52017402180450656015c024805900aa14fa02cc6290bfe16246c689ab16f2159c82b82e502460eec696899680af0cac24e8d8d00ab071429b82ce809314ac15a85890426074c19c905120b20b7c372811d01e218e413780a1032d011601c85b910ad010e15a805d06a2168c2eb822f008600e442b896d0ada0c6410880451e520eec696814c808b047409186bf12dd010e2c1832b1cde006c4b6850f0299006e10a8fb31dba0f3423140198c52017400c875f0656128c00d8351042a25d44ed8fb28037225c00b89290bfe163c109897503be0ce44ce89b31dea143c4b18993086e15ac1df830107e21a541ed89a6803300e44ba401780ba40ac1a79025064e18dc7f281a50bae25d44468857002e241c2618908802f04d44f484c313e5004e00b8045045e005c3bd80430092004c21284cb0eed005e2e985d70c62004c0248019002e006c0218055012e10ac00282650f61015602a805700b20bca02ac013008a012400c80170036010c02e809704ca1cc2009c0450e5e3f4402b805500b2016c118844b03f6082c6e68013060602cc317816f8b820562059c05500b207ec02d823100ae373400983031de901160b780b302ca010c02281fb001237346d4416f809201140b7847702ca010c0048da9046e08cc11687b88467139426787ae82df05bc6e68232846f059411b423382ca006400b8043008a04c4004416f808608cc02b80550092016c226848f084a175c0b74233846607ec05942338ba605bc03787bf09ca1ec20b7c05b00aa111c0228043002e02640b782330f0508de84687b309ca1f02119c4d509d21eba118c043008a08c4119422f809a201a116c1650092010c726822d045d08ce004872e846301140218196845f133c3d5422d89a6175c265873284570aa47d680008453172c4df40398072013c345899f132a130c5f541f3864e01720d2c1871dea013a0c3c1a5030e07cc3458228830f06940c381df04520f2c250811d0d1625a411988668453175c01c899f045226520c3c29104560d4405a8187058a0a2a115c5d7009e1a2c01c87c305f608a626189868073175c01c421787d633442788c328073175401c85a1042e0d4405a82291b7a1f12114c0b506a20a2c7cc8c14842f08a4010822b009a085c20380390e4e105c311873a842f00e411480210b42085c22a422b80420e340264229807208a41e5804d0b420ef402782a90b9e017411583130c220c9c107800105f6260c362422b80ba156425180210c2e0b2474984590ac20d4c01b87d90b52073a114c0390b4207860f082178dbe108a0f0c02108b1059e26182fa8073013c2e785d70baa008401c83c1097e115472d8373108608b201cc1df009e00e42eb85d5042e078419c822904a618dc0b389850986264a0b3c13502ce2162114c851026a24a210bc25d055217542c0834f0c460004303898283c3077c02785a1007209742c083c10ac617540f085d7004218dc12e82a9042e330427684bf1985085e12e8271052e11ec2e38860807300e42e785d5136500e6027850d009e173c2d080af0b020f042b18e3f0a32077c01c805d125a) (ReplayFast.packedGroup 6 0xadc0d984d3099e00d40df8013124906fe6e685d712b900d625984a90946177415b83df006a143c7bf814c806b177415b82ef05ee0c4c0df8035188906fe18982f70bba06fc0d6808f096e14b469641bf8cf2265201ac2b7006a19e44f8814d13a6281c2ec81b0836706cc0dac4d5022505360f4898f124a06d442d85830652017440281ed13360bbc26c81bf09a605340e8896e83db017440284d5131d06d64c881b5132e136439b899480270bdc4c7899500ba0c540f28133023e20145f18bd70c2206b400984ed17b907a617b82ef09b201740f28133023e2f520f3c32d05fe000a0f2c1130342263a07ac0f5207904f6206813c8317062c0f1c179175d07665de8173187507560a88002837b007c14f4017802e22120ddc1bd1f7105de1238112803300644bb416d82ee2f5209bc18302da2baa009c01310362f7a098c55f0aae095412b4031823617d47b7400b807600c432286410cda192c00581ba813b01ec04e8f531b9a04c401981368053076401441c98b4a00520e1c34f0d6a3efc2a786b505523bd47e28036836f07d432041ab9a9a39dc0e440878b4a021a0d3c89f1b32225c44984cd0bb2223a0cac4f709e62d1a0b5c2cd04060b22040c0810b5e11da0a7c2c9059a080c0088f70827b0cc4001413b82d6053a08bc99b134a1324089c1171022175c4018113100a130c4034117822605044024113822604ec405806f022e115a09dc1130bae044c4058021022e35044008807079210cc6e687ff088612cc68e4117901612ec25c87ff0946044c2e78807086e203c406883f022d044e08986fb100d044e08988071022174c26688028227202c4038811101a1a2c4078d41094612e408987ff100610dc41f85d91011045e2ea880882271334403410b9dea0dd2084c2eb01de137c26c4105820a0b6c31785be820b39043118104820f2afc0bb8173157504161288d9f03f2086477d83090ece17542e785d70a7e0c3c499865718f22f4465a81730bf502ee1fc80ba8207066c173880681ff03fc4f884c313cd03fe26584c5140d03a6315800281cb353c1b9857d1b42102c1db8ec881c30cf415a850281af14e40d84059878a01642468e12801f0aa400740d581aa160c30a40d587aa1f5c7e281da81a718dc081401f81a6007c30c832701aa035c02685cf06ad035e33d80d281ab383c3af83991f4a1f5a069c01f0c2a156430c83271c1e034c1ab80d701aa013206bc49907020e3400282bb098e0dda069ce0f0bae03540268102803f1864707813d01a618641938e0f0ebe000400f80f70f86341c2598768803f383c3af801f0fad03561c6874d0731034e30a85570c4d01de1a1807681a309c44c3401982ca0062065c1090579022e19e878e810f021c04540c5831e198205dc0df0a45023e130864880f3045c110403d8bae03fa009c14b1dbe052c01e8f53004601740098fe500f201340478f530ebe2082047c117011e3a5c2478f531ec6161406b84070afe112a047c5e90bde0e3203cc03d08e6115a01ec1990027052c7a9807901ae3b7c02e81950ebe3f9c05d83550046052c0098edf1ec6065405a8283038609dc13f825d1ea6089c840803d011e2eac09d8b24811f017415b808f186a31746358c19073603540f281051691023e02e82b70aaa041c0628c85199a023c66340c58276017415b81e71aaa06dc5a7403d98f6325c5da8c25195a32c40f680d1007a041c7b984f70cb6013422f80e88027052c7a9807901ae3b7c02e81950ebe004c05dc04f0175004e0a58edf17be06545cd8107007a3d4c02e8fe702ca3d8c1aa87631a8a09fc0e1828317da15545f38fb7180a004c60381e701ca13dc7b9804d0cb6096a02dc41d0f3a016c7a8400d82ca017415b8469074d000e0b78cf516e6000c5e0800d18a2059427b83a3045d00360b78cf500062f046288173138d000e0068003028a07dc819822e801b314427a8cf700062dcc5c987ca8007000c23a8cf0800731440068cf7022613d422f81e9072e11fc35b86a50e7a33bc0698cf5018a000c2e989a0818b0fcc1f781608007034c67a845f001a33dc1cb81e918a2044c27a847f0d6e1a941bd835d0e7a33bc1bf86bd01c2000c06880cb018a32fc55281a7161103860f185310356038467e80010b2607b464640d388be07a40068cf7072e314408984f508fe1adc352837f0a321cf467786bd0d56034c0ea843f03c614bc67e85d31a650036628800d02162dca006cc5102de33d427b80d303de11c4678845f03d21eb40fb8b092066003423041f7831e3b7c2df41ef88e233c41ca820083d307bc0fb804d03d207de0f78c5103ee13dc100c16f19e907de628880702da0aac5ff41ef98a207bc0fb8cf709ea201c27485d7134907de207847119e2104420a8cf507562c220f4cb7318a213d467b81e91612063c3e541ef82de33d42098b09031e05120f4c40f082a0e1c67841ab99ba07bc0d58c8c834f3a24113807901ae090c11c8249191a3d44797844504ba09d467e8ea9211632946778cf1034e3e5c3338ed6835733740f481f7194a33f416481aa83f7046c008848e836315f41b98f111a9e06c40368543091a15320d8c3730afa353c78881b103e70edc220804483630dcc2be90271ea6353c1d683731a9e15342f581b083bf0fbc3ea40e1875e0384136419f8b660aba0c3c98109ce)))) (q (q (ReplayFast.packedGroup 6 0x125403e885a80e7009401a82fb024600ee3048850801700941768f53011e0594054808b008612a45718bdf018e068c00580d5108a22143a2829b007613dc603403b8ada00947a98ae300762f7c216854701be37642c38d57180a025c039869501461b643258f1d0b55002e5ef81a3004a3d4c57180c70026007c0b282b704ba029c05585471f4a037c6ec85a5089630143e88ebf072202ec6068be503ea142400540ab82f6301c2f88510811702a4176808f004a3d4c84180ab0086184407380f50166022c2eb8319004211ac5fb40b384ba18440b284c71092009443487930f2e02ca07ac04301ea131c49840f5804a00e41d440e7808621240b2802501aa211444287450e9202ce14d8319016503560218025006a0a5c04583ec815700941769083011e30242d380250f8e21744938637063207e44d240a985da023c0b280251ea600d417d885b0efe1df44c78925092a097414d829d0156420c059861117c62b9c0548c0881672f5c5fb8adf0153068c2198439015102ae0128035092a216c7a98013003e029c314807c814f004c00f809f0c61023e0128035014e02ac17d898f092a07945eb80f50b4606b42a3808e8157044c26481110b9e034a053c113006a057c493409f86a2066a04bc123004a3d4c053833702ea066c089407d80fa266a015c025006a0bec01587688117009401a885b0072131442b4019804a00e4262801880fb41dc4794043804a00d431b885d124e267c4c789a50632048c04588f48027010c00982ec8087004c02e8025006a04cc02185cf01a601f404b82a91b6a367c2eb861102ae14840c8409780fa010c02e85cf01a600d47da813303d2025c10f85a3069a367c6be82870bae1754189860f03ba1a0c6d38e03011d025e01280d500fa010c2e780d3013e025c101409f802600da03ec04300ba173c01a8133004a35cc085820e8087010c318805d03d200d40aa814120c1010e01a807c802700d400980430c6201f62e980aa8087009403e8fc50026010c3108ed9185d010e012807d1ef6019c02e80351f6a004c31482f5029a3f4c14781c70c9a3e4c7a981e9060a087c0d783070572042402182bf10e901f603e80251ea601741518d57003a388404f407d8026039c318805d016601f403283e1004a3d4c04fc009022501f6012809f1aae160403e40e782ee053400980250c5236940cc80d501cd066602e81e9004a0662059c177002600947a9805d03d202cc31485a30c4a0b9c0ccc2eb06d230aa059c05d006a02cc0e4805d06b1035606a86888167004c2af8177029a0c34308819900ba00946fd80b31f5a07441b4419980ba00d40e44177829a009402e803505523f547898581078e021c6d38014829b01740f48025006a0bfc1968133023e2f5a046c0251a6a3f52009c0130119039e0128f5300ba07a401a8ae90b62060c3268bd28027004c2e7814c8027082402e8035002605dc073880711be13844724177804a053408581e6829b017407a410b802600946b981be81eb00d40da811280b7016c2f24025804a080401a86c7014313f402640839fca0172024c19902ed00962e78201006a009402680d30d8d0096100820b0656009411e82c8804b03d40a68083006a08440128f63033621f40ce4025804a082c3af84a30e560cac23283af08b1009607a820b0ebe128c395832b040200d413d850708ca13f4041832b0b06175476680a10092009408584588423082c3958623207903d607a820a829b00d410081130992133c4bf40838402020c77a832b029a00d477a832b0402034c055414d80ba00d4108814d11b6133c3f6421180ba1324261882b00261faa105c201006a0354463808d09862312104c0d5119d020e041803500ba3bd41948133097e34f4125814a8403175c100420381aa2332100c20100ba174c10081e905de00d43188e7b188a04cc1c242018bae174c81e41cf8842073a0fbc4bf0885020e25f875e806b1a2c0fb80830c3a100401a41f9a0c623d201ac035009a07de041861d0976147471c408d81aa2322041c035010618dc4d280839b9a00d402e868b010610842218e390d7e1dbc28780191f8a175c04684cb12b9023625984290996023442c41ef92ee132c4c34083806a0174345897d12d610bc25984bb0ede0b0424f8443155d00d634580350df600d44d2868b12e213a408940358b9e020c089868b0df6133c269803483db1e9430f41e981aa1fc20e8c34901aa22e20dfc2a90d1200020dec5fd06ad06ce68184f518b1061e318800080b312e402c40ef8c5206f206ac01301aa03bc4d081871381035607782b700ba044c0d980d5036b132426a899a81ab12ec0d980d50bce12642968406836703bc4d282b700ba06cc0da80ef056e017420f41b5897619ea0d9c1b30225061e15b805d0369045e0c384cf09aa263206ac2b700ba044c0778d35022e26944b080d5097606ce270898e822f34d402e8113022e13544b5411780ba044c06a84bb09aa045a077c5cf01de19c4089801313421a2c269897881df004c07785cf134103be3388113002613242e7899680270adc02e85dd0026020c07785dd0c62004c0d985dd056e07940aa41b381de05044d240ef8bba034c009c113099e134c26480130342177415b81b305de03bc62084bb0bae25fa077c4d90d1603ba01ac5d712d9004e25984a90342) (q (ReplayFast.packedGroup 6 0xe7a018c16509a1006600c80310992267a00cc11300b200641b6803080b300c424880b6806326546e6806d02260164042803100c626e42e186030e2a11244ca88fb0d5219e2018c03109620212018c0850ade00c44d440638b9e035c03189bd09ce261a06bc11300db01b44ca8063130e04b4374902b137a138c4bb406d80c6261c0368113099e267a036c06d00c6013406b892b010a12d447d80e11379035e031804d003207ba036c50b0109018e4ca85d700c604a42e989b880c70bdc33c4059810a12d435c4031827e00c402c83c501fd0166018813f00b20392018c3c1006234f46a7820500da06c42ce806280db04fc06b83c1006234f46a7820502a601b42a1859d1b1203740a641539a9e3dbc2a640d79a7a353c10283730afa0b4c06b8153091a11620a9c04503e60254813414d8baa05f40054059897203fa018c031027e229c06b805901fd00c609f89b91a9e14941b98085029a116401882c8829b0c4c22c845b08f2128c10d413f86e63d0c2ec8d3d1a9e08141b9837d0a8504d609a8c47031a2bb209dc195170213d45a2413582f22c1a02dc3f500b504267ab810480fb01f431d410389ea34a2080c0d90b8624a451487bb1bad03ee5388db90e4e192207ac6c701e60f2c32840f383da1e8a05ec91f063a03d205bc5911379025e2e184af0d35023e0c584ea810720a45ef818315e500be0a080830226226c04788fd068a025c01780b71b0e1c9431a87412026233a05bc9c1012f0074047c89b010600bc49685690226023c4d04083913600bc04b8141010615a449688fd00a2268204bc05d0282025c35987591fca0cdc830802f132e17244d54097925a04244e08493005d023e05e867c80c3178404d403d8aa604ea00ec5d701f608bc0b280fb0bae0184047803d02020aac032801d1b4a02dc081408f8b9e03ec030808f11ea03cc05581e31789018604780fb11ea03cc2ea899d02ca018423c85d70c460d3444984e503a625c404b84670be62edc6b08bc6812f24cc09a84090dd2045a030c13f011e136c07d85d5133a173c07d89a1011e025c4c7803511ea35042518061133d025e2e780fb1342023c04b85c312e238c44cf4097811e04fc07d84e5012d04fe07d85d7045d03ee07d813f011d03ee04785cf01f640ac02080ab0986024a0a0c0ab041d04fe04180fb899e044a041c34f0105023e07d808f0bae173c4c485d5130a23c4020888f130e04f6295856920a2145c0e986e30d2e1c3c27c8366811f175c04740d38056034c00141238b8641a482d869a823f1d0c01080ff81fe28642898a0e822f3c2c01c40e98a7a23da005c00b01d1044600581ca821b002c11d403f801600fa020c00b0081042e00589048213002c11440f580160732077c00b06e1036600580d881cf002c13940df80160e4a06ec00b117d0356005832281a7002c18f40d180162082066c00b146503260058b84818f002c25540bb801641f2059c00b116d02ae00586328153002c31540a7801626b2051c00b06610286005889c813f002c4974097801627f2047c00b1315023600589c2810b002c4dd407380160cba027c00b0c5d010e76f81488073002c26040378016103201ac00b134500be00589be8057002c19a40258c460b9a00fc00b02790066005804e8027174c00980190e16045c08940198ba600641ac8f0e803301343748400801f002c317800e8027174c050802e8017004c005832700323a1418581a90c46392200cc00b00260c9c01580250386006401a86c70016004c1938035005600940e182230712007a015c01300160c9c82a81530033004c0058025064e00641128d9f0bae0aa42e780d3006e009401a816701a1007e009800b064e0b340b581aa8033004c174800b804a00d400581330032007c077803903ee002c01a8019003e009409980390c6e18a43248487004203fa00fc02b00e6007a015c5d30031007e01a800b008604ca00cc00b005618c400f80190701007e0128d351f89006601586310032007c69a8085006a26f4045c00509f9021601586310032002c00f80350266009426384cd0126022c34c84a708422a2405a82c70109022e01a874d000a0dda00fc019002600ac318801f0c2600d400585070906009469a8fc5070218c469a80250c9218ec6de802d030e0334039845f08b216341ba87d9135e17647c480691d26001c0c0810d00fa31e46398e17034901f627a858a80e700d427e402b803200d40058133004a034c01c802b0c2201cc064864880e7006401a800b005617543098483002600942eb823d0d063b4416584531f3500ae0698019006a002c0998457035a009401c80350bae03fa00ccef500e600d400581330056034c00c80250072110c01a84ef039d01ce00580190b7d00ae00580190c6216fa00cc013004a3dec74982c88017002c00c8013004a052410382348033009400580130032052c06e819e8033002c308808d0811002e0058001003218446fd4019827e002e176800b006a0ab44ca899f095200ac5ef8f150026007c4cf8035132a131c00c89bc805700d44958025055a3d4c8418073097e00aa039c02510c60c644cf87c704ba1e243c6899f0c222fdc5eb846b1e2a068c1508bfd0be20ee431881970bae21da005c0350016047c039812301e901ce01282ed001601cc01a811f1ea6249404f8025006a) (ReplayFast.packedGroup 6 0x1046e68023008201e40128037071e3ab47e28f6300ca0304021845900de049c04885d31eca013409d815115e22ea46308c630e5101be1c78113012e13ea021c02300f2009401b838f1ec601042438b93008604b408980730311010e69f805e806f01e401180431f1a00dc0378082806f008c02080431f1a01e40128085092e116404d80a9003a00da054c08300f1026e08282511416017c0e28500810b1b541c787d50aca1162021c45700de013c0ac402580460104021842d00f2013c04186d5010a17b4012408580f2032419082c91181008e02080790046052444584310086013c0a24083809e056a020c08300ba34fc2e9845d00820132041c015003a002402785bf0c9a037203cc5cf01ad01de03c810680d714fc5bc8102808305bc324402580a6054421a401b8702006c2eb8637045e0024099804305560104221806b1dbe1a6431183e9004901ae31b80090bae0aac0558188808318dc00480410265006e00d86371b9a005200dc9a101b2006c4aa88eb1b9a04844a484e1045e006409185d91251006e00c89a101b21e046e6812100d60d0c3d38363043a01342fc84dd03721ef43b685a50bb2006c48a406b863a151438a84490d860b442a48a1c802701c40b2806b0972010c21680a900ee020c096801308a601d427b82b7169a2a241ec891f12ce058c16e8baf031e21ec23984250801020e03b8043015201ac21682670f8d01de03884b900ee010c038806b097204b4756828d003210dc00280bd001501de7b1807f032e11cc146407180e2010c0048113015203ac725808e80e3010c08984b9015216fc075862c80d7010c216806b00e2002403b828d0d0603d4356811b059202ac009407780ee017c01780d5001501de16484891c460b32038c9a108f2128c0268fbf01b2176404280d91d3a01da035c06b001201c4026406b8626010c24b806b0226020c18180a91b72023a041c497023a10b402184b908f2128c08989a10686177c06c85750b86182c38a8449013601dc04189570032152448d408392aa020c71d84e71285026e4d080d9010b1a8c00c408392aa13a449e40778202245415a892880e3001400c406b934236741af404b8a360062024c285086607c44b684cd1149010e6e6842100830f2c2d080190bae17540f0403185560c42015c05f00220342012cbc302e6314a00ac1330011004e02f802f01a5002601284570012009400a8013022e102431183568013044c1738edf004a005400480130296116401c83ef01d201dc2eb85d502d202e2012c0eb001100560128edf0012004c089801d005600e4075845907f60fbc07480150096051c1ac84bc8057115c161811908e60f8443b4025804a044c1738013001203ac01c811308b23c2c15883fb07de03a400e81bd206d0096009811301ce020a004c113001202ac04d4009805600c40898013004a002402485d30032008402180a30b0a0ac458d403186ae0122015c113003a013c04d40258072031c07e4013894200c401583cb0226010400980b905ce00941ab404180560f2c2ae8559079e044c02480091dbe0d9405f827f008201ac6d2804e80d70f4402f80a31f6e03b2020c17f1e1a39cc01b40318ba6175c054802b828a004c1e283d102261024018809901a2174c749401389360f142ae85591e1a00ac192801d00263d2480c840880570f2c01585d3003a03ca015cf0d005600be017805d00d600bc1778085022602ec017808505de01ac066811300e206140bc8bd501f201040548c4480e300bc0358070819b044c0668ff3160503360c6817915d502ee0ec81790b2d01ae01782ef010a017408980cd017601ac28f80971599033608981431dbe04dc0b68adc814f23d41a2834911260104830409794e20acc326407981e20eca035c3031dbe0422017c0ab064a006404b875904320c247f3802f069604140898edf031201ac03c4097864a08641848fe7040e3d5c03c834b1f2a0b2203cc113031201e4164402f803a0cdc1ac802f025a418406685331322025c05340dd822616fc76f818880e302ac042807081b701bc055405b82ba1d0a02bc35500c63b2a014c0190052044c00780571d2e3a4c226405785de00fc02b8edd06a9015e2c2844107820d2c6b683251fce3b1c20c81310376049402b4029803200a40b2818900c2106c20e80db04fa037423b80a5000a0f9c02d816081bb3a5c22681ff07c6034c0fd8458816f2ebc27a8bca805317a405540278052009a039c01d009d00a61c1802880bf02dc039805d00be03bc0898135018a3b7c1b040b780e6017402f811301de02dc0978edf11ad035e0278002816f02dc311804e816f01cc2df406b80d629c2050c3b701b6016c226405f80e6017408980ef0142017c76f81d6814301cc0a4405f80ba044c021867680770cec47a400f8226028406b800f013e0aa40278111000226dc01d805f052e213c05b84cd10b102de2ec85d310c204f40a0403b855200ec000409f82260d2c05080b6801f035c089800f0696027a007c0a1001d035e05082f7016f013c00f40a18b9e0074055801e802f005c4428d63123d021604285510142133c2eb81908143418402e82eb09aa1542042c05d05d501b63908d1680bf017c00e889f1df22244263889280bf007400c833700da028402f81a680db007444f40638a5a0f9401c405982ca))) (q (ReplayFast.packedGroup 5 0x146e6874c8017005c008801302563e3425c8c6f170e02640a8828d000a002a00fc165004a004400d805f002e141c241803907aa00ac00f8ec5006200cc04f8e53042a00dc7c68ed91c6e167c13c81fd0a7e176c000838b04ca117c1b5806c806f022c2df4033833a05c45c9807b000a16fa018c025002e004400d80390056116200fc0170022006c01280390056017c00f8e53004200c407b8355036500c62ea806b0a7e2de463c4021804a004400d80170062175c010403181ee0d540588f8d16f500ae22983ef0c91009e067803f0111005e00b801108ae009c00d804d0c6e00bc00280df0015009e0088031004e00ac00281588063036c318402b804218c43b88398802f005c013c7d7004b00440554017802e044c0088edf004a02ac38c8577031100960ac80171dbe044c0088631003a04bc03b402382ca003c7f84017802202ac0ed40118ba6173c00b804f0022102200bc01700ba009401185ef0595008e00b81650022008c1259081001e066a012c0251bb21162012c5cf0022008c012804f0bee1b741b74025802e01740118025210217b41654025802e017402685cf02ca0044011802507a6045c37485ed0ba20b2c09c824b001e3d6402482d8804b173c0274017801200460118313002e187402780110226392c01280270946426438a8d2f04d60452013c1130fae3b7c33d803c8023005c30e804f004601742e9804d0022009c3eb8399076a3f4c29483250055009e22b80118ba6013400b861d004600c4245801109fa2e4c095812d024e12e40518565014a110c353819d00ce1a8402b8215004e0a22008c0310916114c24685d31726013402e80170c3a013c0118033025a028c01b807f0022011403a8699094e31140e0839b08760f5c5a680cb183900de09680a3092e049c0958b93009a017401b86a10326011c6d180e3080a167c14081eb1f6e015201bc0b1033a02b407b4033806200e42e9848b1726005c30e804f004600cc051802b0482047a015c02b014500ce02e8125064a00cc2f5809d0ae2012a015c095005500c62e9804d002e187402780230ba2116436f864907de1c9c4d784431eca00cc02b819c802f174c00b85cf0119005e2e780170ad2008c18988a10e2a112408e804f12022634261899b006e00ec182812d0062044c81788aa807715a418988a10e2a2634261899b12021124051893100a2255c36b889f1bce083420083cb0b4a09643c84037823a0c4c19b830312ae24c200bc023009a08bc01b8017134a0474011801d035a23d4189892712ae370438f87a108ad005e4d2801d02660cfc01d8016806f028c00e89a4804b044c08580b28047) (q (ReplayFast.packedGroup 4 0x1c6476f80a716f5001e00880051342000400e8017094601342ec88f5006a2694091899c800b00140088001003a044c26a9060800b000402e8017002200740178165001e3be401c8005076215cc2d280ae800b0074318802f0126131c0884001802202ac00080090022006c02f8017000e192416c8409028a004c27b8023048a093c00281ad0072229c11f80530e8635ac29f40078002005c031810d07ee1022000c0110036005c0128001022600540d084cf00163e3401580070312023c2e68081014200a470b8988800f00440128001002e006c00a81130342002c0038a7101f6377432983f5010d002e324807118dd001e08980cf00c21c6415585d706b500060128011003600040c98007001619240d9802701ed002e01080078002009402f8ec5016a02b4003800b0e861214002814e800f031401280110036192475a847700b5000600b80110036009400f800b0c923e3403e8b4d001a117c0008059016d000600f80250016004400b801b0c923e3403e8c73001a17645a6810f15ee18ec01680c3000e059425c844308b2103c3ec81df1ed211d403480010c96152c0db8c78801b0044012800b0036005c3248f8d00fa31cc5a6800d016e3d946e687268017005c008801300563e340058c6f170e06b40ea402b8022005c00985bf0d32) (ReplayFast.packedGroup 1 0x320044000802f003a18c400280070012002c18180df0005002e0038113000a0044000801d0c62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21753 : (runProg 6 (evenMask 217) (s21753,get4 s21753 0) p21753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h80 h91 h96 h106 h111 h112 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s21753 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4980 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),(R Z5739 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1970,Z7366,Z1970,Z1970⟩,Z3158⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1173,(R Z6787 u80 80),Z1173,Z1173⟩,⟨(R Z2266 u42 42),Z7503,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3564⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1473,(R Z6981 u64 64),Z1473,Z1473⟩,⟨(R Z2480 u64 64),(R Z7786 u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3839⟩,⟨⟨Z719,(R (R (R Z5618 u32 32) u96 96) u112 112),Z719,Z719⟩,⟨Z1802,(R Z7158 u74 74),Z1802,Z1802⟩,(R u117 Z2787 117),(R (R (R Z4441 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5010,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R Z5838 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2022,(R Z7414 u80 80),Z2022,Z2022⟩,(R u123 Z3242 123)⟩,⟨⟨Z281,Z5259,Z281,Z281⟩,⟨(R Z1207 u32 32),Z6844,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z7586,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3635⟩,⟨⟨(R u14 Z603 14),(R (R Z5510 u32 32) u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u14 Z1519 14),(R Z7043 u74 74),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2649,Z7838,Z2649,Z2649⟩,Z3880⟩,⟨⟨(R u14 Z762 14),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u4 Z1836 4),(R Z7190 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2846 117),(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5048,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1113,(R Z6716 u80 80),Z1113,Z1113⟩,⟨Z2060,(R Z7440 u80 80),Z2060,Z2060⟩,Z3353⟩,⟨⟨Z334,(R (R Z5340 u32 32) u96 96),Z334,Z334⟩,⟨Z1310,(R Z6891 u74 74),Z1310,Z1310⟩,⟨(R (R Z2398 u78 78) u112 112),Z7655,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3732⟩,⟨⟨(R u14 Z656 14),Z5551,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1568,(R (R Z7072 u74 74) u80 80),Z1568,Z1568⟩,(R Z2714 u120 120),Z4178⟩,⟨⟨Z901,(R (R Z5651 u32 32) u96 96),Z901,Z901⟩,⟨(R u117 Z1900 117),(R Z7256 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R u57 Z2929 57) u59 59),Z4620⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5122 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1131,Z6758,Z1131,Z1131⟩,⟨(R u47 Z2190 47),(R Z7468 u80 80),(R u47 Z2190 47),(R u47 Z2190 47)⟩,Z3456⟩,⟨⟨(R u68 Z379 68),Z5395,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,Z6923,Z1394,Z1394⟩,⟨(R u47 Z2417 47),Z7701,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3787⟩,⟨⟨(R u14 Z672 14),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u65 Z1689 65),(R Z7118 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2751 117),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R Z969 u91 91),Z5707,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1950,(R Z7305 u80 80),Z1950,Z1950⟩,(R (R Z3073 u59 59) u64 64),Z4722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4986 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5795,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,(R Z7387 u64 64),Z1974,Z1974⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z5228 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1178,(R (R Z6792 u64 64) u80 80),Z1178,Z1178⟩,⟨(R u106 Z2272 106),(R Z7511 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3575⟩,⟨⟨(R u4 Z554 4),(R Z5456 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z7000 u64 64),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2576,(R Z7796 u64 64),Z2576,Z2576⟩,Z3859⟩,⟨⟨(R u47 Z723 47),(R (R Z5622 u32 32) u96 96),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1814,(R (R Z7166 u64 64) u74 74),Z1814,Z1814⟩,(R u53 Z2807 53),(R (R (R Z4453 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5025 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5846 u112 112),Z1077,Z1077⟩,⟨(R Z2028 u111 111),(R (R Z7422 u64 64) u80 80),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3291⟩,⟨⟨Z306,(R Z5278 u112 112),Z306,Z306⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z6855 u64 64),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u14 Z2352 14),Z7600,(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3645⟩,⟨⟨Z639,(R (R Z5516 u32 32) u96 96),Z639,Z639⟩,⟨Z1535,(R (R Z7053 u74 74) u80 80),Z1535,Z1535⟩,⟨Z2668,(R Z7848 u64 64),Z2668,Z2668⟩,Z3884⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1851 68),(R Z7196 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2878,Z4518⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5064,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,(R (R Z6733 u74 74) u80 80),Z1118,Z1118⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7447 u80 80),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3373⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R Z1337 u74 74) u89 89) u122 122),(R Z6902 u80 80),(R (R (R Z1337 u74 74) u89 89) u122 122),(R (R (R Z1337 u74 74) u89 89) u122 122)⟩,⟨(R u47 Z2405 47),(R Z7666 u64 64),(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3739⟩,⟨⟨(R u14 Z660 14),(R Z5559 u112 112),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1572,(R (R Z7078 u74 74) u80 80),Z1572,Z1572⟩,(R u53 Z2725 53),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z913,Z5660,Z913,Z913⟩,⟨(R u117 Z1909 117),(R Z7282 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2951 57),Z4638⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5126 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1138,Z6768,Z1138,Z1138⟩,⟨(R u47 Z2196 47),(R Z7474 u80 80),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3489⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1435,(R Z6934 u80 80),Z1435,Z1435⟩,⟨(R u47 Z2421 47),Z7728,(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3803⟩,⟨⟨Z707,(R (R Z5596 u32 32) u96 96),Z707,Z707⟩,⟨Z1712,(R (R Z7127 u64 64) u74 74),Z1712,Z1712⟩,(R u53 Z2755 53),(R Z4338 u91 91)⟩,⟨⟨(R u4 Z978 4),Z5722,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1955,Z7332,Z1955,Z1955⟩,(R u123 Z3085 123),(R (R Z4939 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4990 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R Z5800 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z1982 47),(R Z7397 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,Z3200⟩,⟨⟨Z257,(R (R Z5239 u32 32) u96 96),Z257,Z257⟩,⟨Z1182,Z6820,Z1182,Z1182⟩,⟨Z2295,(R Z7566 u64 64),Z2295,Z2295⟩,Z3591⟩,⟨⟨(R u4 Z563 4),(R (R Z5484 u91 91) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7023,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R Z2607 u113 113) u122 122),(R Z7807 u64 64),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3866⟩,⟨⟨Z743,(R (R Z5626 u32 32) u96 96),Z743,Z743⟩,⟨Z1818,(R Z7173 u80 80),Z1818,Z1818⟩,(R u53 Z2817 53),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5030,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z5854,Z1098,Z1098⟩,⟨Z2033,(R Z7428 u80 80),Z2033,Z2033⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z322,(R (R Z5294 u112 112) u120 120),Z322,Z322⟩,⟨(R u57 Z1239 57),Z6872,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2362,Z7619,Z2362,Z2362⟩,Z3691⟩,⟨⟨(R Z647 u78 78),(R (R Z5520 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7059 u74 74),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2675,Z4080⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R (R Z5643 u32 32) u96 96) u120 120),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u68 Z1859 68),Z7220,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z2884 u64 64),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5102 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1123,(R Z6739 u74 74),Z1123,Z1123⟩,⟨(R u57 Z2100 57),(R (R Z7452 u64 64) u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3413⟩,⟨⟨(R u4 Z351 4),(R (R Z5350 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1343,Z6908,Z1343,Z1343⟩,⟨(R u47 Z2409 47),Z7678,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3759⟩,⟨⟨(R u14 Z664 14),(R (R Z5568 u112 112) u120 120),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1599,(R (R Z7094 u64 64) u74 74),Z1599,Z1599⟩,(R u53 Z2732 53),(R Z4226 u112 112)⟩,⟨⟨Z924,(R Z5680 u112 112),Z924,Z924⟩,⟨(R u117 Z1917 117),(R Z7292 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u123 (R u121 Z3027 121) 123),(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5165 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1157,Z6775,Z1157,Z1157⟩,⟨Z2224,(R Z7479 u80 80),Z2224,Z2224⟩,Z3505⟩,⟨⟨Z493,(R (R (R Z5434 u32 32) u91 91) u96 96),Z493,Z493⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z6940 u80 80),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u47 Z2458 47),(R Z7753 u64 64),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3826⟩,⟨⟨Z711,(R (R (R Z5601 u32 32) u96 96) u112 112),Z711,Z711⟩,⟨Z1750,(R Z7135 u74 74),Z1750,Z1750⟩,(R u53 Z2759 53),(R Z4394 u112 112)⟩,⟨⟨(R u4 Z986 4),(R Z5728 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1962,Z7343,Z1962,Z1962⟩,Z3095,(R (R Z4959 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5005 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R (R Z5819 u112 112) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2009,(R Z7407 u80 80),Z2009,Z2009⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5243 u32 32) u96 96) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1192,Z6835,Z1192,Z1192⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z7576,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3596⟩,⟨⟨(R u68 Z581 68),(R (R Z5492 u91 91) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1508 14),(R Z7036 u64 64),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2613,(R Z7829 u64 64),Z2613,Z2613⟩,Z3875⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5630 u32 32) u96 96),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u4 Z1828 4),Z7182,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2821 53),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5041 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,Z6513,Z1105,Z1105⟩,⟨Z2047,(R Z7434 u80 80),Z2047,Z2047⟩,Z3339⟩,⟨⟨Z329,(R (R (R Z5314 u32 32) u91 91) u96 96),Z329,Z329⟩,⟨Z1299,(R Z6883 u64 64),Z1299,Z1299⟩,⟨(R u106 Z2379 106),Z7639,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3726⟩,⟨⟨Z651,Z5530,Z651,Z651⟩,⟨Z1564,(R (R Z7067 u64 64) u74 74),Z1564,Z1564⟩,Z2694,Z4142⟩,⟨⟨Z887,(R (R (R Z5647 u32 32) u96 96) u120 120),Z887,Z887⟩,⟨(R u68 Z1864 68),Z7229,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2918 57),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5118 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1127,(R Z6746 u74 74),Z1127,Z1127⟩,⟨(R (R u106 (R (R Z2186 u74 74) u105 105) 106) u122 122),(R (R Z7460 u64 64) u80 80),(R (R u106 (R (R Z2186 u74 74) u105 105) 106) u122 122),(R (R u106 (R (R Z2186 u74 74) u105 105) 106) u122 122)⟩,Z3425⟩,⟨⟨(R u68 Z366 68),(R Z5366 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1358,(R Z6917 u80 80),Z1358,Z1358⟩,⟨(R u47 Z2413 47),Z7692,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3778⟩,⟨⟨(R u14 Z668 14),(R Z5583 u120 120),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7109 u74 74),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u117 Z2740 117),(R Z4286 u112 112)⟩,⟨⟨Z956,(R (R Z5689 u112 112) u120 120),Z956,Z956⟩,⟨Z1937,(R Z7298 u80 80),Z1937,Z1937⟩,(R u123 (R u121 Z3039 121) 123),Z4682⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5196,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,(R Z6781 u80 80),Z1164,Z1164⟩,⟨Z2242,(R (R Z7488 u64 64) u80 80),Z2242,Z2242⟩,Z3543⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5438 u32 32) u91 91) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1469,(R Z6958 u64 64),Z1469,Z1469⟩,⟨Z2465,Z7764,Z2465,Z2465⟩,Z3830⟩,⟨⟨(R u47 Z715 47),(R (R Z5605 u32 32) u96 96),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1782,(R Z7143 u74 74),Z1782,Z1782⟩,(R u53 Z2763 53),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z5733 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,Z7357,Z1966,Z1966⟩,(R u57 (R u53 Z3110 53) 57),Z4971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4982 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),(R Z5748 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1971,(R Z7369 u64 64),Z1971,Z1971⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z213 65),(R (R Z5215 u91 91) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1175,(R Z6788 u80 80),Z1175,Z1175⟩,⟨(R Z2268 u42 42),Z7504,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3566⟩,⟨⟨Z546,(R (R Z5447 u91 91) u112 112),Z546,Z546⟩,⟨Z1476,Z6983,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7790 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3841⟩,⟨⟨(R u47 Z720 47),(R (R Z5619 u32 32) u96 96),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1803,(R Z7159 u74 74),Z1803,Z1803⟩,(R u117 Z2788 117),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5011,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z5841 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2024 u111 111),(R Z7417 u80 80),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u123 Z3244 123)⟩,⟨⟨Z302,(R Z5261 u112 112),Z302,Z302⟩,⟨Z1209,Z6846,Z1209,Z1209⟩,⟨Z2348,(R Z7587 u64 64),Z2348,Z2348⟩,Z3641⟩,⟨⟨(R u14 Z609 14),(R (R Z5512 u32 32) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u14 Z1520 14),(R Z7047 u74 74),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u123 Z2659 123),(R Z7839 u64 64),(R u123 Z2659 123),(R u123 Z2659 123)⟩,Z3881⟩,⟨⟨(R u14 Z771 14),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u4 Z1837 4),(R Z7191 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2847 117),Z4502⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5052 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,Z6725,Z1114,Z1114⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7442 u80 80),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3355⟩,⟨⟨(R u4 Z335 4),(R (R Z5341 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R Z6895 u74 74),Z1311,Z1311⟩,⟨(R u47 Z2402 47),Z7656,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3733⟩,⟨⟨(R u14 Z657 14),(R Z5552 u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1569,(R (R Z7073 u74 74) u80 80),Z1569,Z1569⟩,(R Z2717 u120 120),Z4182⟩,⟨⟨Z903,(R (R Z5652 u32 32) u96 96),Z903,Z903⟩,⟨(R u117 Z1903 117),Z7259,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2947 57),(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,Z6760,Z1134,Z1134⟩,⟨Z2191,(R Z7469 u80 80),Z2191,Z2191⟩,Z3471⟩,⟨⟨(R Z384 u80 80),(R (R Z5399 u112 112) u120 120),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1398,Z6928,Z1398,Z1398⟩,⟨(R u47 Z2418 47),(R Z7704 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3789⟩,⟨⟨(R u14 Z676 14),(R (R Z5593 u32 32) u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u65 Z1692 65),(R Z7123 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4322 u91 91)⟩,⟨⟨Z970,Z5717,Z970,Z970⟩,⟨Z1951,(R (R Z7306 u64 64) u80 80),Z1951,Z1951⟩,(R (R Z3074 u59 59) u64 64),(R (R Z4908 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R Z5796 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,Z7388,Z1975,Z1975⟩,Z3183⟩,⟨⟨Z225,(R (R Z5235 u32 32) u96 96),Z225,Z225⟩,⟨Z1179,Z6794,Z1179,Z1179⟩,⟨(R u106 Z2282 106),Z7520,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3579⟩,⟨⟨(R u4 Z557 4),(R (R Z5457 u91 91) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z7008 u64 64),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2581,Z7801,Z2581,Z2581⟩,Z3860⟩,⟨⟨(R u47 Z724 47),(R (R Z5623 u32 32) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1815,(R Z7168 u74 74),Z1815,Z1815⟩,(R u53 Z2808 53),(R (R (R Z4454 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨Z35,Z5026,Z35,Z35⟩,⟨Z1082,(R (R Z5848 u112 112) u120 120),Z1082,Z1082⟩,⟨(R Z2029 u111 111),(R Z7423 u80 80),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z310,Z5279,Z310,Z310⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6862 u64 64),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2356,(R Z7604 u64 64),Z2356,Z2356⟩,Z3647⟩,⟨⟨Z640,(R (R (R Z5517 u32 32) u96 96) u120 120),Z640,Z640⟩,⟨Z1544,(R Z7056 u74 74),Z1544,Z1544⟩,⟨Z2671,(R Z7851 u64 64),Z2671,Z2671⟩,Z3886⟩,⟨⟨(R u65 Z840 65),(R (R Z5640 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R Z7198 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2880 u64 64),Z4520⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5075 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1119,(R Z6736 u74 74),Z1119,Z1119⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7448 u80 80),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3385⟩,⟨⟨(R u4 Z345 4),(R (R Z5347 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R Z1338 u74 74) u89 89) u122 122),Z6905,(R (R (R Z1338 u74 74) u89 89) u122 122),(R (R (R Z1338 u74 74) u89 89) u122 122)⟩,⟨(R u47 Z2406 47),(R Z7672 u64 64),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3741⟩,⟨⟨(R u14 Z661 14),(R Z5562 u120 120),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1593,(R (R Z7080 u74 74) u80 80),Z1593,Z1593⟩,(R u53 Z2726 53),Z4206⟩,⟨⟨Z914,Z5662,Z914,Z914⟩,⟨(R u117 Z1911 117),(R Z7286 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2953 57),Z4642⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5131 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,Z6769,Z1146,Z1146⟩,⟨(R u47 Z2202 47),(R Z7475 u80 80),(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3491⟩,⟨⟨(R u65 Z424 65),(R (R Z5424 u91 91) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1436,(R Z6935 u80 80),Z1436,Z1436⟩,⟨(R u47 Z2425 47),(R Z7729 u64 64),(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3806⟩,⟨⟨Z708,(R (R Z5597 u32 32) u96 96),Z708,Z708⟩,⟨(R Z1734 u42 42),(R Z7128 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2756 53),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u4 Z980 4),Z5723,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1957,Z7333,Z1957,Z1957⟩,(R u123 Z3086 123),Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4991,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R Z5801 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z1986 47),(R Z7400 u80 80),(R u47 Z1986 47),(R u47 Z1986 47)⟩,Z3204⟩,⟨⟨Z264,(R (R (R Z5240 u32 32) u96 96) u112 112),Z264,Z264⟩,⟨Z1183,Z6825,Z1183,Z1183⟩,⟨(R u47 Z2299 47),Z7567,(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3593⟩,⟨⟨(R u4 Z564 4),(R (R Z5488 u91 91) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,(R Z7026 u64 64),Z1500,Z1500⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z7817 u64 64),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3868⟩,⟨⟨Z745,(R (R Z5627 u32 32) u96 96),Z745,Z745⟩,⟨(R u4 Z1822 4),Z7176,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2818 53),(R (R Z4465 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5035,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,Z5855,Z1100,Z1100⟩,⟨Z2038,(R Z7429 u80 80),Z2038,Z2038⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z323,(R Z5296 u112 112),Z323,Z323⟩,⟨(R u57 Z1242 57),(R Z6873 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u14 Z2363 14),(R Z7626 u64 64),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3692⟩,⟨⟨(R Z648 u78 78),Z5521,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1551 u78 78),(R Z7062 u74 74),(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2677,Z4088⟩,⟨⟨Z864,(R (R Z5644 u32 32) u96 96),Z864,Z864⟩,⟨(R u68 Z1860 68),Z7221,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2885 u64 64),Z4552⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5108 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1124,(R Z6740 u74 74),Z1124,Z1124⟩,⟨(R u106 Z2173 106),(R Z7455 u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3417⟩,⟨⟨(R u4 Z352 4),(R (R Z5351 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1346,Z6913,Z1346,Z1346⟩,⟨(R u47 Z2410 47),(R Z7681 u64 64),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3763⟩,⟨⟨(R u14 Z665 14),(R Z5570 u112 112),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z7106 u64 64) u74 74),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2735 53),Z4230⟩,⟨⟨Z935,(R Z5683 u120 120),Z935,Z935⟩,⟨Z1919,(R Z7295 u80 80),Z1919,Z1919⟩,(R u123 (R u121 Z3028 121) 123),(R Z4672 u112 112)⟩⟩,⟨⟨⟨Z175,(R Z5176 u112 112),Z175,Z175⟩,⟨Z1158,Z6777,Z1158,Z1158⟩,⟨(R u123 Z2225 123),(R (R Z7482 u64 64) u80 80),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3527⟩,⟨⟨Z512,(R (R (R Z5435 u32 32) u91 91) u96 96),Z512,Z512⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z6942 u80 80),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u47 Z2459 47),Z7754,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3827⟩,⟨⟨(R u47 Z712 47),(R (R Z5602 u32 32) u96 96),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u106 Z1755 106),(R (R Z7136 u64 64) u74 74),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2760 53),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u4 Z987 4),Z5729,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1963,Z7349,Z1963,Z1963⟩,Z3097,(R Z4961 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5007,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1059 117),(R Z5821 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2010,(R Z7409 u80 80),Z2010,Z2010⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z277,(R (R Z5244 u32 32) u96 96),Z277,Z277⟩,⟨Z1195,(R Z6838 u64 64),Z1195,Z1195⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),(R Z7577 u64 64),(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3613⟩,⟨⟨(R u68 Z592 68),(R (R Z5493 u91 91) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,(R Z7037 u74 74),Z1509,Z1509⟩,⟨Z2623,(R Z7832 u64 64),Z2623,Z2623⟩,Z3876⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z5631 u32 32) u96 96),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u4 Z1831 4),Z7184,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2822 53),Z4478⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5042,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1107,Z6515,Z1107,Z1107⟩,⟨Z2050,(R Z7435 u80 80),Z2050,Z2050⟩,Z3341⟩,⟨⟨Z330,(R (R Z5327 u32 32) u96 96),Z330,Z330⟩,⟨Z1300,(R Z6884 u74 74),Z1300,Z1300⟩,⟨(R u106 Z2380 106),Z7641,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3727⟩,⟨⟨(R u14 Z653 14),Z5534,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1565,(R (R Z7068 u74 74) u80 80),Z1565,Z1565⟩,Z2706,(R Z4162 u112 112)⟩,⟨⟨Z888,(R (R (R Z5648 u32 32) u96 96) u120 120),Z888,Z888⟩,⟨Z1871,(R Z7237 u64 64),Z1871,Z1871⟩,(R u57 Z2926 57),Z4598⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5119 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1128,(R (R Z6747 u64 64) u74 74),Z1128,Z1128⟩,⟨(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u122 122),(R Z7462 u80 80),(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u122 122),(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u122 122)⟩,Z3427⟩,⟨⟨(R u68 Z367 68),Z5382,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1363 u59 59),Z6920,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u47 Z2414 47),Z7695,(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3780⟩,⟨⟨(R u14 Z669 14),(R (R Z5587 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1605 u91 91),(R Z7112 u74 74),(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R u117 Z2741 117),Z4290⟩,⟨⟨(R Z964 u91 91),(R Z5691 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1945,(R Z7301 u80 80),Z1945,Z1945⟩,(R u123 (R Z3050 u91 91) 123),Z4698⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5199,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,(R Z6782 u80 80),Z1165,Z1165⟩,⟨Z2248,Z7497,Z2248,Z2248⟩,Z3546⟩,⟨⟨Z541,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z541,Z541⟩,⟨Z1470,Z6964,Z1470,Z1470⟩,⟨Z2467,(R Z7765 u64 64),Z2467,Z2467⟩,Z3833⟩,⟨⟨Z716,(R (R Z5606 u32 32) u96 96),Z716,Z716⟩,⟨Z1787,(R (R Z7144 u64 64) u74 74),Z1787,Z1787⟩,(R u117 Z2784 117),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5734 u112 112) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1967,Z7358,Z1967,Z1967⟩,(R u57 (R u53 Z3116 53) 57),(R Z4972 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4983 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R Z5789 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1972,Z7373,Z1972,Z1972⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z214 65),(R (R Z5222 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1176,(R Z6789 u80 80),Z1176,Z1176⟩,⟨(R u106 Z2270 106),Z7508,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3568⟩,⟨⟨(R u4 Z548 4),(R Z5452 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1481,(R Z6991 u64 64),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7792,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3854⟩,⟨⟨(R u47 Z721 47),(R (R Z5620 u32 32) u96 96),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1808,(R Z7161 u74 74),Z1808,Z1808⟩,(R u117 Z2789 117),(R (R (R Z4443 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5021,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R Z5843 u112 112) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2025 u111 111),(R Z7419 u80 80),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3246⟩,⟨⟨Z303,Z5267,Z303,Z303⟩,⟨Z1211,(R Z6847 u64 64),Z1211,Z1211⟩,⟨Z2350,(R Z7596 u64 64),Z2350,Z2350⟩,Z3642⟩,⟨⟨Z637,(R (R Z5513 u32 32) u96 96),Z637,Z637⟩,⟨Z1531,(R Z7049 u74 74),Z1531,Z1531⟩,⟨Z2666,(R Z7842 u64 64),Z2666,Z2666⟩,Z3882⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1838 4),(R Z7192 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2848 117),Z4506⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5060 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1116,(R Z6730 u64 64),Z1116,Z1116⟩,⟨(R Z2078 u112 112),(R (R Z7443 u64 64) u80 80),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3357⟩,⟨⟨(R u4 Z339 4),(R (R Z5343 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1325,(R (R Z6900 u64 64) u74 74),Z1325,Z1325⟩,⟨(R u47 Z2403 47),(R Z7659 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3737⟩,⟨⟨(R u14 Z658 14),(R Z5555 u120 120),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1570,(R (R Z7076 u74 74) u80 80),Z1570,Z1570⟩,(R Z2718 u120 120),(R (R Z4201 u32 32) u96 96)⟩,⟨⟨Z908,(R Z5656 u112 112),Z908,Z908⟩,⟨(R u117 Z1905 117),(R Z7264 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2948 57),Z4626⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5124 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R Z6763 u64 64),Z1135,Z1135⟩,⟨Z2193,(R Z7472 u80 80),Z2193,Z2193⟩,Z3472⟩,⟨⟨Z387,(R Z5402 u112 112),Z387,Z387⟩,⟨Z1404,Z6930,Z1404,Z1404⟩,⟨(R u47 Z2419 47),(R Z7722 u64 64),(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3792⟩,⟨⟨Z705,(R (R (R Z5594 u32 32) u96 96) u120 120),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z7124 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2753,(R Z4333 u91 91)⟩,⟨⟨(R u4 Z973 4),(R Z5718 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1952,Z7316,Z1952,Z1952⟩,(R (R Z3075 u59 59) u64 64),(R (R Z4924 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4988 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5797 u112 112),Z1023,Z1023⟩,⟨Z1976,Z7393,Z1976,Z1976⟩,Z3198⟩,⟨⟨(R u14 Z248 14),(R (R Z5236 u32 32) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1180,Z6818,Z1180,Z1180⟩,⟨(R u106 Z2284 106),(R Z7530 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3586⟩,⟨⟨(R u4 Z560 4),(R (R Z5474 u91 91) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1497 u125 125),(R Z7015 u64 64),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2582,(R Z7802 u64 64),Z2582,Z2582⟩,Z3861⟩,⟨⟨(R u47 Z725 47),(R (R Z5624 u32 32) u96 96),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1816,(R (R Z7169 u64 64) u74 74),Z1816,Z1816⟩,(R u53 Z2809 53),(R (R (R Z4455 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5028,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R (R Z5849 u112 112) u120 120),Z1088,Z1088⟩,⟨Z2030,(R Z7424 u80 80),Z2030,Z2030⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z315,(R Z5285 u112 112),Z315,Z315⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6868 u64 64),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u14 Z2357 14),Z7608,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3651⟩,⟨⟨Z641,(R (R Z5518 u32 32) u96 96),Z641,Z641⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7057 u74 74),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2672,(R Z3947 u112 112)⟩,⟨⟨(R u65 Z843 65),(R (R Z5641 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R Z7200 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2881 u64 64),(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5081 u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1120,(R Z6737 u74 74),Z1120,Z1120⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7449 u80 80),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3386⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1339 u74 74) u89 89) u122 122),Z6906,(R (R (R Z1339 u74 74) u89 89) u122 122),(R (R (R Z1339 u74 74) u89 89) u122 122)⟩,⟨(R u47 Z2407 47),Z7674,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3754⟩,⟨⟨(R u14 Z662 14),Z5564,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1594,(R (R (R Z7081 u64 64) u74 74) u80 80),Z1594,Z1594⟩,(R u53 Z2728 53),Z4218⟩,⟨⟨Z916,Z5672,Z916,Z916⟩,⟨(R u117 Z1913 117),Z7288,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2955 57),(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5134 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,Z6770,Z1151,Z1151⟩,⟨(R u47 Z2207 47),(R Z7477 u80 80),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3495⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z5431 u32 32) u91 91) u96 96),(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6936 u80 80),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2455 47),(R Z7740 u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3809⟩,⟨⟨(R u47 Z709 47),(R (R Z5599 u32 32) u96 96),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1735,(R Z7131 u74 74),Z1735,Z1735⟩,(R u53 Z2757 53),(R (R Z4343 u91 91) u112 112)⟩,⟨⟨(R u4 Z982 4),Z5724,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1959,Z7339,Z1959,Z1959⟩,(R u123 Z3087 123),Z4944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5003,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),(R Z5817 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u47 Z1995 47),(R Z7401 u80 80),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z270,(R (R Z5241 u32 32) u96 96),Z270,Z270⟩,⟨Z1185,(R Z6828 u64 64),Z1185,Z1185⟩,⟨Z2320,Z7568,Z2320,Z2320⟩,Z3594⟩,⟨⟨(R u4 Z566 4),(R (R Z5489 u91 91) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u14 Z1506 14),(R Z7030 u64 64),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7821,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3873⟩,⟨⟨Z748,(R (R (R Z5628 u32 32) u96 96) u120 120),Z748,Z748⟩,⟨(R u4 Z1825 4),Z7178,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2819 53),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5036 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,Z5860,Z1101,Z1101⟩,⟨Z2042,(R Z7430 u80 80),Z2042,Z2042⟩,Z3331⟩,⟨⟨Z327,(R Z5297 u112 112),Z327,Z327⟩,⟨(R u57 Z1248 57),(R Z6877 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u14 Z2364 14),(R Z7632 u64 64),(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3696⟩,⟨⟨(R Z649 u78 78),(R Z5525 u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7064 u74 74),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2678,(R Z4094 u112 112)⟩,⟨⟨Z882,(R (R Z5645 u32 32) u96 96),Z882,Z882⟩,⟨(R u68 Z1862 68),Z7223,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2916 57),Z4590⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5115 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1125,(R Z6742 u74 74),Z1125,Z1125⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R Z7457 u80 80),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,Z3422⟩,⟨⟨(R u4 Z353 4),Z5352,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,Z6915,Z1347,Z1347⟩,⟨(R u47 Z2411 47),(R Z7684 u64 64),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3775⟩,⟨⟨(R u14 Z666 14),(R Z5571 u112 112),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7107 u74 74),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2736 53),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z938,Z5685,Z938,Z938⟩,⟨Z1924,(R Z7296 u80 80),Z1924,Z1924⟩,(R u123 (R u121 Z3036 121) 123),Z4674⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5193 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R Z6778 u64 64),Z1161,Z1161⟩,⟨(R u123 Z2235 123),(R Z7484 u80 80),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3531⟩,⟨⟨Z514,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z514,Z514⟩,⟨(R Z1446 u96 96),(R Z6944 u80 80),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2461 47),(R Z7758 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3828⟩,⟨⟨Z713,(R (R Z5603 u32 32) u96 96),Z713,Z713⟩,⟨Z1761,(R Z7139 u74 74),Z1761,Z1761⟩,(R u53 Z2761 53),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u4 Z989 4),Z5731,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1964,(R Z7352 u64 64),Z1964,Z1964⟩,Z3098,(R (R Z4966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5008 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z5822 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2013,(R (R Z7410 u64 64) u80 80),Z2013,Z2013⟩,Z3211⟩,⟨⟨(R Z279 u78 78),(R (R Z5245 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1198,Z6839,Z1198,Z1198⟩,⟨(R (R Z2345 u111 111) u125 125),Z7582,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3620⟩,⟨⟨Z599,(R (R Z5505 u91 91) u120 120),Z599,Z599⟩,⟨(R u14 Z1510 14),(R (R Z7038 u74 74) u80 80),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2634 u59 59),Z7833,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3877⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R (R Z5633 u32 32) u96 96) u112 112),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u4 Z1833 4),(R Z7187 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2844 117),(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5044,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1108,Z6545,Z1108,Z1108⟩,⟨Z2052,(R Z7438 u80 80),Z2052,Z2052⟩,Z3351⟩,⟨⟨Z332,(R Z5333 u112 112),Z332,Z332⟩,⟨Z1302,(R Z6885 u74 74),Z1302,Z1302⟩,⟨Z2382,(R Z7642 u64 64),Z2382,Z2382⟩,Z3729⟩,⟨⟨(R u14 Z654 14),(R Z5535 u112 112),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1566,(R (R Z7070 u74 74) u80 80),Z1566,Z1566⟩,Z2707,Z4166⟩,⟨⟨Z895,(R (R (R Z5649 u32 32) u96 96) u120 120),Z895,Z895⟩,⟨(R u53 Z1874 53),Z7239,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2927 57),(R Z4606 u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1129,(R Z6749 u80 80),Z1129,Z1129⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z7464 u80 80),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,Z3428⟩,⟨⟨(R u68 Z372 68),Z5384,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1364 u59 59),Z6921,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u47 Z2415 47),(R Z7696 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3784⟩,⟨⟨(R u14 Z670 14),(R (R Z5589 u32 32) u96 96),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1659,(R Z7114 u74 74),Z1659,Z1659⟩,(R u117 Z2744 117),Z4302⟩,⟨⟨(R Z967 u91 91),(R Z5692 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1948,(R Z7302 u80 80),Z1948,Z1948⟩,Z3052,(R Z4714 u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5200,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,(R Z6783 u80 80),Z1169,Z1169⟩,⟨Z2259,Z7501,Z2259,Z2259⟩,Z3547⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1471,(R Z6970 u64 64),Z1471,Z1471⟩,⟨Z2469,(R Z7768 u64 64),Z2469,Z2469⟩,Z3835⟩,⟨⟨Z717,(R (R Z5607 u32 32) u96 96),Z717,Z717⟩,⟨Z1788,(R (R Z7151 u64 64) u74 74),Z1788,Z1788⟩,(R u117 Z2785 117),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),(R Z5736 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,Z7360,Z1968,Z1968⟩,(R u57 (R u53 Z3122 53) 57),Z4976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R Z5792 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,Z7384,Z1973,Z1973⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z218 65),Z5226,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1177,(R Z6791 u80 80),Z1177,Z1177⟩,⟨(R u106 Z2271 106),Z7510,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3572⟩,⟨⟨(R u4 Z551 4),(R Z5455 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1487,Z6992,Z1487,Z1487⟩,⟨Z2560,(R Z7793 u64 64),Z2560,Z2560⟩,Z3858⟩,⟨⟨Z722,(R (R (R Z5621 u32 32) u96 96) u120 120),Z722,Z722⟩,⟨Z1813,(R (R Z7162 u64 64) u74 74),Z1813,Z1813⟩,Z2806,(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5022 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5845 u112 112),Z1076,Z1076⟩,⟨(R Z2027 u111 111),(R Z7421 u80 80),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z304,Z5277,Z304,Z304⟩,⟨(R Z1229 u96 96),Z6852,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2351,Z7599,Z2351,Z2351⟩,Z3644⟩,⟨⟨Z638,(R (R (R Z5514 u32 32) u96 96) u112 112),Z638,Z638⟩,⟨Z1533,(R (R Z7052 u64 64) u74 74),Z1533,Z1533⟩,⟨Z2667,(R Z7845 u64 64),Z2667,Z2667⟩,Z3883⟩,⟨⟨(R u1 Z814 1),(R (R Z5638 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R Z7193 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2869,Z4512⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5061,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1117,(R Z6732 u74 74),Z1117,Z1117⟩,⟨(R Z2079 u120 120),(R Z7444 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3359⟩,⟨⟨(R u4 Z340 4),(R (R Z5344 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6901,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u47 Z2404 47),Z7663,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3738⟩,⟨⟨(R u14 Z659 14),Z5556,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1571,(R (R Z7077 u74 74) u80 80),Z1571,Z1571⟩,(R u53 Z2721 53),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z911,Z5657,Z911,Z911⟩,⟨(R u117 Z1907 117),(R Z7277 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2950 57),(R Z4634 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5125 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R Z6764 u80 80),Z1137,Z1137⟩,⟨(R u47 Z2194 47),(R (R Z7473 u64 64) u80 80),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3488⟩,⟨⟨(R u1 Z389 1),(R Z5413 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1415 u32 32),(R Z6931 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2420 47),(R Z7726 u64 64),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3801⟩,⟨⟨Z706,(R (R Z5595 u32 32) u96 96),Z706,Z706⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z7126 u74 74),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u53 Z2754 53),(R Z4334 u91 91)⟩,⟨⟨(R u4 Z976 4),(R Z5721 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1954,Z7328,Z1954,Z1954⟩,(R u123 Z3084 123),(R Z4930 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4989 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R (R Z5798 u112 112) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1977,(R Z7394 u64 64),Z1977,Z1977⟩,Z3199⟩,⟨⟨Z251,(R (R Z5238 u32 32) u96 96),Z251,Z251⟩,⟨Z1181,Z6819,Z1181,Z1181⟩,⟨(R Z2293 u112 112),(R Z7556 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3589⟩,⟨⟨(R u4 Z561 4),(R (R Z5481 u91 91) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z7021 u64 64),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2602,Z7806,Z2602,Z2602⟩,Z3862⟩,⟨⟨Z742,(R (R (R Z5625 u32 32) u96 96) u112 112),Z742,Z742⟩,⟨Z1817,(R (R Z7172 u64 64) u74 74),Z1817,Z1817⟩,(R u53 Z2810 53),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5029 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,(R Z5852 u112 112),Z1093,Z1093⟩,⟨Z2032,(R Z7425 u80 80),Z2032,Z2032⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z316,(R Z5293 u112 112),Z316,Z316⟩,⟨(R (R Z1234 u96 96) u120 120),Z6870,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u14 Z2358 14),(R Z7617 u64 64),(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3675⟩,⟨⟨(R Z646 u78 78),(R (R Z5519 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7058 u74 74),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2673,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),(R (R Z5642 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R (R Z7201 u64 64) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2883 u64 64),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1122,(R Z6738 u74 74),Z1122,Z1122⟩,⟨(R u57 Z2095 57),(R Z7451 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3390⟩,⟨⟨(R u4 Z347 4),(R (R Z5349 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1340 u74 74) u122 122),Z6907,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u47 Z2408 47),(R Z7677 u64 64),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3756⟩,⟨⟨(R u14 Z663 14),(R Z5566 u112 112),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1595,(R Z7091 u74 74),Z1595,Z1595⟩,(R u53 Z2729 53),Z4222⟩,⟨⟨Z917,(R Z5673 u112 112),Z917,Z917⟩,⟨(R u117 Z1914 117),(R Z7289 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u123 (R u121 Z3026 121) 123),(R (R Z4658 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5157,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,Z6773,Z1155,Z1155⟩,⟨(R u123 Z2223 123),(R (R Z7478 u64 64) u80 80),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3498⟩,⟨⟨(R Z464 u42 42),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z6937 u80 80),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u47 Z2456 47),(R Z7747 u64 64),(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3823⟩,⟨⟨Z710,(R (R Z5600 u32 32) u96 96),Z710,Z710⟩,⟨(R u106 Z1743 106),(R Z7133 u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2758 53),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u4 Z984 4),(R Z5725 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1961,(R Z7342 u64 64),Z1961,Z1961⟩,(R u123 Z3088 123),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5004,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R Z5818 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2007,(R Z7405 u80 80),Z2007,Z2007⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z275 u78 78),(R (R Z5242 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1186,Z6829,Z1186,Z1186⟩,⟨Z2330,Z7574,Z2330,Z2330⟩,Z3595⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R Z7033 u64 64),Z1507,Z1507⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z7822 u64 64),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3874⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z5629 u32 32) u96 96),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u4 Z1827 4),Z7179,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2820 53),(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5038 u112 112) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1104,Z5866,Z1104,Z1104⟩,⟨Z2044,(R (R Z7433 u64 64) u80 80),Z2044,Z2044⟩,Z3337⟩,⟨⟨Z328,Z5305,Z328,Z328⟩,⟨Z1288,(R Z6880 u64 64),Z1288,Z1288⟩,⟨(R u14 Z2368 14),Z7633,(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3725⟩,⟨⟨(R Z650 u78 78),(R Z5528 u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1553,(R Z7066 u74 74),Z1553,Z1553⟩,Z2683,(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z885,(R (R Z5646 u32 32) u96 96),Z885,Z885⟩,⟨(R u68 Z1863 68),(R Z7226 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2917 57),(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5116 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1126,(R Z6744 u74 74),Z1126,Z1126⟩,⟨(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u122 122),(R Z7459 u80 80),(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u122 122),(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u122 122)⟩,Z3424⟩,⟨⟨(R u68 Z361 68),(R Z5356 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,(R Z6916 u64 64),Z1349,Z1349⟩,⟨(R u47 Z2412 47),(R Z7687 u64 64),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3776⟩,⟨⟨(R u14 Z667 14),(R Z5582 u120 120),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7108 u74 74),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u117 Z2737 117),Z4266⟩,⟨⟨Z940,(R Z5687 u112 112),Z940,Z940⟩,⟨Z1931,(R Z7297 u80 80),Z1931,Z1931⟩,(R u123 (R u121 Z3037 121) 123),(R Z4678 u120 120)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5195 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,(R Z6779 u80 80),Z1163,Z1163⟩,⟨(R (R Z2237 u105 105) u111 111),(R (R Z7485 u64 64) u80 80),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3540⟩,⟨⟨Z515,(R (R (R Z5437 u32 32) u91 91) u96 96),Z515,Z515⟩,⟨Z1447,(R (R Z6945 u64 64) u80 80),Z1447,Z1447⟩,⟨(R u47 Z2463 47),(R Z7762 u64 64),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3829⟩,⟨⟨(R u47 Z714 47),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1765,(R Z7141 u74 74),Z1765,Z1765⟩,(R u53 Z2762 53),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),(R Z5732 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1965,Z7356,Z1965,Z1965⟩,(R Z3104 u122 122),Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5009,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R Z5834 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2016,(R Z7412 u80 80),Z2016,Z2016⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z280 u78 78),(R (R Z5246 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1203 u32 32),Z6842,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7584,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3633⟩,⟨⟨(R u14 Z602 14),(R (R Z5509 u32 32) u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u14 Z1517 14),(R Z7042 u74 74),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2635 u59 59),(R Z7836 u64 64),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3879⟩,⟨⟨(R u14 Z759 14),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u4 Z1834 4),(R Z7189 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2845 117),Z4490⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5045,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1110,(R Z6669 u64 64),Z1110,Z1110⟩,⟨Z2055,(R Z7439 u80 80),Z2055,Z2055⟩,Z3352⟩,⟨⟨Z333,(R Z5336 u120 120),Z333,Z333⟩,⟨Z1305,(R (R Z6886 u74 74) u80 80),Z1305,Z1305⟩,⟨(R u106 Z2391 106),(R Z7651 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3730⟩,⟨⟨(R u14 Z655 14),(R Z5538 u120 120),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1567,(R (R Z7071 u74 74) u80 80),Z1567,Z1567⟩,(R Z2713 u120 120),(R Z4174 u120 120)⟩,⟨⟨Z897,(R (R Z5650 u32 32) u96 96),Z897,Z897⟩,⟨(R u53 Z1879 53),Z7242,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2928 57),(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5121 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1130,Z6754,Z1130,Z1130⟩,⟨Z2189,(R (R Z7467 u64 64) u80 80),Z2189,Z2189⟩,Z3430⟩,⟨⟨(R u68 Z373 68),(R Z5390 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1367 u59 59),Z6922,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u47 Z2416 47),Z7699,(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3786⟩,⟨⟨(R u14 Z671 14),(R (R Z5590 u32 32) u96 96),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u1 Z1663 1),(R (R Z7117 u64 64) u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2745 117),Z4303⟩,⟨⟨(R Z968 u91 91),Z5705,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1949,(R Z7303 u80 80),Z1949,Z1949⟩,Z3072,(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5202,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,(R Z6784 u80 80),Z1172,Z1172⟩,⟨(R Z2264 u42 42),Z7502,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3548⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1472,Z6976,Z1472,Z1472⟩,⟨Z2472,Z7783,Z2472,Z2472⟩,Z3837⟩,⟨⟨(R u47 Z718 47),(R (R Z5617 u32 32) u96 96),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1790,(R (R Z7157 u64 64) u74 74),Z1790,Z1790⟩,(R u117 Z2786 117),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R u68 Z1006 68),(R Z5737 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1969,(R Z7361 u64 64),Z1969,Z1969⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4979 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21753 ok21753)
