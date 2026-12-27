import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s34781 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 7674584206371291693076) (lf 90117)) (node (lf 1351717) (lf 963857187447488540) (lf 122060556402776) (lf 1351717)) (node (lf 14027399367) (lf 8043699252721969889338) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738633) (lf 1022420480646676518) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1253521) (lf 3416479) (lf 8560136009401529499670) (lf 1253521)) (node (lf 24741897609229) (lf 15301640220) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632368042000) (lf 126458467762266) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811059) (lf 1022435875822960708) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 95666437472300) (lf 7674638256163890004000) (lf 11879587985)) (node (lf 134702322458773) (lf 123151745204268) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 738668410858405902) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436586065756220) (lf 6493974566855176880140) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 50031738724379) (lf 1144026464598868044) (lf 990893084902883376) (lf 50031738724379)) (node (lf 34638307647519) (lf 1144009971320422446) (lf 34638307647519) (lf 34638307647519)) (node (lf 123710025212121) (lf 124806918242330) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522845) (lf 6493974567954688507918) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138823) (lf 3227993) (lf 7969840197942238478356) (lf 1138823)) (node (lf 30239724216359) (lf 11677319196) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107521035) (lf 126456320278586) (lf 6107521035) (lf 6107521035)) (node (lf 909387) (lf 1022424879364341808) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 95666437472284) (lf 936836688792256538) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 95668115193886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761491) (lf 17046683768) (lf 1761491) (lf 1761491)) (node (lf 1728691) (lf 1044959922079203408) (lf 1728691) (lf 1728691))) (node (node (lf 83417800140907063963435012) (lf 11678031918) (lf 990899680899006496) (lf 83417800140907063963435012)) (node (lf 93696104730988573316399126) (lf 14362001452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438467608) (lf 124809334865934) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783967) (lf 7674593209172499939340) (lf 17114783967) (lf 17114783967))) (node (node (lf 10478020865789331144716) (lf 1008923973201428566) (lf 122060556075056) (lf 10478020865789331144716)) (node (lf 1597507) (lf 9371909858729212428340) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 1022407286104293408) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 7305739393590442262542) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155205) (lf 3424613) (lf 792716001010728982) (lf 1155205)) (node (lf 7046766631) (lf 981886979388424220) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849541) (lf 125358016593996) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056395) (lf 1022425979412856888) (lf 2056395) (lf 2056395))) (node (node (lf 43432789811215) (lf 125353251864604) (lf 846777889042399258) (lf 43432789811215)) (node (lf 11879702697) (lf 102265185058846) (lf 11879702697) (lf 11879702697)) (node (lf 14832836757) (lf 720652912837263372) (lf 14832836757) (lf 14832836757)) (node (lf 8523817079) (lf 7674485122781442850828) (lf 8523817079) (lf 8523817079))) (node (node (lf 118207768879251) (lf 8926117942) (lf 7674674287159932289060) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 837765192095285294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967399051474) (lf 124809334915092) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178761) (lf 999902480764993548) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850382935736334) (lf 1135026961791287386) (lf 120958896029756) (lf 10551816850382935736334)) (node (lf 125907840311491) (lf 918836583665713206) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 972865487086747680) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178809) (lf 122060555796494) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335877) (lf 3482023) (lf 990879889018322966) (lf 335877)) (node (lf 15637881001) (lf 139646433083420) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 17046683726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 120958896332860) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 810734803405406238) (lf 120959567183898) (lf 2214731791)) (node (lf 33538930286613) (lf 125354929586206) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 891789698677653516) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164280) (lf 5903633720499123699724) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825475609) (lf 1026922978548154426) (lf 6936804525309719674918) (lf 3825475609)) (node (lf 33538661785629) (lf 11677581358) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025162911) (lf 1022424877619511318) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293455) (lf 675618011176157198) (lf 3293455) (lf 3293455))) (node (node (lf 10625473221738958618640) (lf 15436144742) (lf 120960238354494) (lf 10625473221738958618640)) (node (lf 1035937878814244998) (lf 1008926169741606966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118798886) (lf 124805576114212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424579) (lf 122055723008020) (lf 3424579) (lf 3424579))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 6936768486617095995412) (lf 155655)) (node (lf 55528894341157) (lf 98959536521244) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 1008908577555464250) (lf 14564270277) (lf 14564270277)) (node (lf 128108608659657) (lf 1022425978204897318) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1646745) (lf 3539325) (lf 122055857520662) (lf 1646745)) (node (lf 33538124849165) (lf 17046683676) (lf 33538124849165) (lf 33538124849165)) (node (lf 1008921229187940496) (lf 125359358771296) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056437) (lf 124809469526084) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 112159112134700) (lf 6936804522011184791584) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 139646432886828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1022413881966198798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549821) (lf 7674566187574735667212) (lf 16980549821) (lf 16980549821))) (node (node (lf 18143888236565) (lf 123154228576334) (lf 7305757426680649449520) (lf 18143888236565)) (node (lf 11732696719070564040734) (lf 1008905279020384308) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101321433) (lf 107758783856666) (lf 15101321433) (lf 15101321433)) (node (lf 3178785) (lf 999887087736193038) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3359067) (lf 936830091722735636) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 12080021532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504387) (lf 1144016568390189114) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 936845487771353136) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 98965106622492) (lf 1044923081459761178) (lf 42334217805837)) (node (lf 96218744414351) (lf 7896017198347805163550) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 137999715950628) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 1044959922616074328) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147925139) (lf 98959670804485) (lf 990910676015448096) (lf 12147925139)) (node (lf 66524279136297) (lf 15033172012) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272279) (lf 1022405086275698708) (lf 15101272279) (lf 15101272279)) (node (lf 2089185) (lf 7674638245168773726220) (lf 2089185) (lf 2089185))) (node (node (lf 18144022454287) (lf 14362386518) (lf 990895284463042616) (lf 18144022454287)) (node (lf 13356277955) (lf 123157382692916) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 1022413883174158368) (lf 827491) (lf 827491)) (node (lf 3457327) (lf 999902480899211278) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3457383) (lf 891795194289274902) (lf 1105927)) (node (lf 3825606697) (lf 1144016568389681180) (lf 3825606697) (lf 3825606697)) (node (lf 130306155323589) (lf 139651667968076) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 124809335210040) (lf 1941613) (lf 1941613))) (node (node (lf 81605370651179753903570950) (lf 1089564) (lf 122058139172890) (lf 81605370651179753903570950)) (node (lf 3691421747) (lf 1026907583170592798) (lf 3691421747) (lf 3691421747)) (node (lf 16443482309) (lf 747674510601535500) (lf 16443482309) (lf 16443482309)) (node (lf 8523800679) (lf 6124985642184786214924) (lf 8523800679) (lf 8523800679))) (node (node (lf 7895918115861830975622) (lf 1105974) (lf 990895283120865316) (lf 7895918115861830975622)) (node (lf 1126003273486450858) (lf 1008901980485500974) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101305051) (lf 720658410395402262) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 990899679556829196) (lf 3293449) (lf 3293449))) (node (node (lf 122606218043535) (lf 15033491552) (lf 7674737350748855124028) (lf 122606218043535)) (node (lf 15369609413) (lf 12482723894) (lf 15369609413) (lf 15369609413)) (node (lf 130307766132901) (lf 138003474546720) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309881) (lf 6789077440436839301140) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335897) (lf 3506547) (lf 7674593214670058078230) (lf 335897)) (node (lf 3020251171) (lf 1144031961552699420) (lf 3020251171) (lf 3020251171)) (node (lf 12322920481182758551622) (lf 123159664394326) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449731119) (lf 1044938474623098940) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 837756401169678366) (lf 120960775290906) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 10604183582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419007622332438) (lf 1022435872064864268) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496542763149099064) (lf 720652908340920332) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805780631) (lf 12483354682) (lf 846767993571999782) (lf 10805780631)) (node (lf 11658900734477227884572) (lf 119858445107246) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 140202699579551) (lf 1022435872735952918) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227925) (lf 675618013592076302) (lf 3227925) (lf 3227925))) (node (node (lf 10625756950164750401552) (lf 1089656) (lf 122060286918718) (lf 10625756950164750401552)) (node (lf 1646665) (lf 1144037459110920246) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 1022425978070679588) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260741) (lf 6789122476433113088020) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 828743699457835028) (lf 286731)) (node (lf 99517145063587) (lf 5234851868) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638143177) (lf 963872582892437562) (lf 15638143177) (lf 15638143177)) (node (lf 1049465172316979368) (lf 1044959919260631078) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1006739467) (lf 3441023) (lf 990910675344359446) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 810734797835304990) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1008921229187940496) (lf 139653010145376) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023651) (lf 1022435875957178438) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 125353251864620) (lf 7231970441589584003104) (lf 10134659219)) (node (lf 34638441930791) (lf 1135009369000722476) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 78071969857550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104127525053) (lf 8560009903114404757516) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537051025429) (lf 638983) (lf 999902483180912688) (lf 33537051025429)) (node (lf 12685025441) (lf 8264979113515059462196) (lf 12685025441) (lf 12685025441)) (node (lf 15101321377) (lf 118753900298266) (lf 15101321377) (lf 15101321377)) (node (lf 3326241) (lf 990883187016384526) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597587) (lf 3490139) (lf 7969930269934786052116) (lf 1597587)) (node (lf 8486285992611741450374) (lf 5234933788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 112158239735884) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 138003474677808) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136398098436) (lf 112159246352412) (lf 91263626166298) (lf 81000834017453136398098436)) (node (lf 8781442908838841073806) (lf 9371756724247253647390) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 16846127203) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 127558584336488) (lf 7852564533) (lf 7852564533))) (node (node (lf 47832447000599) (lf 98965106835508) (lf 6936768495413189017636) (lf 47832447000599)) (node (lf 11511025036863824265240) (lf 983084) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905540248) (lf 1022420479438716948) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 828739301411323916) (lf 3195139) (lf 3195139))) (node (node (lf 34636831121423) (lf 1135024762902249558) (lf 120958627594296) (lf 34636831121423)) (node (lf 8338874188302428700867) (lf 9371972909123995729972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 1022420480244023328) (lf 1876195) (lf 1876195)) (node (lf 3260721) (lf 7305793436785970806798) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3260777) (lf 122055857225750) (lf 581639)) (node (lf 11879653543) (lf 1135019264605519900) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 14630469710) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 882808887701962812) (lf 8389501005) (lf 8389501005))) (node (node (lf 96217938911371) (lf 8053293063) (lf 120958896013338) (lf 96217938911371)) (node (lf 12148170915) (lf 8412679154799943008286) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269854691524) (lf 828739303894351884) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986798647) (lf 666609714825691148) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 138547525812278) (lf 120957285416996) (lf 1253401)) (node (lf 137451504287914) (lf 1135002771930923054) (lf 137451504287914) (lf 137451504287914)) (node (lf 139103053766861) (lf 1022408384944848918) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244301) (lf 122060555780108) (lf 3244301) (lf 3244301))) (node (node (lf 122056529404046) (lf 15301910628) (lf 8560226102284798001212) (lf 122056529404046)) (node (lf 56630687948871) (lf 981896874993221686) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 747687704741068836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 747678904554307604) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187975) (lf 3408249) (lf 990888685111476246) (lf 1187975)) (node (lf 3959775243) (lf 14630469660) (lf 3959775243) (lf 3959775243)) (node (lf 53331750412365) (lf 14362280022) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 124808529051710) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 86870478929950) (lf 990882088712699936) (lf 5436219409)) (node (lf 101716973740197) (lf 95661135872044) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653084887) (lf 124809469067276) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007675) (lf 846753699786342412) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 1144016568860000314) (lf 936839987327385638) (lf 12416393365)) (node (lf 16980091061) (lf 9371954891426951331886) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621479582) (lf 1044959918186889238) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162391) (lf 720654007852548110) (lf 3162391) (lf 3162391))) (node (node (lf 1008894837821472912) (lf 16912449543) (lf 999913479773749318) (lf 1008894837821472912)) (node (lf 7047028807) (lf 15435874358) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 1022435873675477028) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 7969714097152671875092) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 8560117993903508357140) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 360476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5167996995) (lf 123157785346106) (lf 5167996995) (lf 5167996995)) (node (lf 893003) (lf 1022420481317765168) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 86870344319004) (lf 792721498568917018) (lf 9597722763)) (node (lf 34637904994319) (lf 1134993975837818910) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151123) (lf 15436021862) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 1044959921408114758) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 138547391594540) (lf 936836688792502304) (lf 14161207443)) (node (lf 30239992635415) (lf 119852807864364) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 1022425976594284558) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529086) (lf 7674584201973245181964) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537319477261) (lf 138547525812302) (lf 122057602351152) (lf 33537319477261)) (node (lf 1515697) (lf 9371864822732938641460) (lf 1515697) (lf 1515697)) (node (lf 15101305041) (lf 16846127130) (lf 15101305041) (lf 15101305041)) (node (lf 3260709) (lf 7674638246268285353998) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3408225) (lf 122060555845652) (lf 106501)) (node (lf 1384489) (lf 8053506076) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 981896877006602316) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958091) (lf 1022420481854636088) (lf 1958091) (lf 1958091))) (node (node (lf 112159649513604) (lf 117656804573212) (lf 96761184387098) (lf 112159649513604)) (node (lf 1450033) (lf 86869472100382) (lf 1450033) (lf 1450033)) (node (lf 14832787605) (lf 675616916563476492) (lf 14832787605) (lf 14832787605)) (node (lf 2007269) (lf 5903597691702104670220) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546404981246148614) (lf 1135006071070359604) (lf 8560081973902582349860) (lf 84023517546404981246148614)) (node (lf 101716906541208) (lf 1144052852273938476) (lf 101716906541208) (lf 101716906541208)) (node (lf 1558312547386998810) (lf 1022425976996937748) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326211) (lf 846753699920838668) (lf 3326211) (lf 3326211))) (node (node (lf 34636696838159) (lf 14630821978) (lf 8560226100085774745656) (lf 34636696838159)) (node (lf 11953832472922519257092) (lf 138550545711156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 1022424878290599968) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 990906276760911886) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3391851) (lf 720658407912374294) (lf 1630343)) (node (lf 12416524453) (lf 126450682937372) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 15301640270) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 936852083230507068) (lf 15906676941) (lf 15906676941))) (node (node (lf 783713206245908614) (lf 138546786828295) (lf 118753161887770) (lf 783713206245908614)) (node (lf 837768498751226002) (lf 119857371365406) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1098999269451923604) (lf 76972458229772) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577781975) (lf 990873291277369356) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893719) (lf 963872583764852794) (lf 6936768496512700645414) (lf 5972893719)) (node (lf 68723570860085) (lf 837765196256067630) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195735) (lf 846759199962005526) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162383) (lf 6789068429939049660430) (lf 3162383) (lf 3162383))) (node (node (lf 53328528793629) (lf 125352379449351) (lf 1044957171957956668) (lf 53328528793629)) (node (lf 98531217821735768226848774) (lf 1144026463994478646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 828752498033885220) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244349) (lf 81368021418004) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1187973) (lf 3187075) (lf 846759197478977558) (lf 1187973)) (node (lf 12550758563) (lf 1035951066443415580) (lf 12550758563) (lf 12550758563)) (node (lf 53331750395921) (lf 8486511200076538052698) (lf 53331750395921) (lf 53331750395921)) (node (lf 974947) (lf 891820485003231300) (lf 974947) (lf 974947))) (node (node (lf 14026940559) (lf 10604306462) (lf 6789194540624220913696) (lf 14026940559)) (node (lf 103916265447573) (lf 981883680853491756) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 78071969562638) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056379) (lf 120955674509324) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 1026932871938015237) (lf 990910676418101286) (lf 14564139161)) (node (lf 69823216705591) (lf 11677925422) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556769360) (lf 124805575901210) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293463) (lf 846754799297970190) (lf 3293463) (lf 3293463))) (node (node (lf 12013838499) (lf 17046757502) (lf 990910679236673616) (lf 12013838499)) (node (lf 5973352521) (lf 17046683702) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 792724800526483494) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 6493992585651732906004) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 990882087907393556) (lf 155653)) (node (lf 29140078338083) (lf 1008893184392282140) (lf 1044956074325377112) (lf 29140078338083)) (node (lf 14564270279) (lf 8265060181606887161914) (lf 14564270279) (lf 14564270279)) (node (lf 13282128667113555558440) (lf 124805710331942) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1384593) (lf 3441021) (lf 936831191234363414) (lf 1384593)) (node (lf 33538393350181) (lf 15435874332) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556937) (lf 14630715482) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 120959433203780) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 95666571690028) (lf 7969786161343779700768) (lf 14027071633)) (node (lf 6936804533563976614036) (lf 442412) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 1022407284896333838) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436586065690684) (lf 6789122472035066576908) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 50031738740763) (lf 117656670355534) (lf 8560118009296671146032) (lf 50031738740763)) (node (lf 69823216672815) (lf 9372080992216517935150) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321437) (lf 103360737280026) (lf 15101321437) (lf 15101321437)) (node (lf 3359007) (lf 720654009865863182) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204359) (lf 3277145) (lf 990895282047123476) (lf 1204359)) (node (lf 56628540203047) (lf 981883680853491740) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 12483231802) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 891809489886953520) (lf 909355) (lf 909355))) (node (node (lf 909820592747806859) (lf 95666571690012) (lf 972865486348091418) (lf 909820592747806859)) (node (lf 97318524510351) (lf 9371729702649489375262) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794259) (lf 139654889193596) (lf 1794259) (lf 1794259)) (node (lf 9224480056518695862450) (lf 120960775381080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182728842672787832836) (lf 95666438078510) (lf 990900780410650656) (lf 10182728842672787832836)) (node (lf 1515577) (lf 1135024762163740716) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495359512) (lf 1044959917650018318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114718431) (lf 990883186882166796) (lf 17114718431) (lf 17114718431))) (node (node (lf 10478020867438799912972) (lf 1026938371710943318) (lf 1044956071641022512) (lf 10478020867438799912972)) (node (lf 4765294659) (lf 119858847760436) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 747685505717813280) (lf 15101272225) (lf 15101272225)) (node (lf 3260711) (lf 846754799432466446) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1220741) (lf 3457381) (lf 828744798566563862) (lf 1220741)) (node (lf 3288670245) (lf 1008908577555300380) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 126457528238156) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056363) (lf 1022431476971077688) (lf 2056363) (lf 2056363))) (node (node (lf 43433863553039) (lf 125351036682247) (lf 101159230963738) (lf 43433863553039)) (node (lf 11879702673) (lf 9297996769550045495326) (lf 11879702673) (lf 11879702673)) (node (lf 16443449541) (lf 1022405085738827788) (lf 16443449541) (lf 16443449541)) (node (lf 8121147495) (lf 666609712409772044) (lf 8121147495) (lf 8121147495))) (node (node (lf 118208171548823) (lf 9060335670) (lf 8560118002699601379364) (lf 118208171548823)) (node (lf 94905178124558541550600218) (lf 918829986595913774) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967399051466) (lf 1044959918052671508) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211529) (lf 936825693676224524) (lf 3211529) (lf 3211529))) (node (node (lf 88521357582479) (lf 1026943867054456837) (lf 122058407657532) (lf 88521357582479)) (node (lf 15369543875) (lf 102259816349750) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076773038304280612) (lf 1022435873407041568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211577) (lf 1044957168870948878) (lf 3211577) (lf 3211577)))) (node (node (node (lf 204817) (lf 3359091) (lf 999887088273063958) (lf 204817)) (node (lf 8560118009301034123428) (lf 1035945568885194780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854107422429315212) (lf 138546787582030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 124809335242812) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 86865042718725) (lf 972891874627551258) (lf 3288473615)) (node (lf 31339638464533) (lf 9371972897029367824414) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 1022425976460066828) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466033208) (lf 6124994649384040972300) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972959257) (lf 12482723845) (lf 7674674288259443916838) (lf 5972959257)) (node (lf 68723570810925) (lf 95665565319214) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612375) (lf 1022425977131155478) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326223) (lf 5903633721598635327502) (lf 3326223) (lf 3326223))) (node (node (lf 87046200935750735069642768) (lf 126451891093509) (lf 122059749982270) (lf 87046200935750735069642768)) (node (lf 8486466154191170060422) (lf 14630469686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563297027211302) (lf 882795693562429476) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 1044916484389945364) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286727) (lf 3178833) (lf 7674638249566820237332) (lf 286727)) (node (lf 88253503491431971867082756) (lf 3624239132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012101) (lf 12482887738) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542600) (lf 1022435873809694758) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1646761) (lf 3359103) (lf 990900779739562006) (lf 1646761)) (node (lf 59926403915789) (lf 138546787581980) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912656949392) (lf 126458870415456) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007267) (lf 1044942872669610052) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 8926117932) (lf 828750296527601696) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 102259816349740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1022418280012775438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980484317) (lf 7969714092754625363980) (lf 16980484317) (lf 16980484317))) (node (node (lf 18143888236557) (lf 125353251864654) (lf 7674692308155511570480) (lf 18143888236557)) (node (lf 12685090993) (lf 12080037940) (lf 12685090993) (lf 12685090993)) (node (lf 123710025179297) (lf 124807723647002) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211553) (lf 7305649321597894688782) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3391835) (lf 120956211675156) (lf 1335435)) (node (lf 127005338443943) (lf 98964099989532) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504331) (lf 9372080998813587701818) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 1022435874480783408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 9060139036) (lf 846766893925957658) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 8486313008707584557086) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 138000521257008) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 14899970147) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147957909) (lf 837768495663366196) (lf 122060555943968) (lf 12147957909)) (node (lf 66524279136281) (lf 1135030259721961516) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564384969) (lf 1022407285298987028) (lf 14564384969) (lf 14564384969)) (node (lf 2072801) (lf 990888684440387596) (lf 2072801) (lf 2072801))) (node (node (lf 34636831121435) (lf 14362402902) (lf 999902483717783608) (lf 34636831121435)) (node (lf 14161584323) (lf 9371954894725486215220) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 828750299010629664) (lf 843875) (lf 843875)) (node (lf 3178801) (lf 936826793187852302) (lf 3178801) (lf 3178801)))) (node (node (node (lf 122887) (lf 3178857) (lf 936831191234068502) (lf 122887)) (node (lf 7046832169) (lf 112155421147164) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 14362001486) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 1044959920468590648) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723237347941498886) (lf 229383) (lf 103358254252058) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 10603839518) (lf 3959857203) (lf 3959857203)) (node (lf 14832672917) (lf 1022408384273760268) (lf 14832672917) (lf 14832672917)) (node (lf 8523800663) (lf 6493920523659648335884) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 8926462006) (lf 999902482375606308) (lf 963853893275631750)) (node (lf 137451571470514) (lf 1026916379263418414) (lf 137451571470514) (lf 137451571470514)) (node (lf 123709890977997) (lf 1022405086409916438) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326217) (lf 990906276626694156) (lf 3326217) (lf 3326217))) (node (node (lf 87971601760398) (lf 1135030260326170720) (lf 7969930291925018607676) (lf 87971601760398)) (node (lf 8412634141899923931268) (lf 102262634922038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644037) (lf 124809469231136) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326265) (lf 7305586274501646270484) (lf 3326265) (lf 3326265)))) (node (node (node (lf 598041) (lf 3539315) (lf 990883187553255446) (lf 598041)) (node (lf 3959791659) (lf 1008926169741606940) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551566) (lf 8486529212276024311894) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718439) (lf 1044959920737026108) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 918821194328277022) (lf 14899970074) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 138549069316126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110882003) (lf 120955675107340) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024123) (lf 747674506507796492) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 102263507845178) (lf 7674692302657953431590) (lf 12416393367)) (node (lf 12685107381) (lf 981880384332185646) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621479638) (lf 120956346195990) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277077) (lf 7305586271203111387150) (lf 3277077) (lf 3277077))) (node (node (lf 10805829785) (lf 1106040) (lf 14899970110) (lf 10805829785)) (node (lf 4899528773) (lf 1035953265466703926) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288167) (lf 936838889090973732) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293509) (lf 6936696429023057936404) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548875) (lf 3162451) (lf 7674674278363839266836) (lf 548875)) (node (lf 125906229436579) (lf 119852807585820) (lf 125906229436579) (lf 125906229436579)) (node (lf 8560262142083443769540) (lf 9371909862027747311674) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541313192) (lf 828759095103651888) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1812045835) (lf 3473791) (lf 122060555862038) (lf 1812045835)) (node (lf 1433647) (lf 837756396002181150) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1035953266674679908) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 120959567421510) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 360453) (lf 7674692299359418548256) (lf 12013707411)) (node (lf 34638441930775) (lf 1144016568389681196) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 124804099719182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 6789140486433576091660) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537051025421) (lf 8926462030) (lf 8560136023695180660784) (lf 33537051025421)) (node (lf 1548465) (lf 102266661453876) (lf 1548465) (lf 1548465)) (node (lf 123709890961617) (lf 124809065988122) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178789) (lf 999890386271125518) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3539291) (lf 990906277163565076) (lf 1597603)) (node (lf 1035920284480454790) (lf 117653515976732) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386436) (lf 1144026463994495052) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941707) (lf 124809469362224) (lf 1941707) (lf 1941707))) (node (node (lf 112709673787531) (lf 8926117916) (lf 120957419438106) (lf 112709673787531)) (node (lf 1071953480082866318) (lf 963857187447685150) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14564352197) (lf 639588119544446988) (lf 14564352197) (lf 14564352197)) (node (lf 16980549861) (lf 127558247841891) (lf 16980549861) (lf 16980549861))) (node (node (lf 47832447049751) (lf 981883683739484212) (lf 7674638258362913259556) (lf 47832447049751)) (node (lf 11511308765289750265880) (lf 16912449580) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 124804502372372) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 7231952416195958210572) (lf 3227907) (lf 3227907))) (node (node (lf 17044242358287) (lf 1008926172224684122) (lf 122058139222072) (lf 17044242358287)) (node (lf 1613893) (lf 126455917625396) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 87967574507552) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 7969885230639977381902) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1171591) (lf 3309929) (lf 6125039690877872898070) (lf 1171591)) (node (lf 12416524455) (lf 1144026463994478620) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629957) (lf 1144034160575987790) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389500973) (lf 1022424880169648188) (lf 8389500973) (lf 8389500973))) (node (node (lf 6420178585566483398790) (lf 9060679708) (lf 122058407641114) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 117658348077086) (lf 12148170899) (lf 12148170899)) (node (lf 990910679371776148) (lf 1022418279878557708) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 918836587491065914) (lf 122056797044772) (lf 1677910037)) (node (lf 1548349) (lf 837765193437495342) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 792716004433461270) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 5903624714399380570126) (lf 3260685) (lf 3260685))) (node (node (lf 999887088878010510) (lf 15301927012) (lf 990910677894496316) (lf 999887088878010510)) (node (lf 98530627489893313900199942) (lf 1008918473160097846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 1022408385884373028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 792714901499101204) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253511) (lf 3424633) (lf 6936804516513626652694) (lf 1253511)) (node (lf 11745452195) (lf 119854821228572) (lf 11745452195) (lf 11745452195)) (node (lf 53331750412361) (lf 138552827412566) (lf 53331750412361) (lf 53331750412361)) (node (lf 958563) (lf 124809065988158) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 963857190736281630) (lf 6494001599448057430048) (lf 9731956877)) (node (lf 103915996995749) (lf 837765192095219756) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 1044959917515800588) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072827) (lf 76969974906892) (lf 2072827) (lf 2072827))) (node (node (lf 14563877013) (lf 112159112151116) (lf 120957419634726) (lf 14563877013)) (node (lf 138551150198964) (lf 125356003328046) (lf 138551150198964) (lf 138551150198964)) (node (lf 1144037465621446814) (lf 87967574261786) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211543) (lf 747675606019424270) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 16912539772) (lf 990910678565584966) (lf 2617548835)) (node (lf 5436416069) (lf 126451891093558) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 124809335046180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 990879888884105236) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 846758097967349780) (lf 1138821)) (node (lf 1026919682161262724) (lf 8053424156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107537483) (lf 9371954898024021098554) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 1130506872374657072) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 86863432089607) (lf 828750296124751898) (lf 11476770955)) (node (lf 34637770743823) (lf 1144001175226777630) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107586627) (lf 138553901154406) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 1022435876628267088) (lf 2056371) (lf 2056371))) (node (node (lf 945853788350218387) (lf 95666571755566) (lf 972865486348337184) (lf 945853788350218387)) (node (lf 34638307581975) (lf 639020) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 1022431474152505358) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884832141374) (lf 990882087370522636) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 33537050976269) (lf 139647037456462) (lf 990899681972748336) (lf 33537050976269)) (node (lf 1515681) (lf 981883680853704756) (lf 1515681) (lf 1515681)) (node (lf 123709890896033) (lf 15235530778) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309861) (lf 990888684574605326) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3473761) (lf 1044956069761974292) (lf 172037)) (node (lf 2751782949) (lf 138546787041308) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531337228) (lf 9371927886321861476428) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958059) (lf 124806918291512) (lf 1958059) (lf 1958059))) (node (node (lf 112159850864772) (lf 119855693643804) (lf 936845484885409818) (lf 112159850864772)) (node (lf 11215841098488869093392) (lf 837756397344473118) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14161584277) (lf 1022399588180606988) (lf 14161584277) (lf 14161584277)) (node (lf 16443547829) (lf 6124958620587021942796) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517546408279848181766) (lf 1135006071204577332) (lf 6936804524210208047140) (lf 84023517546408279848181766)) (node (lf 1531963) (lf 810743594062610478) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 1022431474555158548) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3416479) (lf 7674692288364302270476) (lf 3416479) (lf 3416479))) (node (node (lf 10551681742394114621454) (lf 14630469639) (lf 990910677626060856) (lf 10551681742394114621454)) (node (lf 11953940559313576148996) (lf 139650057355316) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930430971973) (lf 891800693793931296) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408183) (lf 999913476015652878) (lf 3408183) (lf 3408183)))) (node (node (node (lf 57349) (lf 3457387) (lf 7305631311597431685142) (lf 57349)) (node (lf 15637749925) (lf 639004) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 15435874382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 1022431477239513148) (lf 16980484301) (lf 16980484301))) (node (node (lf 783713206178758790) (lf 138547525812252) (lf 14764458010) (lf 783713206178758790)) (node (lf 1482805) (lf 981871588239163422) (lf 1482805) (lf 1482805)) (node (lf 1098999269854576788) (lf 124803965501452) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 66528306077753) (lf 999880490532110348) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214797333) (lf 963872583899070522) (lf 990888686185218086) (lf 2214797333)) (node (lf 33539064438813) (lf 9297996778346138517550) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862875) (lf 1022420479572934678) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 666610814337318926) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793625) (lf 1135032459349426276) (lf 122058944577598) (lf 53328528793625)) (node (lf 127008023060679) (lf 639030) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1022418281489170468) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 936830091722440724) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1253509) (lf 3219847) (lf 7674692293861860409366) (lf 1253509)) (node (lf 12550758539) (lf 15033171996) (lf 12550758539) (lf 12550758539)) (node (lf 101553310987325458780586000) (lf 123159932829786) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 1022425980218163268) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 86870479274014) (lf 6936768493214165762080) (lf 10805715085)) (node (lf 101716973625493) (lf 12080021548) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 124804099424270) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 122055186137100) (lf 2072701) (lf 2072701))) (node (node (lf 17044376608787) (lf 13691297868) (lf 122060555993126) (lf 17044376608787)) (node (lf 34638576082975) (lf 138550143057966) (lf 34638576082975) (lf 34638576082975)) (node (lf 193520556769312) (lf 96763667415066) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326231) (lf 78069486534670) (lf 3326231) (lf 3326231))) (node (node (lf 11476983971) (lf 138547391594616) (lf 999917878491414608) (lf 11476983971)) (node (lf 7047094345) (lf 138546787582006) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1022413883576811558) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375437) (lf 6936714443421567451156) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3408207) (lf 747678906165018644) (lf 548869)) (node (lf 29140078370853) (lf 10603446300) (lf 127558248792168) (lf 29140078370853)) (node (lf 15638012103) (lf 112162668904506) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 882796793074057254) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646737) (lf 3473789) (lf 972859988790198294) (lf 1646737)) (node (lf 26941055082509) (lf 983068) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 138553095848026) (lf 123709085556881) (lf 123709085556881)) (node (lf 111830139851395718072385586) (lf 124809335308356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 98964972404780) (lf 990888685782564896) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 8053506092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 1022408384407977998) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347516) (lf 6936696424625011425292) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 85232590831888008332066826) (lf 117656804573262) (lf 846773491130138672) (lf 85232590831888008332066826)) (node (lf 69823216672799) (lf 918833285130797108) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025212065) (lf 124807186710554) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408159) (lf 7674566188674247294990) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335431) (lf 3293529) (lf 999902481301864468) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1026919677798285340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 138550948364346) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 936845486160740400) (lf 811083) (lf 811083))) (node (node (lf 1155085) (lf 98964972404764) (lf 120957016735770) (lf 1155085)) (node (lf 97318524477583) (lf 810734797969588254) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728707) (lf 137998105337868) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 124809335472216) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 1135002772669693998) (lf 7969930276531855818784) (lf 10182836929063844724740)) (node (lf 31339772813353) (lf 14630469676) (lf 31339772813353) (lf 31339772813353)) (node (lf 103972048137830297584074776) (lf 1022399588717477908) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1148555360443678942) (lf 6936768482219049484300) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1302559) (lf 1026938371845161046) (lf 846777889176649784) (lf 1302559)) (node (lf 5033746499) (lf 9298140896832749518900) (lf 5033746499) (lf 5033746499)) (node (lf 15101206689) (lf 1022408385615937568) (lf 15101206689) (lf 15101206689)) (node (lf 3309863) (lf 7674692289463813898254) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3359079) (lf 846759197344481302) (lf 1351813)) (node (lf 3825541157) (lf 12482723868) (lf 3825541157) (lf 3825541157)) (node (lf 121509793849485) (lf 13691191372) (lf 121509793849485) (lf 121509793849485)) (node (lf 1663147) (lf 1022435875017654328) (lf 1663147) (lf 1663147))) (node (node (lf 43433863667727) (lf 125353386082332) (lf 936849882931986458) (lf 43433863667727)) (node (lf 97318457376912) (lf 9371783745845017919518) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564237461) (lf 738667311346778124) (lf 14564237461) (lf 14564237461)) (node (lf 8121147479) (lf 5903624713299868942348) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171532435) (lf 123154228576310) (lf 846766894060372004) (lf 118208171532435)) (node (lf 94905178115550791936065562) (lf 95662746550318) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020867820241098) (lf 82470016073750) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227913) (lf 120955674804236) (lf 3227913) (lf 3227913))) (node (node (lf 122606352326807) (lf 1026943869269082208) (lf 1044938474622795836) (lf 122606352326807)) (node (lf 13758963909) (lf 981886979388424246) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076771388835266596) (lf 120957017284640) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227961) (lf 675621309711040532) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335889) (lf 3391859) (lf 6936723451720333836310) (lf 335889)) (node (lf 1400875) (lf 14362001436) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 119861129461846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 122058407960636) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 86870478733342) (lf 120960238354458) (lf 5435957263)) (node (lf 33538661720085) (lf 126454441230366) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788950) (lf 1022431474018287628) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643491687329514818043960) (lf 675616914080448524) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5973155865) (lf 12483338298) (lf 990893084231794726) (lf 5973155865)) (node (lf 68723570810909) (lf 1144009971320078382) (lf 68723570810909) (lf 68723570810909)) (node (lf 122610245099679) (lf 1022431474689376278) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178773) (lf 6493929531958414721038) (lf 3178773) (lf 3178773))) (node (node (lf 10625756950164884652056) (lf 126451891093511) (lf 1044949469739221054) (lf 10625756950164884652056)) (node (lf 1035945575462789254) (lf 119854821228598) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 135805726957799) (lf 1022424878559035428) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195205) (lf 6125039689778361270292) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3211601) (lf 990888684977258516) (lf 548871)) (node (lf 88255274378863047984037892) (lf 102258474057756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335817) (lf 1144016568389845050) (lf 14564335817) (lf 14564335817)) (node (lf 128108541542568) (lf 120957419937830) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7379454317793767374980) (lf 3383707) (lf 990906277297782806) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 139646433427484) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123159329734800) (lf 15033368672) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007251) (lf 1044959921273897028) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 119855693643820) (lf 7969822190140798730272) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 981886979388424236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 846754801915494414) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980484285) (lf 990879888347234316) (lf 16980484285) (lf 16980484285))) (node (node (lf 33537319477275) (lf 638981) (lf 7969840213335401267248) (lf 33537319477275)) (node (lf 12685090977) (lf 98964100005940) (lf 12685090977) (lf 12685090977)) (node (lf 15101321425) (lf 124807857881114) (lf 15101321425) (lf 15101321425)) (node (lf 3244321) (lf 7674584203072756809742) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3440987) (lf 122055723302932) (lf 1597579)) (node (lf 127005338427555) (lf 1144013269854748700) (lf 127005338427555) (lf 127005338427555)) (node (lf 981896882577490058) (lf 981896874993238092) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958125) (lf 120958091026480) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 102263507337244) (lf 120957285203994) (lf 81000833945388945089052676)) (node (lf 792729753094504590) (lf 98966650126366) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14430134419) (lf 138001326563388) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 15235530972) (lf 8389566565) (lf 8389566565))) (node (node (lf 810731505810817156) (lf 918833289090400308) (lf 1044956070567280672) (lf 810731505810817156)) (node (lf 66524279119913) (lf 15301640236) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564384921) (lf 1022418280415428628) (lf 14564384921) (lf 14564384921)) (node (lf 17047716064) (lf 999895883695128588) (lf 17047716064) (lf 17047716064))) (node (node (lf 18144022421519) (lf 117656670634070) (lf 8560136028093227171896) (lf 18144022421519)) (node (lf 13624729795) (lf 8486529193584326639668) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 1022418281220735008) (lf 811075) (lf 811075)) (node (lf 3211569) (lf 120955809021966) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3211625) (lf 972859988789903382) (lf 188423)) (node (lf 7046897705) (lf 981896874993221660) (lf 7046897705) (lf 7046897705)) (node (lf 130306960662733) (lf 1026940568519524430) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 103360737296444) (lf 7315693645) (lf 7315693645))) (node (node (lf 87420906365067) (lf 1105948) (lf 936852081955274778) (lf 87420906365067)) (node (lf 3959873587) (lf 86869472296990) (lf 3959873587) (lf 3959873587)) (node (lf 16443482261) (lf 792710506875322380) (lf 16443482261) (lf 16443482261)) (node (lf 8523800631) (lf 6789068428839538032652) (lf 8523800631) (lf 8523800631))) (node (node (lf 963857191877664902) (lf 138546787041285) (lf 8560136017098110894116) (lf 963857191877664902)) (node (lf 137451571470506) (lf 11677384750) (lf 137451571470506) (lf 137451571470506)) (node (lf 14832853197) (lf 738672808904917014) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 999913475881435148) (lf 3178765) (lf 3178765))) (node (node (lf 999887088878010510) (lf 1144037459715145824) (lf 990906279847919676) (lf 999887088878010510)) (node (lf 1630279) (lf 1135009369000722486) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 1044923081460310048) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359035) (lf 7674521155976508391444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598057) (lf 3252619) (lf 6936768487716607623190) (lf 598057)) (node (lf 3959808043) (lf 1026940568519524380) (lf 3959808043) (lf 3959808043)) (node (lf 12322920480632667160590) (lf 125358687682646) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040911023) (lf 124807723647038) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 918821194462494750) (lf 127558113624090) (lf 3288604689)) (node (lf 93091568007182266614972436) (lf 139648580960286) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441748119) (lf 124809334849548) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040507) (lf 792710503452590092) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 102263642062906) (lf 999902482509824038) (lf 14563877015)) (node (lf 16980091067) (lf 9371927869829187059758) (lf 16980091067) (lf 16980091067)) (node (lf 1008928926708973726) (lf 124809334931478) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293461) (lf 990874390923231246) (lf 3293461) (lf 3293461))) (node (node (lf 10805829777) (lf 16912449541) (lf 127558247841854) (lf 10805829777)) (node (lf 5436416071) (lf 15301640246) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 1022431475628900388) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 720657308400746516) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3408215) (lf 7969822183543728963604) (lf 286739)) (node (lf 810740302977712260) (lf 123151745122332) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 128108407095464) (lf 1022418282294476848) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 2885787659) (lf 3506559) (lf 738678302235164698) (lf 2885787659)) (node (lf 34637904994343) (lf 963857187447603230) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 138553766936676) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 124809335324742) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 1089580) (lf 7969840204539308245024) (lf 14161191059)) (node (lf 31339772698647) (lf 13690830892) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 882783598934523918) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 6936714439023520940044) (lf 2089087) (lf 2089087))) (node (node (lf 18143888187405) (lf 9060679758) (lf 936845484885524528) (lf 18143888187405)) (node (lf 1548449) (lf 9371783757939645825076) (lf 1548449) (lf 1548449)) (node (lf 15101305049) (lf 14764761114) (lf 15101305049) (lf 15101305049)) (node (lf 3195173) (lf 6936768483318561112078) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 999913476418306068) (lf 7158066364012550996100)) (node (lf 1035923583082487942) (lf 119852807667740) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12248998395249496195084) (lf 117661435084876) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941675) (lf 1044959919931719728) (lf 1941675) (lf 1941675))) (node (node (lf 79174300680324) (lf 9060335644) (lf 122056931065882) (lf 79174300680324)) (node (lf 1071953480082833550) (lf 1008893184392478750) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14564352149) (lf 1022395190134030348) (lf 14564352149) (lf 14564352149)) (node (lf 2072821) (lf 127558584352872) (lf 2072821) (lf 2072821))) (node (node (lf 84022336846697872777953286) (lf 12080685108) (lf 990888686051000356) (lf 84022336846697872777953286)) (node (lf 11511308765289616048152) (lf 17046683692) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558312547387064394) (lf 882786897469407252) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260675) (lf 7674674273965792755724) (lf 3260675) (lf 3260675))) (node (node (lf 34636696870935) (lf 1026940570734198874) (lf 990900782021263416) (lf 34636696870935)) (node (lf 55530505150531) (lf 9371981916323250487348) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859779) (lf 124805307678752) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 999907978457432078) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3342697) (lf 6493974572352735019030) (lf 1237127)) (node (lf 15637749927) (lf 119852807864348) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 15033172046) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 891816086956720188) (lf 7315497005) (lf 7315497005))) (node (node (lf 711647915559436422) (lf 138546786828293) (lf 1044938474622779418) (lf 711647915559436422)) (node (lf 12550824099) (lf 963857189729648670) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854691476) (lf 846753702403866636) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114783975) (lf 7674512144379207122956) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 102263507501114) (lf 1044925280483262500) (lf 2214797335)) (node (lf 33539064504365) (lf 8264979110216524578862) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353229) (lf 1022413882503069718) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 6051198666989325418510) (lf 3293453) (lf 3293453))) (node (node (lf 122056462221454) (lf 125352379449349) (lf 122060556173372) (lf 122056462221454)) (node (lf 98531217785703672605851654) (lf 13690830902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 792723701014855716) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506491) (lf 828743699054936084) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384583) (lf 3449251) (lf 7674674279463350894614) (lf 1384583)) (node (lf 12550791339) (lf 1135026961187029020) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412305) (lf 139652339056726) (lf 53331750412305) (lf 53331750412305)) (node (lf 958547) (lf 15235514430) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 1008893186875850782) (lf 747685503234785312) (lf 10805715087)) (node (lf 103915996995733) (lf 11677319212) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 1022398488803180558) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089211) (lf 936825693675929612) (lf 2089211) (lf 2089211))) (node (node (lf 12416458905) (lf 112159246368844) (lf 122056931262502) (lf 12416458905)) (node (lf 34638576148527) (lf 9371972905825460846638) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 124805307432986) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 792711602964217870) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 17046741118) (lf 999917877820325958) (lf 11208532131)) (node (lf 5973286981) (lf 983094) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 124809469263908) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 999887088138846228) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 7231970434992514236436) (lf 1204357)) (node (lf 1026919682362613892) (lf 138546786959388) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5302214723) (lf 125356808634426) (lf 5302214723) (lf 5302214723)) (node (lf 909411) (lf 96763667529776) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 86870478536732) (lf 846764694902669338) (lf 13624254603)) (node (lf 34637770711055) (lf 6641611579735509680158) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586579) (lf 139653412798566) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 124809335406672) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 837765197128482862) (lf 120957016981536) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 138546787237932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769417) (lf 972855591482097678) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884832075838) (lf 999889286625263628) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10478020867438799962132) (lf 981902375437156438) (lf 990906279042613296) (lf 10478020867438799962132)) (node (lf 1450145) (lf 12080234548) (lf 1450145) (lf 1450145)) (node (lf 15101304993) (lf 127558583386138) (lf 15101304993) (lf 15101304993)) (node (lf 3162407) (lf 999895883829346318) (lf 3162407) (lf 3162407)))) (node (node (node (lf 303109) (lf 3490145) (lf 720658405899059222) (lf 303109)) (node (lf 3288670247) (lf 139646432886812) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 123158993305676) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859787) (lf 882806688678707256) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 123151744991239) (lf 120958090608666) (lf 1171471)) (node (lf 1369121227842846736) (lf 7896044219945569435678) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14832836805) (lf 76972457934860) (lf 14832836805) (lf 14832836805)) (node (lf 2007221) (lf 6493893502061884063756) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279781031942) (lf 102258474139653) (lf 828752495550857252) (lf 84023517546408279781031942)) (node (lf 34638710399003) (lf 98967723868206) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350227) (lf 1022435872601735188) (lf 122610379350227) (lf 122610379350227)) (node (lf 3514795) (lf 7969840193544191967244) (lf 3514795) (lf 3514795))) (node (node (lf 10551816850933027127310) (lf 14630838362) (lf 122060556140600) (lf 10551816850933027127310)) (node (lf 11953940561512800755716) (lf 1144013269855305780) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731139018789) (lf 1022425977802244128) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 990910674807488526) (lf 3424567) (lf 3424567)))) (node (node (node (lf 139271) (lf 3539307) (lf 7674566193072293806102) (lf 139271)) (node (lf 12416589993) (lf 8053702684) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 983118) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 972880880249536572) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 139647037456412) (lf 14898675738) (lf 1187857)) (node (lf 33538930286643) (lf 123155906297886) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 882782499422896140) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 8559955859918876213260) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410069) (lf 981886982274367546) (lf 999895885439959078) (lf 3825410069)) (node (lf 68723570860077) (lf 9371783754641110941742) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195679) (lf 124804636590102) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 990873291411587086) (lf 3244303) (lf 3244303))) (node (node (lf 53328528793617) (lf 15435874309) (lf 120959567183934) (lf 53328528793617)) (node (lf 127008023044291) (lf 8053702710) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 846766896543399972) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 972858889278275604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384581) (lf 3375485) (lf 7969840199041750106134) (lf 1384581)) (node (lf 837765199679471754) (lf 123153356161052) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396576851988690042896) (lf 9298167939321234718810) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 1022431477776384068) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 1134993976576671774) (lf 792721499508572192) (lf 11879456909)) (node (lf 134702591025317) (lf 1144013269854748716) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631447) (lf 720654012348891150) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711436586065756268) (lf 1044912086343434252) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 32437673631771) (lf 112159112495180) (lf 6936804530807277813808) (lf 32437673631771)) (node (lf 69823216705583) (lf 139649654702126) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556703776) (lf 124806381305882) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162395) (lf 120955808727054) (lf 3162395) (lf 3162395))) (node (node (lf 12013854883) (lf 138547525812344) (lf 122060556337232) (lf 12013854883)) (node (lf 7047159881) (lf 139646433427510) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498665) (lf 1022418281623388198) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391821) (lf 738671706910261268) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 6789194534027151147028) (lf 90119)) (node (lf 55528894308389) (lf 1144001175226662940) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399365) (lf 963872580610670650) (lf 14027399365) (lf 14027399365)) (node (lf 13282196222757233557544) (lf 1022424878693253158) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1384601) (lf 3506557) (lf 120956345892886) (lf 1384601)) (node (lf 33538393350157) (lf 16912449564) (lf 33538393350157) (lf 33538393350157)) (node (lf 123159329734856) (lf 139652607492186) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023669) (lf 122058944831556) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 8925921324) (lf 999895885037305888) (lf 1204243)) (node (lf 9002857885867424759956) (lf 138546787041324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 792711606386950158) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549853) (lf 720652910354235404) (lf 16980549853) (lf 16980549853))) (node (node (lf 85232590957988797898440714) (lf 119855693643854) (lf 7231970450385677025328) (lf 85232590957988797898440714)) (node (lf 69823216607263) (lf 98961281433652) (lf 69823216607263) (lf 69823216607263)) (node (lf 123710025179345) (lf 6644285466) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522847) (lf 990879888481452046) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3342681) (lf 8560136008302017871892) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1035926877187244060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 139650460008506) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1022431476434206768) (lf 811051) (lf 811051))) (node (node (lf 42333143965709) (lf 98959536390151) (lf 122056528363546) (lf 42333143965709)) (node (lf 131403519221903) (lf 810734799580200990) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728659) (lf 137999447515168) (lf 1728659) (lf 1728659)) (node (lf 8389599349) (lf 124809469689944) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836931263069331460) (lf 1144009971790233646) (lf 990906277968871456) (lf 10182836931263069331460)) (node (lf 66524279136309) (lf 1135026961187029036) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987383320) (lf 124804502077460) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089213) (lf 792710504392294412) (lf 2089213) (lf 2089213))) (node (node (lf 18144022454295) (lf 1035945571099918422) (lf 7674692312553558081592) (lf 18144022454295)) (node (lf 97322144410151951708749891) (lf 9371927873127721943092) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8302034753247350751392) (lf 792721501991600160) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457325) (lf 990895281644470286) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3424615) (lf 82467533045782) (lf 1613957)) (node (lf 7046766629) (lf 1135009369000722460) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301381) (lf 138552156323916) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023323630321834) (lf 120958627897400) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81604190059559036492267526) (lf 126452897726492) (lf 120958627545114) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 112160789856286) (lf 1466419) (lf 1466419)) (node (lf 16443449493) (lf 1022407284762116108) (lf 16443449493) (lf 16443449493)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447))) (node (node (lf 711652314142883974) (lf 1089590) (lf 7674692301558441803812) (lf 711652314142883974)) (node (lf 94905178124557991190806554) (lf 981880382318624814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126021967331868874) (lf 124804636295190) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260681) (lf 122055186432012) (lf 3260681) (lf 3260681))) (node (node (lf 122606352326799) (lf 15033475168) (lf 999906882032795708) (lf 122606352326799)) (node (lf 15369576645) (lf 1008908577555300406) (lf 15369576645) (lf 15369576645)) (node (lf 130307766132933) (lf 124809335013408) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277113) (lf 5903633724897170210836) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598033) (lf 3424627) (lf 7305658333195195957270) (lf 598033)) (node (lf 3154485291) (lf 117655797940252) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 981902374564741206) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 124809469460540) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 837756401035460638) (lf 122059749982234) (lf 2214731789)) (node (lf 64324987297813) (lf 1035914783767707678) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713690646) (lf 972854491970469900) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13872496543862660726840) (lf 990874390789013516) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10268893333) (lf 12482723847) (lf 8560118003799113007142) (lf 10268893333)) (node (lf 68723570745373) (lf 117659421818926) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699612319) (lf 972859989528608790) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195157) (lf 6936651389728249266190) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164884619280) (lf 1135033558995271782) (lf 120960775290942) (lf 10625756950164884619280)) (node (lf 1035945575395639430) (lf 15033172022) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777095) (lf 891802892817186852) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227973) (lf 6493974571253223391252) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 6936804515414115024916) (lf 155659)) (node (lf 88255274414891845003001860) (lf 112155286667292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638077641) (lf 117660227125306) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 124809335062566) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 3408255) (lf 8560226081394077073430) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1144052852273938460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123159329702032) (lf 138553498501216) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007219) (lf 1022431477910601798) (lf 2007219) (lf 2007219))) (node (node (lf 3422740499) (lf 123154228576300) (lf 990893083829141536) (lf 3422740499)) (node (lf 31339772796951) (lf 12482723884) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076770979996205891734) (lf 1022420479036063758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980353213) (lf 999887087601975308) (lf 16980353213) (lf 16980353213))) (node (node (lf 15944730714125) (lf 1089614) (lf 990895283926171696) (lf 15944730714125)) (node (lf 1548473) (lf 1144013269854765108) (lf 1548473) (lf 1548473)) (node (lf 123710025113761) (lf 124808529051674) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 6936723447322287325198) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3473755) (lf 990900779605344276) (lf 1335443)) (node (lf 783718705347707014) (lf 102258474139676) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679437) (lf 13690847308) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 124809335144496) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 102263641554972) (lf 122056796831770) (lf 81000834017446539126980612)) (node (lf 1071953480082866342) (lf 9297969747952281223198) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698569923) (lf 16845135934) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 127558113624163) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 98964972617780) (lf 6789194542823244169252) (lf 1237015)) (node (lf 66524279119897) (lf 15435874348) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101272217) (lf 846758100450377748) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 6936804511016068513804) (lf 3162371) (lf 3162371))) (node (node (lf 34636831121431) (lf 117656804851798) (lf 936849882932035640) (lf 34636831121431)) (node (lf 14161600707) (lf 125356405981236) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 846764697520144416) (lf 811043) (lf 811043)) (node (lf 3244337) (lf 122055320649742) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3228009) (lf 120956345597974) (lf 319495)) (node (lf 11342766245) (lf 13690830876) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 1035947767908483150) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 124807186726972) (lf 7315693613) (lf 7315693613))) (node (node (lf 96216999387275) (lf 8926461980) (lf 972880879511109658) (lf 96216999387275)) (node (lf 12550840499) (lf 8043744273325080887326) (lf 12550840499) (lf 12550840499)) (node (lf 16443285653) (lf 1022413881831981068) (lf 16443285653) (lf 16443285653)) (node (lf 7986798679) (lf 6936642381429482881036) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191810515078) (lf 138547391594550) (lf 936838887815757860) (lf 963857191810515078)) (node (lf 1126003273486450858) (lf 95665565122606) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353243) (lf 1022407285433204758) (lf 16980353243) (lf 16980353243)) (node (lf 3195149) (lf 990910674673270796) (lf 3195149) (lf 3195149))) (node (node (lf 122056529404054) (lf 1035953267681312868) (lf 999913479102660668) (lf 122056529404054)) (node (lf 47834058006599) (lf 112155421147190) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474179749) (lf 1044959918857977888) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 720657306387431444) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 792716001950433302) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 1035947767908483100) (lf 3959775267) (lf 3959775267)) (node (lf 1712209) (lf 126458199326806) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 108858295500862) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436088337) (lf 86870344712222) (lf 6789140497428692369440) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 1144001175227400222) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 138003474382860) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007707) (lf 828739301008424972) (lf 1007707) (lf 1007707))) (node (node (lf 10805780629) (lf 1135009369739460666) (lf 8560136018197622521894) (lf 10805780629)) (node (lf 139100906021045) (lf 123156980039726) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194654) (lf 124809469149206) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326229) (lf 999881590177972238) (lf 3326229) (lf 3326229))) (node (node (lf 15100813471) (lf 16912523388) (lf 8560181070686570725444) (lf 15100813471)) (node (lf 5973286983) (lf 1144039658134208566) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 972867686110003236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 7674566191972782178324) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 990893083023835156) (lf 548899)) (node (lf 1026913085091496068) (lf 126450682658844) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 119859250413626) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 846773493613166640) (lf 909421) (lf 909421))) (node (node (lf 1812062219) (lf 3539327) (lf 747685501624123418) (lf 1812062219)) (node (lf 26941189316623) (lf 10603560990) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151171) (lf 139653278580836) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 124809469542470) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 8926461996) (lf 990895282852429856) (lf 12013723795)) (node (lf 34638307680279) (lf 1135019264605519916) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348809) (lf 1022424877082640398) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884832141422) (lf 7231862344203410636812) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537319477269) (lf 138547391594574) (lf 120958090723376) (lf 33537319477269)) (node (lf 12416589985) (lf 112162266251316) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 15235514394) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227941) (lf 792711603903922190) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3375457) (lf 990910675210141716) (lf 1089541)) (node (lf 1035923583015338118) (lf 442396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386380) (lf 119860458373196) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958115) (lf 846777891659677752) (lf 1958115) (lf 1958115))) (node (node (lf 918813498284261508) (lf 117656670355484) (lf 846773490995822618) (lf 918813498284261508)) (node (lf 1071952929991475342) (lf 10603642910) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832787653) (lf 1022398488668962828) (lf 14832787653) (lf 14832787653)) (node (lf 16980549813) (lf 5534662810227242549260) (lf 16980549813) (lf 16980549813))) (node (node (lf 84023517438318590189256710) (lf 98965107179572) (lf 999895885305741348) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 138546787581996) (lf 12416622761) (lf 12416622761)) (node (lf 1558312547387064346) (lf 1022424877485293588) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3293443) (lf 990893082486964236) (lf 3293443) (lf 3293443))) (node (node (lf 34636696870927) (lf 14630469637) (lf 990906279579484216) (lf 34636696870927)) (node (lf 55530505183301) (lf 12080578612) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 882793494539173920) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 8560181040999756775438) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3359083) (lf 6789122477532624715798) (lf 1368199)) (node (lf 11879653541) (lf 125351037091868) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 1135030259721961550) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 1022425979681292348) (lf 16980484325) (lf 16980484325))) (node (node (lf 783705509597364358) (lf 138547391594524) (lf 114354578505754) (lf 783705509597364358)) (node (lf 12550824083) (lf 8265123216608507674654) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070428668052) (lf 1022420478901846028) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114783959) (lf 7969660049559096819724) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 102263641718842) (lf 6789194543922755797030) (lf 3825410071)) (node (lf 33539064504349) (lf 102266258800686) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520908) (lf 828744801452490774) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326221) (lf 6124985643284297842702) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 125353252028516) (lf 1044956072446328892) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 112158239719478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 1022413883442593828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 846758097832853524) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646727) (lf 3506553) (lf 990893083158052886) (lf 1646727)) (node (lf 11745452171) (lf 1026943867054456860) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395977) (lf 8412724223781565628506) (lf 53331750395977) (lf 53331750395977)) (node (lf 958515) (lf 127558583386174) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 10604290078) (lf 990883188224344096) (lf 11879456911)) (node (lf 99517816152213) (lf 1144009971319816236) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1022399588314824718) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056411) (lf 972854491231764492) (lf 2056411) (lf 2056411))) (node (node (lf 14563942553) (lf 1008918475643289676) (lf 990906278371524646) (lf 14563942553)) (node (lf 34638576148511) (lf 126455514972206) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287299617) (lf 90166597550106) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 828740400520052750) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 17046683655) (lf 122060556255302) (lf 11476967587)) (node (lf 7047028805) (lf 16912449590) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 1044959919126413348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293511) (lf 8560009907512451268628) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 7674692292762348781588) (lf 1335429)) (node (lf 1368103) (lf 139646432804892) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 9371972912422530613306) (lf 6107553867) (lf 6107553867)) (node (lf 1007727) (lf 882802290632196144) (lf 1007727) (lf 1007727))) (node (node (lf 11476787339) (lf 8925839388) (lf 87965091233818) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 8264925058224903012382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12470404365078690807826) (lf 16912449656) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1859763) (lf 124809469624400) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465171) (lf 1035923580733145134) (lf 122056528609312) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 1026938369496236076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769369) (lf 1022435872199081998) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902529086) (lf 747674508118507532) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478020867438799962124) (lf 981902375571374166) (lf 990910677089189936) (lf 10478020867438799962124)) (node (lf 103366442483872) (lf 117659824472116) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101272273) (lf 738678306463055904) (lf 15101272273) (lf 15101272273)) (node (lf 3211559) (lf 6936804512115580141582) (lf 3211559) (lf 3211559)))) (node (node (node (lf 565253) (lf 3514795) (lf 747680004065935382) (lf 565253)) (node (lf 3825541159) (lf 102259816349724) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082829) (lf 9371954907919625748556) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 1022424879901212728) (lf 1859755) (lf 1859755))) (node (node (lf 25840603766799) (lf 125351036682245) (lf 122057602236442) (lf 25840603766799)) (node (lf 1369121227708629008) (lf 8264979101420431556638) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16443482329) (lf 124803965206540) (lf 16443482329) (lf 16443482329)) (node (lf 2023543) (lf 639588117061419020) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301523) (lf 102263507337270) (lf 7231952429390097743908) (lf 87421443301523)) (node (lf 94905178124558541550665770) (lf 9371756733043346669614) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 120956211978260) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 990895281510252556) (lf 3383707) (lf 3383707))) (node (node (lf 10551816850933027094542) (lf 119855693889626) (lf 882808885621538876) (lf 10551816850933027094542)) (node (lf 13758931139) (lf 9372080995515052818484) (lf 13758931139) (lf 13758931139)) (node (lf 64328208785445) (lf 1022431475360464928) (lf 64328208785445) (lf 64328208785445)) (node (lf 3473719) (lf 999917874062229518) (lf 3473719) (lf 3473719)))) (node (node (node (lf 204807) (lf 3285391) (lf 7969714098252183502870) (lf 204807)) (node (lf 15637815465) (lf 138546787237916) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 16912449614) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 1022435875286089788) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 86870344433694) (lf 120959432949786) (lf 1140973581)) (node (lf 33538930286629) (lf 8486529181489698734110) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 1022424876948422668) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 675616911664529420) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893717) (lf 1008908580038639674) (lf 8560081975002093977638) (lf 5972893717)) (node (lf 68723570860061) (lf 112161863598126) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 882787996981035030) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 999880490666328078) (lf 3260687) (lf 3260687))) (node (node (lf 53328528777241) (lf 15436128358) (lf 122059078811710) (lf 53328528777241)) (node (lf 963880284776317062) (lf 14362001462) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118798918) (lf 1022420480512458788) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 120956211380244) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3391869) (lf 990895282181341206) (lf 1646725)) (node (lf 33538124898341) (lf 1135030259721961500) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396644407632502259728) (lf 125358956118106) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 972885278296047684) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 1144001175831429150) (lf 7305703374689027883040) (lf 14026940557)) (node (lf 103915996881045) (lf 102258474139692) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1022405085873045518) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 6125039685380314759180) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50029859676187) (lf 1135019265344110668) (lf 7231952435987167510576) (lf 50029859676187)) (node (lf 69823216705567) (lf 1135002771931463726) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401054597152) (lf 101161713991706) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490077) (lf 122055320354830) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 86865042718748) (lf 1044956073788506192) (lf 12013887651)) (node (lf 13490512069) (lf 918836583800078394) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 846767996055027750) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440973) (lf 7231862348601457147924) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p34781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd741ac8904a627040c04653118f2a1d0a987d2370f754c36293874780de1d1c411530b80de12043a2886d101d1e5e436879689b705e404644d389a61a3426d530983b215f2983c2d705aa108a982c7d70fbe20ca981c6f106f220f2908d21110514bce36992f2902f21d440b52078946481a980c1050119493e3788181249d4a3e3ef87d690932184424488b8de20de494747198de20b341bb833e8cfb222c3e686ed0e3219f419f52ffa42621f2318c6330c6218b42a386930e494bf637881830a711ff63fe92fb910220e294ac5ab25294be6364865f0e2d4bde07b80d4a5eb18f434e8544a5e704cc19052a98dfa4aa2978c655015248a2977c40b01194bb621284a30a9a1512906c6f924160d3c90682d505ae4ab2975c4950a691df643c877ca5d31e3c973c74700dd482e37c864504f209ec90547c590da1f12972c25b0c254b8e41287c9906a1f2296dc49509c94aae29492daa52317b4308473f8e7e1c5a42dc85b0c5520ae37c86a105aa0b5c955854686a31be42a086a106a11cee39d887e8e7f1bbc445888f0e7e1cec43e882b2522186438152a18dde106c32892a0a5c31be413a834ca5bf1be413a866f0e4a1a541a852dd8792116a96dc4a10a194b6628a84d4a5af223441452a98dde14e429b862125511c76376871ca5ab1be413d834ea5a7021404481f0a5a3199438e434b8df20d2a401d211100520f6366871a8dfb1bac445888f0e7e1cec43e882b0df91cf639e883c8dfb14e429b86190cea1bf2967c22322e94b3635a84d4a583194c9608716a59712942538034a5931be41a845118df24a92285c5110d26142a963c6670dda1b341c18718a58b1bb4364865f0e314b0e12f86108bc716ac2f152c1a52e1c0a95fc255049e174a95ec5b30b6e08c295dc8590e2d215e39f88570c551c1638292b98c5621f4446885690631cf441852b78ca24ad637692b10dfa4ace43e873f1052222c92252b1883e199437686710cea1c5c2468534a55f220441552ad88564aae21480348847109c2118034891b12344154847908e2242954c67b0e2d4a9e2da85b700694a9625485650a8d4a8e36587169003218440052a1911e1cec415888b0e7e21f437e86750a694a7e3768718a53b16c435986570ba54a6e0fe8236a53309d41595297a50e222a423c875108d4a561e885e2a52721244308818a5231bbc29a86750e014a3e166833ea51b09b41668346a5171bac37e47178dda1c5a21bc535086e20a444687faa51320a4943c88d10f91ea643087a8a50b08bc3368232a507015c117866d0f9d1d1e42f8746a5030ea41f0430d808a093c0fa821886070c0c347830ca4ff1d9c43d878aa4fb12a42a0527b81ce078293cc11502261a8a030c06500c2024c0554349859e0d2293bc6950d42142293ac4eb09e21a8a939c04302e20232930c5ed080a49822f7c5b30bde191a938c1f5042d49be35e8306a4d70164935526d9b7a0fb46df526b875a0f7a934c1fb04f9499e0bc841124c9498602b9260a4cb015c129808ca4c7092419852558486004400082830416495415d5261846600cc1f1525f8a0213ec351525d8802123a92dc059080a023292cc5b30dea1b543515257881e184a05ac041016949563d6879590f61e523e7c24f0f9d1fbe1cb838d23091f3e02b81f504651e1643c87ee8907120c04641c1868e07043e788810f09494e39f887d0e09494637587cd0faa1cfc39e887d106214dc29c86750c321c12927c3450d0614ea926c40f0119485e376837f242e490a909c88d0f9910569098c81082a327290bd2390e31105620a8a82a423223441b448d8e76223a243c487010a123220ac6ed082a1cfc4459210882b1bb443e921719361fec37b8b2f082a4934621855109461512926c7fb0caa02a462d922988e2105c21b4415882a10946218c5b0caa02a42388436a41348242a3522788e215f2909cc99193a484c64d86a72451484e54192270302484c6105227993a2a0c9138c21249a0d6c597524d8dda2cbc1358c990d8248f490e8bf0a47b1bb43e787d50e761cf444788310e2e188429c52338caa48ca913cc9d244e1cfc43e9213247a326a2e2c5a90d62193c2e252279116489a925c2cf061517462d885d086970d2c1a6868f0c6a1c4a924c77510da1d72923c6f7084a1512922c6ed0cca107c38b867b0a69490e376837f02fa0d6c1358342a483486c41b523f8b620f242ec523d8dda485e90b8b2ea4771abc32983630dfd48d6376817d246a1cfc43e87010ce219dc38d83412473223c91bc8810f9d48d637687cd11160d0433e871aa46702a4148523185960cfa2e2c2090b8948be2388578a45b102c309522b8dda20a4415873f0e7621f444786fd0c2e1c5a914c6ed244e222c39f887d0dfa194c59752278dda4842912c3270dc5484e1b692132431488e376871b111e1cec415841b0caa488433f8534a4271be434792131886196c2aa8712a4431bb433382670e322166315888f1102216290fc6a70ca21bfa90ec2cd0689486e446888aa4331be41a552178ca61c0c1b38a82a42b1ad438952138de6327420d86ef2422223c39d882b10b214d433f834d04ca09d45bb8b2f0cce1954315521197e21b3438b866518b5483e39e8894a41b1514350834ea4171514904c4af096200d2903c54f0a7d183620b83d108d1182e305808b0c19) (ReplayFast.packedGroup 6 0x98430753858d5217ec3705217a42e2c0a9c1c2b3056a09cc119538189c6205c416537f82e204b29bec275069d4d9632c9364a6f716c41e484d726f349e409653778e861ecc15e5375894615341e484d0a42307640bf9210a6e704e49b8c7710e714dbe35985d0a6db154c1e484a10a521ae426852dd8cb24b72161c2c3058202329b5c54d0a85484629b92110af522364468538a42f0db451b921717914da6328928aa6cf196435c936587921742306c4710c194d8e35393618ca24d3c9afd28925154d7607c80d8a6b7201c4175359820607c29abc4ef0a614d4639e8578a69f1254990c41b0a694bae2a5853e8e0b1bac136835f0e094b0620f8534a52705fc946c41b0a714a1e3a187b3057d494e254853ea49f4d442bd52358a321b7a90ec25f0c25482607b80d89fcb099c41a488d82fe28da43dc3a907c521e62fd86de90eb1cbc39c40b1807202c221bc6ef086d21ce37592c083831bc40e0486d80a64d3a435c5ab252521a620d924e90c71bdc904486186be48d2306c6610c19217e0cb925290bb1bc47f2485b809a4c8242ac6ed250d214e37792ea90a30dd4946483d8dda20f21a1c6f1068517062d485c0824300ec09045df8b56177a106c03d0419083e01e820e841700f410543b9807e0ee21ddc03f077502be01c80ae815700e405540ad807202b209cc04d027104de0268136827b013409e413b809a04ea09ac04d0269049601d8124818f012c06340cb8096032a064c04b0191089e02782268453013c1144225809e0892093c03b024d0ef601f83bc824700ec091484f8de248721eac05107a90f5e02883d687a701441e943d980a20f6238dc6ed0e3517862d585e08e9322343a44845911a21123c1c88d0f051cd642f87348fd3217c3f447a390be1e8a3ccc85f0f311d4e42f8752907f217c42847b190be1ec23afc85f0ebd1fd642f87f48e6721b439947f390da213a3f3c86d0fcd1e8643687a08eeb21b43ba476990da1da23efc86d0fe51e1e3ef87868f031f7c3c0481b907e206a3bfc83f0efd20d6430885a874f21d41d347ed90ea21ca3dbc8750f6d1f763ee87ec904f1f7442a48138fba209a408c7dd10211fe63ee87f88fcb20d442947b3906a1eca3d2c8350f491e6e41a879a8e6321ec39847e190f61f9224fc879093d1cbe43c872e8f3b21e43ce468590d61a123a5c8690d091d2643186848c572174315449f9026127a1d3c7e1074d01be3a5806e8e871d2403747418e8601ba39cc74100dd006639c80188e6b1cd400c47378e6e0062399c73300311cc639880188faf1f5c3ef8897253d4b4637692d0867f1bc419f43478de20d1a1a0c6f106810d1637883448e071bac381521f8dd6487a29cc6ef0a7114d637785348a6f1bbc29b453b8dde14ea2e1c5a90b854d1e02c9346a68b014c9a252f780a64bda94dc05725354a0e1279282a50b015c942535581fa02d290ac6f324294afe2d892bea503016494053538cca4a8a952c6f7254949f637b927c86931be41a45271849e49c2930c25524c1495e1309256845f015c117423180ae08c2119c057046508de02b823687c701641f143e780b20f9a1f0c05907c10f7e02c83de87cb01641f247258dea1c9211ac0570469085e02282168a871bdc2a145418dee15022a3c6f70a8d14fe37b853e8a8b1bdc2a252078dee481a05cc04101710ec62da83b0825b010c09640d780a6035a06dc05301b517de2d985f6829301540a4414b80aa052a0a7c055029d053602a814c81b3014c06c40d380a6034a06ac05301a902de02080b68177010405d414780aa051a2e9c5b10ba5175e2d885d68beb16cc2fa45f38b6617ca10ac04504290876022821c8433011410c421b808a086a1e5c04707950d3637c834c869f1be41a7523b8dd648ea2eac5b10ba917662d885d88e271bcc38952ed8dee4bb297ac6f725e94af602b92bc8e5f1cbc00c535183b228da9a7c0d3013e4d360508646a6970f8c2da83af0d453b867708fc7031e40f29a4c63f04f609e435184ab895612b401a520f8c7e18f405192a6901345648be831520d91c7e376866508d61c7c9078808a68f0eb41f05345814203529a1c41708e211aa9a0c4a109ad4cfe7a2902b032a447299ec189032a3be299dd039032a3d4299ccfaf23c6119c8ef4f539ee23ae40c78f52a66f429483081b31f0d1f3637587cca66b16ac33186d1266d4bee1be933490ff4bec43f53378446178299ac6670cfb1bac33e52318d5a192c37fc6eb0dfd1e9e43087a6a12f063c6ba4fe7a1323f9c0c78f008e031bac3804fe584da48c277fd0971dfe063c7f25287892a14da33ec6ff250e19f28dfd1bf2389201e4308806a37f16f48df509da4a63c140c7909ca4a706240ca8ef08f9b494c3e6533385b21a8a998c6f104da0dd419f532f84763842992d32500dd02c60379325016120a6414888d106e15e2421c86110851d16436874500dd4c46037931104152106420887511054cb60b5808c910320743b8c8790ee1219644088650d094cae0f19317a62e1dd2994c81f0ecf21ec3b3532795fa0d6458953258e9e1d0a410c82110da4c8e3c681e8a643042409b531f857a0ccc3e287ae8f7b21d43de486790ea219c342531d90da208298dc7890eb321e43ac531990424c5e436878ca5271b3c27192930bbd1d3e43d874ea62b05dc080808c920b)) (q (ReplayFast.packedGroup 6 0x88408e8ab7033905ee1c08850815f155c0578c7b14e207640bd8c1706ee0d7c0be909f072a432a0bdcc830d4e1b1c0ec89bd136e26ec4dc86eb0e461c8437a81bb110a220c43e88870f52201c3db87ed0e7a4c242bd85150a32147c28e8c650942314423a817b16d209d49fe8ba305920c9c1b286e105d20bac123811d0e8a1ebc15e822126fa0e3c1c9839521f10886347869f260e06fe26b84530c8d05ee6328783136e26ec1c080c50cd206f40df817b025e143c59283cd04ce11b414f82a10c4a107411e83190e92127c39c41bba7ee4a2a057d3f90d4e06ec057822110fa484c96b82b9148a202e0bf8539083e302a15cc377059a060c1a3862925f908869458653161e186430d8377059a060c1a3930525f902be35382b9110621f43db87ed25ae02bc53d817f27d102be217880b015e0d9c1b2822115f5202e35386c7144209d49fe8a2905920c9c37085f914b6107c29c940125920d8c34782e926ca082454042b98e024a2c3298a19156e08869fe8af483770a4c1c08221101605fc0dd93dd1832432c0ec8395213d08869fc86a7044229ec0bf82b910fa4b5c9f4c539083e315215cc70106ce2ca2110c3810d4e10bc1108353071e0e541b58701110a220c43e8887100e1fb439e82b927d2296c5ce81d9064e442a15cc6c70dc615ec19381d9145108861c086a70d8e4ffc442888310fa221c3d488070f7a1fb43c192d70e7a0ae428f851d27d2296c4c6899102fe07649848537037a1a0c05f847d101e1d14194822106394fa696b86eb083e19a49f48535280219fc329826710ad0ae61c086c70dc615ec191832703ae07641cf8a2914b60ae49db8265053d4ffe353928b0c36186432994010a7220bc9ff880716364fa6428857727d150060bf8a18a7ff20bc41692d70f521fb441b86e30af60c8c0eb81d9073e296c15c829ea7f33234542817f03b24fe45bc924f106620c4947888727f62edc9fe8c2306ee0b341af8340a7fb09d49db53fb86ca1abc38053f98702214462e429f818a19a414f53f78ca62c92842c1a7035642129fac14f022e48629f9c74910f9213e560818106be4944380884f10fa18a496b8538a7e303bc974d2e903c14fbe3a2875c83771bac0c0835f03754fb616692f2a7d71a9c9b453e9883e0314334846aa7cf0b341a053e5a4a20d029f1c16d02994f769ee93e187020ddc5ab53dda7ba4f7e647835f18314f760bf81d927ba2dec4288c5ea7bb07640bf835f16ae21446055211892a14649084851883e031429c81bd0f0e20ca405c6ef144229140c188510faa296c418841f25f9108607d845e8407080c5dc83571849080e1b2835f172506ee9288850815f07640bf86a70e02220c43e88870f6e1e0c96b877f0e7a14dc29c819d033e4c242bd8683093a126c20f842100760fe4075851f08fa203c405880d0ed21d643a78125019602bc19381bb05d20134101872ea7b7094c11a53c38106021c0f8524f8a72107c62e52178bf2174a55bcab706ca0d845994ab797720d9c57d488d82ea07c404183388a7f14fc4468ab70e4e2fd45fc86c1249e481c2a78633242a2f6c3329216a49f2f8c927888d156e28dc0bf90eaa49f14fc3958be70e4e2fe455b855517aa28dc20d817f0a7220bc41892d7100e225441b924ea7831ae41ff83caa7571ae41e552eb8942135229fcbf70a7e2fd4353872917f21b0444693c309464bac5ea8bdb0ca219949d5453f911a2f9c9e093c3094614fa927d24f17b54f065fb93c3156e4f045f353d782fa0d029e0c54d17aa28dc9e08bf5243e221c39e930908e22f6a9e4c2cf060d4f0e55b8be317ee2fd435393c28a7f14fc2128bdb090e2f5423891fca75b05a40a3524f8cca4b4423893d726852fb63b38740911b493c395888d249e2fd42ac8bdf0ab62fe45ed9353111e1cec2c48bf70d4e4eb45f6524fa792493c35a872ca49f4f244468ab70ac61c9c5ef8be717ea14643528bf70d72493a9ecc26b05960d129e8c26b06854f265f3888d156e4f245fa8a3717f21b040ec8bdb0cca1c5c9e88894a7a749042bd53c9a7921bec55b888d27a61cb2430c37f10c12fb69b4928b17aa192c9ba8beca7af06c42be53d5859e1a8a9e9c56317b62f7c5f38bf50d4e14649cd8bd5273a493e5f6864b249d4f4639e857d08e24f3e9768bd4a79b1b0438b866517b54f1e36086a72769223655b8be3278e1ca45fc8bf50d822f6c332841f0e2e223444753c7a78e15c29e5c64b0d5a4a2a9e3d3c727931c9c5fb488da55e22329e3cbf50d4e2f8c55b93c3a7862f6a9e2c09f01b54f0e20f8a3702fe14e441888870e024f061b38b02a77f09e49dec27b25954eee04d80b4a5d7109497553b98efe067a9dbc36b06914ed691585350c3218849d553b38a3215ea9d8d21b0a6a188438b53af906214da9d6c6a50cca1ae45fa8bed0d82192c9d5c717111e1cec94553a9884a19641e493750b0e116a9d3c4a309a14e9694b86fea74719b42f953a183f208529cfc3a907bd4e762a684a326ea4d941e484110a6205cc26c539ba6d211c49a88886a7331bfc97f8340a49f4a2c443873d249d1d2e40d874aa72f19ac36a85f70be6095430a539589421342067c277019e0aca9c9c1470052036a9c8c255045d4e3e9578534a71b0ee43ee806e908b2114437536f8cae4dba9c5c73b10e14e2620b8704a70f) (ReplayFast.packedGroup 6 0x542e447873b26d1152e212854b0a85542643192c890571a8441548638c8a09e413d8862aa0f125429d5505a9a621baa81c5b30db2504aa80c4d708aa1352a09c4a128254ed63658495276953fe9d28716a9fb1254a7d453d8d4214f490592c8a9f74a2c94492c0a9f31b1428c94f7a51653d69c586dea9e700bc11754f18ac61c92a77c16b029920ae2a3842b10554c8e3a293228a23144432292c8a9db155490a54eb8a9e4852a74c8910fda1b7a91fc6b9247d539e3a880aa908b03a415d80ab0e9e1eb22efc6df108a177aa72d29f0c460cfa10ec25b0439538e20583caa9c34b0441888870e0521ae1e8886a851b20043d38433282a0a32a6fc5f926cd53763608716a77b1a84a5e93bd069d536e34a8304a9b3173c26b54d7894214c2a6ac35f0e05534e90d8716a9a30f2426c53498df24d22a67c415191550f60178029028250f2a66c14b2997046408b86a2a9931fe43b154c781ca02b43a887df08ce0f4aa62c273298708b4a60c66d055d52fe084812488cb18b431c845e88bb1194319845c888b11642228646a97b0b5413c834ea9270fac1d1812329260ee2a5dc5dd044d52e618d85dd045152de01c80eb0e7152d62e38449079552ce2f383e0a96317a427a83e2a95f039c01c804d02121d04a56c7672957065409154a9821606240914207840e0eeaa53c6bb0bb152963fc877aa9470e8c1dc54a18cd61c92a40d4810f251d5e1dc87dd0ead527e0438530a93b0414248549b81fe123aa4cc135002a08929b5c42526d5525e343869309a95256316863908c1524e3ee876ea92305dc298548f8116020c247548d87e21d12a45c6b70e2510fe21f84510c8d52260af810909be04e2a43c4b309861a8aa42c4470911520e1698338a9031e74113547f8b3e14c2a3ec03107bd51ee0848122a8f30bdc096430184b600bc93c830128ef173410c5475849e08baa39c5cf0c291d56035806700da082c3cd876d0eaa51c6090800f0155519e035806700220054a33546f89ee052aa36c5e90c2151ae2f68612a8d308343cd8754a8cf02aca138122a8cb042c0c78122a8c7140c1ef54618f361db2a2fc31503e608a2a06c121281a04da065c091019551760408530a8b7026407980d4a8b319e43409457a53e515691c833ea8a7095c10c545184b2085aa27c5db0c214bbe02392eea89b1b1428c84e2a8971af496584d6a893043409a544781c603848805445812e0322a21c0ef01ca3e02a20c3f91d4150fe7488e0b0bba3aa2303c7e50c0d467e882919f0aee4672a1ec4ab0a1950ee08d803490f70ffc43d543983e6082aa1bcd4305ca37da912c71d248215f2057d2250a9e02baa1ac3672867194c38140af8b0602bc3965431810a07c2a17c0fb017550b60b4814ca85703d406c540d8ece1dca912c583015e50327c1c0f3017502be39380ae8ab706cc7c141a38f6e0baa057c1a30ab602ba41dc4711869068e05785630a7a069439081a31076323c53d8c5518d22ca4646865306ce1a9c3628703110a220c40087a70f6e1fb42a68c3d082e02a421c83b32856489429f542b96521be4964921904ca18fc1b592330d461ae4a105225858e0b3c9128ba9023a0c9c175483b83b22a1c52d8a65150a1a9c28c939b0a9a293a0d1c1a51076323c53d8c5518d22ca4646865306ce1a9c3628703110a220c44388010f4e1fb43bf854d187a105c054843903460ecc08e942b244a14faa15ca7b165230f405492c92432099413d839506d60e3c91980b917520b8c78152258d1e0b3c26b8ba90a2a489241dd42b18be31cc5438b33193e14642bd883b10024bc42a68c46a8571534a15942f110e1cf42bd857d0a3250b2a17c78128064a2c1a986af0d4e48641678bb6a85729946258c3508e250ac3fe9308a85b31142388c5c815f0694057542b94ca2c8462592f1186950a63538700a84f1d4c3b5542584ea4b22a11c41b08715076973941ca8432ea464482091651507e360871aa83b208c291541b8ca21c0a18fc2c9063d506644a88870e3a1c6c30b86712515505e60584711809505610083b30bb1504e35e86a2a82314e44188895281214faa07c0a9087150360d28570a817082435885c2a8130e1441e54078592219aa02c3870e35500e3c08702a803060c1a253ff84120ba23c0c6510f014fe65cb847117394d26167934906914fde2468538a7d34a2c9f2d2970e354f761af818127c94d9635d85d0a60f189429a52cf8ca230f2908c381259d3f9604c8034937b19bc39249b78ca64a2a428c66716ed213e36686c7194102be2c180af0ae11e0e0b381468f03194c58a4749908e4cd237ec6d90be9127e1679218883b0e4c159431986ee309a14fc17f0dfa1c6a057c53f0e4602bc5748aeb0d4e2b642ab8a05109e1a9c37a829f110a220c43e87b725ae2b2c35386eb11f223dc20f85350cfe1a0c54b865306ce0ae4550827527fa4b24556869f260e0c9c32382e90cb2082457042b98cd23f9214fd28b0ca62a5a057c0af0a7d088613d834c82f7107c20d8c2e815f1c8c37a8557015e32146478a87193e05fc0ec921118e6128462f841f0a7220b441992d70f6e1e043c3928f106e15ec28a817b16f608846128377059a0d1c84f81bd04ca0e7405e82b2844327cc4f7827527fa2ee416486ab064e08849be8353071e0e4c1ca819f05d243e41428b328443))) (q (q (ReplayFast.packedGroup 6 0x596e0c7962cacb305e42089657ac3614c2b2ac18f1e4a594e07d964f88aa02daaead64f1e4955c6ab881e08d7708e4aea917d02d61aeab28c023003a101c989564f885e592e07d80b6ac8313740a6963f838a4642aeac239005e386470d823f048a09348ac9131232608cc2f594cb0d7a5752b0ec18921f51aee35d8338a4ff048493f81e08d7705acb1f91930d760b6c0889009216e046411c81070046007470c8e1b2c96456411d913105e21b640a696412c3a02340f690faac970b6c0889009216e01a403281072c9643ec0c481210ece1e2c0f081ab2309592e11c802f045e0b6c01487ef2c96070cb26c0f501a9592e1498111201242dc0348065020e00a47ca81b71d861d743b481212c8f063c792964581f602d2b1fc2db0222402485b8119020e386470d8247049a44c48be964505e11aee11c802f0d76464c12096368d770b6c088900900da01a411c81070052386470d964729961aecb1f8610ac9303547ca564785b6044480490b7022e041c34383072c8b5874b21c39b21f558760b5806900ca062409087670f160784b0e8505232159060368069020e00a4b1fc085080a103c20591892316461c092876b0fd2528cb1ec42f086258ee05b8f24ac73046401794cb05e251dab1bc23322b158d60d490b6ac67112c244563181d610c4056562f8dba58aab16c093015958ae1cd917ca65705540d3932b026d58a6130808cac4f128c2a256258862588e8c79621897a461ab0fc7c90ef158760d281a7029a41b2b0dc589232158663c581e8ac2f06940d69615a8b63e52b09c25b24b55846088814aac1f128c2a0560d881a1684298548d80a25232b05c01d00460232b04c1f905b10bf600d802101190bc617e82f10d45535e040808529ad581e02681a725d15816a6595d2ac071034b00c4ef07bd57fe02883a3271957f62078599092157ee1788218a953056ca5455f98136027432355f7807607a43c5878d0ece1d140048122a5c7149c9718334abeb173c1e555f3853a031aaf8c24f2a3157be23380c8abdb06cc14b80c6abd7021c0a655b3807656caaf4c03b02be0fe4ad955e78386516aaf2c3a30bba0f52af1c0f3016957862508512abbf010407d808cabbb1f843f842a385460a9c32355db89be04daaecc10b05c60482a35c087011251aaacbc23f2b2d51ce2059472a6334c6429055d78b0a07c2aeac5cd0619574e0b684f30291574602795cf8e8657363e48330ab9709141898330ab9308ec0f9820eaa7703b4a9d55c7813e0a8c06b55c583c649fc091539f87fe4e7a926c1052499570e01f83f525cd3b0e04b80c690bf217c761818d1d9d56bead78199031a32faae0c4df1ae139ce73985771ce15676adf818d2b3956fe6c985771b1d56f6735818d1b39567eacf8ddb1c720b946964d1b81c2346aaddc2e102ba0482adcc153021204d2acbc311066156562d88baea65f565474683f31d41082eacb932f1bed005600a820aab6f0b94a1c55b582c6056c69e55b3a5ce56c63b58122ab5f36140c58cd6ab5b4b9c36e87c7066956ae07395a9812602aaa29c5b10b6e514aad3c0f101c6346aad2c5550795568e34f863f069e39ac71a8e771c22367414a8311067a2d02ad0c6dd176d567eacf8d3105be34aaacfc2e105c6377aacece5b0aee397aacdc5b30b62182aaccc44f016d565e12382411ba556561fd83f71cf94c460f99310ab27564c0cb818d1a4d564e69881891b091f663b487d894fb039c0778ce494f329e453e54718e8a1d043a8876728e156462278486ab07560c66b81951a61560e0cb9582ab1f008403880b6ab1b55646ce558b85f654d2ac4cea10aee3aa2ac3c69d0d16135aac2c09901ad560e0cc8cb69bf737ec71a823d1c2137ee12582411bf5229620188a4ab03372c753ce9f0aee3a9aabfcd3d0aee34eaabecdb90312362aabdcdbf0312363a692cd3909be3492abcc15502b635a4a928d3c910304dc4408520aaef04b426a5559aab22a12abac5fb176554960b39524aae71d6406355718f121dc409a55358b6216dca9a4a798b6216cc53c85fb14ed55be72486dd1d4955b664585fb191155ae7218e3f0862334aab4c029016d559e2de8db8aacb055409b55638fd21ddaab0c051009a358aaafc0ed250d5576014812caab71a4434e85b30b6a0f8428755598b6216cc54185fb1501555e2d985b70465555674e85771d49554e314853aaaa316c42db825b0431553e0c0954d892a14da454c7e50e8522962d985b509de0f8a451c8a511520232450c8a111460232aa5c447080e0f2aaa4c3151a95551e6fb8d4305c6392aaa2c06f0fba0ef2aa1c88f246e0d02aa0cced032a3502a9fcdc72a7b33b40c58d96aa771d14a8f553981fe1222a9bc79d0e7154d612c8218aa671ac42de82e89d2f36b46d082e31a5135be74b8ea709be35baa98c41f0a7154be2078105091d54b63598712a523101494847478e8e1482a95c7430f92498aa94c62d0c6a0acaa93c1fd05b151be0b6946eaa4b0444096529184aa4a42a91c6dd0b7a2762a90c7e9104513fe27f85070d45547e3c681e6aa3b094c119551b8222059c0a5551983ea0852a8bc29d22b1513624a944caa2b05bc09655138bee4e442f950ab8bb2096c2e84ffba1563c540c78ffaaa233d048a58285232110860818420aa1f015402981d4aa1320aca84550da6a6) (ReplayFast.packedGroup 6 0xf2c8c35681820e048c3b58753015a024c85b567f8bd20f82b3ecf25031e42dab23c41124b1587607f80b4a89f4024b0e944eac73062485b561da01242dc0149646a8db008c85b8189031e43ec79281692bbd513eb0e90b68603576c2338300840f00ec0348029216e063c79295e7016e3e54217967c827f402401d80690052008c103906d216e513c09f90fb02d258e4a36818f1e4a463caef80fb2bce02dc2279655080a3e54217918b230e4624b3ec0e52bfd51b6804820720da58e4b3b813f21f605a4a278069020e00a4011801d28da56cc8c380dd011a496c20791892316524c075842f2c7558e670c8e1b02be05748c6917d2c7259ee27c9658acef00bcb3d546d840e41b409f90fb02d2513c8048069020e008c70c8e1b28da4bbc8c480dd2c370144ad9413fa012081c83690b70312056ca278069020e008c00e802f2cee586c8c5840f011a04fcb3d95b301ce0384b0ad6151e4959ee028804f231259a48ac561bacee513c103906d216e4024077967b231a05b4208961aacf703bc0c4815b00d2041c01485772b6657140258300acef4024103906d216e06240ad944f00d2041c018808501ba56cc028918928c64642b0dd009040e41b485b818902b6513c03481072c3656cc298805109ee4622b3ac4f32321513e103906d0062386470d83e9289e4624a36918707ea59be8c685cd89ee0f7a103c0311c32386c103918928da461c2e683f507e64634b01d18b2c064642b36c1770206582ab2ec4052c0300c4b0091908b9b1734b12c02f0429558e04083388be30204aef81031e4a10c48c545cd8be217342dc90091c363864103918928da461c0a9804d007601a4014801d05b60b4ca5f83070ed61fa497383bd01ba10bc92d80b702ea3c9407390fa8be3081c8c4812f005e086416985f1005e086420280311c32386c30885e905e212b41ef544b8052008c00e802f289551b620280290046007401785cf2596086416986bd28da1a8a103d00902a6013401d8069020e00a4011801d005e00c4a278207231a03048c3840b0b9e57d4965821905b61af409284d52a021dac2238f2525ce0c96075918a8183137c0a9804d007601a40838029005e0e8c19294bf05b608642dc83bb0fc61f843c2877101821d02192c4df009a01a408380290eca1dac3c2877125ce03061e995db01ba0304180c1a52c91081ea278207201200bc2088301230e585cab183250431585e011801d01ba02340bc917d06264612ab1c5b90746054c026803b00d201bc3ee83baa89f0fbc1f5918d0602461a103d00902a6013401d8069040e46342088301230e0e8c8c8956300de1f74a2785b90775513e017944f0431558e011801d01ba02340bb90fb01ce03bc792918b0b0e54e4a6cc44f231d513e8048207064a463235dc139294a0f5a192c2d30822386c35e83072cb2540c3084301805e173c10c82d32cf649ba103c153020e00bca4487730ece081c8c385cf04320b6c0924207a9121dcc3b38153289e52fc2dc82db043101a6017823900da1aec836806922fa091412691312326081c2028411081646248c6918706024024b2e82db064a08642dc944e860301a48be824d23260914898823f22b208e40178e191c360c02103c06922fa09348c98245226208fc8ac8239005e386470d8207060359d4180544f87465224ab183baa4b305dcaef45f1860e1a3408d420780d2081c169926e840f008c00e802f00524b2c804806922fa09348c98245226208fc8ac8239043251dc2e784d70466586c034917d048a44c412691930b9e461c2dc823f22b201b42ed85ed23120e8c1dd90b70fc61f743c2876f07ae52a426e949121f501a61039193048e44c40178239042a08e40178207232609048ac8233048e44c4011801d00524b2c0368069020e386470d82db05a61af409482f12a06496480485f1024a46243b2876b0ede1fa4409944f231a05e4b0d8531010a1024206918723160e8c1dc842f2c4a58eaa27c7710d7641b40368069020e137caed8521034a15d42b99190840f008c00e802f00524b2c11c80311c32386ca279009040e4624202966922b208ec89896170d7a0bc42f494b129b21842b0bd66d043251dca6c544f825259ba103c023003a00bc01492cb0d7641b411c811d2cee0b6cb36918d09be585c8c384d728ee1ae419c91310112513c103561784721aec836806d00d20194205966d231a0ce4040817521f6585c2bb8575231652148c75677823a1aec83680690472041c01481250eca1dc4b3b91872cf64634aed81a52cfa0ce4040817501aa43ecb1a8f94acfb008c00e802f00524b2c169811aacf7102c70d81792cb2130cb3694830616540cb3cc5cf0c2159de0838069024a1dac3f486bb20da01b411c8e1b074659741dd918d0b7205e4b2c84112cda1844a419502acbb0e8c03680692cba52fc2dc876b0fd20eeab3ac5eb0465597626f806d00d252fc3b2876b0ede1e143f488132cba1482b39c597231d59c622a918eacdf05c419c5521aa421482b36c1790671081e1d1806d09be0f5c3f887670fc2081ab35c3d72bba0eeab34c5ed0465599e26e83deac2f4c64b0b56658aee462cb31c40107bd59861179158ac2f07a40f381952c2e3c92b2fc4ef23214c5e98b81e6acbb01b411c83a307a60f5c1dc85db08e21844207918a840f01b40348207297d)) (q (ReplayFast.packedGroup 6 0x1a4083943d080e56cc011801d0062014402591891f2a03e41ef8141011950f630380c1023204fc8c98325231a0ff4140900900d2041c011801d006256cc028804b23123e5426b840101f21a1c0469463287a0f7a40fc0e101ce3e549948f248c0f03740608023003a181c046816921f603840738f951e4a4ca48c846078182181c044881e8197032c1eb481f8052030440f8f2501ba46449948f9501c243ec2c7941d838a07c2994c1c928b5207e06e80e701be43ec7ca81c301a9181e8c580ef01d6039487d8f252bce3e52060c13f23260c948c683fd050240240348107006241b402680c12b66181c26e84df23224624404c3df0802513c8c5460782461dbc40987650ee20ff4303885b0a421b740ee964322f9181e09193290a4516e63fc806e8197176c2ee9636818341b4026813f23260c948c683fd0502402401d8069005e20248c484df2c7243ec06091870b72037407d80f50206523439c8f251f2a462c3ae878508ce032c1ec82930bba5982060c325231a137c09f919307fa0a0480483a3018244c42de83bb0fc2207cb1785228b7304fc8c98325231a0ff41408069006250748c59651080e05d48be86dd231e111c1e585230b72181c4125431889602daa0ec13f23260c948c68281201200a4a18941d29473c94a3ed64f231d507609f9193064a46340ba917d0dba01341fe8281201200ec03480eb283950c602683fd007601a4014918f2c9e3c9407594b725ce1dc4411885b034a07c42ba962f0a49202683680291012021420083ff2316461cb1e91912862513e077925b21f550c6192918d2012013409f919307fa0a0401d8069005e4b9c3a0876b0fc252fc9f7c3bd05b616e42de821922614a460d281f0a4b703ac0728f251f2a071ca2d4809a01258e487d947d09ba41b4026813f23260c948c683fd0502402401d8069020e008c00e8809026e1ddc3bd92e710260374046817522fa1b742914809a0da40240d290b7031e06ccb0a45f19e4a536405b45c78e721dc420cd667026d0c961929189074f100cb004325864a43ec140813f232640240348107005201441f884192316103440485c720da05b41d3960a8b8f00a4804832521f610648c58809081a0a040838023003a00bc2f885c701ba585c046813502f21dcc8be876702420b6c17182152261171e19290fb0832462c2f88029201220242e345f1834a17c2404c1951e4a463c3ffc0ff2b3117c601496351f2a172e07c80d48b8f0144034813f23260fc4140900900760c9497490fa88330144034813f23260fc4140900900760c9487d80ef25ce1daca5490b6864b0a0409f9193201200ec0348023003a05dc146918b07f60c94836804d083246248c8858b092e171caef808d1e4a037407a94b71f2a1d642338091019206e48c245c782ee50c224bc1a5038e42dc7ca80e5012e119ca46875d019110668c8840302ee13bc2c58530864b05dc1929189080613dcb398530864b04fc8c9828d23160fec0bb8281201201a40838023003a01441929187081251b404683a781ba56ca192c051216e0fec01d8069064a3c940c7809301d64c94b184325a16e05dc01d8069005203ec0c3918f0b2e07c4af381a51f2a0394a46875d28890a36206966c850340240ae917d02b6590a0c3c46723223e540e480d4827f40240118187027e056c0af90fb2c8e463209fc1872cee513c09f9131201200ec034810700460074140918d0822591c87d828d011a595c06e80f301fe13747ca918b2c6a0c9442d906d09ee42dc8c4809707da4fbcaf743258ee61d9c091428d820e05b40bc906d22fa0b8c090876d0f92572c8c24281830e59dca27900900d2041c00e81230eca1dac3ce87e905020a342179671230e0fd4ae194a3077a0ee48c485b9002e101492d92910c2245642ed822704520a4c19290fb01c256147ca432582d205d4404428da012513cb3b81872ad20a06034810701ba03fcaf4918a830f4024a2796771e4a061c146918d02be0c9408381230d0e01a401883a708320a04ad983ef05170f7c8c44281ac1646340af80e701be43ec7ca816905020a2c8c4432580d2041c1f4840f064a56ca20ccf25289e40240c3828d231a1a3c34683a72c16050408d43a7820e057c091876b2cee01a406e95c3230e172c30a428dacee01a40838023003a10442619187051a41b40a983a7011a595c06e95b307d6597c8c443a782a601a40bb965d21f646241f594ae851b1044b3b8069020e008c00e816d011a037414695b307d6462427b9656851b42dc049801d0822008c0b6808d00d6056c0ae90fb22fa59b42f880f52cb2462c7ca84dd09ee46241d194c6830f402470c8e1b030e054c0af815d20da46348be967b2995061e792944f2012041c011801d0062048c0c380dd01ce03ac06f90fb23163e54207966d011a46340b4828b231259fc140428ba0da1d943b881070052576c0d280d4850300a4011801d00620f7c06a81c72879061e792944f020e4024091876b0ea61d943be87712cee04fc898803b00d200bc0188e171c32386cad983e92d0210bcb0195e907ea0fbc8c391890796171cb3f94cb20da42dcb34809322b202ac0f9828b05021cd420c8433051a1ffc3e983a7092e126c09b81390e32061ab01d009289e59dc08380692b664634b11803107d60fccb019188876f10bc1f485b9076e) (q (ReplayFast.packedGroup 6 0x39487d918b08330304043808303e2166c8c743bd80a204fc08a906d0222402401d90b70182020c034802908320f641e985dd0746464c8c3825b04c244c48be83bd25ce1dacaec80b5031e3c921dec0c1010600a407280df0779106608a906d216e025c028813f0222402401d80c1010601a408380290fe21e1439887390746039406f9187077b462ca188f24827f0454836811120120304043808b02be4634b3a9656822b0454060808b09ba021c09f828dacae46320f2c0c10062022c1ef413f822a1374060808b0062137c145413d81220ef208ac1e521f6045409e917c822b04fc8c68159020e045409b828d216d04563bc87c90f4a04fc8c68159022a079487d80c10106022c03485a5230a0c4c19986dd2326095412d9159226212440f982290bb6182c180c659247d04fe09f917d02ae079487d81150b4203040438083020e07c40d28137216e1dcc3b384190602402220cc1150182020c01494650be10ef606f80ac827f079487d813d8fde0304129915904b244c40f982612326022c0348031063604f43bc87a5045252e42ed83e1231104f6083813d036a42da08ac1e521f60304083918b022a01ac0a9815702b240248be918d04a642dc8ac813f0fde06d418d813c827f0304130919304b244c404180290ee61f8426291870b7a58f41de4115809a03040418069020e00a4018813f2012044c08a90b70502106414681370eee1dc430394b72946461a146c0c1010600a414644198182020c01480eb016a3c9209fc1e521f604fc0f290fb009a0304043808324b6216c0d28418a4b71dcc3bb8767007601a497380c1020e0fec8c9825b04c244c48be82e3024910668c895d7231d079685b8155009a041c0d395650eee1dc43c4841924b6462c9f780e71e4a0554a1e81e4a8db07cc112543d8aea0304041808b29b212229f7d25b231601340aa8107034e55943bb841901824cac2ba948ea4b701340aa8107034e55943bb841900d203bc9958577231a463cb108607807e0fcc97344198182020c0348029006206240c590091e4a463c089811528fa02dc8c3844f007e462c077828125cd032e2ba80970106022c2e3918b091210bc05694d91e49030606080cb06024632065c607019643ec92d8f9501c20304088906d02aa42dc0d3804d00d2041c01893ef2312463c26591872b861ddc20c53ef819643ec92d8f9501c20304088906d02aa42dc0d3804d00d2041caed87772b864fba303c0cb21f6496c7ca80e10c0e462c060811120da055485b81a7009a01a40838401081a101c8c4918d230e576cae18776a4b7181c8c580f924b63c94a6c8f82a4b70304303918b28da463492d9187022241b406590fb02aa42dc0d3804d00d2041c01880e7031650f40f195c30eee04dcaed84dd2cca4622a36c023003a05cc206808ca87b496c8c3803f0182044483680cb21f6055402680690f1a1e3c3a295c307d246340b9960a8c0f181c01f93efa30e496e06084cb231d181e01880c10226045414080cb21f603bc088906d02aa42dc0d3804d00d2041c39c92e70ee21e3c09b84dd0c0e46241ef8403231a15dc0f3480988060232303c0c1022241b408380cb21f6055485b81a70ee204d4aed918d02e64614189917d02520ce22e3c0972bdd0a061f483fb07da464c1409188892f062c01c80ef02aa581a140ce191c360fcc1fc91870b8e4632065c0c1022a044c01180311c32386c0b780cb23160a04b0595df1e4a125c1fd83f307f20fb48c99187231a46242e3c4c329621a8a24bd0b7022241b407a8f950366024c01c80dd009a01a424b91892bde1d748c7874502b213048c64497a16e044483681b300720134034810700620c048c681590b8d0c06260918e85030304088906d0502055cb1542818502463420191890812461c01f841123260214065918b018205bc18083258b4607c2180c069092e4642140c3e9010a032c8c580c102de0444836804d216e01a4014802f00620564140918907fe461c01f828d060213748c888090e721d6419281f1038e3e548c28ec3052608bc04b95f322b10c962c2918e860300fc088906d02b201340348107026e1ddc09f92e685030304088906d02b20214065918b216e041c01482810ee2576c146c1a503665922140c281230e0444836815907d202140268069005252dca514281822241b426f815907d20214083802907460a043c2877106020f4a140c03f022241b40ac804d00d21ce409fd25b2321032e060816f022241b40838023003a00bc14681032ca24634046918702b20fa420784012326462426f83a3231e166c0f881a52bb61ddc3fa80ca818301a4083802900460074804803b027e464c1408325231a0ff406090b70c0e50f40b493ef2316040cb28808d230e10048c480512bfe56cc217818f2c754fbea1e8607018242dc09f9193064a46341fe8281201200ec0348107005200bca63946d031e0214792918f2c96579cb27842f1f2a461c02592e70e821dac3f093ef0249531e060943d02d2181c09f9193064a46341fe8281201201a4083802900460074ad9812300a2012c003800d0ed646247ca87530fd203d404683ff230e58c4aea83b8a87b181c85b813f23260c948c683fd0502402403490fb031250f48c585772bed513e0289322a87b402406090b721f60624303813f23260c948c683fd0502) (ReplayFast.packedGroup 6 0x1182b37c059095613fc08d566dabf202e2956d2ad2cd318f435152ad85a24ab2b33c3fb0e8959960c78f0cacc3105c41a53898ca219a49c4565f8cd220d2b2ec05700b217da3d1c2250f461dda118c08b0461596e98d81e2acb319642ea5333806200cc999565784ee09cc01a565589521a8a42bc66110ad594601983c12c19592e077932aac93022404386148a9715742a556478312431ab21c53b0c4a219ab20c66b0daa17d2a03c6c7280d0a3e0548655051d58fe07e80b6ac7b195441a563b8322426a431c86310560d3ab1ccc9f192a17ec64d4457a59218ec32287250d26151a221c44308ae191ab1bd0c7221e062c79b5635883614eab17c0fd017558ae7d39117035a41fa806d105201a062485e5623a02e431c0c78f3687bb01641ee8034ac4318e42a34543880a17421a8c3510c8a150ab0ec2af25ee0adab0bc2d52591174685586130ba148b62e9922d0bb158562ae9508ac1b17648558214ac0f21242f1462b883618ac41a928f105e21a29c7d2a3092a4e3c44756038f521efaa6dc68729b50d2613a8348ac0304440a455ff8c961ab42e152ad8d420b4c9568546875f00cc1d792c48907121424147198dfe4bfc38c55fb82fe4aa2afbc5fb266957d620283deabe702a41b08f14813702e404d834ca74b4e9494f55ef85960d5c9eb55ed864e1b1c37055e982b657da971c16525c54dee35c937a90b31bb442c45db8b32176a292c4a10a4910ce1fa8432ab9b0914ae654ad82b652b2ae2c15b2b89579e1f595fea69701649a54437883610daa6cc6cd29b14c3e0b2930ea3eb0ff48fa532b821a4caaae5c1552b95061e3608186abcb025caf654af82aa52ba3c1c1110f05516630e9458a753154c9d4539d8d724e72a63c2cd298d4b1633592c4a8eb1b5ca3a531382b24c4a8c4c3fd231145660ae91588987015426155d982ba57622e3c0e50b8d578e07295eeabb70fdcaf255b782b2576a0f2c42903c955e611d95b6a977058cabc54ab82b652aaa5ac24129754e163619384a8f71b54a3d543d82da50f29e0c25b278148fe12d923e874f103ca5a436f86de0e9aa3bc25b28ed575e0bb960ca89704a4a2555d584b257eaa39c25b28e5571e20595f4ab870954b345439847650e2ad5c18b2b5552ce20294b2a8c71004a31559984ae085aa23c0e5288d510e0789442a6eb1ae49ba485b82a6216aac2c0e3057a55ceab987aaaad30264af1552d81ee571aa90c0f32b09528636a94a0a9db196ca76534788024d1a941c1f525054a061ff9280a4e3011493854d986f21f5c44554c784d60de419f52c58daa544a42cc5ab10b24b123f7c2d30fdd52e694788890e0152c60c08538a94714e4a4bc48d253d51f630b861b28ad51ee2b494a0a8eb19aca5085030bed519e5fb8c2506ea2dea26dc25d09b5517612b8214a87b13e40a5543187f203c439c53ef81fe02ea2ebc6b90bad4f5641f8822a783102cb3c53658976133c351531389be043409c530f8dba0cca92dc1c926b9494e02681590e89493610a9365042d0aae13b82ab269948fe2e78218a3eb09348c6c1650e8946260b286dd0a4d461e01f87e70e8a00341dc4755a8ce1d528acc2e3024d43ee9cb860aa0db06a47614fbf8f621e3a7dac25f24993c9608184909c3703fca18481fa57e08ca3f7c2d100691ade0fa94748be303e424445db890e15543964525a92e135426993c10a1d130e0b4931286430b34190930f067d10cea9083b888331be49ea43d9882e10ca1dec40107c10ad6042945c855b0ad431d82ac876f195ca9643a786921adc31a8712851b150c2a284a90ae50a2e7df84df1f690a061ca8306840f0d7452141e5895e15120c3c6a729fd04fe7df91fb08ce47d208cc56524a504560a9947a8197540c09640c190461492034c0c10116021c06584dd051a01a41f78119231101a6065813f022a41b408890090182021c0348107030e4624028919103ca56cc40f964121f5079608a906d0222402485b80c1031243ec8c781c50b0a4f0a0c3c0cb09ba0792065c1870196462408a906d0a0646420c3c0310182022c065828a8233045483680c1011600c408c919307fa59ba08cc031022a41b408c81170502462c033813f0222402485b80c10106041c014825504b609848ac913122fa0b8c1d3918d024a1dac3a987992b920edcb2d83f51e4a50c48c340cb822a41b406080870116386470d80cb07de0fac8c691870986595c27c94ca819704fc08a906d0222402485b80c1010600a40658189031e43ec8c78f252caa58748c382072315032e8c8811520da0444804803b00d2014409f80c101964564127913104a645f485b95d90ed64b9c0418029103e43ec0e283bd030e176c8c543bd822a41b4088900900d204fc3b5876d0f921e643b287850182032c8ac825322fa093c89882e304aa464c1ec83d3002e083c2fd833481970304041802901963e5406a811520da07248c840cb822a41b406583bd01c258fc87d43bd834a045483690b7012e014409f8111201200ec03487450eba57cc8c240cb822a41b40889009216e03040418029077a061c8c591910196062420c90fa8197045483690b700a204fc08890090076030403485db21f658d407092e70e8a1e3c3a8875d0196078a2edc0c10b1e4f0a1dec11520da014409f8111201200ec03483bd002e0f4c3c2873901c2))))) (q (q (q (ReplayFast.packedGroup 6 0x22149e5571d8c9653ea93fc10b02b649fab10d6210e49525e9db863b0e492156a4b8854ae374ddc124824b0dc14d7e328867b0ce24d7c9905419a542506438d88310cf64c82b14c40f2c515c662b3936aae2f21fc9455715883e5c4e332938eae231ae42e9446d900e11b2988c23b262152663ba87a129315c3e04880c6ae1b1024023805301ee136ab85d36b0b624e7493a9374ad2710bc0549692a5ab4b5405c57098052020409657078a324e6ab64d23b06c60824b648882ae0b125496055ffabfe210642093caa5b3152496c570383024a32b80c3b3023a1362b7fc35d2dce1bfab4ac41b1069516611d9458aca31a7cb4a44b18dde12c2b0bc6592ca1579613c9616a61f093498753a981c657929ced39d0d724ea2b6ac6cb2da9178e36485e2a817193ca0555d583f25752ae8c03d2ba15bf60418614adf717ec64b47cd8f9a4f5a90bc7b70fda0ba490b86e4adf3103424445f38daa17ca551c37706ea2a8a313c82d1066219c947862706891c66329871886ab0d5459c56f783f608dab7ac56719095bce3938c72ade357e49aa465b8cb6522ab77d2af10a55bb61ba8aa0aceb195cb3a47fd8ffa15e2b75c727150d522e1b8948aadd320e42bc56e7a5fe4cc29ebc2cd06ee4f5ab70c54115115b6e1ba8b3eacc3532c0a35331859a4cc2a06c1092819481e90386332429554e1d483caa90348dc9579552a82b15d4396488182b22202595c6bd09a213541e28b2a8a831504a40835f282a2862af6c1f5247d550e32896608a831b1c1bc85412dc2223c91b8a872d722cca9d4d3a926d550561ae9480a7cf18e42314c578d5657b22a0c54129da0de4363954327ce293c50c8c5714b54f9e9f39542a46750549195543adb629c4aa18b24a7cf0de436382cd030248f49f356e58cca3142b6fc17d15b15b6e2a096578946153c90a86330a89550e1ad96e2a98f11c45cb4c578cca5b54a518c571125528eb2b96d4a7cf0d1c31186292945315e33f963c965704ac0464b17876613622e1c6a90c9a170a388c41f29611a163428afb06ae2862342c35506b628a22a0cb2b06a61b1ca408685298e2cac1a98379059a1b1c2a0948128fa1a1458e8665253e224c4478895100248dc39e93e725da2c5c2388a1d0e2248a2595c3532dc515063428353290215041a98b2b04d6315ca6c454186a61b1ca4086850a82550ca63c379163a199494f888f246e531aaa1c35329021a1413596df29b1150636383530d0a5204b7182cd0a92128caa1855d0a81225e94788970faa20c424a929f0c4214eaa63c353298e5b6c50e56d38db24a02aa1c3532a862872b48d28109ad520636386a72da551660f99481041d503e2a7960ea5b31574b074711831615f2342c35306e21a1435596e48d0b0dc41a98379059a1b1ca2c87ed0f6e1a1424992d90d6a5b9419395ed05d60ba437185f9023a080428a84d509ae1c442aa83b32d22503c981888f246e4f9c59281811431503e36382cd06f251f413594c7041253643e98a8118821884400940eadc75b8ca6352d986a61b1c1bc82cd0d0a124ca2c87ed0f6e153c35a96e7064e0bac371811d25b15b9e1b883532dcb5b941358afaadcb5b74a6c5635830258d2b71d28f112e4c0ab21c1812c855b8694f96df8cca317ab6ec66517395b6e1bc93e7298e060459356d58cca4a7aaa1ca992a862c72b69c2cd06f251f437f96d32da94ee69dc87d4adb31b6433685f4aac7020cab156d78db20f6c284569d8956108cb4e80348783196421180350782116a18fc327063d5b56a3e93a4ada721f4311921311154e660be939895af060456b56d1911e5b3e39d93caad9b0b341a356cb8f9a0cfa38cc35d0e315b263db82e8ad8f097493956c581020b129f9c5a927e64f2ab61c88327f55b063328c54ad7f015402981ca8347068c44156bd86d6127ab5dc69f25915ae61ad94c6ad6f09aca6c56b5828607ac0e75607a996053a40cd60710311f5e3eb8346ad6712a4a7885632c41315e3328c56ad630d8c9d256af82d6052ab56c7cf055d554eaa98346a60f220c43e886725ae4c1ab55c2d7243158f6378826b105504662128551023120ae20b963c8a2315944158510a547159ca84448d90aa123495156838dde1c5c4489683111d5aa616582eead4f0e546e056858cb65a12aa1c6652a85515e1be866704da515aaa1c17d06fe550c94f56a58e4e3242b51c867105a14d2b50c6450565597e20f965ead3f199c0c3569d87ba0f041d8569b8cca1c5a42bc5ab10ad178e32f85e2a5f70d74135865325f55a6644393faaa570924a95485d86b22172b4bc25105895a5634585b124e20c12b49c09d1e6d5a4635985d2813b02e404e8544ad1f1b5c351527d8aca49f238cc26b0e315a3617986a2ad1712a42b18546a54b159425486f7255a4a92b44c04500860c2ab43c66f29e31b5ca78560182ce580242cc65f10b15a162a88712ad07219c95793068d0b1bb434244afa5ea12bc2a25657891a4b02a2cc7d12cad1a16a2c868510ce4a3cb2bc89129c951663139458a97302f4150485da9722172258c5ab083e215a22bc56708ad12be25784b12cae191a90bc2010d66485ab40c19b1dd159fe1ee95128be719ac2f9567ba3961c3c8fc56778dae19bcb3b56798cae1762b3bc5690e4959d602380450bb159ce36b850890db03d44365671884a) (ReplayFast.packedGroup 6 0x559c6d054a39d1e39ec2188ce2a7b303cc04653b984aa4af29c7c5b10b660214041860ea69316cc2da9736a63f044490753038b6216dcacc52a39be616f4742524f8d3a1a2c921c40909a9452600794aa977b0b841719148976b10342474bb1977a2ec42fd8bb4a3f71af4b449348908f039c0ad819503c1178e28783cd25f2211c2f151f7a1e244141428f0ca18b12849664f3584f6035c0e541a383461bfa790c495278d32868fe8fc108ce47da64fc6d709522a1264cc4712dd2320e957873b264219d49b44c7180ee01cc2984c5d8d8253a462248798d8621e2622c66529b9308e33586d52cb92fd620f938e96b306b48918467224d2cc6022961295d33c8479a8253045d2a1602a80590a2527ae0548c4893d31524b074897a6d6301222bc4570d2a1a84b10484f862a08a2404c059101120f607a9563073d1fee2588c830232493a2a8c5510e590d061b696850d1e0d3a08cc119184612c464189eb13d254245988119184612c4641834113d627a4542883d15d24a8c2888ca118ba31c433292f10d96534c3fd483d950a0d0408c8c23015e07645988a8501520d04217857518ba121c2388f4b285e449a0edc35b01524ee49e84119909e12c4641854f0232311444b81db194212c464183410aea3174243847123fa1594574837f23c10466542884f0962320c44b81db19420464574837f107a223c91b92431661213e0ed884e912f225c2588c83112620045988a85249e0d049788c5c912f076c6508c7126a63172427d415068119f62ba8471090e47ea0edc727193e12c46418c5d109e2de433794f118e231740ed84b119065d6457485672942326454288970cf9213e5fa837503b612c464196b316b2159c42742a1a5e6580c1504b5998e22fd414994a119320f4411191df22ea0f9c019823683830b340e041dba606076c5bc84b119060d042ba85630ace2ba462e837b018a3dec9ae80d921ae03d415a909f0aee43620edc4b119060d042ba829316624c0c2b38ae918ba2d6486281db25da121a862c4b119060d04238924e83b70d0486b90cd06ee0e4c1ca838f2176428486280ed03b6092498f53038962320c1a0857518ba4f642129302a7b312c464184a30a8d4c0e622848708e2439a927d2ed18892d661ad8a84912f0d042588c83110a201c3069756909f5d6457444b1909e1c9c64f84b11062221c5429765112d19f61af88968963213c5ac8c23150a493c0bf95e515d22cc4a51865306ce4b7ca508b7917ea326411b8267044645b433e84b110f92d66542871118b9213e5428ca1109e308c9818b59193e2a144278c2303023284bae853727b219ec91e5303909e308c6508831112a4c0c5fa53d986a60dc459893d9176d4f461ad93d0909f5d0c64f975f194220f4447873b0cfa5c845bc8bf51662213c911974aae875d7c54297432ecb0d9c598575f99425d7c5bc838317e95d7eb908ca0aebb14e420d974ba9da3112b90d2e106da2cc464f86532e41597e37794e10cfe597a258d2d72946528464c84b118b95d0e650883d252e225aa51c56918e25c1462e467d86a60db41b58c9f176e2cc432986af0dfd0d06646834115090d0e1ae826b06fa199c33e4341aebe5d74ba18c832946308c0c0835f06820de45fa4341a946308cbb2883310624a3c44383430682186cba55765ae86493c6415703ae9a20c4b815755a5ae19fc96054a3aebe2fd4a51872b193e1b34ba18c83150a5d5462e54a3aebe528cbae57618ca65ac2a51cb7917ea0e0c366974319065d8433a94a318b95d865bc976117e95d8e32983670dfd5d86963888f0e7626dc59857438a925d0abafc72919415d0eba1975d8e56327aba1c7291942583c2ae8ae92e86308c4308a84ae8727ac4f497430d5e2edc1b5920cae872a1459883670ca61ca4650960f18ba19942ac974318e15d6e1b194feaeb305f45425757a6d6311244bc8970e054fb61bb93ecaeab19949fe8bb706ca1cfaba9c22101a552060d48fae912f194c598483d907a2fd2311c495112e52041a3888f0c464a7aba8c6d90c255d3e20083e2a52b1b3c94a56698dee59a42a352ad8d7a1bdc25485630dae4ab4b455239a4725b5295cc5a90c964ae4918443b90fa1c0a21ac43b0c3210d2a2ac5b30b62184233ec67d2e9e19dca2a574fa53e19c433e54e58d9a5392ba6c35d0ca609ac3ea888703021bfc33b8344ae9719dc37f43ad8bee17d41d695f48baf0f0c35c82152c1a175c3198613080a0ec2ba4c26106715d1e12d8216ae8b52f490c834d0d1e1a5416b86350c7609ecb069513075200d2885cf310316442a94ac66125295d0e36594feacab1bdcb2a573fae7e1bfaba0c6bd008a010c184573fa5fe0d12187c4e325b60f5418794a50269017e3b4873300be0482a00c18328025cf63418536ae774bfc91857398d8a0f4433085dea7330d7c9cc52358d8a48d2b9bc40507c15c8e2d49722ae6b020c069573382fa0d12420c64b10821702b98c36b069d5cb6b969308ae5f17e41e685f2ae5b21fc9e553b383b24ecab95c1690a19177e2fd85deae531994b688716a7634b5c9d856e590fa486cb728716ae4f3094b92c54117ed5c8e32782b893ff0e1c1c189fe960f0d6c58352a98a8228ea5acc18125512d3e5a7837916b146fe2b389bc903346fc8a244e9903213a2b90d2b518b9070609981c0ae3f)) (q (ReplayFast.packedGroup 6 0x523200bc38b1b72005c3a78d8b017e337c0c787f1072e38823f8c0e91ce656a21c5cd8b017e337c00b874f02b656aca5a8e730716394a05fcd8b02164ca405f80170ece4d2c6dc957d02b6048416d95351bca495c3f882472ed63a32994c04f26514d2e1cb8e2129124d2ca5ac10b002e1d9c0c8812105b60b94a9a8de4a91305d405f80ff0082005c3ca815f02a63a046b0840d24ca130c70382591bca0e3472982832af11fc66c5810b002e1d9c6dc957d02b6048416d95351bca0b9472987f107170e2c71047f19b72056c6c5803b01da1d143ae87f11a2e41b414b9329aa3a381a3f8c041023a1a7434f85b70b6a014c04c803502364ca474440bf807602fca8e8e0718561fc4710839b1b72056c736823d009e0a549bb534b871a394a739c5b10b6e0a14a288de48fe30e2c2db85b12b32379400b87671ca60b946c5810b032204840ad87f09ba716c42db8216985739f407880e501d6388468b8b7519bd02fe1f48e72802f547401d8e07009e30ac6b081531ba6495c3a08017291239f200bc0171c0e30ac6b081531ba600ec02792570e8204249a5829301ba1dcc20684011d0239ecadb81a5017e036468b40179c0e30ac6b081531ba600ec02792570e82522400b8e7ca91303c40778e210fe30e5c6dc40179856495c6b08e070f3e1fc49a5840d0802103c7408e7b1d1a137ca5a85dd002e0f5a9a5ce07185635843b986910d3e1a5c2d9868b2c263a04aad934b1cf6551ca4456139c0e30ac6b0877302f2584c26e8e890b0e14c2b09c10902a604e4aa3c31b1cd9495e2d985b507d239ccbb58e8d07e20f8473d4e738b6216cc7394c2b985639b2739d387265d30ae7038c2b052a0e647104c2b9c0e1eb41cc8e21047a30ac73e80f1057930ae70383991c4208f4027803b0b66495c7468c2b1ce61d040768e009ce7056c700c39b1b71374e120959b1d19358e02782410e81356e0e2814c98570fa4bb983f1183f559c73d4b9587d25d949974b7581324d525aec2b72f1e0aca59fc5b30b6e0a4c14e82371c0d2bbe7258df705be39aa571c0e101da3422562c65f165d2ac62fd87fa95475c84bc581a7035233da54dc18925d10d56558835515362b8c56297832f1a2a8a571cab10526584c739835318552a6e1aa961317f2358c31f869f06224b24bc043559562584c7398bf91ac65df431b863f06760d5454d821f06220abc1c98e3895372a6cb098e7306765df46b18bf906aa2b14bc78637156218fc1598373073e38e40e183131ab52b1655886370c7e2b141574ab18b6e584c2d8821b17f2358c2d9823715c6374c558833b06ea5e14b6d4ae38b6e584c2d8821b17f2358cbbe83111bb62bbc2d98bf91ac618fc34f92c916b92ac62d985b7046e584c2d8821b17f2358c31f869f1ba64b24b6d8ab104122c4a562c3931c012ac660f837516e92a8e6b196132df62fe4bbe85b10b662e546108c1f2efe551a54dc5b11ac62fe459f8ae32c265df4b5d8ab1158a2a8cb7d8a9aad77358cb098b3f17f20ddc5ca97892f012b8e60f837715c52cfe31f96ba95df5e1459f4a9b953608246ed832715dd5bee31b863f0b661f3ca2982aeac27566cbbe8d630b6616dcb09823717f25becbc85613aefa18dc31f869f0b6616dc34582932ef60abc15982330f9e5e0c11c83052ad20e545fc8d632efa5de4b7d96131b3a33cc6e78093050a062c422577baefa0e4cb2855479c96551c189977aaf032c4c2d88c1f2efa16dc10d97811729594631b863f0d3e1a2cb28830526060aba739cbf91ac65df42d885b31ce60dc430596fb2ca25e4672583111c21584e6ed8df706225e0c6e94e738b6e16c410d8bf91ac65df42d9860b2df6392c1888e112f1e584c3878eb09b6b39cc6da578f8b6616dc1288232aa9355246d6578d8d3e5092bc5cd4b036633fabc4c32718515e1e3258c96ad9709acb65578596ea082457b57838b6616dc993c255046538ee34f85b10b6e1a2cacc830498571a7c1aa937d15ee28841b08b3e86ab4c9c6158355177d358e2d885b30c165bec73b4d519aa235c42ee8d629c0718dc31f82ae9abb38ec70183151ab95526aa48da4af0308246ed577f8bf630a2bbed6fb2ef92d761ba8c2104462d72bbec69f071e18fc1a7863707325474157959b1c2239ac71a8e77052a2d7419e8d9c9493292450f577baa4a35c2bbccda91afa333c0c58a88aeeb5dd46de56fb8b6216cc3fd96fb19395106a2083fd07f63a6aa20d4411d515dde1f883ef1d51552e2d885b52a955dd66d285dd1b9d5dce1fb83fd1d015dc66f295c91c0d54762d985b72a395dbe2d985b507c15db6a558dceadb75b6c5ca576b8b6216cc207938694935dac615836714915dae1ae835b151d5da62089764a12f425cbb3c1950316349abb2c25f28a95d7e6f68cc708623792baec63d0b6218bc2da95a508c20f2abaccda9050636c2993d32706c60d745ca57438b6216cc1309742aeaf54041e5574b99ae394c2188e5aae87102c3085385a7164e12b9bccc31b520a146d057219a8e33ec0d68d74add335e46be8285197d425e84b8d28ad0b1044a2a5613ac2638d2b10ce2f1be60a146764de1848a09246eb4d339bc238ec1718d32ac271a2c34f83051c9637dc73582df05062bf2b07c24901da0afab01c44b0795559e2d985b509ee0f8aa74c51509ad534e2a983caa957) (q (ReplayFast.packedGroup 6 0xf162658dc6866f005c19b83c509961dd41ca895b92b606440c78cd692b732dc0c98d308eeb32fc00b83c50996349c0cd83951b09162e2c2941c878b02f402385b325020f1403b840b0812493c90781070222022c1ce95571bf6162c6cb43c58c7a16c431785b50796118408183c50b42123a1e2c62f0c7a16c42da83cb08c2040c1f185b325021a7402580bd008e1a2c26a83c500ea08e490781070222162c6c98cbf1b1a351c1f7803901be056426f87390e8e1dc42ba92912b6d162e0258e9519da3a946b6803901be0fbc0d9815926e256da1e2c69d0c5e18f42d885b50796118408183e30b664a042a2804709860f14046955b1b2e3a547528d6d09be2aec4cf818112b50f8e023869d0b6216d4044808700e602040bb83e307950cde00b85b32502005c68b8db9002e03ec6c58d3701f616c42da8337098a10242c58177079650740f88d61034a039429884dd1b2e35046b694452492216a1f1cb2b07890cdea178d6101f6365c7528775066e2b9c0b7859103e10cdea178d611b2e3a943ba80fb066e0f8c1e2c69d0d160f1426a816f2c1604b21f1c59127850cde7588d37285e35846cb8ea50eea0fb407d833707c51dd60d281c50b8e35b43ae810d0eea56da19bc239010e0b6c75281f10aea0cdc724956f25c52aee31f869f2e610f8e6cb869d0c7a151431f869f2e620f8c348869d180e06040bf850f038a2aea603cea507c606040bf8c071576137c0e28d6c87c73ac42d985b707c6313a6dcc01701f63ab46c5c455017534de66f8d371b1e0e5472d81911a76132c74e4d6199be115474e4d378b664a042338d179b1a345c2658e949a2f34e40c883951cad337e2d885b5080e580a420c6ad108131f6aa58dc6985705dc0f84b7987fe5dba59fc0fb03e12b9e34e85b10b6a1a2c205975695ab160c387855687c717741198e0e802f3a141f1801695a31a4434e805500b2143a566c10d026d2b260298fe489630a64ac24017802e12c47428a758a9e1cb2537c173081a14c200bce890962158c2d980171a6e159cb008d611cda29bc6dc81af15ca16cc74484b10ac6159c2da83e71cf639b400b8d372c0235845378db9035e29d42d88ac915a217ec3058e8c959316cc2da83e71cf629d400b8d372c0235842d884df07a23a0456481730a6217ec2088e8c94eb2b9c56a83d1159929be7448e6d0962158c00b8d370ace18dc31f816f073a07c41cd938f01ea0ad471f8e8d1a2e0acc7408b3f0dba2de2258c7fb0b6216cc30584b11d1a29bc74086dd1c7e30acaac8e850e4e0e6c1c785571b72394c2278a7498573a345378e811cfa1b7471f8c1f0aee380260fc5b10b6655b2258c4b10e5a16cc2d8860b1d1a55647428c2b183e3a046dc86dd073638fa63cc111254d31de05a845e8b83015498f44b189621702615c017098234da53ac19919bd29be00b8d3709823a12511c6910d3a15c42b58a138392143a307c2db2a49170600b8d371d0a284c2ab84c11d0217045118db90c1e15dc73e844f19be062c6c5460f942616c42d98c7718f231f4356864b0c1e4f2a511c0171a6e3a1450985571d1218f4317816f084207c4a0e81c71a2e39b46b086370c7e0e741cd8e21056638fc14c8313168d17065098a750b6229b432586ad0b6629bc9e58885108617042fd8a729427288c509863f0d3e362c1b88e6d2592394c19e8a4094473a1460f8db91856337c6c581931445307e60f8d8a9bcb113c9f74c2b8aaa50ba60fc18d14471c3c7294a13942616c453685b71446086c1048de48e271a2c1ca87128fe30c4ca95460f910a210c2e085fb191904e62d985b52e9d005e3078139002e55f21f1c5831d11005e00b859d1d09005e3f88cdf01f6047434e868b002e07c4140c17709ad005e3f88cdf0082307c08e86370d3a18fc34f85b30b6e16d400b8057046e0acc04c81c32875005e60f8e21002e38fc73683e3023a1a7c3458e071c060a54188828116751fc63078139032a36e40cd87f0983f0e74307957d0271183e00b8e3f0492091471093031bc904e630780171c7e057460f8d6102120f8c0908c2b02710f8e00b8e3f0b6216dc16d8e72827304240268e7d002e38fc0ae803b0b6616d43b2876b0ee24b9c1f4932f07da39ec1f184dd02720c54bc18e06983f307c3b580171c7e05742d885b724b637946c5810b02420b6c10d525b983e1dac00b8e3f2bb2362a60fc60f1856307a92bc251054a4af260fc03b0c1e39f460f80171c7e0574973804f1c0e005c71f85b124ae0c346f282e3114d495e08e869f0b661a2c3e78308983f0fa41fc83ed183e3a02307cd8b0216005c71f815d0c1e0b6c090876d0f92047434f868b061216cc3e78e072b2e39b23a9c16d09e614c2307cd8b0216005c71f860f02ba495c090876b0ece1ec43c587531b724d2c71080ed03c2069c0d48e891ac2345c92d948985260af29a5c0172606362c0858e3f02ba495c090876d0f921dac3cc860f0b660cd4acd978f1d1a55d4bb84753873a4d2c6f28d8b0216005c71f815d24ae04843b587531c42522466f8285265152269f7844f1d094d2e6c5810b002e38fc0ae925702421db43e485b126060c347108e0724c60c447365329812603a40555257802e38fc2d885b71ce70b8c10d8de48fe30e54729460f8b6216cc11c824d1d1a103c307438b8b6216dcba340bf8496) (ReplayFast.packedGroup 6 0x16c42da83cb085e0c1c67480bd01ce353c3a78b7900723aa46038c11287e382c68d8d629a9f02b40498d929a3733a42d994bb16460be4ac58e5f1be20a2450b4c0795ce0c1c6748b7918223aa47488051017a039c01c85b10b6a005c20383cb085e1a7434584d5008e015c6a78d1f01f2495c6c98e2b0126092c0568c070ea2549468d8b2a9a9f039c01c85b30b6e04f43a882331a3708e41298b2329192de65bc801695cf3a9405e8e9d002e16c42da862f060e18f423083cb07d255540b18ae70a424c743c6953d01de07a2573c0bd1d3a005c2d885b50c5e0c1c31e846107960ffc20583e9011602243ba8eb115ce093472485b30b6e562c119820a98f3331cac58cd295cf137463c95550b6216dc573803914ce562c10c8cd305b61b749714c79ac225582573c16301de555497388230a4e5564ad7838f2add0c1e05e801719be0c1c55dc0ef1d390c1e34e868b060e13521f1c0bd1b2e06246a04307802e337c55d80bd2aaa0c1cac583e32a4a2b9c05e94bb2882555400b8eb11a360e3c63c4d1b8b66364c6bc8d47007a091c026874709ba137c43d8d8c87c70c1c05e82f907c6345e6cb8c79831a398a1f1cabb2b1a0c1cac5801719be2aec05e95552ab20f8a52cc05518f10f8e00b8cdf288202f402385b70b6a3aa41f1816300aa044452c80350132348a183cabb060e3ac2573d58d2ab20f8e05e80170b6635c41f1932b09ba21ea55dc0170b664a0474a8ea5002e102c57380bd19be555455d945507de01440b1823904b6097c6be8d79007a54ec3a381a509ba137cb008d4695773a941f78051017a058c00b840b15ce337caaa8d17031a398c6dc8df3007a515411c92e70e8e1e3c26e8abb03ce0694b004d1787de014405e8163002e102c66f8d1b28aa08e412d8d171bd9346e1f78051017a058c2d885b5002e102c1e5842f0b6612044078811263a1e4430893c10a42078c11c84dd09be06943a29601007a353a68bc03d2645344e0d485c698fb3efc15d4c6781da039c6674c07980e1d043a780ad19d93046bbb8e9107fa3a62603c16302aa35a25dbc4df0e8d2d2e028804f1c112c8e0b18b1f82c23912533c03d0072331a52cc04b017a005c2d981a914b2078c14987890f1e1d649408a6725ce00f46f685c71bd1299e11c92bd041529660d4965b20d917060778d1a87c736747508d712c960f1675495c11d310c1eab787fa817b005c1e285c1017a296407a8053008e1a7c2d985b70b6a1a2c1f1839514ce1314204839d0b46023468b839b180e0c1c01a8b1f01a208dc1314a67872a0f8c07a8a6703e216941cd863d0c5e516c06c80d508c25944014812d0ee9299e1ca86910c7a1a742d985450386071c286887b1ade0e6c34f863f069e2c8c5338c67182206046cb4b23aade3ac252cc3c5017a170400b839507360e74265869f0d160c1c58f959f0eda29646a14b1f8b6216dc10d4a599cd638d46fb9569050633cc0cd8a088edb16ccaca9575176d02f62e083c5017a005c52c8d21097a347c67a8d230d3e1a2c1ca839b1a1e0c1c68582e12b41170605e80170b8229643b64881821a220252cc4cb1a411db600b80bd0b821db420597651a125d0c68585b10b6a17e431b869d0c7e1a2c26a95a51a260acc9dc8d05052a0c445a8884116951db625e8d208b83005c20597650b6216d41e583c5008e18dc31e863f0c5e014c07a8a59163e170425e817708c24bbc60f809904aa0abc06945c1802e0f1452c8b1f08165d942d885f90d221a742db868b15ce1354bae859d2e8e2c8c9e181c3038e14342e0876c9647005c20594548edb35bc678876d1c660a146fa4b1f881616c42da83cb0c7a18bc265956908c129661e280f5002e102c2d2848e8edb2c7c4208b22878b02f400b8cff14b2102cbb2974318fa005c05e8cff078a296420594551b5a36a41248dbf01e234a40ae803b0b6a16c420583cb00a6011c31e862f0b6e095412d8da51b423a5c0278d8b1b8612f42308099006a041c092876b0eda4b9cae6926d062a559c6a54d8b809e36a40788d29007614541fc8ae71b164c4252ccc7d078a373c6df83fb1a52296466180eb1cae38840ae815f1b5a5c346e14e219c42368492b8da5009e373c123803d0e821d9ca328d749caf296471097371986425c50c4a5994b23e0a710cdc71b9e38846d684bd1ca7370c71fc6dd0ff538862d885b728a1381e22a8f829c0309849394db985fe55426c5c5b10b6e5d1cb9b4d618b6216d420594d2983f16dc2da8053013200d4603c69d0d3e070c08d48af983e32322e0c0f50d221a742d9887b0a1a070c0b481f0866f0ffca6940bd802e0cdc60380bd002e17042d992810b62182caac87539d42119c74c45ff915e234c2a088aa8b83005c20385a50a47040c24740bd8b664a0402386910d3a16c42da8dbd08ce36fc6e584072a96337c1e58cc3085e00e406f813d0ea21da498e8753098a370c1f780bd1a96143c26f925302b2298c11c85230bfe51546e740bd817a17023a9c69d0d1634a426a81150b0e1d4c6a54a5988aa371a52bca5914ae17ec52e4d37a5023a3a3b0c7a50ec134c60db8cda9a2f0f8c0f84c4f87de4632603c33714b5157e2af856903e12aee75284df1ad9267e1ae86fe8eeb1a742d885b50d16490c1e54337802e0cdc3ba8dc70b6216d422a83cb010a02ea3baccc3212e)))) (q (q (ReplayFast.packedGroup 6 0x2f42d88527108229dc19b874c8a4f16d42d880170162001420595a51ac2552c05e8a7f0a4e1d362bb8e26866f02f400b80b12a9616c42da800508160f2c22a8a7d085e35842d988c314ee22fc19b4527817a005c058954b0b6216d4002840b0796115453e842f2b4a35842d988d911aa29fc19bc5771c863394124830707de34da105d783000904f62d885b7042e375a002c005047204f42d885b7042e54741054005802e02c426580051a7a02f4ada813d16f211ec00b80b12a963a6c07794410e9a364a183c0170162552c05e84cb2b6a55fc3a081950e9e02b400795b2800b005c058954b017a0cdc05e8005027a005c058954b28822de423d8163060e1d34adf4307817a001400b80b12a96132cabf4005827a005c058954b28822de423d8307017a058c1918005085e132c3b487630a4e1d143a3878d09ba1f7c65b8d252ece078c0d294ee8fbf11ec0b1874d197e5d9caac47638162005caa59441027a2de42da85b1000a10bc265876911a20f2c044808508f602f40b18f83016e00a4047876300761d343a287471b1a33ec3ae84dd09be578c6a381a502911d8e69c8d2719ea119c689847f8ec6204423f4769802e552c05e85c11f0629f2002c0170162552c05e83370162005caa59441027a0c1c5bc800508f602f40b183230fbe25e429387690e8201bc3a788110bfa552c2408d8e8ed311ec05e81630646149c03788110ed125e600b954b0996115469d8d3908ce3e0c67a47df8162005caa59441027a2de423d80bd02c600ec0378811090223423b4c0172a96120467245fd831658b2293c03b007a00e463c8cb688f754745a54005817a058c00b85b10bfa234423d880f0ed24c742938005099634e4a548d8c800b1f7ca46800507aa17ec4e1855312f1234605e8163002e552c74780511b1e1d342658d3a8e9b06244ea45fd802e552c05e833781ba170453e80992c9d0c1e00b85b325023a6402880bd002e02c4aa58ea101de058ca2084cb1a8600ec2fe413d802e02c4aa59441017a16c42da8b23066e0c1c09e8ea119e603bc26584551a860f2c01d83ff1d3201442fec7410ece52a46ce413d802e02c419b8307017a2c8caa594410b6216d4265813d1c86334c69680ef08aa00ec1e583ff1c8201443a087672952360209ec0170162552c265813d066e0c1c05e8b2328821d3405880170996552c05e88d11d3634f407785fd0e8256fc3b394a891a302c400b84cb2a9602f40eb86dd11a215dcabf8ce508aa3e0cabd95bf0b82275608595b291a302c400b84cb2a9602f42fe8c8d01de17042a98f8319c904f62d885b3007634f436e813c8e9b005c0588337060e16c42d9804b0e9a1b744ec8ab113c91d366748e071a3d17f605e874100de1d9c40991891a7a52a46c943378b6216dc11c8337049a091c10b8dda866f08e42d985b71c9608fc1198e10860f0c1c05e80e7002e02c4aa59441066e17f426595e91a8517f605e818b1b390cde05e83370bfa062c6c045fd802e02c4aa58337060e02f40738039164651042fe944f1c810cde18380bd1646005c058954b28821d3419b84cb1a790cde05e80e70072005c2d885b50dba323419b84cb261a014469c474d860e02f407380391646005c058954b288206542fe874d0dba2344991474d8e9a3a422fec5b10b6a0ffc1e5855314f10c1e05e8b23002e02c4aa594410b663a9cac483072afe17f4722824d0e9a3a4443d8503295e35a23a6c24d017a065407380390b6216dc02887410ece049c8ac82db043637c22fec0bd002e02c4aa59589060e55fc59194410aee390c12680bd032a005c058954b01ce16ccadf8d370216586a183c017099602c605e83072a7a02c209ec9e315622752058d59b15ce0c1c2d985b7027a020c0828233016104f605e874d02c616c42da801715ce101c1e5842f060e16cc2db85fd18ce04f4119823919da38bc533955b10f63044ab08d7894cf02f41838ae70b6216d400b840707961d34345813d19da16cc3e78a670b6e08cc11c8087046e17f46338163085e1a7426a8047022229640a3808f01a202b46be8d1a827b17f418380b199da37ec05e830718ce1d340b185b10b6a005c5738407079610bc34e868b09aa011c2d985b70072362caad887b18222d2c3a080b10e9e02b409e808f01262cac953812904365ba2595c0531a4117f63a683070b6216ccbc78b2b00aa016456888c7118a22e46a883c509be17f46f68ce296575e3c00b8ae7080e16c42da83cb060e011c5958ced1bdb5e3c05e874d02c616c42da801715ce101c1e5842f0d3a1a2c26a85b30072039c6c5955b10f630445a587410e9e02b40498d969b1702f4073803902c6005c0238a59011e02b43a78eb11c1e0ff46b14d1b9a364c92595c69d0b6216dc11c820b165608626bcc0390b6202c43a282850ea249c4b168d789afb16cc028804b250234626a7c24b048609246fb958b1c95346e00b85b325023042603c01104491d362d885b5002e2b9c20383cb085e1a7434584d5060e02f467480e71a9e1d343ac8c072eca38ac6be8d1f01ce5e0c70582972e1e06940d68d1a9afb2b9c00b8407180e1a7434584d50b6216d41e5842f060e33a405e80e71a9e1d3c3c5805301f2364c6be8d8b02a22c8c6dcc26125dd362e93d80bc9afb06940d38d1b8f0635a2603c69d0d16005c573840709aa) (ReplayFast.packedGroup 6 0x49e02085b70b6a2b22031c12700c60cdc09c80e901be342400b8da901ba0ef40b781f1038e38ca1dec0050766561a09cc3bd066e0a0409c8127002e00141d985b10b6604941f1978f072e352c6e18dcf2eea36f426f8c6b2956562c84b8a6287c70ef40928337050204e400b978f07c60e746d685b31b86373cbba86dd17e50f8ebc7839d2a910a06348869d0502143a1dec3bd024d0cde0938337077b03ac00b8dbf01d20e747134337881a018c06e848e80c7049c00b8063066e16842c98dc6866f03ac00b85a31b7d018e09380eb002e1a4434e80630a1e143409e85911b7d018e0938017066e0ef41f180631a96166c6b643e39b86166c75240638aea03a406f801700c6019c00285a519fe36a46de812524ae0e8c26f977507ae1e1440e8520877b049c07580171b7e3a742c28e9e866f16cc2da83e685031004aad4127824e338c00b8cc3027a0cda0c2c16f03e1049e0938017198633c40c28cb5038e0a041de858519d90a0600283b30d3a1a2c14043bd802e330c06e81f0830b049c65d8185002e330c0718ccf196e018c1c88cbf19ae256c698940d05b60b94a298cc6830b039467280e3199e04946798017198632dc08480050746018c03384e1072232fc4ad8d31012e0454a4987650ed61df43f48185077616ec21b41279976049c00b8cc301ba0ef419bcce501e20e746674127824e33940788ccf002e0e746614127800a0e8c65d806300ce049c65a80e3199e04946798cbf021a34c409b87770fea0f5c2ee8762824f005c66180dd19e205bc0e3858f03e1005e03380dd000a039c0708017024e29f465a812524ae33cc665813d19c60e8c2ee8337197632fc08681a7077a0f5ca529564877b04f467184df19e233a42c38bb4866f039c0938cbf002e4c0c09380e7002e038465a92571996331c0028a7d024a33cc2de813d19c617742d885b319b606ac56f81c919e1049e093801716ea1702093c0172f1e03840938337027a34640028017024a348c2db85b12b32340c2de8d050bba0e6468f8d230b6216cc68586dd19250cde0708127027a34640028017024a348c2db85b12b32340c2de804101ba16cc206833719ee5e3c68285dd139e136c685831517d50cde206800501c2049c09e8d190746005c0928d230b6e16c4acc8d030b7a010403380dd00aa05b426d808d1a16094468285dd060e1fac1dd430783e6019c03287a50f361f9411495c9064e1812105c6cd059a188a09ec5b30b6a0ef2093cb75002d04962079764817b0e8c1e940b18f4604d200bc0ed01de2b8c6338e2701321ffc7174005802e02f41f18005066e319a002c017000a12f405e84c50eea10bc18380b10ed102fe11c824b048e04f2058c017000a0c1c05e8cdf016202fca54876b024e1d6c25e84092ace3a54028816d00aa056c01d80471d3a0fb468992e71a4208e49ec40b1802e337c05e830702b600ec1f18005097a02c43b58e9d1c5e35b40268ead114a3a541f692e70496092475897431c9102c605880bd060e056c01d83e3002e001425e85b11d3a38bc6b6804d0212045475681250416076445282db1d2a0fb423d92e70eee56e41c78e4905c60c546f9830d1c1d11ee2d885b70472090c10c8df2824f0c1c05e8767295202fe00b8005097a365a058c0bd060e056c01d83e3002e001425e84c50eea10bc0588cdf18ce55040938b790c221e2c3c6847b199e02fc6714611817a005c00284c5097a02c466f954107c6319c183815b03d1049e05e8017000a131425e80b119be55041f18c67060e056c308874d2c3202f400b8005098a12f4aa083e318ce0c1c0ad8775085e1d9c23d812719a60b6c1719551198d1d3605e8017000a131425e80b119be55041f18c67060e056c3ba842f19e611ecb0c461181625dac420447b8e9e1d9c8a480ac81631844420847b07c61d34058824d049638523a6c3fb0e9902c60588811060e57a405e447b8c22204400b8005097a13143ba80bd060e056c01d842f0b661d34461884107f622bc294887b08f64c2a461c3e3117f16cc2db8239046637ea420c017000a12f47584611902202f4183815b0076005c00284bd081216c42d98611047209549408b4b10821d1445f83ed1d3922fe00b8005097a3a52420c811002e001425e84c50eea10bc407874d09020fb474a481187c602f407780ed1c4d1f7e07681e887c70f8c00b8005097a13143ba842f017a0c1c3b4cced01ce365ca5494270bf91d8ebc78cca87c7005c00284bd098a350400b8005097a02f41f187631a42365c75694a9114a1d9474a87591a250f8e05e815b01fa005c66f80b1000a12f420484c5008e1a7434f80530132495c9538107023605b4ab3808d16963a5411c825f07c656cc1f683f11d411d3600b874d00091d8e00b800519be1d3625e8e9c87c7005c19bccdf000a12f455d80bc860f005c00284c5097a3502105c017000a12f405e81971cc502c600b8005097a13141f14005802e001420585b30b624b0c00b80052e86082c05e80170162552c2d885b5000a102c1e5845514fa10bc26595a51ac217e42d983371d3634f46748e451c1638ac01d81950492013c3a6830707da4a04748474d94ee210453f4337802e02c4002840b017a16c42da83cb08aa132cad2863f0d3e1a2c19b958328aa096c1848527a5920dca19bc0170162552c0028d610bf2)) (q (ReplayFast.packedGroup 6 0xed49f5887d243631144a093fd0a8225521dac043008e27044cb84a329d221ea134c01d00f6011403e8269076a24644cb820908e20ce42d09140876b00749f58885110621f442187b72436311448583630b8a25042d182c92a6509a64978939188a4a5c9f5409580c200dc00e87630d821d3404a8c45130e242c1d289970c0257fc35e8209125d025635488912da21fb491a8095121a26742508852812b5b4425183a510a62462030c03713661d343b18989003a0e944e586c12e5100de4e3841b0e9a19343b185a9003a1bb414980370efa226428a85190a3a147c456866508e23114449888f112a20044038835255e1cf491483d908d211ac04a93210a72489c0c580e7076a0144836849d0eba1d6c39987450e9e09a403048ad8086011c4cb89830d6a4d0244cc01d0ec6263c43dd22f24823112429c8931122210c3f686a90086011ca0586df0a2a135c3fcc6bd0d6a24e23bec01d256e242c00e8763278e1a0c95b877d0fd325542a089408efb1d8c9f588830f6e2214421874d003a09d4a12834d0d1e0b3c1a98601125e168ca9985c48ec7107408c897c8e9b007438a89d100be1cb2300c6c10086011c35393eb110621f43f692d70dbe48d428a84d70926128c25093211339107600e8715083a1cb22ddc66529fd11762a984d30b3e117220ec07b00860104023807f0d6a155426984d908ba1284a3f401d803a27d21d2c4a30086011c35a874c861f0824af9410f850e44da00ec72900f6010c022804700fe1c9c4f785bb083a128429884d3003a26b44c989bf2e0a20c444393cb13ae0c042ab401d8e4e27bc353841d094216ec00e8045061e26244c1898726c625cc180810e861f1c9c4f786a7083a12842dd8045061e26844d983a526c60c044bb430f8e4e27bc2dd830f083a124c02386a7003a011408785d90c9253ec4dc44e58a321b14371441d861e007403d8043008e01fc26b85312cee23da187c5bb0e4e27bc00e86a50d7223dcb3b83a5021e26b44c989d7061e26fa1d2c9a1136626244e2830f892a5c72087c8f72cee043c4da898b1346177ca7e410f8dd616a49e5888310fa221c40b87ed25ae1cf420e8983130e14643628495246a513442984e50af61b8c43386010bf60e940aa810f061d1076325841d137116ee39389ef003a010c02384a30ec6134c2dd84d70a9a23bc47a86a5113223ac9b4888510024bc446f476380f601fcb4385308e9b153c26c45bb8086011c25191bf0d0e135a20ed4fd1351052624a94e0803b1fe42ba87e9034a01ec021801d008e01fc20e853102921d3425184d70d0e1ae42dd807b00f206942ba81f1052601f403f848f0c2a2324021804103b23d4c77081b30ec51d36021804700f615d403f853109a601e40d281f10df60104022855706021d340ec877d137e267428c88419fe23c2c0c790a28efb06940ec857502fe15b4853474d919e22ec46088b70d4e192ca7e88b2883b01ec03c81a50ff215d40f882930086006c023807d00fe1284b4380d5083a135c34786b9284a123c30a88c9034a010c02081d91ea61d8c0be874d12b91d8e0258043008200dc0228fcf1dd2425485190a12152066c06f815f048e427421b83932131107633786d70e4a13bc00e81a52ba6145403c801b01aa5a1c25087f90aea1fa437d86f500860104022804700fe123c20e88410ec60c0422e85df272e12fc43d845f0c5e54a493a8399058e0c0c4b289050efa1c0c314887d25ae484c3ba9733117521ee33781a50036007c03e8645046658723bec9050e0621f444392d70e7a4bf42bd81d911751d8e03d8079034a1fe42ba81f10fd21bec02180470aae136435e86b90ec62414b154763915a1df43b148418cde0114023807d00fe0e4ca948373294e20469cb9382883b09d420e834c8ff30694337807900361fe413a8811072603541594811a5c21fe6394895f121e1fa43948c8d0d4e1c644a247e98e4e27ba3d1c1ab03523eaa3bec95308e225523bad2fd0c5250023b4c1b320c51d9e35084d88ecb1a1c34984d88ec75cb44b0455ba13e156c82c474d830205fc47347139fe6599485246239d9e3fac0c58fd68c23058480a45df8c96194c48845c18d4e53e22ddc079003646fc06a45a39282264c193892e8b43253c49c832713f5163e32996ca8b0f1aa42ef44e18b4643a225ac043008e14a4269405f8d6659d202ec0f72d2d016e63e81e6801b0ffcaa9400980b600340058009000e0174172819b00be539a118c0d7005a00ac04f80a10bde08c41f0447b852e0aea21bc3fb26ed0f8e0db8ec2872f020c043955d01690cde0d381552ae1049e25a84c70d45030e9548a8a80c70b8c8134019802e00646a580631aca03c41ce8d5480c7005c00c8d4b00c6030c227942e824b18bc38940c39ada006603180c327de113cab480191c5e038c69040c3818600661ce80188187030c00c8063008204e460f945a81870064031812501ba030c0b7869f0b6216dc3458127025a04e4acc83910609049600c8063024a049c1cb8139ab4e34240728e26824b018c06e80c3805202d200cc063002e04e400b8d75021a018c19b80171aea018c2d885b7024e33fc07180971b5256640928da12f1e04f400280171b7a0e8c6e7805d00ca00fc6d2977503e6006439887f90f3e576c0618226866f00a43ff8dc6827336fc072956919fd) (q (ReplayFast.packedGroup 6 0x522a012c02511f6009409f83b713f904fe0128995027e01cc038802300420e5405a88db025a25441c2933e827f0db44b6893706fe4b4444792372bde234a012c9c9105601cc011802511e2266449886b3076e0d4c40383390a3204fc4c2433986a6250c35586570d820ce2403c6ab0cae1b0428a89430673502419382c9242e2242012c6c1188a22443f6802511fa238435986ab06721454403433991c21aac4e48c4511221fb4360882b0672201e371832711c90ce603980230a3223cc09fc4a92aed00964e48c4511221fb43de86c1105601cc02c805500ea009449d813f0952201c28786d912a20ce44f38385064e315c164831d0bba46d2403c6ab0a2a1b8c1938950827f01cc02c805300ee15cc4d885310a3204fa012c9c9105600942bfc5730ff100960398023004e0154444857f004a22622bfcc45112a1cf444988070cca01cc011802700aa15fc28a8899825a1492444c42525b915fe02a892d08e24d0c2bf81ad0362420a012c515004a01d43558c5d0bf2085494e486782c6058437148538952016402a93a70d0e143a415c5710ff2014c02a88f11f82424c0dc91ea8ff301640298ca08feb4d3c9ad860c8fd30644add43098d7a0c223eac1892bb11df627993e28ec700ec07681ab15351d7e0028cdb086239c23a1c28703264ca2372c01b2c511736969853087a710241d485cc826f069c09b40c98ebe1fd4064801307a51ac6121829528d918ae01c80eb0e8517f60e281468bbf386c3ff84d28b471be4167950289170f44a26446b810a020c3094469a3ba3eb423391e088bb1034a4e441d81ce17f21ecc3f307f647ba1d2c23f062a0cccb0f813a85cf0a6414b917282333e6c7c882951f5901f616483270c0101e60c581a924f5011e0ac81572375011635e82d30615010e0ac813680831f549478831111214ec30c8702806f006c02a932c803f063caec401d807e10c41f9938c8037006c00e82c7074a5d0200ec947006e010400f835d0039007e00e803705ce010200ec03702320104918887d2426010c44187ed008a0c8c03e801d003e08bc35693310d8e1ac43704043803a248c998894a806f00dc02093cb023100de00d8079127e25ac363801d123a00dc4b88045064601f400f822f0082046435685a90dd61af40218047110a220c42487ed10ce57dc2498c212c8217e4a7486e4808b01e44b2801b008a010c18183530082046422e83d9003a24841ba894687b35cec19f411980f22594235804100361af408c891107b2241c484891705360b9e1af889e85374cc497f921e82330a6c020835d08d6251c998928f1112046437f429b8082006c02280470c92529c2ef4119808201fe35387fa80f3107400d406184ce597a020c5a313dd006e00d804512f60104030830113a101862d189ef126a57fc10489148083046400d897b0ff6007400f807d0bf211a44e8862b00c1006e4c7801d1242245408c801b08e21ca44e3401b80f2007403e82c500fe10bc245801b01ae24d402082e705360a143b18ec085cf19541338079003a01f4162866900fe10bc24589350b46010c0228e29201644cc71282e705ca20ac44286ff13dd1d8e00e80430082007c0228ed51e323ca4171829715d10a6e2d189ef126a1abc375866900f201fc217848b0036007406b80451bd63e349b488852a860a6c8a7474d8c8a117a358c037003a249c2fc85fb2c82247a352c19503123bb2315c22f2c81180635893fe8b471c9c08c445d803a09b41358900823300dc4fa406380c646b4172901880f7088c94a40618bf6277a02fc6ef0c5500de3fd806108ba017c4a385a306da274401b807d00f60ce40208045126a2454104832722760a1c789403780f2007403e82c508d64b1c44887ed00f60ce43608935122a0c9c01b4061883a046403045a38a822592030c41d08d6199c48b894b12d60184b5b445d88ba27ba2d0c2e505c63cba25ad3210cf6488a244c2cb28ad00de3548045006e44bc2de86e088d70074490406385be018a234c045008e596222ec7fb0d4e11749b4887d243631144c7445d922a0074022845d124225ec18089d10d5a4bec20e896488bb194c00e89470d9a248449a83830cce1abcb58441d8086011435e836b24950f6602280470cb217621d2c6bd071e5a2208cc9650a82251a030c35b119d00de0208045008e44fc799828522fd007648a83d9003a1fe435c83a513b6082435e806111ae02a403d8041008a01f419c85a11e2500761ec86b90d7a24541d280610082011420e8373003a29144b0830f1255007601b81190a920f6435e891500c201ec03c807d00fe007449997031145007600e80370232152420e891507b21af41d2837300c21ae4020804508ba26d418788ba88bb4adcb8188b282332454030865507b21a9435e8119083a11a443e921b0d7200dc25a845c88d348ec37f835d1255117600e86ed08ba199420b935312b2268c1358905257111763f4801c883b09d41ec868f25910f6601b841d07b2046422e89b9003a3c844d4445d874a27ba20ec043008e128429484d687b3010c02384a30a9213621dac4a30a9215121d2c72b006d046608c8061806e010c020804708ba25ea01bc037083a25ea01bc03700c20e944dc4269864e0b241744095809a4dca030c74d0ec60254030841d00f201fc24482690ec6018401b801d0d7a) (ReplayFast.packedGroup 6 0x66c0cc8ff4924740b48e18f470336248a087d511021e0a0c1448f2c821f043c78e4923a05a470c8a98923130126266168c4d17360c3c58c498788e2296a4c2c3831441260e5c98379171526061728a0892ff0a244bec5bd165925de29f838312ed25eea0b8c1892f32a4c586817f141925de4bb8aa080bf0d6c02f49778a7e0e141bb87b9184d25b6579838315fd25ae4b5896c92eb00fc01e80391e2d25ce4b98c1b17d20dd45b8497392e62d541c18bc692e70df41bc8b48863b1b3418e48b1830222c24b8d051035a3dfa02fc26b0caa017a4b7c655122925b6584837515ed25ae1be837915e1242691b92af030252c429b86291211259644a873d244d25861ab848892bf036c06c802b010608ba43fc57d10fe1c0a4aec6d71379256e940967292b31a8c26883b300091ee6b5e87270f722eea4abc47118c1254e1b694ec8f731c9c4fc836d297a1ee432b86b305b658341e183b7096e1c9c1aa86f312a61a8c16b8955844200d24a9c36d12a31a5490c494fa04a0b8c8a54947864e1b1c37147b98f721c9c64b47b9928e250c393836d0e5653b43fd8c9118922a241b0807d0f7220049788c6092970db4b2b49478e4e2fe24a2c7271511250e3938b3492830764576426184b60984184493fa76221f2428c65f10a124ee17c952492730a14ad549378506038c121829905764954ab9493581ce062c19b4933860a0b441174931809a4c4c1f793708c3b188430e96a28eaf58c4218875691634ebc38d443786d622c2058c03b02b603b439c4011849610da007c23d29321d74063800f002202c2497c4f3125b0714b0048a3835e0c4c09d471d8d2a1bdc451471b912a1c6c44a871d0cca1b345ed492b880217c2493c4ef0ad50d1e1668181068d24960c093d092473d1c144915292431ca4645491f82ca573a48ec6b509ad24662f587ce886b02a440087a7246610d248bc1ed03d6023248ac6ef2d29244eb12812c9223237c1d8490f8cb21be4323827b2c2e00d221cc039007a00fc01d90031d8e11547ff4291807200f401f86510e06221440087a7087218a4148891292171abc485490d8ca200e401f9422921700f401d83592d51242634183448d6300f402795370d61241e0da8157062622dcb0f926291130a644444905846a08dc045803307c1006e00d8a589203006cba248ff80364ab2404c01b101123f600d969c91f7006cb3f43c180360f0247bc01b2a11218e00d88628a23006c28848f580364a92257c01b095d23ce00d966e87bb006c1ee48f180365852241c01b0905130e00d84c28fdf006c3f744db8036136a477c01b1f6914f600d853c91db006c9df48eb80364ef2255c01b09550b0e00d82c291d3006c90748e780364c52472c01b2415238600d920c8847006c21148df80364b2a46cc01b24c9235e00d9266806b006c01a408d8036023246ac159176d2156333885491a30a1c94348cf96162c741af8a1091932d3c1c1837d1795230e34e8b170009230637a968e8d331a7434986990d1a581a45dc01b081a4c0245bc157026907061bb81c08cfb10bc33e483d81ee20f22e6c1770b9901e60b0807888f7038c23d4337821a0cda459c051189d22c616791fa8ab315644f448ad8d525ce242ac6cb10a9228e35c970a8ff31abcb6446ad8d5a1fe244fc653133d22760b4941c8b1705a42c543ad8c720eb2056c15301591fa608587e8817b0fac05e405d854a0172004c2890011226611d946c91130384836486181be5c3a42ec6bd2791106635e8418860b1af4182430b8d7a0c2a429c563193d20ae35e9476900f090cae847f98dd64fca38fc6ef260d15fe357885c883b1aaca034417807e579a1c3c01b0822097c98a412185fe57c2056c1090241004e21891870ea202b4003801300390ce6218841c851b0d9c1b18a2c827f0d7c9eb402783523db2012c025004e04fc4c04027804a266c47f84171399009601289c91056009c03b8339051a04fc47683cb0ff215cc429851510f623ea146c82b051a15fc4e4833900e601c402981f1116207641c38f868aff272419c841788e2014c2bf4339804a27240138077027e0f2c4ba88f100e601c40f888b52b1e076478691270862448209fc28d105500964158025027e0ce447889310d5e105c447873b26d222244ba4417a812250a19cc417067111a62549246882f272409f802500a611c47dc838711c21abc9b4887d2436311447d413f827e105c47488e50a8223ea20bc02508d2272409f8053082e11c42bfc3871f7111a609f8025067223c420bc95710c222d219cc82b067223b4146c42505190ce64e4882b0afe12a419c438780b2014c02a841708ce0e1c845441780b2014c02a908d070f06e4234433980e601c4029805503e2491c99b81d9116104fe4e4807300e201640298807027e25d447681f11162076419c912308ce3e1a09fc2cf004a16c441580550ca204fc47883870ae62614849813312850e1e35e965512861afc1c293e90d4e265219cc07300e2014c02a908d1f7206b40f89126827f2724403807300e20164029805508e242347dc81f12b1e0dac5ac91271e9647340cc889c804b16c44e4882b00a6009435e813f133223f419c82cf100e25fc238841727fa24941c380c51f761c7c2b986bf2ca9201e41580710042196405a96708673009409f896f12a215044fe413f8cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f649482e105be4002494d14120260b948d3490b929a24f44858928994310449724c79807600fc01c8ed296472c8c63c4ad780a22b5a5aacb551f8e055c7f44c9f993e06ac0d3906e993f42e40d79040992708e411a89fc97d730445f54c7d809e01348294b2381da2c8a63ccb2301e203a47844c6b807600f401c8ec698cf5db4b9b8b2c98bb00146678e191c6a25fc6eb4c4f88064d5a1ecc3ed07b1230e34588c2989b31348d79083062a45c2626cc4d20ea0c448344c4d86260c6c8b149e986260c6c8b2455b93d2156a3b3c68f0ecd30b61ef85f2983f16d49994abb81e6026455d4c1b8c26182c12d9678973700fc0778b9a96f301345bc4b2b81da2caa4f3d4a10cde4e0a2adc55b13ce3dc40dc903c95ef2bdc5954c15834e06bc86e4b4b82b62d2a57bc0f115ed3046125824304922eec8a14beb976e2eee11c951913f92ede122824d22712e6e1f993228fb71f143ed4b8b807a16f41fb954496f30144027906696eb015c128808c96e32dc485c81b920812dc60db81b320dd29f61268a7c8c23057c3084b59a09a06bc86c475787e61d5a5aac15d02b6054c82b4b4f87e60eea4cdc053133527a64f389e9036206bc7b04b239646039c0778f2896473c04075910081bf2c8c7c080df1e012d2e0b081551f912d2602980f301192caea2394431f312c8e07380e11d792c762088530963319141d84b1780a6027c589c1f711bd2c3613b934d05612a4e8098a931f992c2e10988de95ef038c7c24af38896571a574c1af25d12b9e36c87ce95c7056c0f04adf850a2cb256bc04b1ed52b26142897c957f038c0748eb8957726f406b48d5809a235254dc5b70c5e1a7c926830895273f6c483902894fb0ff4ad640ab8e9e001c0554a79852a0a647ab4a778a06053a483c10d120d29ae20184f702da14c2533c6f50de61cb2531c10f12d5296602680f126e5290e317863d08bd28b6088816709ba052a05ec4670b8e532405e4a119e16064c8514a038d7a0bdc35149fd93fa280c125823d22cd280e4fe91570482460a4fec23f049a09248af49fb85c20b9489e49f583c24c6c063496f89fa1a62061c0c3148d2406126966690bf202420893a28df70a94128822e802b091418995cb0f821f0c3b88795002a04d2359d61f0661150e35986570a864dba29ac17f2a9912d64dc8a2886d3188c0cc885e863b1b6428742e9863a0ba41b694ed076e153c3958ba318f630dc592809b090e3144054836108e23cea18ec36d29da1cac39387b90ff60da4a6792e10cbe16ac18e8b5f29ba0d34449890115e90c7632f94dd1126224444787bd255e0c745cb8bd50df612d218ec65f0b56106c29a8683063a0e0c1a68b03120309944b7431d8d82488c57d831d16051f669fb94dc8df72f541c18b5e896b0b2418ec32704460c721b4c36d24320d341b486950c7659721b4d2e112010bb6054942285d31fec1b683b70a9e29c43dc86c1145228dc174969b14b50ba619382c90f720db43958a7b0d5653b452786c10df60cec448888f0f6e1fb49578c570dc64c842fc851f093a4a74970820114420ba41768383096a048c3ec836893df06440c98ec48c47427431149e9a08e427c0d68f7a93cf279c0db81ab036a3d8a4f3c55b0352069c7b4400f852e003a3b4c9db0ed2069c7b749dba14e1da47c443a582ae0e92009c3f3002520a628c88292e0927564ea8945146e275e2a087fa91570efc01a42a184460f4415048a18ca6099c375841f0cd2228441a882f110a4b0433a89b6914319fc33994fa87870b3c1e18a448d5b4ad451f43c393b61c9c54387fb0d2a275c4ed83c3115659dc51b91bf0d8e0b1c5328a71092a4d8c3568a4f26ce2a02435c60b080a4a042e845c98cc221aa1e1c3c328e6276c4eb87290786096c35082f705a20b4c34784d909ae104445086130c2a51eca5085c90e4e14c415a94910ace05b44e181cb0aae55a4211845e8787275c4ed83c313d21ca44f38a7a93d31a54347856928f61c94305862d0bb1279e53287fb0bf227a43938a8713ce2a024f4c68f0bb2192432b85c1150d279e32585c08787276c4eb840b11420f0c455ca3706ea28821e1c40b0cde59dc9cf90fb07861fbc068827705660e4c161839902560c0a450c07500a6015c03880731156308c1ba88a1243a0ab24f2c4070921278ea76872c93bf052c0e549db946e0de454449d9a56a28c24ebc9d5140a0ddc29f49d5859e29124b2c49527025c12372c9651889082e0c1820a82eb05d408186e493a3484c90d82cd06f253924e7c6bd2d190d0e32983428f7f09ac1ae94d88e931d24963446d894214ac26b42a1818a19a497982a10f7e18a423649cd83ee08524e5c68f0d4213420afc15f02c605947f449c7807651c24e2c0ff080e58ca4e1c40f091d27062e795d509421a8a4dfc5cf24e126e629f83270ff51da60d48768936b021cb6249b39eea42640d6904093631b4c51e49ad9fb2427c0ca8ef293274474815818921b525b6015899292d725ac4b649a983fa08ca4d1c12f266e069c0d68f7c93430604560499fa1923f8417190ae92db25b4589499d831e062c7f6499b81ee02324ccc0e901da038c78481c71d81265e4ca8a0315ae2afa4cac995148605fc60a499582fa060c535421d8b9e08724c9c02905b1263e02b825501192426484888f25f1262e13596cc9303) (ReplayFast.packedGroup 6 0xe0c9708a209ddb429c0da9062866f03bc19b4ee9873246f276dcfb90aee3e1a76ac16302aa4242349c69309a13b4e8de92050dba4802765c4a31d8f4bb404e4ec3948a2a1c1ae8a1894fb02247614a0786b625ea342c685161e0d845c949ff944227fc5034a0d941a0de45054a338d961b34519431994fa0c62762ca8f051a287a761c081091d3b06212848686b3080c5148a8706b2291275ec40f29353aee04296fc863314fc18c8aec94fb14fc1bc8a7c856327341584a7d870a2b0251ec16514f9281e503838114793ae605a844b00564932108c2110609396e3298e5a845b08b41584ea786ba38ca748d5250395291e5238e9115153a5e8f391e10aee4472370c6c12a0a1b82023cded008e41826f4d1d3222e15dc8e64b85a25647f42bb920096872e142448b42971700145c584171bd1300660087fa9b934f4c6224cef9b92062c6774c01948a5b8451b457f8a7e2a845608aad15d60dd42bf4bd1980215045e84e91a5522a3a4c3c987149d3a3e6488c190a822f9a2e2c5c51fea3c3c0c790a692af255c6244e8d9e9a40d40c790e69d133a24614cc29052a0a6475d4c2998523afa744ca79031e3a16742829505323dca742cf7b052e42c253cca79200a0a5c7ad45c58b8a3f840c58eda8b8b06540c48efa841322443db8893108608242e2970105dd3a0607c848e817b42948918f87224202f48934cfb99f63a040d781a721b53a0682781ab210d39f673e910501d23c3273ec0ed01ce3caa73dc00507ee0fac74c4e73982e2da49988be290ff1944238887e9ce34ac495987009cb7192c5964d51958e11c45654497800a0ecc9978dcf1d4233cc6ce84971ae10bf6295852d05f9118631c862d08c212f42324b719aa2367251fcb711cb527f61ee95e093b7298452e8a3f0a8228c24b8c78507ad1da63b4897113b50c36123824d13fa0c3489748478f16211a736c78902aa078209bc10d026d369600283b32936350424340eb8d4e4e92009c0eb0025161e361858697fb1a3c5fe4bb7a7b63692308c15b0c21082e1bc820a933303c44cc48a382aa228a09bc155026d11ee11e847a847708eca2f42a9813e0aa20a9c153297d2d7631b8b5c91ff09245db48f382de2cfa22ec59f08b9214e42988fe88af159c22b45d7805e23ca252c4a50bad0076075801c802303c400841a38d5e068a47dc6d911f523d635e88f4895f1bdc2574e5b9f2e3d940da8f749caf43bc1428f029c8b57e405a4e43aad238a2719ca1b141a15045054e31881a148a715c3b10fdd38a60e584f303a124162f68904977703e45da49ef977627ba713c0032ac938963c48ae29c430c4c188906a98530a5c78f4bfd8d361a7c6854b81ad4212ba46ec6b929a10aa615492689193232446e8c2906ea2ff246ec8c9170117fe2ff88dc9c370dc4705d525039d3826a2d8dd69c0f18b431a82ae8247056c0914df1aa36073269ccdf11a723fcc0c68fde9a7337c40cb8d389be3408c88b818921a137b60b0815520ed37ae8759039031244aa6ebcf5121d6062c8954dbda7764b224eac9d524dd369635b823705a20c126c7c7090e5932de02b81fd11551fbe3f783732bca32da6c6ce311c5e049a6c5d6ab2d7a04b26c0c02b016935f69dd834c997f10442e8860a957f468c65f8f2a81bf2afc06f4d5183523f0a68fcd1f031606247664ccf999e3f6c6a890a0999f333c6a8818b1da9333e6678fee997f463c89a897f23350b961728cbe85430e041504d7983f608ba352c6a51fcd0b96172900705be3fe255fc0ed157d35a60cd8ef49aab063c0c88f3e9a773f8c0cd8efc965718b49f34af796562bda4d9d19d1366038c7dc4beb847e45ba4d9cd552339268e0c58f4a8ea7131c685471393661c4c0d481a71ec91c4e7c081b320a90b9e3a98712804f2fac4d18027266d046617381191a76465a6b2cfa7031a3df26b0d11920ba06d48504d55a11a46dc8bb8fb9001f055c007474d8c6a1d32213c42701450eb618083ad25b9341616792d49a07340c6828f3f03164342682c18d1a090eb6af883ac9a4b1c84a664d139a2635547f146a59a4a1a940c58eca9aab065477e4d518312065477a4d4b84f6035a6a3c62f0c7a116a6a0c62f0c7a118a455c423115624424aad4bd2d56255269ec907231d2d7631f8b5c9a770a748ad4d398322429269bc7ef24dd34c63e789a906090b9665f82e505c244ba007c315001d265e4cb90d095af013456b4d2785a20c22608c051009a416a5f5c9a3209d27be5f58c11225e091c8c14753a67a3f7c0c58ed88c471d4c691436986d2188c4f796811f9d34963528fd29a3f3bbc0ca8fd49a37022ca4f4d138312062c76e4d0b824e0bd46654d0984be266a682c1991df1340e88b8f0d0326429267dd061223a06d485242e785ce046267bd00b032242ea67ac12911d1338e78481932141176635c85b1098a17640b9927928f2049a66fd01f03124332374d1270dd243925aad12d21da062481d4b4b96962d5266dc6f502da5332669cff71e22063c85443e588060f92667c18f1e11332e0b993788fe3528433796ac8dd3062481946e782ae1fc2338c6e70ce21ba265dccbb23c932fe898917d05c6402265dd1b90626423a65bc2d7006932d683991a506364582259c4b3183e0f2a4a6c15b25d124464888034927b2aec0e84929927a24a480f82e3228d)) (q (ReplayFast.packedGroup 6 0x1fea1f2c499190a14ec2ba856719361fec1e886610a32161c64a939d090e311c238867d07ca47c224cd6f5294111d629d84752e0a20b440b87ed0932326c24587fa89331fec355944d2e5e48d223ac457190911ce29d8bc5178630cc23993fb10fa220c96b97050fda30c2239d3fb1106221c39e87ed102e1edc44288490d5e06942b394a10ff61b1428c939b0af215ec371894713a211cc23a81df065a0f4494a84e309ce013c24c88b70eee242c9734c338a764fec43e92d72e0a220c3f6845718631abc3fd8519128e2f8a5e1cc5f0d5e2f0c29d4bcf8bf20f342f98c2097971a9cb8347d9883e1f625e2d4150a751ff623887fd25e12f0e9fd88830fda1fec28c894717b52efe606954f18a52e962388c4696b717e49b38c6c912f17e444b4b51892a1c7a588c6ab128d24fe3608b1084cf1bb4333826725750b763658495276221bc41b86ed0a321aac16e468183be4dda30bc681182d123630b8495127d0b762bd86e3031a0b742464627892a0b2c0c0862696230d8413582cb030248f41a24afd96a22d6a39fc1811e05185e30b873e93bf50bc4ef454b86c20d5c1b28b10851b152c146836515f9189e313954c973306247ae4b6581725c2405d4b39a20a42f40c58f2a964f443cb23901695f330f4395853a91e3073ca928f628a7730f4394853a912f4d9cb1c42b98ca60ae229dc55d2d7a2adc29d454b977e0d8459c453b987a23c42a5889715f214ec6394af995f2328cb8a8c5e95f31feca148f2110fa318496b9704912f225c57c8b2706c22e9257cc36706ca2be244bc89718c923c661e855d03de277c47892e106d2362c0b889b491e307bcb5f88f1173231d45b28c6497330d4c0f796bf11e2225c5cc8ca318c21e040a44b998ff605ecb898f2118bd277e05c80bb2ad200a404089de96ff19b41594b6598e6312c3c092b4912f1fec5928c85190e314436286a70ca616ea29dcbc318e9017e20d805f06b614ea340c54117c5157661e872b0ab919fe3628bca8a7719cc29d46798d8a30cc61d8bcb173108b6139822c86fb0df444b453b8cfe19e4340853a96a32d442a08b7e96c730c42a08bce968b2d945b185411689157661e87290ab92f0e7388c4a966f5c943fd49d1a6d6310a44bc379169915762ae8c75181e275c5ef455d987a2f0c2ae8ca3184a15041bc8c632daa223c91b96b9166d15762ae8c270aba0d7c16686d30ff61a9c96c8c87285221f496b88830dd61254b21455d8da62f143fd86a7276a302c60b93530aba223c39d9369112d10ee4e8843a979712540c08f032e092f16166835f13a20de421dd47d08752f0e5fb8bf91ee22f0c9a9888f255e1cecb828bc50aba4dac5e593eb17813dc6365835f0ff61a9c9da8bdb0cca53fc3288be30aba4dac5ea4c3d94f6107620e87271ee127260c08f750c3214e220ecf71187a115c6468c69191e31ec24a89c919161074b5e8ba8883b16ac375849517ce1074b6149c9991e115c63d89c90b661b5462a8f9925823e5c5d44f858cb23e127ccd3b711da10627bac6ff10fa4b5c0c085390a6e18a4341973e987b3dd46478c1906be3dc42b3936b259e323435386ff110a52846458c55187a16ac330963d165114ee313853a9ee33dc453d4f9790625a627c8cf510e1e3d027c2c3c91f093e3619387f89f0b1ae4b064f719ee25af47b8872d16522ea41b682e9297a53b404d9421043657cc61e4f81aa1e23da781c2cb0d56189e378862692b31a444ac4d1f9a3e3c0a7bacc1918f606046348c8f183231ec24a853710625d345944f738b564e2270dc6a729ea50a2246c61d091937c61b6834a935b0ad44d68df10cb6073c0e895252ad23d8a6f8c2b5135a3dcc6f88f831c36340a7b9c0bb1ec526b6260870f135a0da27b8ce8f19193dae89389a3934643927b4d53f0ea53d96ac98db09ec70b9c38783689e0f1a54a664ed18456530230bc6170e0526b62aa80ba929f253c8d5499d935a267478381891da13c0e7f48f03031e426a007c0e3001d3d8614c829d22b9033e94280ce9eb7434c8c891c31e3a3ea2031c06323893d5e2a792069ea7035c0ea48199032461279cd0cb2036063c79c406380c64352799cf9f1e3a45f2031d1ad232642048a68063120d3cb6797900f031e4302186c8ff061a450c12191829ddb02ec722c4591c89305636783d112c92fb67768c15223d1fa601d8bed0fd13ca635e960694871014a35898e861b092c1864545800a0ecc521453d8a7a1512767c03b00723b3a4acc68b0d3e1a744ac4f158492092c8d64f098d3e4c0c18545a19d9e168478a4d619e1235825accb592146446c0da905e95bf3ca40d981b51edd21161248844903320648a28adf1e71234612488d09e5306dc0d94f1d812e06dc2584f198fd2509c3a14f17836206dc85242b1abe20ac2776cc151dd906ce7d790dd03664222789c40b131d3c461fe83f923fd3c3e8fc91bb23e6092402883ed26ed3b2e76581ab29013b2e86e81b11efd30567658c1520a13c2eb1f802b28b93c2678481ab034e420a784d0d7035e412a765c1ab034e422261fc313116d2d668428b5898074c6c0f34bd3ad821c5a53fcecb1a05081e9ef8206942b300c61f854117a526d64da839e840f29fc1038a149dfb1abc165973e9df7056477d443f81fe10fc9f74efb82ca415a76dcedb1f7910fe9dd843e9de7) (ReplayFast.packedGroup 6 0x32fc11b873f1d120d84481411f8d0a0da40eb84871e5a17044d687fb12c225ec35586c1065e122400886df10de21dc90d873d0af62f4a011c2090ac2278c25085570e0e2b54165802305d20e7cb559219038a545434a84d7001a143a011c2090ac2278c2ab8ad50596008c1cf40958d820d5c24485411699008e104856113c6155c56a870709420b2c38581c7038a047c265868503d604b40898107004600bc0e281c70de61584243806913320bacb06809485d7497c7278d851a1e4d246a78f1c812b086c4ba848709ba2b5c18e860b13de20642098711122e098c11b8293012a4334b3d907b2392059416fc313126102563fd83d9065e0c9c04a80112101047e1048561090e137408f835712f624a467b89df05bd047e2438f2d1d9e17044d6899904921fec4bd832f064e047c0c08be28597121c230832307360da424c811d26fe1fec4b096ab0d5625ec1ab82cb0a820bac3da921b2799232636e88c896b7062c79e4b419e7643340c5911294f33f540c68fe893c708242b0846113c61c3c39649fba21243047979073196a24d239fc2e51e5a3fec2d0873f00c51ff60e584fd0a0a558c3518d7d0ff90b7e1ab86b705be31345a042df85be1adc742819114f10b7e5ad829913f63ff416f901096b72d6c17082df1ea92d6e7bb81911eb12d0e7d19079001e45a255dc2991f1d278e104856108c2278a4efd5f1055926b6866901f031e3cea2d0c5a1050a3fea08fcfd7208a433c08f83f90129251e4a389ac89331264671818d03323bd224ccf3b219a062c24c49ad99be12624c6c13d0a892626007916a92c3255c6484947928e06340cb8fda928f42840c88fee927b4b8479a834c8dc72ef4811446184125acc371846104121b5c2b481cf03a2549455d82e688c3082437187270e5251ec2ab893d128e54941b986d70ad21c9431d81d125922aec347895b177611824adc4a12d2259ca4a3c569039d24f610486d70ad21b8c0e79525127a0da2485c4c10a1921ee028804b1f41215e1fc874690774304807818922111cfe1718b2d0b7a4072378d3f9175112ce35a94ed076e12ca371c7290e4e0e6c1ce83950de20154a9281c3041251ec36b85690e4a18ec1a683590e7e1b8c2958917047247048c78fa71e3a434239fc20909421b5c2b487250c760d3431c968b03da18dc2ab873f1c6212fc23088c10ffb25b405a473f84121b5c2b487250c725a2c2ab84a12d6a1bd49bd82092cee51ec3058c930ad21b5c392863b069a0d647ad4711a1823ccc8d246f183da082436b856928f659dc25095e10a1a100c1f0802d1ea51b8e250895b09a5007688891131e0a31f400e4681aa2e3e5233fd0d3204a063c7a0467d899a186233cc0fd1c89189e0c790228c3305bc9bc45c1acfa40222c3c44309a5138e5eb847117b91266893870f2225105623b912887cb100479242efa60a1c42104c4990ff60f942ba82ef04121c9ca7685550ad60e541c78415170a29f4a47912b1da6103c30a949b0602244c99d420987ca0824177872708f215d42b58575090e47f438791cf09c6161c2be8837243631146254587831a439a271c7b917420d5c60942ef85de12661f2872b08390bbe10492ed05de11e641d8c4a85df15d41f292ed090e153c251809d0931082610487fa85bb09ac378885684130f943938af90a32082416e84e308f20bbc4ab82ef10522e9a271c20915f215d416e83e50946153c976809d090e531c24cd6570a9e0e547b5420987ca1c9c3fd8af90aea08242b583e505ba146423c848705de1ee461383570cf211c48fe870f239d0bbe3328bf505dd11e657c85750ad60f94a768555072a480420ac56b13590bbe28c887b186d08261f2894b0ff62be497682dd0a32082462487fd166908263628af90a324bb416e86650e2e21ec10488910fda2c445e042098d8a1aac57c851905ba199438b88910fda1b7c2fc8b1110f60f942a784a30d6a15d41ab82cb091210549768487013a0bbc68d8209253a0edc1c9847884130b2c1ab887b0d562c541048c4088f357c44e694c116850bbe36286ab15f2146416e86650e2e22443f686e3065e0c8c3db83e50a9e128c35a93a7259a4e7c08e82ef2cae00f41c9839516463c3c8cf44158d8a0d5c16586ab0a32199438b88910fda1b7c2fc87b710f6153c25192ed013a105494e83b704020e54177811d1ec5105628c8c41115a105223ac519128d0b761f28727173a2be42ba84750a6615ac1f287fb0d8a1aac23c849905ba189c60544998d8a12542998c0d177e0d5c39f44798f720db4a7689df05ba3e4461780a9163511d65ce83e515f215d423a855529da0e5423b92ed0ad626b490044778a321fea23ac3e508ea2be43fd86c50aea121c628854f09460274630847716c62ffa23bc991131a302c3428b1b12c202a479f8f4b07260e541c7847908ee3cac786969304921a0223ac3e505d20db4a5e94ed0436277cb2b898887cb0f945cf83e517720f945e2853b08ea12642719705105a205c3fd848b1765138e5d187fb0d4e14649cd9719172d1266a50856717465c1441688310fda221c9e587fb175e1a9c9b1923529be2e5a23ac3e5173911ce91a85c110e21864b7743e587ca31cc1f28c4b0a764fec44187ed0f6e221440083650ff62c845ef92f100fa315c5ad8c3487cb2f145e1847308ea0f9461282030cfe))) (q (q (ReplayFast.packedGroup 6 0x16a197c6c10d9a11420cbca79032e58ea187c4a10a1d0c368ec914b238e043c4be42cb852a2aea151d1a51686461210cc3bd09ae1a24afc420982ca05748104095a1fe3c0487e90f92206415484c90f300720c4411f842d1261008e025829926ed0036104800d24fa00342a780230431011e9aa839e804700342ac8208803b0cbc77f400d808e00341ca816f1b1608240968113073607bc1ce802f0942549400e8461034a1cb43798125120653b490a86b5076e1a8c243862d0c6a1b64305830d038e0acc11b809523fe3134165830f00460a8a186c01d008e0e540f784610e5a0edc104800d09421bcc35a816f025a044c09286a30db2182c017821b29da48544818d8b07360e740f68107005200c4a9284dd03aa035c703823301160f2c18684870d0a0b9655f8975103246a483f91cd23ae055c18982e4801b011c2308505072a1cb400e82090d1a003427884eb1be21bcc259400d8d1a007402384610a0a0e5439683b7073607b41048e3109da128429594ed242a1ad405d863509b20f2c00680332bc2086c34a834f1d1a1a14b1186e30de113b628280470d1a007423083950e5a1bcc1048145287a13b46f884b38a561ad425984d88d1b1184282872d003a431410446278d0e1a3428645df9e7e189c868450583de011a280cf1107f6480a247d04f1efa42f400790b288a31b245f94047803a0824023850108a254942478bbb0395123ea928e9101f2497453e848f025a101c256850f0d0e1342228c501008e007417380ff176a0074228956905cd13f6509850888a31404023801d05ce03fc69c846104120e3c59381d1039613f42828487291e270c228872d0de60db438480b51d7225b43518b5d1d621db469988c91d49140610485611c1600741048561008e167c0e882e70132177a023c01d008e340c69c95252ad2072a023c393003a21ec681887b0ffa00742308209124e011c6c781732a7e1cb409686f3022649d4478432da1b60b7e88e818b1e89011e493952510f62c8c3fe801d08c20824396838f0de61c241b684a112b2134447896371672072c12482d90a0258dc023832d1d2e24ac16f857713450b7e8528f0d2246418401c82de925743a4494cf4f031644a216cc4a12a4a4d9493c850f26f225b416c9281010207fca6180d6865b3234196832716022f845f4893f178d249e43d801d05cd240ea768b6490f70824721801d041221ecab481d1039613f4a9292cc90f71ff410c48778aee21be81b818921d1207e02687890f1a1dc471387448ffb08242b0801d0a52169a2e2d02f0312438224ccf8721ee4184887800f22090b961fd8a58803b0b9400e84990b891ed61c795631af917be028804b10f63ecc7c58fb12a463eda220c453088217ba3d8ca430bda11aa2f7c3a907fe17bc1f0473f8f620af22e2c2e5003a1712383c285041918463088ed703163f72308c19503123bda2e2c5c5039d0cbe1978ec903163f42197c19503123baa0afc61102be0cba2e2d5250b891b7e11b82350056020c06b45c1a63a547a252cbc906fa2fe224cd56903a110b60b18efa87b344545ad90ce85cb0b942ce8461072a0ec639683a5a9da50ba1abc6d913f9025604a86f085cb0b9400e950f041254942ce839509420e9425e8a6b06ae0d3458c8954874b0e54230859d0e5a53b410484a105ca5494383801d09ae0e941749219001a49da1d2c39505ca549400e835685cb00740ea839503da0b949708d4b06990b96172801d072a13041abc6850cfd0b96104801d072a11842ce872d03aa1284383850d0d2a48641ab84cb2a2a00c401782e4861f435c0c98f4285cb082400e84a10a1a1b6428584610b3a1cb42a1860b072a53b4495839b073a086c1f0808b04660c3c1d884610b3a1cb4383870b072a0e6c0eb820909ba069462683a500460b9419643a5a0f645acb3d91a723a21b741d243b18ff625ec2a0810f16050c3e4b08c4d17de2f645c7830f16110d5e10484a10a1a1b64b48850a865f44340ae81611fe10bae35b928325310a9e026804b1ecd007615389e31f0608242b0848715aa00743788557285e072ca928946854f0074104856108c2278c2ab86f115aa121c379870b0e0e12640eb81c503d60e6c1ce82a72a2a362c017832d05ca16cc36c867c85cb15f441b921b05ca3134993881f05d50cb66468bab171215045c842eb8afa20dc90d82e519762ec4b6e898324490b965c78b87188a2e32153c2a713590b0662287fa854f33dc54981911ad10a8e4c18bb084331184396413b81f24972011c35706c22bfa00ec9e3004658bc011839d073208242b089e30942155c383870b0de6121c56a8461034a0da424c95250982132c3fd8961039603dca96893d12f60d5c2a08095054a0a9c06882c113f60cb4197801d0a02307c2168647023f56bc6d8401d854a128426e831d14462de4151842d00660e842528219003a182c4ba80ef07b24b9c3c7877703ce04ec2bb907c804708244f18ad500463e0c08f82e5073638a208fc9e300463e0c10485610aae1c1c3798ad5023e0b96a17839e8597469c83d918b13123e9204ac7fb12c202544bd411f87361ff40e595250779008e104856113c612842ab87070e162b5423080230a2a13c42798927098212f41b48c79038e0e6c56b811f05d252f497096ab069a086c31d864504f60b94a8983b1006a) (ReplayFast.packedGroup 6 0xb1401286f9001a07942c39219111a1a3c34a861909321a122c3c39503cb009437c81e525c20da490c868f0d2a0b5c9bc84cda6fe26d20f2c025058a0d4c1b684cd023a079227dc4fb06260c44771903f0316414a27dc4fb062a3c7c87a818b216107960068aeb0a7e2a5c55684990ca60792266c38f058a003424c8d1e858b0b1401284cd02de04b416b83952431154641e9752899b0b1401280af2a4a33ea162c0250df200342c393c30b4252f4970888d045e18543939219069a0854162872305ae18d49d6886d147e133455b85508c2b00942d0872d015e0d2a162c101058916861ca8587804a02bc173457f95721464559455189da2cec2d08af08a4b14940da81af2135149682b81ab208513ee82c8ee50316411a278d10b218513ae028804d0dc63042266ce89147d12feac18cc31b62066c69442d9815e1262158c72712ed09ce1b283671521079616481a280c702bc5568ae1152e2bac29f849905921fe2012c06303ca595c031802505b2079400682a7056212fc139872d0ac64bb4101800d090e2d043fd86f112f6133428c8478899b2ca4647826b259e3bf40be8adc898f156c27544bf898229fa16cc025073a018c37b802503ca0b641b48d390e4e1c8c1018f650cf258ba16cc063004a07941b48d390aa258ba0f2c393004b079401280632ac64bb405d42358766001416c82b483cb009403186f707360e3c0f281711a06153c26684bf0e4208d225fc02507360e3c6818a7500c508d69bc8203023d07961c7839b06d10096031800d004a158c25f92d303ca03eca2d889d072a1c9c390872311e25914016802b07be544c11b868883cb018c012800d097e1bdc0f283950e4e1c8410182350cfa38e42638e4e846b003430a868483cb018c012800d097e4b4c2b193c30dee079497a83df072a1c9c39087230406177ca928619030a589c35c807101ea18cc9cb8b81046913ae3fd8aad15ba2bac5638ad315961aacb8344d181b65c2406c44bf804a1c9c25f429b8ff614fc5508aeb05362b1a172c55b05c912664dc8aac804b018c01296570e590f666a88adc8797113ca9c4025872a009216cc4f1290d0096031800d0ae612a4012872d1ec6153c763402580c61cb401283952cad0096396849907b2018c275870f0e1a1c2497a800d03ca549437b84a32c4e191431c842b1d8215cc012857f09a213ec5c082af268a0b64af8808501061b6491683ca89f7036c2ad82b689d71cb4b2b8062812b327c04a4499a5da018a1ecc2b100c50b9608c8499153d0ac69768b64854f04040c2427387b228440cc818d1ded08266e18d93031633a20fec0891225046e46f8840817b230c2c34063801a018c2b640b78c1607fa034c8df006a5404347811a80c7003405e839527864b4c1ce839b00c613ac27884ef09e630ac07d80f50d021bd439387230d1a16cc9cb85f70d72186446081fd04063e142ab85de80c702f41cd839d072a1a043938723016e018ca9286fc80c702dc03180f50abe05bc37e4063816e1b5c37a84fb0a4a308c2d9800d25a6148c36b86f5278613741498b7f055a54a413b82730562080c25582a7063a1ec41ee810700d23c5438882e518d626b4104801100c50b9600692d30a4605bc9bc867d2e22133c1724525801a4b4c9e185250dfb1a1400682030c2b131c79c45258b6605bc9bc812d0d7200bc30a822f0df913ee00693c30d1902de00688f301f6227427d8557016e00b429244fb801a03ec44e874d28b623c407d93c309f6360411744fb91e61b5c96993c30bee590427d88410c2923c615982772c891d3600693c328b61a369c18235846a1a26006820309da14fa342c68d1e59018e3448062817b003405e87270ae115fe2788f688a5b56bc63342b78ff614fc5768541158102f625080bd056e0e3c68183690aae54949bf84c1099a044c39686d71182263428742b7817a128400684bf0726340c1b485572a4a130426584cd0e5a1bd436b87230a1e26349bc88c124f2021c0408a7d0e9a0b1415b896d25ed0adea9382b6898f26e429f8b9306ee2ab225fc373073d086600e83110a7d07fe71f88c8817b128426e800d0a5a0e3c10c84f109de13cc29586810dea1c8ca2d949b0ab607fc69c84c7098a1a1468b80bc83ff05e42ab84c1097e11641018f65088a1a8cafc93bb03fe020c038948311550866296838f0e5a1bd4391821912b20034101843f11e108662ab84a108aa116410c956301690866014937f043114b61b9800d124e13c4279852d0a561a0437a872328b6526c1cf962f0afe34e426384c51a8e4de2493c6810dea1b5c391839f124e549469c83bd0cf2155a493c0fd001a516c250850f24ba15fc006820311e337a44cb457f801a156c2ab867916ba15fa340c00d0ae10b2e165868090771284af088090a19065e0cb883a89db13b465a9079062a45a2420c3c90d72135a308c611108123266898cd290f72d145a94819a2a2465c1428f448ffb3adc78e8ede8dc73f2c0c490488d9309345f5468d8d1a064c0cd8fd48d1b3b340c88eee8d1334ec0c881931db913b665a83130622419224cc9b309da1262342c4f11995189e4f48e2120ed1416250850b0c4e1434b6984d089db467c76d8577212245e400791ba89b32bf45c1448f891e431a259d1a9218e064c79b4461a0c23b9c0c5904e88a308f478e405b81da)) (q (ReplayFast.packedGroup 6 0x39020cbc01d004616c4a4784870b66182c00283b3071e2a6c0df8197050106fe976856c832f10342608da482bf15dcadf818b19c904ee27d95ce8197580400283b30d3e18bc2db8309071657ac926401d872a007401183710dea1cb200ec023003a0bd41b880cb00461af40ff40cb8726008c00e82ff05f20dc416d80cb0e5a15a4a8d811b839655a405e40cb8046007417a83710d7a1cb439086a32826128c2b640bd967258dc1968cfb08c2055c48390a51df242b41428014804b0e041bd8bc6803b079437a801d00460dc406585670ad2009408d813b03ca1bd400e802306e2032c2b38569004a046cab481cb0d7a1c8c3908cdb0179046e20e855701764fbc37482b510ee105423c40cb8726032c00e81e50dea009408d813b8e46111208dc02306d6032c00e8de503ca55a4012837106a6155c05d80b90ac60ad4016802b0052053c2ad838f0e460acc10c811b053625ea08dc15f189a15fc55a40cb8726079400e9569004a008c1b58723056609f44c9401d871e0e4c011837105ce06fc0f285670aae15a437a802506d60d4c39187212d7e347c35280cb03962d2c00e8293055e034408d92711616273a08dcd1f004631ac18482d105a632dc211813b0f62191c66788c90c9200443fd896713e226ec36d8f748197008c35e81c9299a065c213816d0602084c08d401d9a3e267438a81a505b6072c5a580cb003a13ec14a95970fb60e22065c6f50d7a1adc06586df061217cc35082d10882135c68d822e843308bc0658237011630b20dfc02500460dac1b886bd05ce1cb437a83930e461c8410c8053046a155c15e86a305520b441699605084606fa15ec4a10ad90aa6011837106d60b9c1c78b4b05520a4c11a8557004a1cb41c987230e4208640298d1f0d4a092437a86bd0d46273c16882d318d60c04211864708a6113426b8b23199e0af43d7856d08da13bc87d84eb12022322154c02306d6267413ec2d927c214fa11ac02306d626749768487199e25ec29f837707b1086637a86bd056608d42ab8427043201544b794cb14ee1a8c16888aa843308644ce42358dea26742b18f290433156c16c40cb8d6e349c9c840698d7a3c1a012c069277602043219569004a008c1b886bd0e5a072c2b48d2480d301a4321802306e21af406582f503ff12e435187210e59032e1c7802306e201a401281e50ace155c2b496bf0c8a190c31a86bd1a3e1c8406582d105a60bcc18081970396027c3f788ab077e04ec22f4197a99a05b4b2481ff0c21032e39085670aae15a432286430c6a008c35e83090d462c5c25b81cb08be29f4a664069804a07942b4841d0c8a190c31a80230d7a0b9c17a87211a164d9423184871ed624ac23b8478804b18ec321863500461af4012843f2cda01a417a80cb09721a8c39081e481971914321863508b60b14390936480d3008c1b880250c76190c31a966d00d211540f280cb277601c4afc8219071e1c840cb421980461af43509500832f190c35e830916261a8a065d3bb010201c4042863b0c6a190cafc864500461af429894d7189e38ac93a4069804a4eec040864300461af406580690e425982034c02306e2190c31d8635004a57e49dd966d087e191422d836b2de2032c0cb807101060214ab4838f0e4201a416882d30fde09f41e083a9102101a631d8643087e18d4322966d08b64eec03895f90d7a1a8c18483ab03ee01a20cbc071046a0efc3f740cb8c6a18ec32182c52cd90096011802503ca190c17a82f90d7a1c8435184b92c6e1e0c06584fb0a7d032e32180230d7a1a8c25c86450c7618d402b81fb019612bc13b84ab0ad9032e0fd864300461af435192791af25bdc0458087258a0ebc06583de816f062c79140258726008c1b5899d071e347c01282a904310096011837103ca0b9c1c78d1f0e42190c35e802529965814308896f14ee053c0a389cf10a602242ab8301016d037e3fd851915a5009606f802306d60e3c352899d05b6156c1728293004902de9cb80b6804b347c1248025032d0b964ce82d98a7e5bb4560409596f202546b08b5907f210b416c852509e10b6627d952a83cb008c1b8872c832f347c1248b4b24c60c4c77087fd031606547e240258e7e1f1a011c02500461a7c31f834f004a0db401180478c7e1a7c2934023808e008c0f28903004a0794023802305ca1ed41a5800d05b2065a023c02306da0092011c02303ca00946be804701350b9607d8d7c80c70d845574023804a1cb4af281e500461be4006945b072a1c8c172845508b23bb40418215087217540314439804a5794041821506023aea172c5570176158c040814d098d057e89290e3031240c2011c02303ca00940af8d7d008f02cc07d9563008d057e01181e501360092011c1e5004a1be4006945b0e5a57941ca838f0e461c841c9843f253211a41729525164e110c0418081042a1df4117814d02be51d4235900d04921ba457b8993087214045aa80230ff61b747de4443804a07943968395071e1c8c390839308d20b94a9286f9277636f4221876685cb1be4006945b253210fcaf28573010608bc2b8875305c915c62ad85708ae71be4006945b0ab64eec6de84430ae22ff44e54571801a1264593446983ca0034a2d838f072a2d9405d80b9164e020401481470ab61262162c57108d215ca0f2c1e50d3e009431f92c883cb) (q (ReplayFast.packedGroup 6 0x49fa10cc00b008e1c3c07dc6910c6e1c9439640cb9cd6373c7258df71a86367400b82a9048a1fa2023c0cb008e03ecacd823526061a7c1828218846b0e6402340cb8016008c07d80cb008d08ce6fb828919e5073608281cc84631a7c2d885b70046566418541cd881a136a07dc393008f03ec005959b0e1e07342d885b70736011c011821b043328a4aac8aee808f011c07d800b0e1e07341d2839b0d3e16c42db8305042e4f0c0e38cf4839b03ec023959b039a379413e813d09821c3c002803f0e4e0d5410c811f2ab238d47358ea91c9633cc74c8d9d1a9e22cc3a88742843300142d885b30646562c1048c5d05020b145968ac5046a37dc67985bf03321b8450d41cd8016011c07d959b0e1e13040e6815f1b9e394c6d641cdab1608240afc1cd000a556471a8ea11d5256246a78163117a2e6a07dc047001618dc31f815f02de08c4acd80fb26b20e6c0e382b30466002caac80232b2233d207dd59b0462011c0af800b0e5a0e6c10c84c101f508663178637000a0ecc31f869f0b6e15142ab85672786555c92682af060a08cc011955881f7057c00586372b360e6c3968047000a0ecc997823102de18fc2d885b30b6e16d407d88f30b16157c0e383e70566086411b82332ab258e401182db046a0d9c1bd8e5e846b16c42d98b2d15622cba119c5b30b6e08dcad18e4a84630e540afc0470982057c1cf959b02be011c2d885b30646562c10482311bca317414082c5165a08cc50e8a1b142e4e149e542338b6200141d9852c8463002c31f869f069e0734aac8e6b2b12081a104c005076616c414d41cdab7a5674457415f8016011c00e8005076616c42d9860b2ab238d46e78d4f071e39dc725816102be4cbc09e8e7a82bf005c002803f02be35c46ce81ab25d2012c44d81c91a45057e0268ae8808f002c0af870f008e002c0afc5b10b66182c066815e808f0e5402340cd8d3e16c42db80cd0435011e023839f0016011cacd8197846a057e34f830b0046556471a8e6b1bee50dc1418a08808f002c1de8047071e229473d801d02be55646e98d431c6a373c7258d9d1cee08e4465815d0ec5057e31f869f0612149a023c3bd0822515434f8261008d002e2cc85950015033611a926e80171cac005401b83861e0a005c59d0015004e0028ea1002633ca005c01b0016160c08f959b2ab23ad2051c545000a0ecc2d8974b05ca310200dc00b077a160c00d85530145032e1cc8e3a8147549434f85b10b6e028c1828217010602ea051c1110d221a742d985b5017602141f085092d5d006e2c1800b0d3a1a44286869f0d1659a431f834f0b6616d4ab48aa3039a0f9c6b78a9514022b3c55e80cb03023612005c3ab077a065c49d83930c7e006c31e80a32a4a0bfc16d81bf041215d4002803f07661a5c2d8862f0466057cacd8c670f06069406880cd03ce1e2c3c687950f8a1d148c38051001655acbaf875f2946083c19885bd04625e420cbc3ab0b06566c1c988bf092e065caac43ab877a160c348869d0b6616d41d5801b0aa602640e880bb2c0202141f085088757160c39481cf28b618fc34f92c9039e1da415b438b86ba163a1c4c3611ccd0dee00c8005007e38642768e390492247a1b0c0050b623ad4678897f1be90cb62d8962116590bce7178e0f052e3482172c0051bbe16f473542d985b209341208dfc85b3392c11f8e10858b0a0c1438cc6857b0bfc10d42a982b60aa215ac10702950aa60b08d2c85373684bb697591659077e00285b103bd0a0600285b119ae377c5648e6a84fb005c6d480e919850966281814c846b00141d9862f0b6e09649264233802e36fc0788da882bf057c6f082431bb506fe0df8b1f1b850866028804b1a31082600283f307ea3a6a0ffc1ad03cd079620683ca83bf36846d88cc312fe373a0dfc16502c636b20cbcdcb1b36062c678415f9bc2385209dcf652b2635d40c88d28823f56bc08f8cc3032635d209cc5750ac2157208dc44f0175032e1ad8367158500761ca801c817b07243c1409580ee01d4a2a401d8726025400e85b10b66182c0118371000a0ecc31e863f0b6a0e3c39680cb034a07242b483e7083a046c04182391a36523c1de8db502720bfc00d85ef011e028c05d842f017a36a42588cfe823700141d9951b1535032e011838f012a007406584f30f060ef205ec1df1716562204ac393004600741b8813b012a1cb42b48567071e02f400283b30c7a18bc16d81cb077a55a417f845f15aa046a05ec5b10b66182c00283b3265e0064348869f0b6e346c10b8233153613046fd8dc71c1e37b473a8d6d1b1a39246f983150d61025609d801d00460dac1b882db071e1cb404a8563000a0ecc31b863d0c7e18bc2d9815f16ba0abcab487cf0179057e29f85b30b6e08dc13e8d5c812b008c00e838f027616c42d9860b06d600141d986370c7e15b40cb809516ba0abcab495570f9e08e40af8c66812b16cc2da83e70032001401f85b700460b6c11b81bf154655a404a41bf95ba09f46da41978b6216cc3058005076618f434e862f0b6e346c29f821704662a6c2608c4d08b6027475883d918ce076445740bd88be2b5405e415f8412125c0af88ae8277007400c85b10b66182c0118371000a00fc1d985b705b6121ca47813d085e085cab08e7b032e08cc6fd838f0e5a15a420e81cb2ad2319c0ef813b082e) (ReplayFast.packedGroup 6 0x18c06540fb81020352031c7290a92018c07d8ca3166e309202fc18100bd03ee06687fb0d4e03ec09dc35f014d03ee60286510249033609d87fa814f50a443e92d71391018e0538549019a0ecc07d800d0322065c0318a98832f00341394191801a2bac0068781280622144008ac7152e0bb456c40fb814e132c07d415f8aea158429d40c1907e030207dc36b1a0a0da2066c0cd0a9206946428c471946106c07d40cd814e160c26585490199033e1bb93dc819b033c61b80cd190d033e0af87fb019e31220afc17f0766106c3288539105e20c4400888728462604a0d40178d06005a09ec6530ca2283a067c6c10d4e48acafd40a78e52152405380cb94e2293c0678a86814f1fec06585490aea003429d86bd268204740538c85188e328c5fb841b0a8230942d193fd276e326c5bd826516660e0c32a8858814f1fec2a4811f0276029c6248bd50a82301209dc617190d029e3539369110e1dfc43e921325ae220c3f68885100219440d28575121a04941af81812c6a21a40d0819d093a126c1378271014e19ec43381e70f121cbc4fb92b51321049661392b51815047eb5e800c819715240658c85150e311c20d80fb0e52328a07dcaeb02fe5042065c549019629c45278729019f2a2495b8a5a819715240658c37019a1ca464340cd8ff61a9c36096e526d1032e39480cb158e2bb495b8aca81971fec35380cb189257ec360922a819705fc3fd86a726d221f496b95fb2a62318205fc0050df210649bc40b9817658bc0418f83017202ec156802b019d02ae0558ecb214e06dc7c440ab9d96447a051c66514b502560aa81fe80ef14f41a8401582aa005203ac10513c900260448008809319b4116401980325a0a00ac1af0029011e07089f48033187c30e40178d9e13a2009c3ef11a9002e0ad87628013022c42f40058016004c004959b1d62005c1ce8019001238bc46180052ab1006600b80090249001600283f7002e002401f86910c6e16c42d9872d2c720e6c1ca8e491cea1c9473188a5125e0d9400c8d6d2ac21b9a00bc0091b8e005c00986970012256463884dd012a016473d80550032015c0248009000a00fc6b68e0f1d2a3ac40aa824107461774010c9710e71005e00580130012001401f83b31b8e005c4618173008e3ac41fb80211a8e35042068a6f01fe13740468d97047201d46b6804d02aa4dc409b4075801213cc75640218016004c010840d08ba54e40048ced000a002c4618173008e3ac41fb8dc7002e00fc2d885b71c5e01d4ac58e4902c2374c1278e0f009e234415e8e6280eb002400283b325460cb2010c0090016230c0048e9d02e6011c7588dc7002616c42d980751d5a229474a807708e2008452b4077800a0e8c0048e9d1d620fdc00b83b90fc21f9c406875108fa119c6908f831b2e0ce46764075801222bc75840478012371c00b8005007e16c42d99769271e1044b428e2f270e263c11c825b1c92383c0b0804f008e4a1c9bb9621052654841794047801200141f583f31d2a04f474e40218012007468b4013801600242c48eac80171a5c4ac80098d221a7431f869f0b6216dc004807700ea01c4039800b0026165c2609491150a085c2af92c90bfe007418580228017002403880210016032c05180ab0aaa02d405f96f9008d02ae004800b019601c401080b5017e02aa051c0090016028c065c09500b20154348869d0b6216cc5428c711ade26bc4d289a70bf63ad2051c0cb0012008405187ff017d032e00485b10b66236c46988c5118e02ac35393cb0d8617ec28a94f4817f002c00e811e81572b4404a805900aa16c42d988b911a6231446385fb0789028e0058009012a1a7c00984c1008e008c00e926f0462065a023c05300b202542d885b311a6231446380471169004e0098008808f17ec311401395a2025402c80550b6216cc4d589d313c22ac41e2400981960e7410c959b0196011c98180091bca0e22004c0cb017e4c0c10c959b01560024023800b0d3e560406681bf060a240c0ef978f05b2028c4578cf30332004a066c3990197002c00283b30c5e16dc05f80cb2b3603ec066924d0116155479240fb817e00240658219074a18bcacd80ab008e002c00283b30c7e1a7c2d885b70e4e0d3c066924d043649c404593c30252380c07d85b50a8a1a4434e85b311d20f840e185091ade11e474f40fb915e25cc73b40cd8432032c05f80472b360e941c440cb817e1c3c0658de52b36011c0058005076618bc2db80cd249a022c0418555092103362d880cc819702acacd8009008e002cac088af1b9e08640af40ab89820026004839d001202ac06540cd98ba0d8414040cb8d3e16c42db839b24de086cacf959b0eda38d47358df71a863674141819104c102fe023800b01f502ae1ca8009801202fc06580ab097e4c0c78483992b3e16c42d98a25144e28ac50482e50bf608ca065d769077902fe00485b10b6e5664055959b0d3e0c2c00283b30b66379409d8b950732567c5128a271456229c2fd80ca81570e4c004c005007e16c4acd8219046a12fc13e80cd0412317414082c5165a00241fb80bf0b7a331c69582bf02b61eb4055955e80130b146fb8d4319e650dc121800902b61d544e342618b622cb42d98a091436285c2fd9436846b566c10c80cd0432566c02382092ad2005c09d95591cd6350c6ce8b71286e))))) (q (q (q (ReplayFast.packedGroup 6 0x166c172421b8e6a56c20eac2250f4a18aa0d9c1d5039e03d406b409b894e0b5c0db405589b60dba00cc2e90032182c1b694ed0e561ee4393832f00aa1fec04d81b30d52533c32f85fb25f21b8444988490bc2086c97088430b522d7c5a68af50c9a170c188891504fe471210dc5a90e922c0c5ea864f0836099a0d9d4cf17c617ec3a48b69069202fe0068a70813700641748b2d18fe0db4a76872b0f721bb439394cf188216ac32f92f908361954449883504ca0d3202ac0190f721cac39387fb299e14fc32f80550bf61aa404d87490dc22da44dc93fd1745026e00c87b9065e14fc02a872b0e4e533c174860b06da53b404d93fd297a086c3fd86a90bf6197c29f86e1093226e41c28b9715f647148aa864d083609fc42c409b8ff61ee432f853f06da53b4158929f1126223c42492af2bee140202ac7b905d20db4a768ae118fe31041c2871b083620c429c817f150100661b680190de61ad425086d9036e0b5c16a805504420f7202ac2d50db24b84a89863b069900661b6834b00321c9c395831706da52f42b7836d29da026c35a872b0e4e0c9490c92e1069a11049fa869505ae18eca89939f00aa144448e80bf2a2a133202aca0513fe06ca00cc36d29da026c393872b062e52f417487b9187a131c00683a106a24b8490c834d14e21a5431d80192a260154243856b273e28dc4c28f4723c6105c8ed431786da127a00cc82d1062205c44a871b0e2e199c3fd8b73169a2d9c3548519092a006418b92da8a032d7c510929315410ba6b5e82e883bb07743938c2483bb1ca460c85250a021ca42178293181e259c4b196870ff625ec2438c0b182e1a9c9f58c9926be320c43e851d0a3e201441c887125ae15f4a9881d703ba1e8c0d581a92e3635849a191950cc20a94a3a8c208a4b14046079677158114063fd85250e521402292c72917963062238c4710c1a200c2bc4511898217341b445018a02302226ad60127c6053c0a6869909aa134c0188089275514069f588870e7a10bc28c857512f615e227fd52525550cb67048deb023a0cb2278c03d1479104e243841289df0e149f444eb8d561b04bb044e982da12aa26dc5830b3216742ca83aa867f0b3419f44738d4e11ca029c05311e9131e0298954839b014c0e6443780a610da0bac05302e912fe029891685b3014c16c407780a601da25cc0532d8d12de0298d368963014c48844af80a636e2139c05304e512ae02988ba893b014c92c438780a60e1a24dc0531c01125e02988f68923014c47e448380a6218a23ec0530a2111de029848288d3014c26d445d80a6577a211c05311dd0e9602988ec864b014c47542cb80a64bba161c05309550a2e02982c283e3014c47341cb80a623920dcc05311c102360298422806b014c01a407180a6023202cc6f50dae08b202bc6af26c22b1a02ad54d0a72106c61a405380a6233408f807080a7014c4b489f913ae2522029c8cd00e2003402c805700a601540dc8395073a0e6c39396bd055a0b2c4f988cd06be25a20dcc05900a601540e588f880e706041d2407191f201660398071034a01640f8845c80b306e402c805300aa11da0dcc59100b311f4192805300aa2b7c2349051064a016402981b9051511f602c8055064a142c4d54325834a014c02a876900e201cc19244778b06009a20ec41d15b911a602c805523be422426f91e888c319943ec445f8d5e5d6a22ec05300aa156a22dc6c71c35076e0c081da88b3003451b4455adce1c02190c35f2dce53520e9c3750cc64cc419087d3025e1ea4a5c81d288a719642e8444da3d645ec14a91a088933d1479582951e450bce2c282f2888b15947ab4443905e224c922444186da5af49708550865b1da43c1832c84334eb4a1686d7043110fe312950684830bdc120443d8d0e1a4a21cc78924f510b618a81552891109e0068a8888330b6c006441781261d5a20ac40f131d0f9ea6283dc87b338cc50f43cb8752518a1e2d0eb0b1a43921e0c18111621c6c33d8683106252c431486210fad0c6e3ac879d180e031a0d8c10d063604d2023c1b10532011a1dfc6d50bed0ef623b8c8e877304cc176436184a20d8215cc6eb0571018e2c2858100c50ebe1b1860085bb107c32982dd10fa227a1d5c2e50b4d0e961af925104d65d341a288312e790e7e00e90ea866f20c439e881b2a9a15ec2bc833725b50e269ba85d911b90dee1bd8389032642e48238f7b001e42c2165c057059613b448d42cb85960e6c15143899e4e3b9475f800f1e3d0dee798819321850d8635b893286ab1d844304351946626c4534432d9fea3d7c0d48fe0863f112421e81be8193039423380c886172fb49c980aa86131a9ca7b42f38b020b9203dc07b154d0bc6a8d926e85db1b1c18f42e58e56018a034c17f13410016002806885b300147cc42c5800a280a15ec0050ea50aae002966c85530014a66429b800a342a144c00519950a0e00289ce85030014586427d800a2702139c005121d09c600288c0824f0014093426f800a175a130c005055509060029364846b001420c4233800a0bc2118c00509fd08b6002941284330014a654209800a11120ffc00524f1077e002925e837f001432341b7800a1a8a0d0c17f2a6106661af87cc80f72aa45558aa500f62a720cbc3a307ad018e2a9806283230d7c7ba40cb815e2baa031c7290a92) (ReplayFast.packedGroup 6 0x52a46c14075897a3982000c407006e385c03580751b5e020c06380010f0634bc13f810102d638dc067824901da01441f7802125ce13743b5814f020e048a0a0c5751d0100862d685ab07de0082080cdaf0f0634bc13f807101f2360c0f88d0c818f00ec01c8d2f19aa059c07f80708003000473483fd006e385c12580751b5e0504067400180ea36bc01b8e17195a04040008dff0132395406381410492090c71b8ddd02d607d4415891904fa0aa2063ccad0b5600ec01e89dd018e34bc6ee85eb0066090491f414180a20694076806b0b5a16ac97387390f1e1e141eb84dd2a3634bc093c27f15c5031e01e80391bba2bcc66a4099875252cc1d38098800308f40004099ab8617b40fd9347037d020e01b8e1700ea36bc0418087047202640638e69082a37fc000810187de033e72a83a928c63992063c1a5047203b403585af0b520ff40008dff04a6093c71b8ddd02ba21343f987950f1a083c20c81e080030694076806b000202c61038d0c8003013c2d785ab052e089c3ce87a10e721d7400080c6813308e4043808300ea36bc20380371c2e16bc2d68147029a1e0c6c18029020e045c6978099007638dc25788d91cd237fc1fe804f01aa02c468680c1812e1cba03ac407006e385c03585af0b5a05a426181030472360c03a942d275a1e0c0148107022e34bc01d80991c6e12bc46c8e691bfe0ff402780d51a1a038c04b8874813334bc01485ab0b520264734825b082a37746ff82e328b20a4c14b80d31a19026601484dd195a16b42d583fd02ba212c3c283d71caa3984264826e80eb360c11c8169006e385c2d785ab0386393468680e305320f8c3ae87a10fe6089c6ff82531e2638dc0ae8e68806f16bc2d58099080e041401b8e3700ea36bc0b484c308462dd411c8e691bfe030472e815d10961e7411483111c99030606795d680eb026401b8e370182546c697827f00ea3974274823904ae360c6ee95d928c2074a03ac09903ae398428a844705ca01d2060c099006e38dc20380cf1cba03042ba8e61088e01d2067c10502da13a42118b750472095c7348dff019e377201bc25d006d030604c84dd0182049c1fe8e690846050c0a08100824f01ac290410187de395453b8e648183145404c84070182040426e806b104a207498e879b0fca1e143c6815d1cd2049c03381e8824f34bc08081d7013216b42d5822507ae01940738e5503a633541d48af31bb9030626e810500d6059c25c842300e22dd471b8e690472095c6ff8ddd019e397436e83fd01820572080c099020a101c13f8d2f02ce12e42118e37098a39a472e815d27aa462204cce59013236bc07781011cba0fe42bb812709ba094412f8d2f04ff06246c1425f80d61e0c0d285c10a4109466d78e591cba15dc1fc80ef044b39746d7806b104214820d5c1891cc20b9453d4127813236bc72c81011cba15dc077806b0b5e16b4a8d8d2f007606ac686804b044a041c6c18189012e06a4093422583563434025951b1a5e00ec04c8daf1cb2040472e857707f203bc1cc8e3700d6053c0d282250f1a078c006885d0ab9089603591f50e8a39a4122823f1bba26fc6ff41abaa3634bc04c8daf1cb2040472e83f901de0e6471b8e4d0356081c0a741ab807600bc37d8d831bfe06240d5804f047e253210dd39f1ca907c60d48a04824f1cbc3c481e2820302646d783991c6e396403585af0b5a05b420481011cd2097c68482cb1a1a03f40258cd500720244093814b2a36041c69783690435049e2798e64820305b4077806b0b5e16b412683fb0202377412b8071133603f46868cd5009600e4a5b809102320ad43974101849a00f408c951b1b0634bc0e994610fa902661cc8e370b5616a404c8e5d08120e1c0f881271cd21b2412b8dff1bba033c9f1951b038634bc7268d0d05c60a74a2c40cf807a16ac2d480cf02320c1c3fb4099820205a41cc8e371cb201ac2d785ab07f208945ba80711bfe08e412f8257009e39a46ee815d007a212c41387e500de1e7431580e5044e335468682930132070c069422587f205a42d685ab08160ffc7348e5502ba212c3c283d709ba356c73242078392399201bc407020a00da0e9c5af0b520b8c107415d8b5616a436e824d07fa18120adc5ad0b520eea093c25103e1046627b8e5500a201ac06783f10b71036607780ed1cb2385c12884aa819f16b42d584dd09ee39541f883d680d7033c6d781551ab2056c697811102c6397403585ad0b5616a4a8d946f09ba131472a966b1ca1033e1cd8e3702ca05740ab8e5d1a5e35644978e64804b29ec36b81d315ba033c39384a12d660364011801d046a00944ca8207219503660e98add019e0a4c25086d70dea528406c8783044a049c2868bed0d1e0a2414d839d28562edc08c40d983a62b74067829304fe0364a158081061509fe36b87250c76074c3938add019e5acc25080ab072a0e749e192d3069a265413f845d093a5caa13fc63b069a29ec1038f391ef20a6485b426589421434289852b07c1049e3c181270a19089625087831215033e1328563044a074c56e86d70dea29ec01184a1045a08d41638c7b17ce033c60c426592ba2dba112c727191d074e53d967716de59dca3d800d0dea1b5c3938569045a4a6ca4b8c8f12422f9c60c86d1044609b41af837503a60e548b44017854204cc1e880168443)) (q (ReplayFast.packedGroup 6 0x7e69f84bd088e08842434007800e03fc22580ba800f03fc003400f872a36da003c11b1d050006730801f001e00040608daf0206001c72884072909003e023801f04423982000c0011ab200fc6978109008e397403280430ee616b42d780011ab200fc6978109001e013439880071ca2007c20389c519aa02447308d0d088e17c201dc1050971003e0038e510076003a00fc01f1cba011e00380751ca1007e00f8d83000235640da8e4c803f007c6d780071ca2011c007c00f1a5d011e0038e510002356402380011ab2042401d80071ca201342d785ad10b61dcc398808f1cc2594c66a80931b05007e72c83f901de15dc01f8d2f0a2a01ac66a801f00ce13740008d590212075cae28e6105ca1072033c0011ab2216c033877a803f00046ac81a5035a007a035c19500d60194033406b80d61e4406081e280cf01ac409852080cb001c72880011ab2011e26e84df043501162d685ab09be0f5a01fc0071ca2003e2658e60800f16b42d48007001e39741fa83ba801f001c2d685a9077600fc72c840d008e36bc0bb810300e208e40078d2f07ee0fac0228e691caa1e7c0ba8b310f2a38dc0e98ddc808f00fc72c80c1008e164c73040479cc2011c66a80011ab2003c6978109295a211a023c03f03ca396201fc0070b5a16a45a7400f800e16b42d4800f1cd20fdc1dd400f8b5216b400383bb082205cc2d785a900da019c1f983eb1cb239542118e17001e36bc02281030f3e01c459887951bba083c10682db050a0e5c66a400f80023564058841100d6003c68680f901061e743c481e70aea270a007c1730846385c20880011ab200fc24d898f1c6e003c6ff403f8b5e16ac07f8cd50f6237fc14b8355044d001e01f80011ab21fac3f187e10f4a1d643c580071b5e011c1f4806d00ce0fd41f983f707d6397472c8e691caa019470b80ad1a5e020c07c80ff1a1a33540d6886105260a5c4828dfe815b00046ac804d0b5e16b408481270e5e06940d6808f0b963432041c0011ab216bc2d581730936263c71b884f1bfd019602383f71cd20fcc72c83f51cba39842c9952e808f001c6d787e30ee200046ac80831cba03040328d2f02e6011c07680ef01b2385c72c8dff1b0607342168e36808f0194697803f0fba020c72e80011ab20134035806f008e385c124823d0496090c71b8dff1cd2377446b82fb2ac5011e0008d59009a01ac3ee803f00de08e40418e5d00ca34bc0b987e1095639640238d0d133610447348d63048e37fc6ee82a50d6d011e0418e5d00ca34bc0b980071b5e1f9c3a887e30f0a00fc0568e55008e03f466a83391b0502b62d685ab015901960038daf010639743f0878b00ca031a056c46707a901960038daf0fba1dbc3f5879b0002356403280ed01ce03bc70b8cd51cb209fc0e680ad1c6e0b6c73081d3089e3c2c6ee40c7824e03060008d590163069c6c140838fc600fc3ee80071b5e360c3b880011ab2013403585af0b5a04dc0d3810d09ba137c3978e55011e025c0498d0d19aa03cc06b8e4d036237fc15292611c2e39a4076824b00dd001e3f587a5008a001a023c7dd0fd600046ac804d00d616ac2d48403101208e403780e501e2343470b8d0916ea11a412b8e691bfe38dc1838ddc808b00046ac85ab07ea0fcc1fb83eb1cba39647348e5502ee040c20a8175166237fc71b823b1bb9001e3ee876f0fc600fc0008d59009a16bc2d680071a5e042408a81530e5e0b6c0068d831a5e063c04b8cd5003f516c68640078fc600fc0008d59009a16bc2d68007020e1cbc6c180970126343466a945b003e399201bc093021a1cba003c03f02de1f743f1812d1cca007c2c88006803f00046ac804d0b5e16b40e38d831a1a0434060400780023564026806b030a0a9c06e8e1700de09241218e3705f63772000ce65000e05a40008e510b56071412c942d0efa395426e8e5d07de065caee815a800f0004728803f0b5e16b46d78007034a007c6978e65039234346c1804b01c2025c08581890e5e389200fc0011ca216b42d585a92a36137473284f30a06397472a83f52cd5001e6d780370f0634bc0008e5107ea056c3ee876f010500060008e59000e011c00f8daf0aee00de0678e5c803f011c2ba8d83000e1e0c69780371c2e32b40b4942d275a00c40178029016239a402280c71c6e12dc3cc923f0ed6377400f8b3f19a902c6003942d09ba05a401b8e17000239642d685ab0b52092c1fd860310961e1473283d704b23952023c0070f06000472c80371c2e16ac2d4804702d250b49d680b1107e1e640638e6904960fec30140c7805200bc0188d2f195a011471b84b70492074c91f8ddc8163001c02393ad005200bc018942d02d2360c3c18d2f195a1dac0588e69008a38dc25b923f1bba007c66a96531cc101162569749008a08cc36c93c08163208c0038047285a13743c18d2f007600dc70b80011cb203c4035824b07f604642908e5c808f001c06780070f0634bc6c181ab1b5d001e0038e5d034a00dc70b80011cb203c40358d831cca07140e48daf1a1a39342bb8c031111001e6c180c7007604046d7840902da069401b8e1700023964078806b0312011c00380970126343466a8b4904724ba41f683d31ca9011e0808daf0162062401b8e1700d6011c7264101838a3992067c77d1cc9000600080751cb9031e2628d2e8107) (q (ReplayFast.packedGroup 6 0xe542ef8d5503263b62010cfdf1df20474052819b0bbe0e54173401f9dce3cac77c8f45120e3cda007c3ed0191001e61e8adc800713e41164001800e000400f8045001e000c047840f0b5e16b42d4803f009a008401d803d093605d46b980f91982024c01b810d19fa00e439987930eba4ea46d1806f1b3e090c383403d807616bc2d48cd11b56040c0b782cb0472096c6ec8285041a1e4c01b8d7e807700ec7098dab02de108a01dc17102ea108c6d34021807e103c010803d199a00ec668403d83ae103c073803d02e2126c21180f91af61c4c0c580371cd900f60eb840f1c26108c0b980511c8d008602685af0b52010c01e8243008e0a14010820d0f2635fc20785af0b5a0be40b8849b01f233e4048872f020e04b2023c04d081e16bc2d68cd1093632f407c810d1966025c398875b11123362021c40f00863344662849b0b9e3aea021c0ed0086062c03a40439afe35dc17c821c807f355c65c82f902e205d46a284231a92354c010821d1a9900862d785a904860a14a3489388007003c001803f00420e546a44021881e16ac2d48167084600846d3810309861054a92878304b637e416d81c31baa516470e829d1a0d0086021860f01d200e4124840f0b5616a4023802105fe096c2e7923f03f207dc2618bad0066133c25d8ca729c606dc2f2831e8043059c6cf8ca90206105403684c51ba2379c6f781650041011e12484cb02ce044420785af0b52083c3c9879d008e383412a84c31b89011e12485af0b5608a41138311052e051c6d981c31a21010e0b3840f0b5616a4660810309861054a92878304b6332416d81c3198a30a4a2c403f807e32e40b38423199a058412480470086332478980f91966012c0378cc5007a03b465285af0b52549416d820f0f2a1d0404c8ce107de01aa023c5af0b521e7c3ca952505b60bfc1078cc4808709242d785ab04520c4466c403f82c200e40738065007e010c0b38423008e37e4655823f004201b4711404782c2092426580e700723834658802100da3a4a010c04f145a0082021c4cb1ad500fe032806f007e011c02183931aa5014622382e52939010e0378d4d007e010a023c5af0b52059c2118047099638b4142820d0f2e1d44ad58d94808f059c78980f900de34046bb8ca901ce00e403c878d116602b201fc245018235340b384228007003c028800309963832001c00f00de000c02e808308463c4c06080f9016200fc68080471aed00fe073803902ae01342d785a9050a08343c987950ee200dc3c587ad0e820aec0638067007e32bc04c40c79b0e0a642628d1c807f01340ab87950e821e2c3c98771007e019c73740b19c3a0c4c49a8d7a810701bc02e80030726020c06080b1099632c404c40c1848a09246ea40b181ce00e40ab803f1c46010c6f3408382e604bc041406782ae06bc03388a2815b02646f3405d80a2000c1ca81571b4601bc6cf824500ba0e4c6d3405d815a05cc6e08ca7007203a402e40ad80de367c2d785a90846369c142820d0f2600dc6b9405d807e02646dd400380a2103c664825500063304081816f00e1000e0358051199201bc6628245007a055c0568ccd19b20c4c00180e100ba32ca056cca502ae03b401f809919c101be17f95ec800716b42d5806f19c20fbc01f84df00061aea037cca5013101460ab804d047e0c54028879d0f4a1f043bc806f015a0e5466080ed066613146739473198a00f439c851b11463362056c0510f3e1e543d2823f081e16bc2d480ad016235cc081816f00e2096c3838d76816300e402685af0b5a024c0868736815b0c5449a84cb1b2901be1c984cb1c59019e28b81e6801f337400783931c3d014611f80b0801f003c0288e3d081e019c6af8d8900de02b2058c5af0b56213a033c1671b12014471e840f015a1e243c5879d0e9e019a056c18b02c201e43ef81411a29019e0288e3d0492103c2d785ab1272378c17f825b2be201c470280f9044e0a5c68a4051881e126c0ba8d8901f236dc68a80471276357a023c1a90316055401b8438808b0004003801f0726014470f80451cfe1304741404599ba03a401c8e8b07fa01146db838d1c7a0594023806700961e0c0e18d14808b3a2c022838f1c7901160b183fd0a2a3374074803906460574023804500ce2134027804b1cf2059c3a78e051a2a100407c8071049e362449c8de280a3001c00f8051099633aa035c4c519cd014600080070726007c028806b011f24ec2658e4680df00dc3c4406b80ca00e41ca84cb1cfa37147168eaf1ad6058c12583fd009a365401b873880a300041c9801f00a201ac0328515072a00e46d380e91a920134037406b81ce01940b283230072132c0358eae8107020c0c58d908107039c6b38d9100eb00dc0d38e6c80a3014403a84c52d4d01d60b2952505b60bfc47f807502ba1b7441387cb066901d60b381111b9a17f475940518072039c265806500a23aba032c4c509963a8a028c16100ca3aac02883cb1d2501be6e68dc102ca0192036d525099e0bd4118951a80cf38f40338d5e80d7391c6b58067809a01961fe8046806f013401c85af0b5a00da023c24d11520572022c3f100a216b42d58cdd1c7a39fc01c824d02ca057442588270f0a01bc1eb804501ce13746af8db7125a3a1a00fc01f1a69010e2d785a9050a08343ca87ad2c1d00fe02684df0041) (ReplayFast.packedGroup 6 0xfe2aa8a87007e2a24522855314f62864329835d010a299424a808f0d4e50a43628519110e1c7c1668336811f29940a48a5c810b0214502826b06ba194cb3b8a21011e228452e408facee2884353942908aa2214b2f8a30810b09ac1ae818324a21dd41a288310cee221c44f4083a4a221f496b8774807f01e42a6803f141628d432989d8807f286436680790a9a194c01f8a21130a4b1c447873b136e19cc353922114e6107c52e403f80f2194c01f854d0106021453986a727fa4a2c514888306c60c9c16487b700ce0ebc100830114d902162a6803f00f2194c04192b514ba01e49e386832bca4ff47c28a291f1a2a02041c6ad148101e62aa8a86807f155419d80c30676155401f807901060d74467408386f20b34366843a80f300fc51840758d96123201fc54d0aaa01d451a833b007e39c203ac66506761efc719406f8bee57d42fa4043a2ea466414b8fae807f00fc021406d851a3b12010c0211d8501ae0018d6480cf1aac13440658d5221e202ec6f50431016e070809480ab0d0400c40518df2026a002c69b000900260428008809f055440f404d86be2722022c08d04e5010e5178a3b06ba282a01fc03f06be2c1a01fcaff06ce2f3201ecb5706be136201dc4a10a560f6c18e40398c4e00ea01bca471d4e2922010c02106be0d6c5994021961e0d9c61240158aa60f2496e8659215611da009c147029a12b408b8270800755a40018015214a0084009800d1a060be4863816105fe42b41228ef901ce0b6c0d2803706621f143c681e70aea0e7a01bc0151a06004c006800300420be486390db0626413c05e90ea802b004c0e3803e8027000c0108013002a00e486d8037007a027ca1582af0cde0c6201ed64d002500e61ce8012802b03d402180f5030a3be427080390f06413c07a816f030a16948728575009a056400a898f1e26101486f90e108620e8c26f8432802b439485e90ed00220a4ca154013800600843c1904f1df24294681801305b60bfc17c90ad218e00f40228b39050a005486d4045854a4822021c2a501a600ac37d403d80060084681801305f2431c17f90ad05b63be46cc87832166010c87482bd03e6413c18a8245214a039c0aa804d008a439401e83ed07e6438486f84f5273d0116206859f1d01010e82790b3062a091477c90a501ce055402680390086439407c935d052622643ce873907d203549ae802d0142027c027404383e609141fc803d83aa201c14992092179004e0018ef9214a039c6818021007200f401680290142027c9bf812d218e02240b990e9008601143c1904f02aa0134268804f21ca15dc42b801309ba0f7c870404f809a3664740857500264384b3183e109ba5b642f38747037e0fd41d390de808b00840018d03007a00a49bf90c7008604b40b990e9011200ac77c90a50f06413c0aa86fb167213441498cfb2be242b4142805b0aea15dc74090e4808708fc12290b3024242b201ec021007a03ec096403d8006011486f803f0b964394852804321d215dc010811300623be40738d990f06413c01c80d5009e02142678013007a4382022c0030b964394852804321d215dc1fc80211df2039c3c1904f007210c4022804f24a6203a027cd0300064bdc59c838f008f09248634045a1ca43a41fc8480808700fc6818589003900fe00190ea807b077c1ef401b80d25b7c60b400380360e5401080030f0607246eb400380360e5467d8043021a0b7c001892902b20e3cb1b803f187e3c343b88789007a079c1c98e7c807b15d400e8f508007000c00d839500420e3cb1b803d0006006c1ca802100860b7c1c98e7d167205cc0868cfb2c6e30fc483877905b61ecc006812d291200a4b9a94f2807f006c1c9800300360e5401080432c6e043467d82df187e00f40c581210ef21ecc59c8e7d23ee0afa01ec2450242011200dc0211a0603d401e801b007e003401b81850e5616441ce801f0a96475201fc2db007a000c00f82a506c100f61cd8d028007000c1cd8021008e000c00d803f05b60e7400fc4b3007a007c0c98d3d238100ee01d9172807f0e54001403b8c4e421c18a91b08007011c0108d0300a20be4b1b800306220b7a001c03b00a200840238d0305fe011417c9637048a0bd467782db007e010c02780031252059419887c10f861e743ca889928720e4c59c82850891013ea8d8020807f04bc0e7801d027201540af403b8042011c68182f92c6e0bfc022824505b61e0c67d804309f600fc01d40478042549402e8d0300a233ec021804f021a011c044808702a205cc0b889292c6e13ec11f88b70ef21ddc3b887c907261e24a928cfb001a238cb1b8b391cfa50c49738333261e3dac28e851b15ba079c559858d225a5d4427f40478042549402e8043021a01440278cfb1a060034096806501ba03e407b8f6b167208f41c7963702ae13ec09a88e30eee1dc430394311252131402340658052003406a405d8042003407a8037030a16441ca872b0406475201dc0211e8a062c88e801b210e064c8e082f92362055c17f9151048a0b6c086803700760e4419888190f8225e43b8817d0269014605b90f6808f44840c58f48808b43c40c58f1a80873b9c0c59060807b00f4773403f821a0c4c0ab86b3187d00f60c9907e807703d40c29345076900de07a816f2d7a04b401482d7284a034a010c2e70042)))) (q (q (ReplayFast.packedGroup 6 0x1c9c613835b003e15d4217803b1f0650bc9f7803d12ae473201ec72706e2007400680ab15d900ee4a187b90e4e309c1ad801f01523cfc1b88395001a2504786401f8f72007c3938c26803f1c9c624801f00670dc4a76401f95120034576817d1512003457694ed0e560e54648801d03b2429a004c98714f500161ca81ef03ae00240068005003e1594019803b007a294c5288a4b149a04f495a403d801a29ec01e8a8f14c201b443f403d807a297c52a89db14623bcca0c403da44e1b9441c8a7319062a2a01dc00d007500ce1ca94ed03de0014396401f800a07bc396839529da0014004800d07360e540f781eb180200cc00f403b980200ce23e8018803f02b4b55847d025a155c04f4005800a007c36b8569294200140168264803f15a4b3b81b28013001400485692cee528436b8265005a06ca004c03f072a111400c8395007e111402194ed0de60e6c00281ef073a075c3fd8e8f003e002406680332a060b4c01e81c7007608ac156403b80a600ec60286e5181500f636c84a106ae143428a803d0096014e5fc8c2718922cd45be837503b5012e6e4803b181500f613b8ed0806700fc0f794cf072a53b400f808b1e4a1fec74780430736001406680330f9e00f497c888f255e05ec04794b1161d00f65fc8c27166a0d6c276403b86fa0f02019c03f03de533c1ca839b003e002411c808b0ff6010c35e839d0606536c0198263043e08dc01d948b000654a201dc4a107360e5400281ef0e16130428685e3038e309c59a835b012500ce3058c1b09960eda00fc1ef007e1fec74781ed072a53b405d804309420e6c002839d03d6069425f803b0a56533c00f830529b626a441d850f0aca071c1f280cd011e0ab44b5803c803f001425f803b007e07b41ca94ed0176010c16d839b073a06943e780330e16007c001848e8067001425f803b0f9e00fc0f794cf0a561fec7478043072a53b437986bd0736075c90a94eb019a012c019802b05a2084c25b860b0996014c28583e5011e2cd458d86e51629023e04b8c4d17f2023c5e4409792ae25ec047c35b1211014e0ef841280970e5490a8005097e00ec3e7852b03da53b405d839b03de0e740d28217078e150c926850b2bfa071c156803d094a25ac6268a0709d901265e88c3880870e5401f839b03d627546c58c00807f07bc396403d86f60a8a004c2d10421001600281c3073a002401f81c5072a0e6c06782ad14420034b5e8b57034a00f4b5980b90092010a01ec0cf16ae28840d2804b1eae00f2025c0cf00860de45b68181009342d418890c880872d1c0c080431efd00f6067803d22da3ea486984512321010e85a90bf21a608f4025400583860e7400482ad007e07140f580cf144200341ca839b000900261ca81c500121adc02194a127b608dc5db95e5015a54940294043801200fc0e281ef073a07ac0f68043046e012435b896b0762043a024c34d2d5618ec13d88fb0295010e35b8d812bca298a004c03f038607140f7839d03d607b40d29529001201c44c788d9049e010cb3b8049001a1af418192bf011d024e1ce948b29da148c260896101321c42047c39d07620b6ca9492e10e5a522ca76852309960c340478193067a25ec7a6408fa15e3dfc49b90be8093093c02483c301850126056952525c20122021d2e1007e07141ce81eb2a36052c0028029015a591402180538e4e0d644a74043801a043c021400983860e74970803f038a07bc0f5839b0012003405695252be201264cf894f067a2912021ca0d143d002604589e7000a1cb43798d312a5219b402486d907b6028400482c30a1100fe1cd803f001a0e540f580430009012e071831b06b61eac23d404383860e7402582ad072a00fc00696bd038a023c02980930e4e025c02180b996ae06045b44097855a42e474290cb16ae0d7c5bd4093a1ba0034b5e8053055a010c5ab8181168e2db42a08b6a811f07148f58395007e003428386d700965af40e181c5073a023c04991852172064c7934093855a176c049933910f5024e0498e85052e30a40c98fa2812742c48b481931e3d023e36b839503de0ec2025c03f001a0e54047804b15ce536a025c08f072a00fc00681c503de128404b830505a2012c27b809309820c0a049c00d01aa024c5db9513294218b4a45872c812726f404980b8809707ac0f681c5011e0e5401f800d0942025c18280d7131e0e740e182db1f5e46648d9915323da47a402580e309e1035e250808b0a565b5c4d44097849e1adc3e784bf00125b5a047c395038a07ac8d991c3011e02b4002c00505e1023e16d82e12a4a40b201fc1ed03d60e740e281c3072a035c06c8faf21ba025c1cd91b3233203747a380bb011e00fc8f540dda3860a1c4228f1907b20a4c81694a1176e549206cd6bd1b160bac6be892281af070c0e2839d055a010c51040d5a1b63d140c991c0819f3d847c982951f3903261a780c78c8a09ec13c84b08187094c1278304818317e423940bd8bf611ca05bc023140902c61b38a04815b003451440a184ee0a0413082b2813f475481c82e12379026e26d872c8133472c36e91d0812b07440558adc8127196c3964091a6ce0f2432c92dd1d7a118a047d2ed14e1021625186f70e3a19641c4407dabe201ba03cc54d14e200fcb5e8079145228643fd923b11061edc1b18a3700fa019c10083011501) (ReplayFast.packedGroup 6 0x29143fd86a70e32286201aca5b0e5229ecb75803515061fec28c8bcb115a293c540971926ce030453840358e5229ecb7594a10ace1fec53886c50a3211ccb978964803b48c49c5806480371ca400e86d5294200d43fd872915ba14fc04f8acb15821a9c166801b29e2037c9cd8039a5da2b1a00dc7fb0036281200ec7fb0e521bd400e86d729e21c9401a8a05004608b4163801b813e2b64560801b0d4e0d7c92883450c36064201ac2d9016d00763948add003a001c16c80b70e4900763fd809f0d4e1bac00e853f15962b645728ad315820b3402a401d95a62b2c28c8bcb15ca22b4563807915c1005e1af8a048027026429f809f011e024c00b806a800f1ca436b8035000e1c84009839512a1004e0d28bed006a1b5c34a868727ea0174009814f003a0204014942501a6025201ac039006a2c0c07b86d70a3228e4050836700fa21f444392d70e7a01245f284570afe4c24271872126d5012628c970517b900e601a80f70daa14fc5f8845717c630545ed40358e4200d407d86950daa1b5ca1292192bca08dc1c98395071e0124077803901be1e0c9f1886f225101262268a20806b1c8407d80f912a20d4c1b584972bca0e5401a8f851cb61c0c44187ed110a212424b86952592509407b86d50dae1afc07380ab01be01ec16486af1622012207dc6950d7e1b5407b80f908ae1c8408f801f23d603ec9be834f14425bdc8bd844d06223ba207dc35306d628a416486af0e022d4453840f98e4202a407b86d501f2115c03580e30126305403b40f98d2a03dca12809f0266076407c8381011d03e6343908900ba447a07bc0f70dae1ca4634401d803a29ea07bc6d716421b5436b8c6f01f603dc3fd80f9286a220c3db888510920d9c36b86950d0e2f7c5b395f7266a31b42fc80fd0402019cb5e8b9e81fb174c31a92c881f71fec07c86950aea1b5c337827526fa4ff400e800d072a0e4c1c782b30fe255a45ef8ad3173e07641938e57220d03e636b8a6481ef1b5cb7940f58d4e1b3427740178446198c00b40f3892a4b04416881708e651342458bce81e31ca461387fb010a1a9ca858c45181503be0558bed28b6580417340ed8152293c5328bcb14b503a662a8c8b16de0a8463440e784ea4f12072c0b900ee013c04c80930fea01aa020c1dd1809006600c80408137006404d4037803200da071c0190779038600c8a4681bb0064b9340cb8032032a06cc0191749035e00c889681ab00641ac402180320082067c01928cd030e00c8ab6817700644f640b98032323a054c019150d028e00c8bb8814300645fd409f80322baa04cc01918e5025e00c8bf68127006462f408f80322dea045c0191945021600c8c2480ef0064642406b8032326a031c01913e1016e00c8372809f0064623404780322cca01ac0190aad009e0e595e500ee4b24214842b05ae00d2007c4db23d5000e00c800f004e16342c8858900c615d40018f87224e44a485283f9008e418428180852245011e00c800f0b22018c2c691270b1244a41fc90a5004e13742ba8880801f00642c685910b12018c2b084dd0aea003c1a9818d00d634e487290e90f060fe40b1904f2632016a007c0190ac2018c013858d0b2216242ba800f003213742b080630b1216442c68027011e03bc2ba8ed5009e011c04590e8809f000c8278f6d20fe079c1c9878920e2421c3ac8888808f0fe476a80ef000615d40498f7d21a2016c1c9838f009e011c85e409381de15d4045408f800615d41e291f91f721ba40b180e10f064234045d3171599003e00184dd0a061e0c2e286e907da022c0c49037001e3d72045c3ed21d23df4007c1630a42003c41140278032018c00180190b22018c2b08027011e1e0c045408f9f0e009c7be87831731022e78b8992810f107c91d888510fa5d5415c408581ca119c23f85c680fb50cca148b0480f3153404240538d72014a00cc72b003101b60ff9609036d017e4f58b3480ab125436285ab0e96122a029c3012c2e01f2025c365140901265a88ada80870b2435586ef0d8e04cc24a82ed0f764abc21f8864805f05340a78087006200bc117806e80835c9c651403f8e021c0c33a86770c3601041a2403d8c962a0201dc0190e5900ce0bc8b1c803f006403c8556803300fc00c800d00650066019804b0032007c38a803b0ff600f450a81d9007e008c00f8043223e0e547ab804902fe4372021c38506fe2f0201ec03f0046012ca768555072a0cb201dc019003e010c29f801f2812223c957803b003200fc0119293281e00f2025c01f0032010e38a82b6803300fc1b680190066008c241403f862e007c1b887fb29da00fc2a08bd50ff6007c2a0803306e22c0c1ad80a900862f8c0c0846117b5010ea76854f0946027479f403f808600fc60c404386e2595a01fc37129da00cc00f803d180a302c221880125e22c3a01ec01f0e2a0332019c03f007a00cc514403d807e254c01f801f007a28843fd86c1148a12241a994ec807b00f401fc03b149d00f601e827500a900ee01d8657007a0db4a758018807b007c38a8c00807700ec00f87fb0146296c5408a45188a16a4449963d143100ee4a58018803f251439596a5003e1c9c3dc89430152309c1ad803b0e161c3c01e803f190e0604778403f8a9e00ea01ec7b90e4e309c00f842f0de60aac32e805f0a9e321a01dc9430f72)) (q (ReplayFast.packedGroup 6 0x1b45d18a7106ca1abc0358ad9190e0e149f2804c80db01440358ad900b61284001823527fa1afc36b8b69190e1feca0286a7111e1cec0dd406b80b60144015800300d6321c3668b250ca601b42d193fd14e221445b483670ff60e0c075406d80a202fa035c05b00a2128436b8235017d016e0288c1700b6018e001835f14e1016e028804f10fa484c5388051182e000c1af805b005639cc09f967715b1016e02880cc80b35b3c60e4053800631246138651273101462ac96b3007500ae0158be30a7e01442b2936b1f02000cb3b947b0ff61a9c0018a3717aa2f245ed8b4d1ee62fc2028c56526d63e040018bf9146e2f545e4835f283621f490d82c117b500ae0158be2809b000c91886ff18fe1944026404f800648c4a0d8c7f009b003c61b4047972e003c5d740458006192c967800f191100ae015853e80871c04001403d801e1e02019c0f1180900c60018ad317962b2a017c00316c22f2c5af402b88b25af401b802b0aea1572015cbdf17ce2f6c9e7802b000500b6332887280572f2c3fd402997460d94538402786d602f200cc72915d90056001803d1452299452d86af14e253f400140138a72553420f8c4a801f0054009800f06024d9c12d83c90032154c3b284d30a5e328423b83ac80334d9c00780130032009c21286390c820c0412d8215139a00541e480291942134a014c01f04120034061856d0cfe579402d402780320c049b3825b0026085401583c90d721964229846b081e31da00cc00f0026009a00ac00f00260c049b3825b002a0064309802780761b54335805280330c049b3825b002607f200ac30126ce096c009800f03fa154c180936704b60f243098015087a05cc48940158aa60c049b3825b042a00ac1e48053075a2cac24280b48027004c00a80210aa6153400f800f26ce17e4001801918f630640398b288033000c3fd86a72852220c43e87ed25ae48d4632804d181d0056180821326ce096c1e48659002a237426984a70822023496e846301fe01c42978a7c802b0c0410986b9025204ac04680150121004e37c800f26ce19640098609003217a493585e7046a0e940df4019801e4d9c1e486b906d60064018802900a204a4a2584b70eca154c019401987920dac16780c880270b3c180936704b60f243098ca1080a512c0639730801f0c049b3825b0792196435c800f00260b3c2d18613194221ac236944b018e0bfc1a74013801e1284180936704b60f2435c801309ae006436c81fd0c2500661e484a10d72004c26b95250df24d9c9bd8051036e0c3c04482d508a6179c02240138df21284180936704b61ae465086d9274206da007d36d00764d9c18086b90792003c0098ca10a2a03543fd85f9000651ec22d853e802712849ca84d701361bd436b806c801f003c9b6830126ce096c1e486b90c2611b417b80590075003e007830104264db4250936704b60f2432c86d92a060a0c162807905a623744208491011a007c17e842101660da2007d36d14cd000e054800f0116025c0098093004e027c00c86d700060ddc1c08085011e4b7c21b80228033006403b8003034220cc9478787017207640bf80130dae06f4062808f137a008c02393fd27a20212013c01301261b5c00c8077001a59dc04b8437011e0214067826d00f5003e00187150075000e394808b0ff60374394808b0006003c04f8385012d003e00180a90e52022c04a800d012e0d241c1808e8007004c0548003001d0066021802d0032032c0134019805e0062021c02f011600b404f80130952024c29f8559070a02e42a384251d8203648f1402fad66004a016c0a9001a00b404596bd01ba1fea016c8530027025c0168013013e5af400680a8805b00b400cc0190ff500b60428013013e026439480b9005a52842b387fb01c601dc04986d30176018cb828965105220b441992d7079a0f3c40b87ed251e20dc2f992db0af617e4098867106260ca49f88925008d00b6009809f0126026439480b900d6038c016971908e2013a016c09901c601ac049807701ca125406b85c880270694021808b0e5202e4009808501a61fea009c04301161ca400980df25bd004e0d280130086022c04c81330cd6023c00381a50e52024c01780c501423dbc06d895f005a01ba050c1a50ada02bc0134043870a02643fd804301460ee43de88910141010e02187fb27fa0372021c0990ff6023c06e83850da6501444887bd0772028c021836b01c1010e03b80a901ce023c1c28099015205fc105808527fa028c02187fa81cf0e1403b809902fe2152070c1a50372032c24140dfa7fa008c05440d38a7e027c19d80990a320064069817d0151034e09986d301a6139c06f808f04da0704062809281bf0f341bb866f008e262c3e887bd27da024c10f83d1077e01aa069c377102a48dc4c580468183013450240bd83720bcc24140b78d4e14749458309110e0fec9a840ab801a2992050d41f0ff502561a98097015200341b580472dc60212040cadd013e2b4c56c8ae5017a2b8203ec6a72a1901ee177834680cb1ca404f8ad9158e4adc576404984d6012200dc66f00350176944803e80ab2be401bca65006b015450d8035148a00dc5228055006a2a34b718a3880ab00d452280e107b200dc3298a890d4e1b142a085bb146101261bc9239111500d6b758049006a14fa024c035140a) (q (ReplayFast.packedGroup 6 0x3400980272d7a001c00780030ff650a444187b70e5200040d280110a66232c53d8a2914b6286400f94e1114219ec3418a21016e4b8429f84b507260e3c1ca80670346443c8c091b1040a002a009c011001e000c3fd942910fa4b5ca988a5b000f003c001800d0ff650a4443877f0e7a21f496b8729000e0004008817f002a0684946853703b24c24249819d033e15ec2378235023a029428a802329421c940098c2f12b611942649494801b00040088019001a00440008183001e005c0014019801e00040088003148a060c00bc083007d00560018011001e000402280250e0631a443e92d70a69003e007833b0041003e0078a4500065af451483631431003e00796bd0185003e0008011001b003443e92d71015003600193cb003601fc9b44009801200040d2853f0022000ca04888f25421cec52793cb001e2a02004c001034a14fc366838500220a7c0014001802a000400696bd001100060008a5a801300240008c0a8013005c00880030ff61a9c09d8c00800300040048729166a0044001802725690016001923128360072000c0010006194c004800500520064332802b030e1fea015c0b1000500a600186530052199401587fb030e0d9c510402b8cca000c32987fb030e0d9c1ae8363148a4ff4056402983de1ca40018c7516fa14a42b082e50a0a050c0a287fb0d4e00a461393fd084d00a6250801100060b7464e81d10db25b5c27e80d105160f9a002c0090aea137401480190e52001200cc019001100a600080030ca6002433286cb00522a840158ac127fa117c556402b80060d74024853e8053199426e80030ca615d457c87fb030e0d4c1b18035093e4b8459e400595f22a22000c0010006004400487fb000a2b4c00b8f2115d9005e3948008800b15d43948af915121fec00186530022107c360969f0686099c95b83630b52011cb5e801a8003004420f80090a66000c375800100ca003c57097232e3d000600487290a521584334800507560b943fd802b0052000c3fd86a70e5214a433486530022107c35e92eb272a3004010811d07660004382801680575af4014c00d00062a240568a37070613aa004c0110006002400a803b2cee00a4b5e800d015a2864510808714b500a600187fb0d4e51ec013967700522c6c5ed8c0b2dfe2d82014c0030ff61a9cb3b801100522bd45bb82dd16ad00a60138011000600a401086ff110a21f4909933100c22c3a014c01100062284581401b983a003c60240178022049400140158006004400b801500362bb47388aca8037000c008802915825af45568acb152e021c00d8aa08053000c008870110fa4b5c0604017800600a400b8ac08053000cb5e804b1559005603f8002801300245698029140a2b04001801100d20d7c00a4029800600440048ad3140a00a4576807506ce2a5a014c00915a62814008853300065af43fd8023155a528402b800f0101009e001803d1cb5005602e954e801300ec61e8009006e1fec00a80030d4e004401380a6802b00440018015181d009e3fd801100060d7c013801581e6302a004d6bd187a1fec0088533001a299452d80151052003c004402780060d9c590401d9892003c64b401180524bb4008802f003a013401b800300661fec35380112516221c39e887d242600ac09f93b3181d0046013801d009a00dc008803300061fec353802b15ba066460c401d8006007401987fb009a00bc01687fb009a03b2016c6a72e2e00b2017c0110ff601340188ac6805b4ecc23c9308803b004401484a3004e01340158add003a3244003823517520b2453d802325be5284074401d804e004456e80330ff600ac07a80028023009c0268c3d004e00ec001802d00521fec353804d0ace528401b8021001a010c35e88851106200442487ed005e0a4c02080390022312c9788b208023000c14887fb0d4e010c44187ed110a1e9c014802b0a3248d42728bcb0656264458d8c5b04d60a3c00e8631002210d462c403980560b3400180290ff61a9c0268c35185e2c544e884e507160c4494a402f800600cc3fd802b009e00bc01c83211809013e0018033009a00ac607832116cd00e600180330ff600ac0178bcb0642302a016c02d005100ce001878125da00a6013803b004e31ec0268c650ff600ac00186a70052013c44187ed08ea2e8cb5e8c17246a17e4272887d2426205c44288490a321b1c592826b067e0c4c1888c5109ce4a541e685f3190100a60018063182e001c16c8028804f000c013802b0e52321c01c8ad900665024007888f2d9e31fa01cc0270aea013402840338006009c61b86510e52321c01587fb01ea2b62013c72925b2000c3fd804d004e2b2c5698aed00fa00e2013c0270e524b642a484a3009a00ac0198c7502664bb426a809d00be3b9a019c02700061fec353802b2812223c39d93692ec64bb458a402780661ca496c87fb009a00ac5028a6502662a241c2940911221ef41768027145100ce2ba804d00aa00ac39482b706321fec00180530a825024019888f001e0162029c02b00061fec353804d184e0b3401b80532732003cbc3402d809a00ac02d86d32d7a003422b80031512286452d80ad06c600b202dd6bd0155014657c8a70809b01440358ad900b600ac0368a71009a1b5c39480232bca52844de8c81046e48445b4404d80561fec363800300a2) (ReplayFast.packedGroup 0 0xc004800f000a21f496b800100222a240d08c608007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34781 : (runProg 6 (evenMask 217) (s34781,get4 s34781 0) p34781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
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
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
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
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h86 h91 h95 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34781 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7089,(R u1 Z4 1)⟩,⟨Z864,(R Z4742 u78 78),(R (R Z7843 u46 46) u47 47),Z864⟩,⟨(R u68 Z1851 68),Z5524,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2680,Z6410,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z168 68),Z3875,Z7255,(R u68 Z168 68)⟩,⟨Z1082,(R (R (R Z4890 u56 56) u78 78) u120 120),Z1082,Z1082⟩,⟨(R Z2056 u56 56),(R (R Z5828 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2927 57),Z6610,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4122 u86 86),Z7428,(R u68 Z377 68)⟩,⟨Z1334,(R (R Z5095 u86 86) u91 91),Z1334,Z1334⟩,⟨Z2232,Z6045,Z2232,Z2232⟩,⟨(R (R Z3181 u46 46) u64 64),Z6781,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z609,Z4512,(R Z7639 u46 46),Z609⟩,⟨Z1570,(R Z5311 u124 124),Z1570,Z1570⟩,⟨Z2481,(R Z6250 u77 77),Z2481,Z2481⟩,⟨Z3458,Z6934,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3727,Z7132,(R u65 Z24 65)⟩,⟨Z922,(R (R (R Z4780 u56 56) u78 78) u120 120),Z922,Z922⟩,⟨(R u53 Z1891 53),(R (R Z5577 u56 56) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2728 53),Z6462,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3982 u78 78),(R Z7301 u77 77),(R u65 Z214 65)⟩,⟨Z1155,(R (R Z4933 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2944 121),Z6666,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z461,(R (R Z4238 u56 56) u120 120),(R Z7464 u46 46),Z461⟩,⟨Z1367,(R (R (R Z5161 u56 56) u86 86) u120 120),Z1367,Z1367⟩,⟨(R Z2264 u42 42),(R Z6086 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u128 Z3243 128),Z6812,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z677 u46 46),Z4594,(R (R Z7682 u46 46) u47 47),(R Z677 u46 46)⟩,⟨Z1659,Z5389,Z1659,Z1659⟩,⟨Z2498,Z6294,Z2498,Z2498⟩,⟨Z3501,Z6985,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,(R Z7176 u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R Z4818 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1955,(R (R Z5694 u56 56) u120 120),Z1955,Z1955⟩,⟨(R u117 Z2749 117),Z6506,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z290,(R Z4026 u78 78),(R Z7343 u77 77),Z290⟩,⟨(R u96 Z1213 96),(R (R Z4975 u56 56) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2175 106),Z5969,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3000 57),Z6725,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z523,(R (R Z4326 u91 91) u103 103),Z7516,Z523⟩,⟨Z1470,(R Z5208 u91 91),Z1470,Z1470⟩,⟨(R Z2344 u77 77),(R Z6154 u46 46),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3351,(R Z6845 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R Z731 u47 47),Z4642,(R (R Z7737 u46 46) u95 95),(R Z731 u47 47)⟩,⟨Z1744,(R Z5419 u91 91),Z1744,Z1744⟩,⟨Z2581,Z6329,Z2581,Z2581⟩,⟨Z3581,(R (R Z7031 u46 46) u47 47),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3830,(R Z7198 u46 46),(R u4 Z150 4)⟩,⟨(R u68 Z1016 68),(R (R Z4858 u78 78) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,(R (R (R Z5749 u56 56) u103 103) u120 120),Z1974,Z1974⟩,⟨(R u53 Z2818 53),(R Z6553 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4060,(R (R Z7379 u46 46) u77 77),(R u4 Z339 4)⟩,⟨Z1300,(R (R Z5043 u56 56) u120 120),Z1300,Z1300⟩,⟨Z2204,Z6001,Z2204,Z2204⟩,⟨(R Z3074 u64 64),Z6749,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4398,Z7578,(R u4 Z563 4)⟩,⟨Z1517,(R (R (R Z5264 u56 56) u103 103) u120 120),Z1517,Z1517⟩,⟨Z2434,Z6202,Z2434,Z2434⟩,⟨Z3388,(R Z6901 u77 77),Z3388,Z3388⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4696 u56 56) u120 120),(R (R Z7783 u46 46) u95 95),(R Z779 u32 32)⟩,⟨(R Z1814 u103 103),(R Z5481 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2635,(R Z6366 u95 95),Z2635,Z2635⟩,⟨Z3625,(R (R Z7065 u47 47) u77 77),Z3625,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,Z7108,(R u1 Z9 1)⟩,⟨Z882,(R (R Z4752 u78 78) u86 86),Z882,Z882⟩,⟨(R u68 Z1859 68),(R Z5535 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2695,Z6422,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z172 68),Z3879,(R (R Z7262 u47 47) u95 95),(R u68 Z172 68)⟩,⟨Z1093,(R (R (R Z4900 u56 56) u78 78) u120 120),Z1093,Z1093⟩,⟨(R Z2078 u103 103),(R (R Z5839 u56 56) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2931 121),(R Z6618 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4142 u86 86),Z7434,(R u1 Z389 1)⟩,⟨Z1338,(R (R Z5101 u86 86) u91 91),Z1338,Z1338⟩,⟨Z2236,Z6054,Z2236,Z2236⟩,⟨(R u128 Z3197 128),Z6787,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z653,(R Z4526 u103 103),Z7645,Z653⟩,⟨(R Z1578 u32 32),(R Z5320 u91 91),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u128 Z2486 128),(R Z6261 u77 77),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3469,(R Z6943 u47 47),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7139 u95 95),(R u65 Z28 65)⟩,⟨Z941,(R (R (R Z4795 u56 56) u78 78) u120 120),Z941,Z941⟩,⟨(R u117 Z1914 117),(R Z5585 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),Z6471,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,(R Z3988 u78 78),(R Z7305 u77 77),Z248⟩,⟨Z1167,Z4943,Z1167,Z1167⟩,⟨(R u121 Z2121 121),Z5898,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2948 57),Z6682,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4253 u91 91),(R Z7479 u46 46),(R u106 Z476 106)⟩,⟨Z1403,(R (R (R Z5174 u56 56) u86 86) u120 120),Z1403,Z1403⟩,⟨(R u106 Z2269 106),Z6110,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6823,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z707,(R (R Z4606 u56 56) u120 120),(R Z7693 u46 46),Z707⟩,⟨(R u65 Z1689 65),(R (R Z5399 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6302,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3540,(R Z6998 u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3789,(R Z7181 u77 77),Z88⟩,⟨(R u4 Z987 4),(R Z4825 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1962,(R (R Z5704 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2753,(R Z6518 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z303,(R (R (R Z4034 u56 56) u78 78) u120 120),(R (R Z7350 u47 47) u77 77),Z303⟩,⟨(R u57 Z1239 57),(R Z5006 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2179 106),Z5977,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3010 57),Z6735,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z541,(R (R (R Z4356 u56 56) u91 91) u120 120),(R Z7527 u46 46),Z541⟩,⟨(R Z1495 u95 95),(R Z5215 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2375 106),Z6173,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3357,(R Z6859 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z749,(R (R Z4660 u56 56) u120 120),Z7748,Z749⟩,⟨(R u106 Z1755 106),(R (R (R Z5427 u56 56) u91 91) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2599,(R Z6336 u46 46),Z2599,Z2599⟩,⟨Z3586,Z7042,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3840,Z7221,(R u4 Z155 4)⟩,⟨(R u53 Z1030 53),(R Z4875 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1998 u47 47),(R (R Z5798 u56 56) u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2822 53),Z6561,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4068,(R (R Z7388 u46 46) u77 77),(R u4 Z346 4)⟩,⟨Z1310,(R (R (R Z5051 u56 56) u120 120) u124 124),Z1310,Z1310⟩,⟨(R Z2215 u47 47),Z6010,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3078 u64 64),(R Z6764 u77 77),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4408 u56 56) u120 120),(R Z7588 u95 95),(R u68 Z577 68)⟩,⟨(R Z1524 u32 32),(R (R Z5288 u56 56) u120 120),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨Z2446,Z6214,Z2446,Z2446⟩,⟨Z3415,(R Z6908 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4710 u56 56) u120 120) u124 124),(R (R Z7788 u47 47) u95 95),(R Z784 u32 32)⟩,⟨Z1818,(R Z5493 u91 91),Z1818,Z1818⟩,⟨Z2647,Z6374,Z2647,Z2647⟩,⟨Z3637,Z7071,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R Z7119 u95 95),(R u1 Z13 1)⟩,⟨Z892,(R (R (R Z4757 u78 78) u86 86) u103 103),Z892,Z892⟩,⟨(R u68 Z1864 68),(R Z5556 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2716 u124 124),Z6442,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3883,(R Z7283 u46 46),(R u1 Z176 1)⟩,⟨Z1101,(R Z4905 u86 86),Z1101,Z1101⟩,⟨(R Z2082 u120 120),(R (R Z5849 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2936 121),Z6634,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4166 u86 86),Z7445,(R u65 Z415 65)⟩,⟨Z1346,(R Z5113 u86 86),Z1346,Z1346⟩,⟨Z2240,(R Z6065 u95 95),Z2240,Z2240⟩,⟨Z3204,Z6791,Z3204,Z3204⟩⟩,⟨⟨Z658,(R (R (R Z4539 u56 56) u103 103) u120 120),(R Z7649 u47 47),Z658⟩,⟨(R u96 Z1646 96),Z5333,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u128 Z2490 128),(R Z6273 u77 77),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3475,(R Z6967 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7158,(R u65 Z32 65)⟩,⟨Z966,(R (R (R Z4802 u78 78) u91 91) u103 103),Z966,Z966⟩,⟨Z1937,(R (R Z5660 u103 103) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2739 117),(R Z6480 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z254,(R Z4004 u78 78),(R (R Z7323 u77 77) u95 95),Z254⟩,⟨Z1178,Z4951,Z1178,Z1178⟩,⟨(R u121 Z2128 121),(R Z5938 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),(R Z6694 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z503,(R Z4272 u103 103),Z7502,Z503⟩,⟨(R Z1415 u32 32),(R (R (R (R Z5187 u56 56) u86 86) u120 120) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2293 u124 124),Z6130,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3319,(R Z6830 u95 95),Z3319,Z3319⟩⟩,⟨⟨Z713,Z4616,(R (R Z7701 u46 46) u95 95),Z713⟩,⟨Z1706,Z5407,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6310,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3548,Z7009,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3797,(R (R Z7185 u47 47) u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4847 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1966,Z1966⟩,⟨(R u53 Z2761 53),Z6537,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z321,(R (R Z4039 u78 78) u124 124),(R (R Z7358 u46 46) u77 77),Z321⟩,⟨(R u121 Z1270 121),Z5023,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2183 106),Z5985,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3014 57),(R Z6739 u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,(R Z4364 u91 91),(R (R Z7535 u46 46) u95 95),Z546⟩,⟨(R (R Z1499 u77 77) u95 95),(R Z5220 u91 91),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨Z2382,Z6182,Z2382,Z2382⟩,⟨Z3375,(R (R Z6878 u46 46) u47 47),Z3375,Z3375⟩⟩,⟨⟨(R (R Z755 u77 77) u95 95),(R (R Z4678 u56 56) u120 120),Z7757,(R (R Z755 u77 77) u95 95)⟩,⟨Z1782,(R Z5446 u91 91),Z1782,Z1782⟩,⟨Z2607,Z6349,Z2607,Z2607⟩,⟨Z3593,(R Z7055 u77 77),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,(R Z7234 u46 46),(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4879 u56 56) u78 78) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2032,(R (R (R Z5811 u56 56) u120 120) u124 124),Z2032,Z2032⟩,⟨(R u57 Z2914 57),(R Z6578 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4080 u103 103),(R Z7407 u46 46),(R u4 Z353 4)⟩,⟨Z1316,(R (R Z5058 u86 86) u91 91),Z1316,Z1316⟩,⟨Z2221,(R Z6018 u47 47),Z2221,Z2221⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6769 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4418,(R Z7599 u95 95),(R u68 Z586 68)⟩,⟨(R u96 Z1539 96),Z5297,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2451 u103 103),Z6226,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3422,(R Z6917 u77 77),Z3422,Z3422⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4715 u56 56) u120 120),(R Z7820 u47 47),(R Z806 u78 78)⟩,⟨(R u4 Z1828 4),(R (R (R Z5499 u56 56) u91 91) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,Z6382,Z2659,Z2659⟩,⟨Z3644,Z7077,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,Z7126,(R u1 Z18 1)⟩,⟨Z914,(R (R (R (R Z4764 u56 56) u78 78) u86 86) u120 120),Z914,Z914⟩,⟨(R u53 Z1877 53),(R (R Z5568 u56 56) u120 120),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2724 53),Z6454,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3974 u78 78),(R Z7295 u77 77),(R u65 Z202 65)⟩,⟨Z1137,(R Z4919 u86 86),Z1137,Z1137⟩,⟨(R u57 Z2099 57),(R (R (R Z5863 u56 56) u120 120) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2940 121),Z6646,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4182 u86 86),(R Z7455 u95 95),(R u65 Z428 65)⟩,⟨Z1355,(R (R Z5140 u86 86) u103 103),Z1355,Z1355⟩,⟨Z2248,Z6074,Z2248,Z2248⟩,⟨(R Z3233 u64 64),Z6800,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z666,(R Z4548 u103 103),(R (R Z7657 u47 47) u95 95),Z666⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5362,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2494 128),(R (R Z6280 u46 46) u77 77),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3493,Z6976,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3759,(R (R Z7167 u46 46) u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R (R Z4810 u78 78) u91 91) u124 124),Z970,Z970⟩,⟨(R Z1949 u46 46),(R Z5684 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2744 117),Z6494,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4016 u78 78),(R (R Z7334 u77 77) u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨Z1182,(R (R Z4963 u91 91) u124 124),Z1182,Z1182⟩,⟨(R u106 Z2169 106),Z5961,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6716,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z517,Z4306,Z7510,Z517⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5192 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6142,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3327,(R Z6839 u95 95),Z3327,Z3327⟩⟩,⟨⟨Z722,(R (R Z4634 u56 56) u120 120),Z7721,Z722⟩,⟨(R Z1734 u42 42),(R (R Z5413 u56 56) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2560,Z6318,Z2560,Z2560⟩,⟨Z3568,(R Z7023 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,(R Z7193 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4854 u78 78) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,(R (R (R Z5739 u56 56) u103 103) u120 120),Z1970,Z1970⟩,⟨(R u117 Z2785 117),Z6545,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4043 u78 78),(R (R Z7365 u77 77) u95 95),(R Z332 u103 103)⟩,⟨(R Z1282 u91 91),(R (R Z5032 u56 56) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2187 106),(R Z5993 u95 95),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3039 121),(R Z6744 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4386,Z7568,(R u4 Z555 4)⟩,⟨Z1507,(R Z5232 u124 124),Z1507,Z1507⟩,⟨Z2428,Z6193,Z2428,Z2428⟩,⟨Z3382,Z6890,Z3382,Z3382⟩⟩,⟨⟨Z762,(R Z4683 u124 124),(R Z7766 u47 47),Z762⟩,⟨Z1790,(R Z5453 u91 91),Z1790,Z1790⟩,⟨Z2611,Z6357,Z2611,Z2611⟩,⟨Z3601,(R (R Z7059 u77 77) u95 95),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R Z7248 u95 95),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z4884 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2045,Z5818,Z2045,Z2045⟩,⟨(R u57 Z2920 57),Z6601,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4108 u56 56) u120 120),Z7423,(R u68 Z367 68)⟩,⟨Z1326,(R Z5080 u86 86),Z1326,Z1326⟩,⟨Z2225,(R Z6037 u77 77),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6775 u46 46) u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4489,(R Z7623 u46 46),(R u68 Z592 68)⟩,⟨Z1566,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1566,Z1566⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6238 u77 77),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3428,(R Z6922 u77 77),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4720 u56 56) u120 120),(R Z7833 u46 46),(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),(R (R (R Z5505 u56 56) u91 91) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,Z6401,Z2666,Z2666⟩,⟨Z3651,Z7083,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R Z7091 u46 46),(R u1 Z5 1)⟩,⟨Z869,(R Z4744 u78 78),(R Z7844 u46 46),Z869⟩,⟨(R u68 Z1853 68),Z5525,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2689 u56 56),(R Z6414 u95 95),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z169 68),Z3876,(R Z7259 u95 95),(R u68 Z169 68)⟩,⟨Z1087,(R (R (R Z4894 u56 56) u78 78) u120 120),Z1087,Z1087⟩,⟨Z2067,(R (R (R Z5832 u56 56) u120 120) u124 124),Z2067,Z2067⟩,⟨(R u57 Z2928 57),(R Z6613 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4124 u86 86),Z7429,(R u68 Z378 68)⟩,⟨Z1335,(R (R (R (R Z5098 u56 56) u86 86) u91 91) u120 120),Z1335,Z1335⟩,⟨Z2233,Z6046,Z2233,Z2233⟩,⟨(R (R Z3182 u46 46) u64 64),Z6782,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z615,(R Z4518 u103 103),Z7641,Z615⟩,⟨Z1571,Z5312,Z1571,Z1571⟩,⟨(R u128 Z2483 128),(R Z6253 u77 77),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3460,(R Z6937 u95 95),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3729,(R Z7133 u46 46),(R u65 Z25 65)⟩,⟨Z935,(R Z4791 u78 78),Z935,Z935⟩,⟨(R u117 Z1903 117),(R (R (R Z5581 u56 56) u120 120) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6465,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z225 u77 77),(R Z3984 u78 78),(R Z7302 u77 77),(R Z225 u77 77)⟩,⟨Z1158,Z4936,Z1158,Z1158⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5871 u56 56) u120 120),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2945 121),(R Z6673 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4242 u124 124),(R Z7470 u46 46),(R Z462 u42 42)⟩,⟨Z1394,(R Z5163 u86 86),Z1394,Z1394⟩,⟨(R Z2266 u42 42),Z6094,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u128 Z3245 128),(R Z6814 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z678 u46 46),Z4598,(R Z7683 u46 46),(R Z678 u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5393 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2499 128),Z6297,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3503,(R Z6992 u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R Z7177 u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R Z4819 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1957,(R (R Z5698 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u117 Z2750 117),Z6510,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z291,(R Z4027 u78 78),(R (R Z7344 u77 77) u95 95),Z291⟩,⟨(R u96 Z1216 96),Z4977,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2176 106),Z5970,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3001 57),(R Z6732 u77 77),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z526,(R (R Z4328 u91 91) u103 103),Z7520,Z526⟩,⟨Z1471,(R Z5210 u91 91),Z1471,Z1471⟩,⟨(R Z2345 u77 77),Z6162,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3352,(R Z6850 u95 95),Z3352,Z3352⟩⟩,⟨⟨Z736,Z4649,(R (R Z7738 u47 47) u95 95),Z736⟩,⟨(R u106 Z1746 106),(R (R Z5420 u91 91) u103 103),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2582,Z6330,Z2582,Z2582⟩,⟨Z3582,(R Z7034 u47 47),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,(R Z7199 u47 47),(R u4 Z152 4)⟩,⟨Z1018,(R Z4871 u78 78),Z1018,Z1018⟩,⟨Z1975,(R (R Z5750 u103 103) u124 124),Z1975,Z1975⟩,⟨(R u53 Z2819 53),(R Z6554 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4061 u91 91),(R Z7383 u77 77),(R u4 Z340 4)⟩,⟨Z1302,Z5046,Z1302,Z1302⟩,⟨(R Z2210 u47 47),Z6002,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3075 u64 64),Z6751,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4405 u56 56) u120 120),Z7582,(R u4 Z564 4)⟩,⟨Z1518,(R (R Z5265 u103 103) u124 124),Z1518,Z1518⟩,⟨Z2439,Z6206,Z2439,Z2439⟩,⟨Z3390,Z6902,Z3390,Z3390⟩⟩,⟨⟨Z780,(R Z4697 u124 124),(R (R Z7784 u47 47) u95 95),Z780⟩,⟨Z1815,(R (R (R Z5484 u56 56) u91 91) u120 120),Z1815,Z1815⟩,⟨Z2639,Z6369,Z2639,Z2639⟩,⟨Z3632,(R Z7066 u77 77),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,Z7112,(R u1 Z10 1)⟩,⟨Z885,(R (R (R Z4753 u78 78) u86 86) u91 91),Z885,Z885⟩,⟨(R u68 Z1860 68),(R (R (R Z5538 u56 56) u103 103) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6430,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3880,(R Z7274 u46 46),(R u68 Z173 68)⟩,⟨Z1095,(R (R Z4901 u78 78) u124 124),Z1095,Z1095⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5843 u56 56) u120 120),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2932 121),Z6621,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4146 u86 86) u103 103),(R Z7435 u95 95),(R u1 Z392 1)⟩,⟨Z1339,(R (R Z5104 u86 86) u103 103),Z1339,Z1339⟩,⟨Z2237,Z6058,Z2237,Z2237⟩,⟨(R u128 Z3198 128),Z6788,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z654,(R Z4530 u103 103),Z7646,Z654⟩,⟨(R u96 Z1643 96),(R (R (R Z5323 u56 56) u91 91) u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2487,(R Z6262 u77 77),Z2487,Z2487⟩,⟨Z3470,Z6952,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R (R Z7141 u46 46) u95 95),(R u65 Z29 65)⟩,⟨Z950,(R (R Z4796 u78 78) u124 124),Z950,Z950⟩,⟨(R u117 Z1917 117),Z5586,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),Z6474,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,(R (R Z3992 u78 78) u91 91),(R Z7310 u77 77),Z249⟩,⟨Z1174,Z4947,Z1174,Z1174⟩,⟨(R u121 Z2123 121),Z5906,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),(R (R Z6689 u46 46) u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4258,(R (R Z7483 u46 46) u47 47),(R u106 Z482 106)⟩,⟨Z1404,(R Z5176 u86 86),Z1404,Z1404⟩,⟨(R u106 Z2270 106),Z6114,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z6825 u46 46),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z708,(R (R Z4608 u56 56) u120 120),(R Z7694 u47 47),Z708⟩,⟨(R u65 Z1694 65),Z5402,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6305,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3545,(R Z7003 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3793,(R Z7182 u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4838 u78 78) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,(R (R (R Z5721 u56 56) u103 103) u120 120),Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z6526,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z304,(R (R (R Z4035 u56 56) u78 78) u120 120),(R (R Z7353 u77 77) u95 95),Z304⟩,⟨(R u57 Z1242 57),(R (R (R Z5008 u56 56) u103 103) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2180 106),Z5978,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3011 57),Z6736,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4358 u91 91) u124 124),(R Z7528 u47 47),(R Z543 u91 91)⟩,⟨(R (R Z1496 u77 77) u95 95),(R Z5216 u91 91),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨Z2376,Z6174,Z2376,Z2376⟩,⟨Z3359,(R Z6870 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R (R Z752 u77 77) u95 95),Z4666,Z7754,(R (R Z752 u77 77) u95 95)⟩,⟨Z1761,(R (R Z5428 u91 91) u124 124),Z1761,Z1761⟩,⟨Z2600,(R Z6338 u47 47),Z2600,Z2600⟩,⟨Z3587,Z7046,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3841,(R Z7223 u46 46),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R Z4876 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2001 u47 47),Z5802,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2843 117),Z6562,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4074,(R (R (R Z7392 u46 46) u47 47) u77 77),(R u4 Z347 4)⟩,⟨Z1311,(R (R Z5052 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2216,(R Z6013 u46 46),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6766 u77 77),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4410 u124 124),Z7591,(R u68 Z580 68)⟩,⟨(R u96 Z1527 96),(R Z5289 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2448 u103 103),(R Z6217 u46 46),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3417,Z6910,Z3417,Z3417⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z4712 u56 56) u120 120) u124 124),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u96 Z790 96)⟩,⟨(R u4 Z1822 4),(R Z5494 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2648,Z6377,Z2648,Z2648⟩,⟨Z3639,Z7072,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3697,Z7122,(R u1 Z14 1)⟩,⟨Z899,(R (R Z4760 u78 78) u86 86),Z899,Z899⟩,⟨Z1865,Z5558,Z1865,Z1865⟩,⟨(R (R Z2717 u120 120) u124 124),Z6449,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3884,(R (R Z7287 u46 46) u47 47),(R u1 Z180 1)⟩,⟨Z1129,(R Z4907 u86 86),Z1129,Z1129⟩,⟨Z2083,(R Z5854 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z6637 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4173 u56 56) u86 86) u120 120),Z7447,(R u65 Z421 65)⟩,⟨Z1347,(R Z5114 u86 86),Z1347,Z1347⟩,⟨Z2241,(R Z6066 u95 95),Z2241,Z2241⟩,⟨Z3209,Z6795,Z3209,Z3209⟩⟩,⟨⟨Z660,(R (R Z4542 u103 103) u124 124),Z7650,Z660⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5336 u56 56) u120 120),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2491,(R Z6274 u77 77),Z2491,Z2491⟩,⟨Z3488,(R Z6968 u47 47),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R Z7159 u46 46),(R u65 Z33 65)⟩,⟨(R Z967 u91 91),(R (R Z4804 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1945 u46 46),(R Z5662 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2740 117),(R Z6482 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z258,(R (R Z4006 u78 78) u103 103),(R (R Z7328 u46 46) u77 77),Z258⟩,⟨(R Z1179 u95 95),(R Z4957 u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2164 106),Z5953,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2977 121),(R Z6701 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z512,Z4282,Z7506,Z512⟩,⟨(R Z1419 u32 32),(R (R (R Z5188 u56 56) u86 86) u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2295,(R Z6134 u95 95),Z2295,Z2295⟩,⟨Z3321,Z6831,Z3321,Z3321⟩⟩,⟨⟨Z716,Z4622,(R (R Z7702 u47 47) u95 95),Z716⟩,⟨Z1712,(R (R Z5408 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6313 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,Z7017,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,Z7189,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4848 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1967,(R Z5731 u103 103),Z1967,Z1967⟩,⟨(R u53 Z2762 53),Z6538,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z328,(R (R Z4040 u78 78) u124 124),(R (R Z7359 u47 47) u77 77),Z328⟩,⟨(R u121 Z1271 121),(R (R Z5025 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2184 106),Z5986,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3015 57),Z6740,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4374,(R (R Z7536 u47 47) u95 95),(R u4 Z548 4)⟩,⟨Z1500,(R Z5224 u103 103),Z1500,Z1500⟩,⟨(R u106 Z2385 106),Z6185,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3376,Z6886,Z3376,Z3376⟩⟩,⟨⟨(R Z756 u95 95),(R (R Z4680 u56 56) u120 120),(R Z7759 u46 46),(R Z756 u95 95)⟩,⟨Z1787,(R Z5447 u91 91),Z1787,Z1787⟩,⟨Z2608,Z6350,Z2608,Z2608⟩,⟨Z3594,(R Z7056 u77 77),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,Z7238,(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R (R Z4880 u78 78) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2035,(R (R Z5812 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u57 Z2916 57),(R Z6582 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4088,Z7411,(R u68 Z361 68)⟩,⟨Z1319,(R Z5059 u86 86),Z1319,Z1319⟩,⟨Z2222,Z6022,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6770 u77 77) u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4470 u103 103),(R (R Z7601 u46 46) u95 95),(R u68 Z587 68)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5299 u56 56) u120 120),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R Z2452 u103 103),(R Z6233 u77 77),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3424,(R Z6919 u77 77),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4716 u56 56) u120 120),(R Z7823 u46 46),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,(R Z6386 u46 46),Z2660,Z2660⟩,⟨Z3645,(R Z7078 u46 46),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7128 u95 95),(R u65 Z20 65)⟩,⟨(R Z915 u86 86),(R (R (R Z4765 u78 78) u86 86) u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1879 53),Z5571,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z6456,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3975 u78 78),(R Z7296 u77 77),(R u65 Z207 65)⟩,⟨Z1143,(R Z4920 u86 86),Z1143,Z1143⟩,⟨(R u57 Z2100 57),(R (R Z5864 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),Z6654,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4196 u91 91),(R Z7456 u95 95),(R Z436 u77 77)⟩,⟨Z1358,(R (R (R (R Z5144 u56 56) u86 86) u103 103) u120 120),Z1358,Z1358⟩,⟨Z2250,Z6078,Z2250,Z2250⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6802 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z669,(R Z4552 u103 103),(R Z7663 u46 46),Z669⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5365 u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2495,(R (R Z6282 u47 47) u77 77),Z2495,Z2495⟩,⟨Z3495,(R Z6978 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3761,(R Z7168 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4811 u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1950 u46 46),Z5686,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2745 117),(R Z6498 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4018 u78 78),(R Z7337 u77 77),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1203 u32 32),(R Z4968 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2171 106),Z5962,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2981 121),Z6718,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z518,Z4308,Z7512,Z518⟩,⟨Z1447,(R Z5193 u91 91),Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z6146,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3331,Z6842,Z3331,Z3331⟩⟩,⟨⟨(R Z727 u47 47),(R (R Z4635 u56 56) u120 120),(R Z7723 u46 46),(R Z727 u47 47)⟩,⟨(R Z1736 u42 42),(R (R Z5414 u56 56) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2572,Z6321,Z2572,Z2572⟩,⟨Z3574,(R Z7024 u47 47),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3806,Z7195,(R u4 Z143 4)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z4855 u56 56) u78 78) u103 103) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,(R (R (R Z5743 u56 56) u103 103) u120 120),Z1971,Z1971⟩,⟨(R u117 Z2787 117),Z6546,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4044 u78 78),(R (R (R Z7366 u46 46) u77 77) u95 95),(R Z333 u103 103)⟩,⟨Z1288,(R Z5033 u124 124),Z1288,Z1288⟩,⟨(R u106 Z2188 106),(R Z5994 u95 95),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3067,(R Z6745 u47 47),Z3067,Z3067⟩⟩,⟨⟨(R u4 Z557 4),Z4388,(R Z7574 u46 46),(R u4 Z557 4)⟩,⟨Z1508,Z5233,Z1508,Z1508⟩,⟨Z2430,Z6194,Z2430,Z2430⟩,⟨Z3384,(R Z6892 u95 95),Z3384,Z3384⟩⟩,⟨⟨Z765,Z4686,(R (R Z7773 u47 47) u95 95),Z765⟩,⟨Z1799,(R (R (R (R Z5460 u56 56) u91 91) u103 103) u120 120),Z1799,Z1799⟩,⟨Z2613,Z6358,Z2613,Z2613⟩,⟨Z3609,(R Z7062 u77 77),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,Z7251,(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4885 u56 56) u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2052,(R (R Z5819 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u57 Z2921 57),Z6602,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4112 u124 124),Z7424,(R u68 Z371 68)⟩,⟨Z1328,(R (R (R Z5084 u56 56) u86 86) u120 120),Z1328,Z1328⟩,⟨Z2226,(R Z6038 u77 77),Z2226,Z2226⟩,⟨Z3158,(R (R Z6776 u47 47) u77 77),Z3158,Z3158⟩⟩,⟨⟨Z600,(R (R Z4498 u56 56) u120 120),(R (R Z7627 u46 46) u47 47),Z600⟩,⟨Z1567,(R (R Z5308 u56 56) u120 120),Z1567,Z1567⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6245 u77 77),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3430,(R (R Z6923 u77 77) u95 95),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z849 65),(R Z4722 u124 124),(R Z7834 u47 47),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),(R (R Z5506 u91 91) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z6402,Z2668,Z2668⟩,⟨Z3671,Z7085,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3682,(R Z7098 u95 95),(R u1 Z7 1)⟩,⟨Z875,(R (R (R Z4747 u56 56) u78 78) u120 120),(R (R Z7849 u46 46) u47 47),Z875⟩,⟨(R u68 Z1854 68),(R (R Z5528 u56 56) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,Z6417,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z170 68),Z3877,(R Z7260 u95 95),(R u68 Z170 68)⟩,⟨Z1088,(R (R (R (R Z4898 u56 56) u78 78) u120 120) u124 124),Z1088,Z1088⟩,⟨Z2071,(R (R Z5833 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u57 Z2929 57),(R Z6614 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4126 u86 86),(R Z7430 u46 46),(R u68 Z379 68)⟩,⟨Z1336,(R (R (R Z5099 u86 86) u91 91) u124 124),Z1336,Z1336⟩,⟨Z2234,Z6050,Z2234,Z2234⟩,⟨(R Z3183 u46 46),Z6783,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z621,(R Z4520 u103 103),(R Z7643 u95 95),Z621⟩,⟨Z1572,(R Z5315 u91 91),Z1572,Z1572⟩,⟨Z2484,(R Z6254 u77 77),Z2484,Z2484⟩,⟨Z3462,Z6940,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3730,(R Z7134 u47 47),(R u65 Z26 65)⟩,⟨Z938,(R Z4793 u78 78),Z938,Z938⟩,⟨(R u117 Z1905 117),(R (R Z5582 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z6469,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z228,(R Z3986 u78 78),(R (R Z7303 u46 46) u77 77),Z228⟩,⟨Z1161,(R Z4937 u91 91),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5874,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2946,(R Z6674 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R Z464 u42 42),Z4248,Z7474,(R Z464 u42 42)⟩,⟨Z1396,(R (R (R Z5168 u56 56) u86 86) u120 120),Z1396,Z1396⟩,⟨Z2267,Z6102,Z2267,Z2267⟩,⟨(R Z3263 u95 95),Z6819,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z705,Z4600,(R Z7688 u95 95),Z705⟩,⟨(R u1 Z1672 1),Z5395,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 Z2500 128),Z6298,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3505,Z6995,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3784,(R Z7178 u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4822 u56 56) u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1959,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1959,Z1959⟩,⟨(R u117 Z2751 117),Z6514,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z301,(R Z4028 u78 78),(R Z7347 u77 77),Z301⟩,⟨(R (R Z1231 u86 86) u120 120),Z4978,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u106 Z2177 106),Z5973,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3002 57),Z6733,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z532,(R Z4342 u91 91),(R Z7522 u95 95),Z532⟩,⟨Z1472,(R (R Z5211 u91 91) u103 103),Z1472,Z1472⟩,⟨(R Z2346 u77 77),(R Z6169 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3353,(R (R Z6852 u46 46) u95 95),Z3353,Z3353⟩⟩,⟨⟨Z738,Z4650,(R Z7739 u95 95),Z738⟩,⟨(R u106 Z1749 106),(R Z5423 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2585,(R Z6333 u46 46),Z2585,Z2585⟩,⟨Z3583,(R Z7037 u77 77),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,Z7217,(R u4 Z153 4)⟩,⟨Z1023,(R (R (R Z4872 u56 56) u78 78) u120 120),Z1023,Z1023⟩,⟨Z1976,(R (R Z5792 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u53 Z2820 53),(R Z6557 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4064 u91 91),(R (R Z7384 u46 46) u77 77),(R u4 Z341 4)⟩,⟨Z1305,(R (R Z5047 u56 56) u120 120),Z1305,Z1305⟩,⟨(R Z2212 u47 47),Z6006,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3076,(R Z6755 u95 95),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4406 u56 56) u120 120),(R Z7584 u46 46),(R u4 Z566 4)⟩,⟨Z1519,(R Z5267 u103 103),Z1519,Z1519⟩,⟨Z2440,Z6210,Z2440,Z2440⟩,⟨Z3412,Z6905,Z3412,Z3412⟩⟩,⟨⟨(R Z781 u32 32),(R Z4699 u124 124),(R Z7785 u95 95),(R Z781 u32 32)⟩,⟨(R Z1816 u103 103),(R (R Z5485 u91 91) u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2644,Z6370,Z2644,Z2644⟩,⟨Z3633,Z7069,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R Z7114 u46 46),(R u1 Z11 1)⟩,⟨Z887,(R (R Z4754 u78 78) u86 86),Z887,Z887⟩,⟨(R u68 Z1862 68),(R Z5541 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6433 u46 46),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3881,(R Z7279 u46 46),(R u68 Z174 68)⟩,⟨Z1098,(R (R Z4902 u78 78) u124 124),Z1098,Z1098⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z5847 u56 56) u120 120) u124 124),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2933 121),Z6622,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4158 u86 86),Z7439,(R u1 Z398 1)⟩,⟨Z1340,(R Z5107 u86 86),Z1340,Z1340⟩,⟨Z2238,Z6061,Z2238,Z2238⟩,⟨(R u128 Z3199 128),(R Z6789 u46 46),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z655,(R (R (R Z4537 u56 56) u103 103) u120 120),Z7647,Z655⟩,⟨(R u96 Z1644 96),(R (R Z5324 u91 91) u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2488 128),(R Z6266 u77 77),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3471,Z6953,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R (R Z7142 u47 47) u95 95),(R u65 Z30 65)⟩,⟨Z956,(R Z4798 u78 78),Z956,Z956⟩,⟨(R Z1919 u103 103),(R Z5655 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2737 117),(R Z6477 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,(R Z3994 u78 78),(R (R Z7316 u46 46) u77 77),Z250⟩,⟨(R Z1176 u95 95),(R (R Z4948 u56 56) u120 120),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2125 121),Z5914,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R (R Z6690 u46 46) u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4268,(R Z7484 u46 46),(R Z487 u78 78)⟩,⟨Z1409,(R (R (R Z5179 u56 56) u86 86) u120 120),Z1409,Z1409⟩,⟨(R u106 Z2272 106),Z6126,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z6826 u47 47),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨Z710,(R Z4610 u124 124),Z7695,Z710⟩,⟨(R u65 Z1698 65),Z5403,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6306,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3546,(R (R Z7005 u46 46) u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3794,(R Z7183 u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z4841 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1964,(R Z5726 u103 103),Z1964,Z1964⟩,⟨(R u53 Z2759 53),(R Z6533 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z309,(R (R (R Z4036 u56 56) u78 78) u120 120),(R Z7356 u77 77),Z309⟩,⟨(R u57 Z1248 57),(R (R Z5009 u103 103) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2181 106),Z5981,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3012 57),Z6737,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4361 u91 91),Z7529,(R Z544 u91 91)⟩,⟨(R (R Z1497 u77 77) u95 95),(R (R (R Z5218 u56 56) u91 91) u120 120),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨(R u106 Z2379 106),Z6177,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3372,(R Z6871 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R Z753 u77 77),Z4672,(R Z7755 u46 46),(R Z753 u77 77)⟩,⟨Z1765,(R Z5429 u91 91),Z1765,Z1765⟩,⟨Z2601,Z6341,Z2601,Z2601⟩,⟨Z3589,Z7047,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3854,Z7228,(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),(R Z4877 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2003 u47 47),(R (R Z5803 u56 56) u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2845 117),(R Z6570 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4076,(R (R Z7393 u46 46) u77 77),(R u4 Z351 4)⟩,⟨Z1312,(R (R Z5053 u56 56) u120 120),Z1312,Z1312⟩,⟨Z2219,(R Z6014 u46 46),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6767 u77 77),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4412 u124 124),(R Z7594 u47 47),(R u68 Z581 68)⟩,⟨(R u96 Z1530 96),Z5291,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2449 u103 103),(R Z6218 u46 46),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3418,(R Z6913 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4713 u56 56) u120 120),(R (R Z7794 u47 47) u95 95),(R u96 Z792 96)⟩,⟨(R u4 Z1825 4),(R (R (R Z5495 u56 56) u91 91) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,Z6378,Z2649,Z2649⟩,⟨Z3641,(R Z7073 u95 95),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,Z7123,(R u1 Z15 1)⟩,⟨(R Z911 u86 86),(R (R Z4761 u78 78) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1871,Z5559,Z1871,Z1871⟩,⟨(R (R Z2718 u120 120) u124 124),Z6450,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3885,(R Z7293 u77 77),(R u1 Z181 1)⟩,⟨Z1134,(R Z4912 u86 86),Z1134,Z1134⟩,⟨(R u57 Z2095 57),(R (R Z5858 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z6638 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4174 u56 56) u86 86) u120 120),Z7448,(R u65 Z422 65)⟩,⟨Z1349,(R (R (R Z5134 u56 56) u86 86) u120 120),Z1349,Z1349⟩,⟨Z2242,Z6069,Z2242,Z2242⟩,⟨Z3211,Z6796,Z3211,Z3211⟩⟩,⟨⟨Z663,(R (R Z4544 u103 103) u124 124),(R Z7654 u95 95),Z663⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5339,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u128 Z2492 128),(R (R Z6277 u46 46) u77 77),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3489,Z6972,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7160 u47 47),(R u65 Z34 65)⟩,⟨(R Z968 u91 91),(R (R Z4805 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1946 u46 46),(R (R Z5676 u56 56) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2741 117),Z6486,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4008 u78 78) u103 103),(R (R Z7329 u47 47) u77 77),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1180 u95 95),(R Z4959 u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2166 106),Z5954,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6702 u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z514,(R (R Z4298 u56 56) u120 120),(R Z7508 u46 46),Z514⟩,⟨(R Z1420 u32 32),(R (R (R Z5189 u56 56) u86 86) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6137,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3323,Z6833,Z3323,Z3323⟩⟩,⟨⟨Z717,Z4626,(R Z7714 u46 46),Z717⟩,⟨Z1718,Z5411,Z1718,Z1718⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6314 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,(R Z7019 u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3800,Z7190,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4851 u78 78) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,(R (R (R Z5734 u56 56) u103 103) u120 120),Z1968,Z1968⟩,⟨(R u53 Z2763 53),Z6541,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4041 u78 78),(R Z7360 u77 77),(R Z329 u103 103)⟩,⟨(R u121 Z1279 121),(R Z5026 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2185 106),Z5989,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3036 121),Z6742,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4378 u103 103),(R Z7537 u95 95),(R u4 Z551 4)⟩,⟨Z1505,Z5228,Z1505,Z1505⟩,⟨(R u106 Z2391 106),Z6186,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3378,Z6887,Z3378,Z3378⟩⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R Z4681 u124 124),(R (R Z7763 u46 46) u47 47),(R (R Z757 u77 77) u95 95)⟩,⟨Z1788,(R (R (R Z5450 u56 56) u91 91) u120 120),Z1788,Z1788⟩,⟨Z2609,Z6353,Z2609,Z2609⟩,⟨Z3595,(R Z7057 u77 77),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,Z7242,(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R Z4881 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2039,(R (R Z5813 u56 56) u120 120),Z2039,Z2039⟩,⟨(R u57 Z2917 57),(R (R Z6586 u46 46) u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4094,(R Z7414 u95 95),(R u68 Z365 68)⟩,⟨Z1320,(R (R (R Z5069 u56 56) u86 86) u120 120),Z1320,Z1320⟩,⟨Z2223,Z6030,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6773 u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4472 u103 103),(R (R Z7602 u47 47) u95 95),(R u68 Z589 68)⟩,⟨Z1564,Z5302,Z1564,Z1564⟩,⟨Z2454,(R Z6234 u77 77),Z2454,Z2454⟩,⟨Z3425,(R Z6920 u77 77),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4718 u56 56) u120 120),(R Z7824 u47 47),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),(R (R (R (R Z5503 u56 56) u91 91) u120 120) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,(R Z6390 u47 47),Z2661,Z2661⟩,⟨Z3647,(R Z7079 u47 47),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,Z7129,(R u65 Z21 65)⟩,⟨(R Z916 u86 86),(R (R Z4766 u78 78) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1883 53),(R (R Z5573 u56 56) u120 120),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2726 53),(R Z6457 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3976 u78 78),(R Z7297 u77 77),(R u65 Z208 65)⟩,⟨Z1146,Z4921,Z1146,Z1146⟩,⟨(R u57 Z2102 57),(R (R Z5865 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),(R Z6658 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,Z4198,(R (R Z7457 u46 46) u95 95),Z440⟩,⟨Z1363,(R (R Z5146 u86 86) u103 103),Z1363,Z1363⟩,⟨Z2259,Z6081,Z2259,Z2259⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6803 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z675 u46 46),Z4590,(R Z7674 u46 46),(R Z675 u46 46)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5369 u56 56) u103 103) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2496 128),(R Z6286 u77 77),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3498,(R Z6979 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3762,(R Z7173 u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4812 u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1951,(R (R Z5689 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u117 Z2747 117),Z6501,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,(R Z4023 u78 78),(R (R Z7339 u46 46) u77 77),Z281⟩,⟨(R (R Z1207 u32 32) u56 56),Z4970,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2173 106),(R Z5965 u77 77),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6719,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z519,(R Z4313 u91 91),(R Z7513 u95 95),Z519⟩,⟨Z1450,(R (R Z5204 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2322,Z6150,Z2322,Z2322⟩,⟨Z3337,Z6843,Z3337,Z3337⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4636 u56 56) u120 120),(R (R Z7727 u46 46) u47 47),(R Z729 u47 47)⟩,⟨(R Z1738 u42 42),(R Z5416 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2576,Z6322,Z2576,Z2576⟩,⟨Z3575,(R Z7027 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3809,Z7196,(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,(R (R (R (R Z5747 u56 56) u103 103) u120 120) u124 124),Z1972,Z1972⟩,⟨Z2806,Z6549,Z2806,Z2806⟩⟩,⟨⟨Z334,(R Z4048 u78 78),(R (R (R Z7367 u47 47) u77 77) u95 95),Z334⟩,⟨Z1289,(R (R Z5038 u56 56) u120 120),Z1289,Z1289⟩,⟨Z2189,Z5997,Z2189,Z2189⟩,⟨Z3072,Z6746,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z560 4),Z4390,(R Z7575 u47 47),(R u4 Z560 4)⟩,⟨Z1509,Z5234,Z1509,Z1509⟩,⟨Z2431,(R Z6198 u95 95),Z2431,Z2431⟩,⟨Z3385,(R Z6897 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z767,(R (R Z4693 u56 56) u120 120),(R (R Z7778 u46 46) u95 95),Z767⟩,⟨Z1805,(R (R (R Z5461 u91 91) u103 103) u124 124),Z1805,Z1805⟩,⟨Z2623,Z6361,Z2623,Z2623⟩,⟨Z3613,(R Z7063 u77 77),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3873,Z7252,(R u68 Z166 68)⟩,⟨(R Z1070 u86 86),(R (R Z4886 u78 78) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2053 u56 56),Z5821,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2922 57),Z6606,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4116,(R Z7425 u95 95),(R u68 Z372 68)⟩,⟨Z1329,(R Z5087 u86 86),Z1329,Z1329⟩,⟨Z2228,Z6041,Z2228,Z2228⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6777 u77 77),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z602,(R Z4502 u124 124),Z7633,Z602⟩,⟨Z1568,(R (R Z5309 u56 56) u120 120),Z1568,Z1568⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6246 u77 77),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3441,(R (R Z6928 u46 46) u77 77),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z851 65),(R Z4724 u124 124),(R (R Z7837 u46 46) u47 47),(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),(R (R Z5507 u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2670,Z6406,Z2670,Z2670⟩,⟨Z3672,(R Z7086 u95 95),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z7107,(R u1 Z8 1)⟩,⟨Z879,(R Z4750 u78 78),Z879,Z879⟩,⟨(R u68 Z1857 68),(R Z5533 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2692 u56 56),Z6418,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z171 68),Z3878,(R (R Z7261 u46 46) u95 95),(R u68 Z171 68)⟩,⟨Z1090,(R (R (R Z4899 u56 56) u78 78) u120 120),Z1090,Z1090⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5834 u56 56) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2930 121),(R Z6617 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,(R (R Z4130 u86 86) u91 91),(R Z7431 u47 47),Z387⟩,⟨Z1337,(R (R Z5100 u86 86) u91 91),Z1337,Z1337⟩,⟨Z2235,Z6053,Z2235,Z2235⟩,⟨(R u128 Z3196 128),(R Z6784 u95 95),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z624,(R Z4522 u103 103),Z7644,Z624⟩,⟨Z1573,(R (R Z5316 u91 91) u103 103),Z1573,Z1573⟩,⟨Z2485,(R (R Z6257 u77 77) u95 95),Z2485,Z2485⟩,⟨Z3467,(R Z6942 u46 46),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,Z7135,(R u65 Z27 65)⟩,⟨Z940,(R Z4794 u78 78),Z940,Z940⟩,⟨(R u117 Z1907 117),(R (R Z5583 u56 56) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6470,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z243,(R Z3987 u78 78),(R (R Z7304 u47 47) u77 77),Z243⟩,⟨Z1165,(R Z4941 u103 103),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5894,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2947 57),(R Z6678 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4250,(R Z7475 u46 46),(R Z466 u42 42)⟩,⟨Z1398,(R Z5170 u86 86),Z1398,Z1398⟩,⟨(R Z2268 u42 42),(R Z6106 u77 77),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6820 u95 95),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z706,Z4604,Z7691,Z706⟩,⟨Z1680,Z5396,Z1680,Z1680⟩,⟨Z2502,Z6301,Z2502,Z2502⟩,⟨Z3531,(R Z6997 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3787,(R (R Z7179 u77 77) u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R Z4824 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1961,(R (R Z5703 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u117 Z2752 117),(R Z6517 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z302,(R Z4032 u78 78),(R (R Z7349 u46 46) u77 77),Z302⟩,⟨Z1235,(R (R Z4998 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u106 Z2178 106),Z5974,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3003 57),Z6734,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4354 u56 56) u91 91) u120 120),Z7525,(R Z540 u91 91)⟩,⟨Z1473,(R Z5214 u91 91),Z1473,Z1473⟩,⟨(R Z2347 u77 77),(R Z6170 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3355,(R (R Z6853 u47 47) u95 95),Z3355,Z3355⟩⟩,⟨⟨Z740,(R (R Z4658 u56 56) u120 120),(R Z7745 u47 47),Z740⟩,⟨(R u106 Z1752 106),(R Z5424 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2598,(R Z6334 u46 46),Z2598,Z2598⟩,⟨Z3585,Z7038,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,Z7220,(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R (R Z4873 u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,(R Z5793 u124 124),Z1984,Z1984⟩,⟨(R u53 Z2821 53),(R Z6558 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4066,(R (R Z7385 u47 47) u77 77),(R u4 Z345 4)⟩,⟨Z1308,(R Z5048 u124 124),Z1308,Z1308⟩,⟨(R Z2214 u47 47),Z6009,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3077 u64 64),(R Z6760 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4407 u56 56) u120 120),Z7586,(R u68 Z574 68)⟩,⟨Z1520,(R (R Z5281 u56 56) u120 120),Z1520,Z1520⟩,⟨Z2443,Z6213,Z2443,Z2443⟩,⟨Z3413,Z6907,Z3413,Z3413⟩⟩,⟨⟨(R Z783 u32 32),Z4704,(R (R Z7787 u46 46) u95 95),(R Z783 u32 32)⟩,⟨(R Z1817 u103 103),(R (R (R Z5490 u56 56) u91 91) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2645,Z6373,Z2645,Z2645⟩,⟨Z3635,Z7070,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,Z7118,(R u1 Z12 1)⟩,⟨Z888,(R (R Z4756 u78 78) u86 86),Z888,Z888⟩,⟨(R u68 Z1863 68),(R (R Z5555 u56 56) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2715 u120 120),(R Z6434 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z175,Z3882,Z7281,Z175⟩,⟨Z1100,(R Z4903 u78 78),Z1100,Z1100⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5848 u56 56) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2934 121),Z6630,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4162 u86 86),(R Z7440 u46 46),(R u1 Z401 1)⟩,⟨Z1344,(R (R (R Z5111 u56 56) u86 86) u120 120),Z1344,Z1344⟩,⟨Z2239,Z6062,Z2239,Z2239⟩,⟨(R u128 Z3200 128),(R Z6790 u47 47),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z657,(R (R (R Z4538 u56 56) u103 103) u120 120),(R Z7648 u46 46),Z657⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5326 u91 91),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2489,(R Z6270 u77 77),Z2489,Z2489⟩,⟨Z3472,Z6961,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z7154 u46 46),(R u65 Z31 65)⟩,⟨(R Z964 u91 91),(R (R Z4799 u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1924,(R (R (R Z5659 u56 56) u103 103) u120 120),Z1924,Z1924⟩,⟨(R u117 Z2738 117),(R Z6478 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,(R Z3996 u78 78),(R (R Z7317 u47 47) u77 77),Z251⟩,⟨(R Z1177 u95 95),Z4950,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2126 121),(R Z5918 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),(R Z6693 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R Z4270 u103 103),Z7501,Z493⟩,⟨Z1410,(R (R (R Z5183 u56 56) u86 86) u120 120),Z1410,Z1410⟩,⟨(R u106 Z2281 106),Z6129,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3317,Z6829,Z3317,Z3317⟩⟩,⟨⟨Z711,(R Z4612 u124 124),(R Z7699 u95 95),Z711⟩,⟨(R u65 Z1700 65),(R (R Z5404 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6309,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3547,(R (R Z7006 u47 47) u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3795,(R (R Z7184 u46 46) u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4845 u56 56) u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1965,(R Z5727 u103 103),Z1965,Z1965⟩,⟨(R u53 Z2760 53),(R Z6534 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z310,(R (R Z4038 u78 78) u124 124),(R Z7357 u77 77),Z310⟩,⟨(R u121 Z1268 121),Z5021,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2182 106),Z5982,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3013 57),Z6738,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4362 u91 91),(R Z7533 u95 95),(R Z545 u91 91)⟩,⟨(R Z1498 u77 77),(R (R Z5219 u91 91) u124 124),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u106 Z2380 106),Z6178,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3373,(R Z6874 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R (R Z754 u77 77) u95 95),Z4676,(R Z7756 u47 47),(R (R Z754 u77 77) u95 95)⟩,⟨Z1770,(R (R Z5443 u91 91) u103 103),Z1770,Z1770⟩,⟨Z2602,Z6342,Z2602,Z2602⟩,⟨Z3591,(R Z7053 u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R Z7229 u95 95),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),(R Z4878 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2030,(R (R Z5807 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u117 Z2847 117),(R Z6573 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4078 u103 103),Z7400,(R u4 Z352 4)⟩,⟨Z1313,(R Z5055 u124 124),Z1313,Z1313⟩,⟨Z2220,(R Z6016 u46 46),Z2220,Z2220⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6768 u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4416,Z7595,(R u68 Z583 68)⟩,⟨Z1533,(R (R Z5294 u56 56) u120 120),Z1533,Z1533⟩,⟨Z2450,(R Z6222 u47 47),Z2450,Z2450⟩,⟨Z3420,(R Z6914 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4714 u56 56) u120 120),Z7801,(R u96 Z794 96)⟩,⟨(R u4 Z1827 4),(R Z5498 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,Z6381,Z2658,Z2658⟩,⟨Z3642,Z7076,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R Z7124 u46 46),(R u1 Z17 1)⟩,⟨(R Z913 u86 86),(R (R Z4763 u78 78) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1874 53),(R (R Z5562 u56 56) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),Z6453,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3886,(R Z7294 u77 77),(R u1 Z186 1)⟩,⟨Z1135,(R (R (R Z4917 u56 56) u86 86) u120 120),Z1135,Z1135⟩,⟨(R u57 Z2097 57),(R (R Z5859 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2939 121),(R Z6642 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4178 u86 86) u124 124),(R Z7449 u46 46),(R u65 Z427 65)⟩,⟨Z1353,(R Z5136 u86 86),Z1353,Z1353⟩,⟨Z2247,Z6070,Z2247,Z2247⟩,⟨(R (R Z3232 u47 47) u64 64),Z6798,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z664,(R Z4546 u103 103),(R (R Z7656 u46 46) u95 95),Z664⟩,⟨(R u96 Z1649 96),(R (R Z5359 u56 56) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,(R (R Z6278 u46 46) u77 77),Z2493,Z2493⟩,⟨Z3491,(R Z6973 u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7163 u46 46),Z35⟩,⟨(R Z969 u91 91),(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1948 u46 46),(R (R Z5683 u56 56) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2742 117),Z6493,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4014 u78 78),(R Z7333 u77 77),(R Z277 u86 86)⟩,⟨(R Z1181 u95 95),(R (R (R Z4962 u56 56) u91 91) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2167 106),Z5958,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2979 121),Z6714,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z515,(R Z4304 u124 124),(R Z7509 u47 47),Z515⟩,⟨(R u96 Z1431 96),(R (R Z5190 u86 86) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6138,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3325,(R Z6835 u46 46),Z3325,Z3325⟩⟩,⟨⟨Z719,(R (R Z4633 u56 56) u120 120),(R Z7719 u46 46),Z719⟩,⟨Z1724,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6317,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,Z7020,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,Z7191,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4853 u78 78) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,(R Z5736 u103 103),Z1969,Z1969⟩,⟨(R u117 Z2784 117),Z6542,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4042 u78 78),(R (R Z7364 u77 77) u95 95),(R Z330 u103 103)⟩,⟨(R u121 Z1280 121),Z5029,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2186 106),Z5990,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3037 121),Z6743,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4380 u103 103),Z7567,(R u4 Z554 4)⟩,⟨Z1506,(R (R Z5231 u56 56) u120 120),Z1506,Z1506⟩,⟨(R Z2398 u78 78),Z6189,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3380,Z6888,Z3380,Z3380⟩⟩,⟨⟨Z758,(R Z4682 u124 124),(R Z7764 u46 46),Z758⟩,⟨Z1789,(R (R Z5451 u91 91) u124 124),Z1789,Z1789⟩,⟨Z2610,Z6354,Z2610,Z2610⟩,⟨Z3596,(R Z7058 u77 77),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3863,(R Z7244 u46 46),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R Z4883 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2041,Z5817,Z2041,Z2041⟩,⟨(R u57 Z2918 57),(R Z6594 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4106 u56 56) u120 120),(R Z7419 u46 46),(R u68 Z366 68)⟩,⟨Z1322,(R Z5072 u86 86),Z1322,Z1322⟩,⟨Z2224,Z6034,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6774 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4486,(R Z7619 u46 46),(R u68 Z590 68)⟩,⟨Z1565,(R (R Z5303 u56 56) u120 120),Z1565,Z1565⟩,⟨Z2472,(R Z6237 u77 77),Z2472,Z2472⟩,⟨Z3427,(R Z6921 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4719 u56 56) u120 120),(R (R Z7827 u46 46) u47 47),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),(R (R (R Z5504 u56 56) u91 91) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z6394,Z2665,Z2665⟩,⟨Z3649,Z7080,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,Z7131,(R u65 Z22 65)⟩,⟨Z917,(R (R Z4767 u78 78) u86 86),Z917,Z917⟩,⟨(R u53 Z1885 53),Z5576,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2727 53),Z6461,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3978 u78 78) u86 86),(R (R Z7298 u77 77) u95 95),(R u65 Z213 65)⟩,⟨Z1153,Z4930,Z1153,Z1153⟩,⟨(R Z2105 u42 42),(R (R (R Z5869 u56 56) u120 120) u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z2943 121),(R Z6662 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z446,Z4234,(R (R Z7458 u47 47) u95 95),Z446⟩,⟨Z1364,(R Z5159 u86 86),Z1364,Z1364⟩,⟨Z2261,Z6082,Z2261,Z2261⟩,⟨(R Z3237 u47 47),(R Z6809 u95 95),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z676 u46 46),Z4592,(R Z7678 u46 46),(R Z676 u46 46)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5386 u56 56) u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u128 Z2497 128),Z6293,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3500,Z6982,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3763,(R Z7175 u77 77),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4815 u78 78) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1954,Z5692,Z1954,Z1954⟩,⟨(R u117 Z2748 117),Z6502,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z289,(R Z4025 u78 78),(R (R Z7340 u47 47) u77 77),Z289⟩,⟨(R (R Z1208 u32 32) u56 56),Z4972,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2174 106),(R Z5966 u77 77),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2999,(R Z6722 u95 95),Z2999,Z2999⟩⟩,⟨⟨Z520,(R Z4314 u91 91),Z7514,Z520⟩,⟨Z1469,Z5207,Z1469,Z1469⟩,⟨Z2342,(R Z6153 u46 46),Z2342,Z2342⟩,⟨Z3341,(R Z6844 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R Z730 u47 47),(R Z4638 u124 124),(R Z7733 u95 95),(R Z730 u47 47)⟩,⟨(R u106 Z1743 106),Z5417,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2580,Z6326,Z2580,Z2580⟩,⟨Z3577,(R Z7028 u47 47),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3823,Z7197,(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),(R (R Z4857 u78 78) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,(R (R (R Z5748 u56 56) u103 103) u120 120),Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z6550,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4050 u86 86),(R (R Z7373 u46 46) u77 77),(R u4 Z335 4)⟩,⟨Z1299,Z5042,Z1299,Z1299⟩,⟨Z2198,Z5998,Z2198,Z2198⟩,⟨(R Z3073 u64 64),(R Z6748 u77 77),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4394,Z7576,(R u4 Z561 4)⟩,⟨Z1510,(R (R Z5254 u56 56) u120 120),Z1510,Z1510⟩,⟨Z2433,Z6201,Z2433,Z2433⟩,⟨Z3386,(R Z6898 u47 47),Z3386,Z3386⟩⟩,⟨⟨Z771,(R (R Z4694 u56 56) u120 120),(R (R Z7779 u47 47) u95 95),Z771⟩,⟨(R Z1813 u103 103),(R (R (R Z5477 u56 56) u91 91) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2634,Z6362,Z2634,Z2634⟩,⟨Z3620,(R (R Z7064 u46 46) u77 77),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3874,(R Z7253 u46 46),(R u68 Z167 68)⟩,⟨Z1081,(R Z4887 u78 78),Z1081,Z1081⟩,⟨(R Z2055 u56 56),(R (R Z5824 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2926 57),Z6609,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4120,Z7427,(R u68 Z373 68)⟩,⟨Z1331,(R (R Z5088 u86 86) u91 91),Z1331,Z1331⟩,⟨Z2230,Z6042,Z2230,Z2230⟩,⟨(R Z3180 u64 64),Z6780,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z603,Z4508,Z7635,Z603⟩,⟨Z1569,(R Z5310 u124 124),Z1569,Z1569⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6249 u77 77),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3456,(R (R Z6929 u47 47) u77 77),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4736 u78 78) u91 91),(R Z7838 u46 46),(R u65 Z854 65)⟩,⟨(R u68 Z1848 68),(R Z5521 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2675,Z6409,Z2675,Z2675⟩,⟨Z3674,Z7087,Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34781 ok34781)
