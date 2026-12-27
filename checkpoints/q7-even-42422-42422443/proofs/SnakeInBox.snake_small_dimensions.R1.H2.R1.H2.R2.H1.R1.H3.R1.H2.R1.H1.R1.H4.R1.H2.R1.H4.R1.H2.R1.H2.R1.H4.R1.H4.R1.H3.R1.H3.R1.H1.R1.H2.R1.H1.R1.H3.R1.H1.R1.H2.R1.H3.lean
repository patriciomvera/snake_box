import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s29866 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 113261777895476) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 1117005965339344974) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 103363622961166) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646745) (lf 3449251) (lf 1646745) (lf 1646745)) (node (lf 62125695672361) (lf 138552693194836) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192781) (lf 1022418279878557708) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693613) (lf 7969849206241004863510) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 17046741118) (lf 12013707411) (lf 12013707411)) (node (lf 11511025036863824265240) (lf 1144008871808630828) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415303) (lf 1130525562596212762) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982617780) (lf 7231970443788607258660) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 2214780943) (lf 963886877416013908) (lf 2214780943) (lf 2214780943)) (node (lf 12685090993) (lf 1135033558256894006) (lf 12685090993) (lf 12685090993)) (node (lf 1567305452923551820) (lf 15235334214) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 3260675))) (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 737334) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1035944470044786772) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 6493992585651732906004) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 17046683738) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1022431474152505358) (lf 1728595) (lf 1728595)) (node (lf 1958119) (lf 8191093043734633545754) (lf 1958119) (lf 1958119))) (node (node (lf 954846693886673028) (lf 98964972716084) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665754) (lf 954862083089530932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348821) (lf 1022408385884373028) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 104465416306736) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551960982613844508694) (lf 117654455762951) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 13624729795) (lf 927843783860142138) (lf 13624729795) (lf 13624729795)) (node (lf 6376087631) (lf 7674485122781442850828) (lf 6376087631) (lf 6376087631)) (lf 3162383))) (node (node (node (lf 1351813) (lf 3342685) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 12483166266) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 136347495727194) (lf 1695823) (lf 1695823)) (node (lf 909421) (lf 8191210134026410508308) (lf 909421) (lf 909421))) (node (node (lf 13892722831) (lf 12483354682) (lf 13892722831) (lf 13892722831)) (node (lf 103915996995733) (lf 16643981424) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385285) (lf 1044959918052671508) (lf 5973385285) (lf 5973385285)) (node (lf 2023669) (lf 118757591285786) (lf 2023669) (lf 2023669))) (node (node (lf 2214797335) (lf 123154228576310) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504365) (lf 1116991671688364084) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904298930391) (lf 1022431476434206768) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933528) (lf 104466221613116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351717) (lf 123154362925152) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 1144016568390025274) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338129) (lf 101164465455116) (lf 6510338129) (lf 6510338129)) (lf 3195173))) (node (node (node (lf 598033) (lf 3285391) (lf 598033) (lf 598033)) (node (lf 11879669903) (lf 117661569302606) (lf 11879669903) (lf 11879669903)) (node (lf 113813078204559) (lf 1144050653250650212) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958115) (lf 8191075027137100775446) (lf 1958115) (lf 1958115))) (node (node (lf 11879456911) (lf 1089636) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 7822257251347178405932) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070629994644) (lf 1022405086678351898) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8389599349) (lf 104464342564896) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416458905) (lf 1035930177802911802) (lf 12416458905) (lf 12416458905)) (node (lf 1135011022429913260) (lf 963886874261880886) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6376087635) (lf 1044959920737026108) (lf 6376087635) (lf 6376087635)) (node (lf 1139548161054703804) (lf 118760409858116) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10846928731713944436742) (lf 102266124582956) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1646665) (lf 112157702963276) (lf 1646665) (lf 1646665)) (node (lf 1859683) (lf 8191029986742780477454) (lf 1859683) (lf 1859683)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 123157382692916) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 9372081009808703979598) (lf 15638143177) (lf 15638143177)) (node (lf 131407143297191) (lf 108861181181966) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 1450157) (lf 14362116182) (lf 1450157) (lf 1450157)) (node (lf 114912858317001) (lf 1022439170599796748) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980484301) (lf 107762206408726) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161207443) (lf 837764097616855084) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 837768490630168628) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 118211661586583) (lf 1130500274231050272) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 107763145932836) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612431) (lf 1008922873824018516) (lf 6375612431) (lf 6375612431)) (node (lf 855787295642878112) (lf 1135043453861691446) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332690034767) (lf 16846028880) (lf 53332690034767) (lf 53332690034767)) (lf 3178761))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 917558) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 1144030862041284692) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454227497) (lf 8560027921910960783380) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9887797105876965343236) (lf 11543830572) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 136354475212896) (lf 1482805) (lf 1482805)) (node (lf 5839151123) (lf 16845488142) (lf 5839151123) (lf 5839151123)) (node (lf 62129454063665) (lf 96767358402586) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 98964972896308) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 1135006070466101300) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426882073) (lf 1022425978070679588) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466164312) (lf 118759067680816) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6509830161) (lf 123154362794074) (lf 6509830161) (lf 6509830161)) (node (lf 55531042086981) (lf 8265096210403906191418) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523604055) (lf 82472767504396) (lf 8523604055) (lf 8523604055)) (lf 3227925))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 113263388508236) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 1135043453861691482) (lf 52232104501263) (lf 52232104501263)) (node (lf 909411) (lf 118757188632596) (lf 909411) (lf 909411))) (node (node (lf 1140973581) (lf 13825064965) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 139654620758136) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 1022407285433204758) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056439) (lf 90170691190816) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 136348368306230) (lf 3825410069) (lf 3825410069)) (node (lf 1423171021246464044) (lf 954865381221548086) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 136904298930389) (lf 11812167728) (lf 136904298930389) (lf 136904298930389)) (node (lf 1121531562716496056) (lf 114361826410556) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88253503491431971867082756) (lf 8926396516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 9372062984415078187066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288977) (lf 107761535320076) (lf 6510288977) (lf 6510288977)) (lf 3162407))) (node (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 12819243151) (lf 126457662455886) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297862) (lf 9372063008604333998182) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859787) (lf 90170020102166) (lf 1859787) (lf 1859787))) (node (node (lf 14026940557) (lf 15436144742) (lf 14026940557) (lf 14026940557)) (node (lf 34638307680279) (lf 8265060173910305767468) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232775721031) (lf 1022413882771505178) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 118757993938976) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107389979) (lf 963882479369502796) (lf 6107389979) (lf 6107389979)) (node (lf 8523341883) (lf 1135023662652096566) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905947) (lf 1130522266477199422) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089087) (lf 118760544075846) (lf 2089087) (lf 2089087))) (node (node (lf 15503515811) (lf 117659287601196) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 1008918474234003532) (lf 7047028807) (lf 7047028807)) (node (lf 811043) (lf 7231817309306648477710) (lf 811043) (lf 811043)) (lf 3277113)))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 136351522422836) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 1008922871206723668) (lf 6107553867) (lf 6107553867)) (node (lf 8781695141208057757862) (lf 127552879132686) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 138552827412566) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 1022399588314824718) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 118757322850326) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 94566926286892) (lf 1220629) (lf 1220629)) (node (lf 136901614280857) (lf 7527109350565335220276) (lf 136901614280857) (lf 136901614280857)) (node (lf 135804116066455) (lf 1022431475360464928) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 127554355527716) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375563287) (lf 1117009264746889300) (lf 6375563287) (lf 6375563287)) (node (lf 104465954111648) (lf 7822338323837052616762) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338135) (lf 15235481688) (lf 6510338135) (lf 6510338135)) (lf 3293449))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 112162668904506) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 1144031961552732246) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835915977) (lf 96766955749396) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552868493) (lf 12080701492) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 917604) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 1022407285298987028) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 7674692296060883664922) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 1144013270325116980) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 9371954894725486215220) (lf 105015911276699) (lf 105015911276699)) (node (lf 103972048106303450790821912) (lf 1022413883576811558) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496542763149099064) (lf 7231970454783723536440) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 123156108083344) (lf 136348368306266) (lf 123156108083344) (lf 123156108083344)) (node (lf 117111747289283) (lf 963872580879171642) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202833862863) (lf 7674566187574735667212) (lf 140202833862863) (lf 140202833862863)) (lf 3162391))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 6936768500368374268044) (lf 123158993305676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300615) (lf 123152819322976) (lf 114912858300615) (lf 114912858300615)) (node (lf 811051) (lf 6493947550754970746902) (lf 811051) (lf 811051))) (node (node (lf 2214731789) (lf 14228185172) (lf 2214731789) (lf 2214731789)) (node (lf 134702322458773) (lf 7822230229749414133804) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 1022425977131155478) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056419) (lf 96767761055776) (lf 2056419) (lf 2056419))) (node (node (lf 5973155865) (lf 139646903238710) (lf 5973155865) (lf 5973155865)) (node (lf 16980091067) (lf 1144016568389681206) (lf 16980091067) (lf 16980091067)) (node (lf 136904298930377) (lf 882806688678707256) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007707) (lf 7969876249829001691198) (lf 1007707) (lf 1007707))) (node (node (lf 99517413531813) (lf 139646903238756) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 927853680941187148) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179345) (lf 5534689832924518449166) (lf 123710025179345) (lf 123710025179345)) (lf 3211569))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 12819161231) (lf 139651802185806) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125265038) (lf 1022395190134030348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023323630321834) (lf 6789194535126662774806) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1204243) (lf 1106032) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 954857686519414828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1022420479841370138) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 91270471270436) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403070090) (lf 1117004866700378188) (lf 10403070090) (lf 10403070090)) (node (lf 2089151) (lf 6711623734) (lf 2089151) (lf 2089151)) (node (lf 8389402715) (lf 12751495230) (lf 8389402715) (lf 8389402715)) (node (lf 14093884496544365527102) (lf 127557308317776) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288670247) (lf 126455380754476) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 112157703045196) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 7231844330904412749838) (lf 57731139018789) (lf 57731139018789)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 13690830902) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 1135023662652145748) (lf 13893198019) (lf 13893198019)) (node (lf 62129454243941) (lf 5903651739295679725588) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 15435874394) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 1022408384407977998) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7449927759) (lf 7231844337501482516506) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981059645284720644) (lf 837768495663366196) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1531963) (lf 837768494254080052) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 10738229280) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 104464745218086) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228046863) (lf 1144030862511161428) (lf 4228046863) (lf 4228046863)) (node (lf 5570601027) (lf 918836585276473402) (lf 5570601027) (lf 5570601027)) (node (lf 52232909938767) (lf 15571116136) (lf 52232909938767) (lf 52232909938767)) (lf 3244301))) (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651620) (lf 12482986042) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 123152013983834) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541313192) (lf 101165002326036) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 918828891447050372) (lf 1105974) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025196665124454420) (lf 15435956326) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369477) (lf 1022425976996937748) (lf 48933972369477) (lf 48933972369477)) (node (lf 974899) (lf 8560145018799807512602) (lf 974899) (lf 974899))) (node (node (lf 117657945956486) (lf 113258623778870) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224227824150619963546) (lf 1144013269855141940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441764553) (lf 1044959919260631078) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905641238745) (lf 108863999754296) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013838499) (lf 123154362826848) (lf 12013838499) (lf 12013838499)) (node (lf 954873085387358340) (lf 1116994970223067194) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139653010940110) (lf 90169349013516) (lf 139653010940110) (lf 139653010940110)) (lf 3211553))) (node (node (node (lf 335879) (lf 3359083) (lf 335879) (lf 335879)) (node (lf 8707709974640019669132) (lf 136353133035596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858267791) (lf 1117019159478976612) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941731) (lf 8559982887014198624278) (lf 1941731) (lf 1941731))) (node (node (lf 5436088337) (lf 15033171973) (lf 5436088337) (lf 5436088337)) (node (lf 9002839869819446395028) (lf 837764092583657516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 972894631594852500) (lf 1044959918186889238) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859763) (lf 7674701306558673305632) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 954865384510095418) (lf 14563877015) (lf 14563877015)) (node (lf 12685058221) (lf 112157702848566) (lf 12685058221) (lf 12685058221)) (node (lf 9150593986187843240088) (lf 15235219512) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2056379) (lf 118760007204926) (lf 2056379) (lf 2056379))) (node (node (lf 810742502000967812) (lf 1144050653720461432) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486430125394151096454) (lf 954875278705459276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709958062288) (lf 5682272792713718054926) (lf 123709958062288) (lf 123709958062288)) (lf 3424565))) (node (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 1071961176731369614) (lf 14227898452) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843434573) (lf 1022405085738827788) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194637) (lf 7674674279463350894614) (lf 7584194637) (lf 7584194637))) (node (node (lf 5570207763) (lf 16912523388) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 94565516918828) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441748119) (lf 1022431474957811738) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114357) (lf 7010591500505180471332) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214813719) (lf 1008919575154917454) (lf 2214813719) (lf 2214813719)) (node (lf 12819341473) (lf 138546787336246) (lf 12819341473) (lf 12819341473)) (node (lf 6510256205) (lf 1022431477910601798) (lf 6510256205) (lf 6510256205)) (lf 1148555360443678910)) (node (node (lf 3825541157) (lf 139649520484396) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 1144026463994773580) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 90169483231246) (lf 1892455) (lf 1892455)) (lf 3522875))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 116560312827956) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 1135020364117262414) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 8191210130727875624974) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646761) (lf 3473785) (lf 1646761) (lf 1646761)) (node (lf 62125695672337) (lf 139652204838996) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192777) (lf 1022421578413490188) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389501005) (lf 8191210135125922136086) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161191059) (lf 17046757502) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750364184) (lf 9371981911925203976236) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 119311441649815) (lf 1044959918455324698) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 103365099356196) (lf 2023543) (lf 2023543))) (node (node (lf 4228128791) (lf 116557158760532) (lf 4228128791) (lf 4228128791)) (node (lf 12685090977) (lf 1144040757645852726) (lf 12685090977) (lf 12685090977)) (node (lf 1567320846489043028) (lf 1022439175163199568) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 3416479))) (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 15033172022) (lf 1400995) (lf 1400995)) (node (lf 5436448781) (lf 9298194957620464107604) (lf 5436448781) (lf 5436448781)) (node (lf 62129454243881) (lf 6789140490831622602772) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7453250302387237781643) (lf 116557158711303) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 15033204832) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1022439170734014478) (lf 5839167571) (lf 5839167571)) (node (lf 17114718415) (lf 90170288537626) (lf 17114718415) (lf 17114718415))) (node (node (lf 7822230218758660702340) (lf 1008905281503756340) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124558541550600218) (lf 8265096207105371308084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 1022413883442593828) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 107763951239216) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613441822734) (lf 1117010364258517078) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14161600707) (lf 9298086856935755857978) (lf 14161600707) (lf 14161600707)) (node (lf 8523604059) (lf 78074720927756) (lf 8523604059) (lf 8523604059)) (lf 3244303))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 103915460059277) (lf 136351925076026) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784583) (lf 1117019159478976602) (lf 52232238784583) (lf 52232238784583)) (node (lf 893027) (lf 104463537258516) (lf 893027) (lf 893027))) (node (node (lf 13892706443) (lf 13691297868) (lf 13892706443) (lf 13892706443)) (node (lf 99517816152213) (lf 16912449648) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385237) (lf 15234924564) (lf 5973385237) (lf 5973385237)) (node (lf 2007267) (lf 122056126218266) (lf 2007267) (lf 2007267))) (node (node (lf 3825410071) (lf 8926298166) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860085) (lf 1144013269855240244) (lf 68723570860085) (lf 68723570860085)) (node (lf 136903762043081) (lf 1044959919931719728) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933496) (lf 8560172059089269456956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 55528357437477) (lf 1135030260460388448) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687899719) (lf 1135009369001164858) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338081) (lf 103363488743436) (lf 6510338081) (lf 6510338081)) (lf 3227941))) (node (node (node (lf 598041) (lf 3375473) (lf 598041) (lf 598041)) (node (lf 12819243175) (lf 13825163342) (lf 12819243175) (lf 12819243175)) (node (lf 122609439694991) (lf 1144052852273938532) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056431) (lf 8560009908611962896406) (lf 2056431) (lf 2056431))) (node (node (lf 14026940559) (lf 819207) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 8264979109117012951084) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1130491477735243802) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 107762877497376) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563942553) (lf 102263507779642) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 116554273030198) (lf 1564735) (lf 1564735)) (node (lf 6376087579) (lf 15235252284) (lf 6376087579) (lf 6376087579)) (node (lf 139105000128700) (lf 122058944790596) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10847144904496058220550) (lf 112161729380396) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4899528773) (lf 1135019264605634636) (lf 4899528773) (lf 4899528773)) (node (lf 827491) (lf 82472901722126) (lf 827491) (lf 827491)) (lf 3178809)))) (node (node (node (node (lf 286731) (lf 3342661) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 12080414772) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 963886874530332756) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 114358739402766) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812045835) (lf 3375485) (lf 1812045835) (lf 1812045835)) (node (lf 1450153) (lf 126458199326806) (lf 1450153) (lf 1450153)) (node (lf 123709085573325) (lf 1044959917515800588) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484269) (lf 8560181045397803286550) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013756563) (lf 918828890909671468) (lf 12013756563) (lf 12013756563)) (node (lf 12416622761) (lf 98962086740020) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 1022420480244023328) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147447) (lf 114360215797796) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375858209) (lf 116557158842452) (lf 6375858209) (lf 6375858209)) (node (lf 104466222612656) (lf 1144050653250650166) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825498701915) (lf 1022439175700070488) (lf 69825498701915) (lf 69825498701915)) (lf 3211529))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 16643981366) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 9298276022413756923988) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500738633) (lf 90169885884436) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 12080021509) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286643) (lf 138553498501216) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430150867) (lf 1022399588717477908) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992464) (lf 7969822186842263846938) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691175955) (lf 1116991671687872519) (lf 3691175955) (lf 3691175955)) (node (lf 105016045559963) (lf 1144013269855060020) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769429) (lf 1022431475628900388) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164280) (lf 122057602613296) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297089471455625232) (lf 8926298202) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926090784102505085681668) (lf 954865383100809274) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523604047) (lf 7674539165976971395084) (lf 8523604047) (lf 8523604047)) (lf 3277077))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 116561923440716) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 1144050653250650202) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909387) (lf 122055723565076) (lf 909387) (lf 909387))) (node (node (lf 2214731791) (lf 13825531982) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025317) (lf 139654889193596) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 1130500273559961622) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023651) (lf 6789149504627947126816) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 138546787041285) (lf 5972893717) (lf 5972893717)) (node (lf 1423205656064065580) (lf 102260621656118) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 123709622493337) (lf 16845766704) (lf 123709622493337) (lf 123709622493337)) (node (lf 1121530463204868280) (lf 118759872987196) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88255274378863047984037892) (lf 136348368306276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 9372080998813587701818) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510288929) (lf 114358605185036) (lf 6510288929) (lf 6510288929)) (lf 3309863))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 16040583345) (lf 13825343566) (lf 16040583345) (lf 16040583345)) (node (lf 8191291231262545068174) (lf 9372081023002843512934) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859755) (lf 7305658333195195957270) (lf 1859755) (lf 1859755))) (node (node (lf 11879587985) (lf 917509) (lf 11879587985) (lf 11879587985)) (node (lf 30239992635415) (lf 7896134299634698403884) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775720983) (lf 1130500273828397082) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566549) (lf 122056528871456) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738707987) (lf 112159112249420) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341879) (lf 1144030862041055286) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825607806998102042) (lf 1022439173955239998) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 122059079008326) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1035920284480454790) (lf 11543461932) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 9298167931624653324364) (lf 5436416069) (lf 5436416069)) (node (lf 1892579) (lf 8191048001141289992206) (lf 1892579) (lf 1892579)) (lf 3309881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 138550545711156) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 1035944469373599828) (lf 13893214411) (lf 13893214411)) (node (lf 9076843046387410583718) (lf 5682272796012252938260) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 1022401787338113038) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523751535) (lf 122055857782806) (lf 8523751535) (lf 8523751535))) (node (node (lf 10182836929063844724740) (lf 94566926385196) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622825) (lf 7896044232040197341236) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 1022435873407041568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 96768163708966) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228079631) (lf 1117009263874179079) (lf 4228079631) (lf 4228079631)) (node (lf 103366442483872) (lf 7896125300132025040954) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825498701903) (lf 1044959923018727518) (lf 69825498701903) (lf 69825498701903)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3227993) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 113262180548666) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1008923970986836054) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915945) (lf 7010591491709087449108) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 774698310208405636) (lf 442373) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661720085) (lf 16643981412) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 1022408384810631188) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 103364428267546) (lf 958515) (lf 958515))) (node (node (lf 118207768879251) (lf 1144013269854748679) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911211163) (lf 1035926877187637300) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297584074776) (lf 1022420480646676518) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905775456473) (lf 103366441533496) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2617548835) (lf 138547525812314) (lf 2617548835) (lf 2617548835)) (node (lf 117111747322053) (lf 9298122885732774887482) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202699579599) (lf 87970325725196) (lf 140202699579599) (lf 140202699579599)) (lf 3359007))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 13691027532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 1144037459110953056) (lf 114912858300559) (lf 114912858300559)) (node (lf 614443) (lf 7010456384819777716246) (lf 614443) (lf 614443))) (node (node (lf 3288473613) (lf 14362402902) (lf 3288473613) (lf 3288473613)) (node (lf 6936804533563976614036) (lf 810742496966901804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 1022431474689376278) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056403) (lf 8560118000500578123808) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 139646432886791) (lf 10268893333) (lf 10268893333)) (node (lf 103916399665325) (lf 927853678659469366) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904298930329) (lf 1022425979412856888) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007675) (lf 7969930293024530235454) (lf 1007675) (lf 1007675))) (node (node (lf 6641602578041397330052) (lf 139647037456484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486173379) (lf 9371873843126332932172) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025179297) (lf 5682263785514463297550) (lf 123710025179297) (lf 123710025179297)) (lf 3244337))) (node (node (node (lf 1253509) (lf 3473779) (lf 1253509) (lf 1253509)) (node (lf 855780697633505422) (lf 117661971955796) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092016033906830) (lf 1022398488668962828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 7010555464011580047382) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 16644087928) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 963864884968865836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 1022421579353014298) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 6789194542823244169252) (lf 7852433461) (lf 7852433461))) (node (node (lf 12483518610) (lf 1135019264605519877) (lf 12483518610) (lf 12483518610)) (node (lf 17114325179) (lf 126450683035702) (lf 17114325179) (lf 17114325179)) (node (lf 6107603021) (lf 15235268670) (lf 6107603021) (lf 6107603021)) (node (lf 115457101795695841518534718) (lf 122060286967896) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825541159) (lf 11543642156) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 1144026463994675276) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280644) (lf 8191075022739054264334) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 1417387) (lf 13825065014) (lf 1417387) (lf 1417387)) (node (lf 13893197963) (lf 1008922871475208276) (lf 13893197963) (lf 13893197963)) (node (lf 66527500755045) (lf 8191048004439824875540) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 3959840803) (lf 917594) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322190992) (lf 1022418280012775438) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523735119) (lf 8191075029336124031002) (lf 8523735119) (lf 8523735119))) (node (node (lf 117110136283283) (lf 927840488345157684) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638710399003) (lf 9371783757939645825076) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 15235022880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 6936804530807277813808) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375530511) (lf 117656670388310) (lf 6375530511) (lf 6375530511)) (node (lf 13356277955) (lf 918836586081779770) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 16846225512) (lf 69825364451415) (lf 69825364451415)) (lf 3260685))) (node (node (node (lf 565253) (lf 3440987) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651596) (lf 123157785346106) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963875027697804) (lf 123152819290202) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1117020816129196200) (lf 7010609506107596963860) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918828891648401540) (lf 12482723845) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740197) (lf 136354877866086) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369429) (lf 1022431474555158548) (lf 48933972369429) (lf 48933972369429)) (node (lf 811059) (lf 104463939911706) (lf 811059) (lf 811059))) (node (node (lf 117657878806662) (lf 116557158711350) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224218816401005428890) (lf 1035926877858742324) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043093) (lf 15235072038) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641238713) (lf 118759604551736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11476983971) (lf 1035951068523839584) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 1135009369000984634) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 139652943757518) (lf 7674638245168773726220) (lf 139652943757518) (lf 139652943757518)) (lf 3244321))) (node (node (node (lf 598023) (lf 3391851) (lf 598023) (lf 598023)) (node (lf 8707709976289488437388) (lf 138552156323916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606508239) (lf 1144040757645852772) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056429) (lf 84672461881366) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 15033475168) (lf 5436219409) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 1135001672419295276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070630109332) (lf 10067140630) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1728691) (lf 7969849211738563002400) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 963872583764852794) (lf 10805780629) (lf 10805780629)) (node (lf 16980091061) (lf 1144026463994478646) (lf 16980091061) (lf 16980091061)) (node (lf 9150562459341049888920) (lf 1022421581634715708) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2072701) (lf 122058542137406) (lf 2072701) (lf 2072701))) (node (node (lf 810742502202318980) (lf 1144050653250650119) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466154191170060422) (lf 9298113888429124780108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709958062240) (lf 5903633721598635327502) (lf 123709958062240) (lf 123709958062240)) (lf 3473717))) (node (node (node (lf 1384593) (lf 3375481) (lf 1384593) (lf 1384593)) (node (lf 1071961176731336846) (lf 126458065109076) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434569) (lf 1022407284762116108) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194605) (lf 8560117995003019984918) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812127763) (lf 16912449543) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 1135001672419590188) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610110881991) (lf 1022435873004388378) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549845) (lf 7231952429390097743908) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214813711) (lf 113258623959118) (lf 2214813711) (lf 2214813711)) (node (lf 12819308721) (lf 1135030259721961526) (lf 12819308721) (lf 12819308721)) (node (lf 8389402709) (lf 1022435875957178438) (lf 8389402709) (lf 8389402709)) (lf 1148555360443547838)) (node (node (lf 7046766629) (lf 12080037940) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 9298113889528636407886) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 91268994875406) (lf 57731273252903) (lf 57731273252903)) (lf 3244349))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 117659824472116) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 1144027563506221134) (lf 14564335817) (lf 14564335817)) (node (lf 135805324288167) (lf 104463134605326) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7379454317793767374980) (lf 3539321) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1369121227708629008) (lf 14362034262) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 101553310987325458780586000) (lf 1022425976460066828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389500973) (lf 8560145016600784257046) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403111059) (lf 810742499852582956) (lf 10403111059) (lf 10403111059)) (node (lf 94300641405253634983526424) (lf 1144008871808729132) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804250415255) (lf 15234973722) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 8191210142822503530532) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375612439) (lf 116557292978260) (lf 6375612439) (lf 6375612439)) (node (lf 12685025441) (lf 138546787516470) (lf 12685025441) (lf 12685025441)) (node (lf 1826911) (lf 1044959922079203408) (lf 1826911) (lf 1826911)) (lf 3514795))) (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 1532075) (lf 819254) (lf 1532075) (lf 1532075)) (node (lf 5167947789) (lf 1117009263874408532) (lf 5167947789) (lf 5167947789)) (node (lf 66527500754985) (lf 6936714443421567451156) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 136348368306183) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 126458870415456) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 1044959917650018318) (lf 6107603027) (lf 6107603027)) (node (lf 2089199) (lf 91269800181786) (lf 2089199) (lf 2089199))) (node (node (lf 954862087049461892) (lf 98964972798004) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178115550791936065562) (lf 954862084565925940) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769431) (lf 1022418281489170468) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 108863462883376) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 1144031962022789206) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 7896161328929044070458) (lf 1613893) (lf 1613893)) (node (lf 69825364418639) (lf 6051198665889813790732) (lf 69825364418639) (lf 69825364418639)) (lf 3178773))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 138550948364346) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 138546787516506) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007725) (lf 107762072190996) (lf 1007725) (lf 1007725))) (node (node (lf 927820697673220230) (lf 13690830855) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916265447589) (lf 17046683760) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 1022401787874983958) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 127553684439066) (lf 2007251) (lf 2007251))) (node (node (lf 5972893719) (lf 126452763508790) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 9372080995515052818484) (lf 68723570860077) (lf 68723570860077)) (node (lf 136903762043033) (lf 11811971120) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521802424) (lf 107764756545596) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 55528894308389) (lf 126452763508836) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 1144016568390123578) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690018385) (lf 104463000387596) (lf 53332690018385) (lf 53332690018385)) (lf 3260709))) (node (node (node (lf 598057) (lf 3408241) (lf 598057) (lf 598057)) (node (lf 11879637135) (lf 123159127523406) (lf 11879637135) (lf 11879637135)) (node (lf 122609439662223) (lf 1144040757645934694) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958091) (lf 87970996813846) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 1106020) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 9371783753541599313964) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 1022407285701640218) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131093) (lf 108862389141536) (lf 8121131093) (lf 8121131093))) (node (node (lf 14564139161) (lf 1116994971095728186) (lf 14564139161) (lf 14564139161)) (node (lf 4228341815) (lf 1035944469373550646) (lf 4228341815) (lf 4228341815)) (node (lf 6107586587) (lf 16845865020) (lf 6107586587) (lf 6107586587)) (node (lf 139105000063164) (lf 127556503011396) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10847144912192706764806) (lf 113261241024556) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436416071) (lf 1008918473428697164) (lf 5436416071) (lf 5436416071)) (node (lf 843875) (lf 5903651735997144842254) (lf 843875) (lf 843875)) (lf 3211577)))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 126455917625396) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 963886876006727764) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394310) (lf 118756785979406) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2885787659) (lf 3391869) (lf 2885787659) (lf 2885787659)) (node (lf 1450129) (lf 14362214486) (lf 1450129) (lf 1450129)) (node (lf 114912858316945) (lf 15234859020) (lf 114912858316945) (lf 114912858316945)) (node (lf 15906480301) (lf 108861718052886) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 954857687928700972) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 1135006070465806388) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 1022424878290599968) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 118758262374436) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127759) (lf 116554944118791) (lf 1812127759) (lf 1812127759)) (node (lf 104466222612640) (lf 1144052852273938486) (lf 104466222612640) (lf 104466222612640)) (node (lf 6510338139) (lf 1044959922616074328) (lf 6510338139) (lf 6510338139)) (lf 3227913))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 16912449590) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1008923970718351446) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500738601) (lf 6789194534027151147028) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887797121270329483268) (lf 12080685108) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538930286629) (lf 139653010145376) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916739) (lf 1022401787740766228) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510992432) (lf 8191183115727181119514) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5838659603) (lf 1135006071070359604) (lf 5838659603) (lf 5838659603)) (node (lf 103916399583387) (lf 8486511179185817124916) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287332377) (lf 1044959919126413348) (lf 53332287332377) (lf 53332287332377)) (node (lf 13872496543863466033208) (lf 127555160834096) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813465) (lf 9060515930) (lf 15100813465) (lf 15100813465)) (node (lf 97926681115941660810297348) (lf 9150539925943575281722) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025162959) (lf 84671790792716) (lf 123710025162959) (lf 123710025162959)) (lf 3293461))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 117661435084876) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 1144052852273938522) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909355) (lf 127553281785876) (lf 909355) (lf 909355))) (node (node (lf 3288473615) (lf 14228168788) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025301) (lf 810742494550982700) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 1130504671606538262) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 91270202834976) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 138547391594550) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 1008908577555300406) (lf 12685107381) (lf 12685107381)) (node (lf 136903762026697) (lf 1022420481854636088) (lf 136903762026697) (lf 136903762026697)) (node (lf 1024123) (lf 122058407919676) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414891845003001860) (lf 136347495727111) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848774) (lf 8265069198701746569292) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510223393) (lf 122055186694156) (lf 6510223393) (lf 6510223393)) (lf 3440941))) (node (node (node (lf 1384583) (lf 3359091) (lf 1384583) (lf 1384583)) (node (lf 16040468623) (lf 136353267253326) (lf 16040468623) (lf 16040468623)) (node (lf 8781587041621250719886) (lf 1144052852273938544) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056395) (lf 7969741119849947774998) (lf 2056395) (lf 2056395))) (node (node (lf 14027071633) (lf 1089648) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 8265096202707324796972) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1022418280818081818) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 127554087092256) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707979) (lf 112159112331340) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564859) (lf 117653784674358) (lf 1564859) (lf 1564859)) (node (lf 6510305365) (lf 1130525565012131902) (lf 6510305365) (lf 6510305365)) (node (lf 14093884496544902529086) (lf 127556637229126) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 9371954907919625748556) (lf 5973286981) (lf 5973286981)) (node (lf 1859779) (lf 84671925010446) (lf 1859779) (lf 1859779)) (lf 3326265)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 139650057355316) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 116555749474388) (lf 13758980291) (lf 13758980291)) (node (lf 9076870067985174806694) (lf 5903633724897170210836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 15033172058) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 1022405085873045518) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7584211023) (lf 127553416003606) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981044251920580612) (lf 1135001673023848492) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622809) (lf 837768492777685044) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 1022439171941974048) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 101166210285606) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375563279) (lf 1135023662652096519) (lf 6375563279) (lf 6375563279)) (node (lf 1597507) (lf 918836584605384762) (lf 1597507) (lf 1597507)) (node (lf 6510338127) (lf 15235530846) (lf 6510338127) (lf 6510338127)) (lf 3178765))) (node (node (node (lf 106501) (lf 3277145) (lf 106501) (lf 106501)) (node (lf 33538393350157) (lf 116560715481146) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062963875027697860) (lf 9371954913417183887446) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136355080093896) (lf 7231952420594004721684) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 918813498284261508) (lf 1089590) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 16912449636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1022418280415428628) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 7969849208440028119066) (lf 974947) (lf 974947))) (node (node (lf 83573018345606) (lf 102263507337270) (lf 83573018345606) (lf 83573018345606)) (node (lf 9224227824150620029098) (lf 98963563511860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048137830297449857048) (lf 1022425978204897318) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905775456441) (lf 8191210153817619808312) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11208532131) (lf 123154228609120) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 102261293006906) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123160269340878) (lf 7231862344203410636812) (lf 123160269340878) (lf 123160269340878)) (lf 3408159))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 126457528238156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 1035951067114553440) (lf 122609573945543) (lf 122609573945543)) (node (lf 109412288176133264657432618) (lf 7231817313704694988822) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957261) (lf 1089626) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 8264952087519248678956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1022435872735952918) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056371) (lf 101165807632416) (lf 2056371) (lf 2056371))) (node (node (lf 10805780631) (lf 918836587491065914) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021045) (lf 112156226453558) (lf 139100906021045) (lf 139100906021045)) (node (lf 9150593986187843240136) (lf 1022431476971077688) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2072827) (lf 114361960628286) (lf 2072827) (lf 2072827))) (node (node (lf 774711505958748292) (lf 138547391594608) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023109831) (lf 954875277229064268) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025113761) (lf 5903624714399380570126) (lf 123710025113761) (lf 123710025113761)) (lf 3309873))) (node (node (node (lf 1384581) (lf 3506547) (lf 1384581) (lf 1384581)) (node (lf 1071961176731369638) (lf 14227816532) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1712209) (lf 1022399588180606988) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 8191147084731138834454) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 963864885774172204) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 1130507970409906202) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980582645) (lf 6936768495413189017636) (lf 16980582645) (lf 16980582645))) (node (node (lf 12483518602) (lf 963883578881130574) (lf 12483518602) (lf 12483518602)) (node (lf 12819341497) (lf 7516930102) (lf 12819341497) (lf 12819341497)) (node (lf 8389353557) (lf 16845881406) (lf 8389353557) (lf 8389353557)) (node (lf 140204310257855) (lf 127557845188696) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7046766631) (lf 136350985551916) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1035940071998275660) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280612) (lf 87970459942926) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473723)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 14227767350) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 9298167936022699835476) (lf 1679437) (lf 1679437)) (node (lf 57731273498697) (lf 84672327663636) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 16643981402) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322158224) (lf 1022420479036063758) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114718439) (lf 8560009910810986151962) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136316053) (lf 954862085975212084) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064422427) (lf 8265060178308352278580) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798001593970114710) (lf 10738425888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 101166881374256) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375858199) (lf 1008923973201428566) (lf 6375858199) (lf 6375858199)) (node (lf 13624713411) (lf 9371864826031473524794) (lf 13624713411) (lf 13624713411)) (node (lf 6376087639) (lf 6051171644292049518604) (lf 6376087639) (lf 6376087639)) (lf 3293453))) (node (node (node (lf 1155205) (lf 3490139) (lf 1155205) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 12483067962) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062962225558880396) (lf 1135030259721961562) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1117020816129196200) (lf 103364025614356) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1171471) (lf 12483338298) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 138553901154406) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933445) (lf 1022435872601735188) (lf 5704933445) (lf 5704933445)) (node (lf 679987) (lf 107762474844186) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 117656670355510) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 9150620987438333214772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441764505) (lf 1022418282294476848) (lf 119311441764505) (lf 119311441764505)) (node (lf 136905641107641) (lf 122058139484216) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 954875284611965060) (lf 9298167921729048674362) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1843297) (lf 96766418878476) (lf 1843297) (lf 1843297)) (lf 3277089))) (node (node (node (lf 204817) (lf 3441003) (lf 204817) (lf 204817)) (node (lf 11879669927) (lf 139651667968076) (lf 11879669927) (lf 11879669927)) (node (lf 122609573945487) (lf 138546787516516) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941707) (lf 7010483406417541988374) (lf 1941707) (lf 1941707))) (node (node (lf 9731956877) (lf 15033171975) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 1144008871808253996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 15234940950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056518695862450) (lf 8191210140623480274976) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 102263507599418) (lf 12416393365) (lf 12416393365)) (node (lf 16980091053) (lf 954876376337989686) (lf 16980091053) (lf 16980091053)) (node (lf 9150593986187843141784) (lf 1022425979681292348) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14020088513050675347516) (lf 127556100358206) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 8265105227498765598796) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1013431976446263456) (lf 7010438366023221690382) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522869))) (node (node (node (lf 1646737) (lf 3408249) (lf 1646737) (lf 1646737)) (node (lf 1071961176328683662) (lf 14227996756) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192783) (lf 1022408384273760268) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501029) (lf 101165136543766) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 16912539772) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 9298167914032467279916) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653084887) (lf 1130522264061280282) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549813) (lf 101166076067876) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228128795) (lf 1117005965339246599) (lf 4228128795) (lf 4228128795)) (node (lf 12819308705) (lf 1144037459110920246) (lf 12819308705) (lf 12819308705)) (node (lf 8389402701) (lf 1022439174492110918) (lf 8389402701) (lf 8389402701)) (lf 1148555359906676926)) (node (node (lf 3825606697) (lf 102266661453876) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 9371909873022863589454) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 96766553096206) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277117))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 12416524455) (lf 12080332852) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 9371954909019137376334) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 107761669537806) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 1369155862660448272) (lf 123159664394326) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 101553901350691461164236816) (lf 1022431474018287628) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315497005) (lf 104463671476246) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 94566925910060) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 9372080991117006307372) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122609976631447) (lf 16845586458) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 104464611000356) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128783) (lf 1008922873689800788) (lf 4228128783) (lf 4228128783)) (node (lf 12416589985) (lf 139646433361974) (lf 12416589985) (lf 12416589985)) (node (lf 53332690034775) (lf 15235416144) (lf 53332690034775) (lf 53332690034775)) (lf 3383707))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 1400971) (lf 15435874358) (lf 1400971) (lf 1400971)) (node (lf 114912724082885) (lf 1135023662652325972) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642341) (lf 7010501419716539875348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887652990688889487364) (lf 11543814188) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 837768498751226002) (lf 15033303136) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107619411) (lf 15234875406) (lf 6107619411) (lf 6107619411)) (node (lf 1958095) (lf 7010555466210603302938) (lf 1958095) (lf 1958095))) (node (node (lf 954862087250813060) (lf 98962757812231) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178124557991190806554) (lf 1008905279020679220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882121) (lf 1022420480512458788) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 114361021104176) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6509830169) (lf 123154228576346) (lf 6509830169) (lf 6509830169)) (node (lf 55531042054213) (lf 954865381624414266) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376054863) (lf 8191020978444014092300) (lf 6376054863) (lf 6376054863)) (lf 3195157))) (node (node (node (lf 122887) (lf 3375461) (lf 122887) (lf 122887)) (node (lf 97318390243469) (lf 139650460008506) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 139646433362010) (lf 52232238784527) (lf 52232238784527)) (node (lf 892971) (lf 114359142055956) (lf 892971) (lf 892971))) (node (node (lf 1187857) (lf 13691314252) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 138555109113976) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704818709) (lf 1022405086409916438) (lf 5704818709) (lf 5704818709)) (node (lf 2007219) (lf 8560027928508030550048) (lf 2007219) (lf 2007219))) (node (node (lf 2214797333) (lf 8926396470) (lf 2214797333) (lf 2214797333)) (node (lf 68723570810925) (lf 918836583665713206) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622493385) (lf 15235153968) (lf 123709622493385) (lf 123709622493385)) (node (lf 9187586568371679461560) (lf 108864268189756) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 55528894341157) (lf 126452897726564) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 9298276008120105762874) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018337) (lf 8560172032700990390284) (lf 53332690018337) (lf 53332690018337)) (lf 3309861))) (node (node (node (lf 79791760605869320014184452) (lf 3441009) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16040468647) (lf 13825245262) (lf 16040468647) (lf 16040468647)) (node (lf 131406606491791) (lf 9298276032309361573990) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958059) (lf 8191093041535610290198) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 15435874311) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 7896125292435443646508) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587159) (lf 1022408385213284378) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131061) (lf 114359947362336) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 1144016568860000314) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1117009263874179126) (lf 69823216705591) (lf 69823216705591)) (node (lf 6107521051) (lf 1022431477373730878) (lf 6107521051) (lf 6107521051)) (node (lf 1139548161054703804) (lf 114362497499206) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15503532199) (lf 116559775957036) (lf 15503532199) (lf 15503532199)) (node (lf 5973286983) (lf 8486511192379956658252) (lf 5973286983) (lf 5973286983)) (node (lf 811075) (lf 7010456380421731205134) (lf 811075) (lf 811075)) (lf 3227961)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 12080513076) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 9298122900026426048596) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394278) (lf 122055320911886) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5033271307) (lf 3416479) (lf 5033271307) (lf 5033271307)) (node (lf 11879686313) (lf 136353804124246) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573321) (lf 1022398488803180558) (lf 123709085573321) (lf 123709085573321)) (node (lf 138554371571884) (lf 114359276273686) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7748434236364146507923) (lf 94566926204972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614280873) (lf 1144013269854765108) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804653068439) (lf 1022425977802244128) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 122056797306916) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228079639) (lf 116557158940756) (lf 4228079639) (lf 4228079639)) (node (lf 104466222547104) (lf 7600977394952135344186) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825498701911) (lf 14496325720) (lf 69825498701911) (lf 69825498701911)) (lf 3260681))) (node (node (node (lf 1597603) (lf 3178841) (lf 1597603) (lf 1597603)) (node (lf 33538124898317) (lf 17046683702) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724033677) (lf 1117010363385856086) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642281) (lf 6936768486617095995412) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835723) (lf 12080021511) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286613) (lf 15435874404) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916691) (lf 1022405086275698708) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510795824) (lf 101165404979226) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5838921751) (lf 1144013269854748677) (lf 5838921751) (lf 5838921751)) (node (lf 105015911276715) (lf 9298167918430513791028) (lf 105015911276715) (lf 105015911276715)) (node (lf 103971162662587912732344344) (lf 15235055652) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 113643491687329514818043960) (lf 7010609525898806263864) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15100813457) (lf 8926396506) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115943860034904068) (lf 9298113878533520130106) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202833862871) (lf 6493974566855176880140) (lf 140202833862871) (lf 140202833862871)) (lf 3326229))) (node (node (node (lf 1171591) (lf 3359079) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 13690945612) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 1035951066443448416) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811083) (lf 5903651740395191353366) (lf 811083) (lf 811083))) (node (node (lf 5435957263) (lf 14227767303) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 7527082324569524437036) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 1022420479572934678) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023603) (lf 7674638256163890004000) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 139646432886789) (lf 5972959257) (lf 5972959257)) (node (lf 12685107373) (lf 1135009369000722486) (lf 12685107373) (lf 12685107373)) (node (lf 136903762026649) (lf 1130507972423172152) (lf 136903762026649) (lf 136903762026649)) (node (lf 1040507) (lf 127555966140476) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499043) (lf 138547391594596) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486189767) (lf 927853680135880780) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332287299617) (lf 127552744914956) (lf 53332287299617) (lf 53332287299617)) (lf 3457325))) (node (node (node (lf 1646727) (lf 3391859) (lf 1646727) (lf 1646727)) (node (lf 12819193999) (lf 138552290541646) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297806) (lf 124808529403984) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1663147) (lf 91269531746326) (lf 1663147) (lf 1663147))) (node (node (lf 14027202705) (lf 917511) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 954857685714108460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 1130504671874973722) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 7231871364596804927524) (lf 7852564565) (lf 7852564565))) (node (node (lf 102264984453258) (lf 112159112429644) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325179) (lf 1135024762163740726) (lf 17114325179) (lf 17114325179)) (node (lf 6510305357) (lf 1044959920871243838) (lf 6510305357) (lf 6510305357)) (node (lf 14093884496544902398014) (lf 122059750096976) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2751782949) (lf 11543543852) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 1035940071327170636) (lf 7047028805) (lf 7047028805)) (node (lf 1859747) (lf 7010483402019495477262) (lf 1859747) (lf 1859747)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 12482723894) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1117009263874228308) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 82473304375316) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 819290) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 1022407284896333838) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523735143) (lf 7010483408616565243930) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980840614172431630340) (lf 98964972421172) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1116994424494424216) (lf 8264979113515059462196) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076798002144061571222) (lf 1044959918857977888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 103365233573926) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858203) (lf 1135023663390621780) (lf 6375858203) (lf 6375858203)) (node (lf 4765294659) (lf 8265060181606887161914) (lf 4765294659) (lf 4765294659)) (node (lf 8523620447) (lf 16846143582) (lf 8523620447) (lf 8523620447)) (lf 3195149))) (node (node (node (lf 172037) (lf 3342681) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 117660227125306) (lf 33538124849165) (lf 33538124849165)) (node (lf 936861435992506508) (lf 9298276023513268551766) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136355080093864) (lf 8560117993903508357140) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 7527046280383705464964) (lf 442375) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 17046683748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385299) (lf 1022420479438716948) (lf 5973385299) (lf 5973385299)) (node (lf 974931) (lf 8191210137324945391642) (lf 974931) (lf 974931))) (node (node (lf 963853893275631750) (lf 112159112134710) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 1116991671688265780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509781) (lf 1022431475763118118) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905775325369) (lf 104465953177656) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11476967587) (lf 123152013983751) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 102262098313274) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139653010940118) (lf 8191093036038052151308) (lf 139653010940118) (lf 139653010940118)) (lf 3490079))) (node (node (node (lf 204807) (lf 3506535) (lf 204807) (lf 204807)) (node (lf 8707709976289488486540) (lf 13691125836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967751) (lf 9372081019704308629600) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958125) (lf 8191048005539336503318) (lf 1958125) (lf 1958125))) (node (node (lf 3288604689) (lf 1106010) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759956) (lf 9371756731943835041836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070630109380) (lf 1022439171270885398) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1859795) (lf 103364830920736) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 927843786745823290) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021037) (lf 1008918473160097846) (lf 139100906021037) (lf 139100906021037)) (node (lf 8265118743802991411352) (lf 12348842040) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2089211) (lf 8560262132181328658494) (lf 2089211) (lf 2089211))) (node (node (lf 810740302977712260) (lf 1135043454465704056) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7896134315035445444742) (lf 8265096220299510841420) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709622460577) (lf 81373390077966) (lf 123709622460577) (lf 123709622460577)) (lf 3375413))) (node (node (node (lf 1646725) (lf 3539315) (lf 1646725) (lf 1646725)) (node (lf 1071953479747289230) (lf 123159530176596) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412365) (lf 1022401787203895308) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389533805) (lf 96767089967126) (lf 8389533805) (lf 8389533805))) (node (node (lf 3422724115) (lf 16912449541) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 1008900880974168108) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110882003) (lf 1022425977399590938) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114389) (lf 96768029491236) (lf 16712114389) (lf 16712114389))) (node (node (lf 102264984453258) (lf 113258623877198) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819341489) (lf 136347495645238) (lf 12819341489) (lf 12819341489)) (node (lf 8389353549) (lf 15235317828) (lf 8389353549) (lf 8389353549)) (node (lf 1148555360443678942) (lf 127558247841886) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3288670245) (lf 138550008840236) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 9371981929517390020684) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076771388835266596) (lf 6936714440123032567822) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 14362001462) (lf 12550774955) (lf 12550774955)) (node (lf 5436448837) (lf 116555749556308) (lf 5436448837) (lf 5436448837)) (node (lf 57731273498665) (lf 8560009907512451268628) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 16912449626) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229187940496) (lf 1022425976594284558) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040911055) (lf 87971265249306) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 954862082686615559) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665770) (lf 8486430114392524308532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 16845635616) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 103365904662576) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375858191) (lf 117656670470230) (lf 6375858191) (lf 6375858191)) (node (lf 14161584323) (lf 7822347331036307374138) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451407) (lf 6936615359831718608908) (lf 69825364451407) (lf 69825364451407)) (lf 3326221))) (node (node (node (lf 1220741) (lf 3539291) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 126456320278586) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027648652) (lf 1144037459110920282) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136355079848104) (lf 7231979442191768993812) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 9961593089371192508422) (lf 12482723847) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996995749) (lf 139653412798566) (lf 103915996995749) (lf 103915996995749)) (node (lf 46734814781461) (lf 1022439171136667668) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395718072385586) (lf 114359544709146) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 8926216246) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 9371981916323250487348) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 1022420481317765168) (lf 123709622509769) (lf 123709622509769)) (node (lf 136904835801273) (lf 127555697705016) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8338730055520019054755) (lf 123154228707424) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 9371954898024021098554) (lf 1630279) (lf 1630279)) (node (lf 6510338137) (lf 8191183108030599725068) (lf 6510338137) (lf 6510338137)) (lf 3178789))) (node (node (node (lf 335889) (lf 3457387) (lf 335889) (lf 335889)) (node (lf 12819243179) (lf 116562057658446) (lf 12819243179) (lf 12819243179)) (node (lf 131405666967695) (lf 139646433362020) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941675) (lf 7231844335302459260950) (lf 1941675) (lf 1941675))) (node (node (lf 10805715087) (lf 15033491552) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930803) (lf 7527109346167288709164) (lf 34638441930803) (lf 34638441930803)) (node (lf 1098995421161226388) (lf 16845553686) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 8560145022098342395936) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 102263507681338) (lf 14563877013) (lf 14563877013)) (node (lf 139100905971885) (lf 113255738097718) (lf 139100905971885) (lf 139100905971885)) (node (lf 9150593986187708924056) (lf 1022431477239513148) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139105000128748) (lf 114362363281476) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 56628540153895) (lf 11543167020) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 1008918473160212556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709555343520) (lf 7231799294908138962958) (lf 123709555343520) (lf 123709555343520)) (lf 3408183))) (node (node (node (lf 1384601) (lf 3424633) (lf 1384601) (lf 1384601)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 1022413881831981068) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315693645) (lf 103364159832086) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 17046683653) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 9371954890327439704108) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610110881943) (lf 1022439171539320858) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443416757) (lf 7010609514903689986084) (lf 16443416757) (lf 16443416757))) (node (node (lf 6375612443) (lf 1144027563976278094) (lf 6375612443) (lf 6375612443)) (node (lf 12819243169) (lf 139646433263670) (lf 12819243169) (lf 12819243169)) (node (lf 8389304397) (lf 1044959921408114758) (lf 8389304397) (lf 8389304397)) (lf 9408965512754617893054)) (node (node (lf 7046832169) (lf 112162266251316) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 1008919572671840334) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 101164599672846) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p29866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d41188db8a15f0dbc0b950ad882610ea855ce1102f63b12854c5251d21429e25884b30061429676b8f490b9e3d2a051c66b0cd2028c80250a38d2e17fa229c0e308a60272850c45107420f6284fc6c30d961d0204ec09d01894276027805304ed426e3a88753177508e634081c7047130f62cb85a31879426637b854f0e89425e38e85170d8a1d12838c71d0dee14ec3a2474b8dee41c23a4c7490d821d2a849c5df20d715448354e99a126296a72fc54508350086036802103ad37c66f88e5f031a3a6284ac01d003e05c2849ca810ae62a7a848c6f70a9a1d02847c30d05a5423631b88468edb1d343b65081807e010c840508b8d8a13e43a247d78bc6211c3eb85f5056a185c17a8742a1131ba433e875d8e9a1d72843c719107942163ed87cf90d61f3a841cf031c7a0ac479950818a9213627f6c3c51af91db63ae8fed0ed9206e435881aa0ff166c3b5507d854e1b7283dc2b5109b213443587da8f9b212c44087cc90e322042508870983b0fc460e4fa39f461afa83cc1c71a4d41de0f78d38983b3074033507580ce307405648538e3a15043a0481990a6220440c507390d62132838c54909b941be34b85fc8f1b21e43c68066a0db212c44088908f63221c3d8506b8aa6021282cc16120b121be447886f0d7d41a641887a791121e9a571c34315c52b9656b834315c9419e1f68534983b41743c54833906621e4608c7bb03552f8e2b88be297d730442bf8bde97c715dc2ba8bd697b72f8c5ed8beb0ae630725edc56d0ade2f6a5f1cc3d17c615e460c4fe582b204d23cbcfe50f2d1f8644087e0a0cb2204438c8710d7d418e43c88328f43221c3d050618e1a1a5c28c85170b0a0efc3b990070bf9417e40f905d91121e5a82dc16320b303ac04249978ada265a82bc0ed010926b64d689ab010941562ba8a96a0a714d43c7c0670f1e20d24e9c83310f220823e1c8790f8527464e889d3010941461c08742a09f038c042417582ca02120b9c175004a05ca826c323209215aa270c1f70391136626c86c509c1412e1d1839b09ad20f63ab86a5107941263fc8801107d411e3ab871f0d3a1de2813c75306ce404a7fcd0270ef120ae440882a90b319543558ff910b1216e34a84790caa216c225481d908a2072822cf630be23c3a821c0ef0109410640087f8a07f0a2413a4fef851209e242ac86b10a922563a983671fdd1fbe3a9829906ca0c7a3b6c8950fde1d3c3b686b9063d40f67ce888a8ec31d643b0503b8e1a1a5c3b5503981c2031281bc3c50bf940d604c81708ec31d8419a5033882610d2818c40301093e5e29b84d68ec71d643b187650d8e3e5a817c78f00cd40b63dd87e790f21f9a42dc85b111e205a3f5c8430fd540ae25384f2a03b14dc80e50298c0e18ea813c6cf06694096349876a90bf217c32a5023825e3a4a810c7210eed22361e28f6a8f071e0c446501f8eb208941b68338a03b12ac28b501b8d8e1b6c26d50198a3e136a3b8c74f0ee1405e03e8081036140560978e82a0271c443b75011820a05c22acc105027515562aa80810ab1146e25684af006114563ac872106de1dea20dc51b0d9a145220cc41b083200c2807c74f0e1a1a5c3b646018bca1802806c5eb0d3e0f543918614907b0dcc3bc47878f0e216432a47858f0a20f220bc88f1071105620b84150061126e24d8838a01700b40b8500986ae1a2c12950079fe2226a802c5ed0bde00c2801c70f0b4a1daa800c89d0ed53ffe34487649ffb223444788649ff718dc4314ff9912e218a7fbc6931feb1d3c3b64ff39fda22527f8c88110a53dee7bd86549fdf0a6418f44f1894613c23b5c74f0ed53fb644b888a9fd71a840f54fe98d423eca183c30700ce1fa43c7c8610f1d3f9e1cd83d885bb010410181b503ad0b4e16986c705b902ce01e824b01653f9644487b88207040c08086dc9fc70a7419a4fe1807e1bdc37c81269fbf0fe422b84989fbb1b3c36d851289ef13dc27e86dc9fb700fc0ae80849fb3181c1fe8fc69faf06d40ea4fd580aa0e8420983d69fa70fdc1fc84349fa31d6410f86708003003400084c707553f1e0298fc69f9f014c10380849f9b03fc08f4fcb801600040fc81c89f9303fc0ae811e9f8f07ac01783da9f8b0fe422a849c9f8701541fe80849f833bb43548ee69f7f0dec7684fbd849e3eda7ddc0ff0592047a7dccfb7016a1a341294fb7807a02ca7dac37d070e3c823e0c8890f813ec60298fb09f67080c02981b503d53ec60f5801901092036443880c9f5f1d5c38c8faa9f5b12440424fab8d4a0dc43bc4fa986260c540424fa78e9e1c441b587729f4b101c04246438c86191c35f831f1f4721c444087f29f4303f40924f9f80f2155a7cec8970fdd3e6e3a782990e220c9c7c2876c89371e0c44c4495892a01f424d47618d8e1d827ccc759043e0d3c19c4f7f8bc61bc43408f7e9f2f197c19a4f958eaa1a2c37d835d0ec13e4e14e82da9f230c3416b4f8f88021d027c6c169064d3e2e37a8f898eaa1d8a7c3c12f03413e063768685068e1d727bec74f1f0d1fc63a78f810f0e222c7be87f10f0622647c3c76f0ee21ac4320875c9efb0c843598f7c9f0b22647c1c88f0fe13e063a787ef112a0c8435c876e8ecf1d543b34f7f838e17da7bec3230c8e1d727bdc88f10b53de61cd83f70dee0ee231bc897112918d631a80830c6d) (ReplayFast.packedGroup 6 0x86c33851738e3245c62a48740a2df0ea42fb516d8fa61f9c18450598a761bdc255871d20e2145c36e831520b1459e2a09166a23f122c209869f223d45ae38c877aa2d31c6c8b1515b86da456a8b3c71d22c5459638c916289e704bc29184f2a2a70a648a951638df20c343a25161825e0f1427a515f82a604d28aec29d066d43be03b90eea2b7089488e515990861cb23fdc7fb0f52044a612c6e10dd630928abc39b09b9455641684f2a2a70a5458c5151825e40aa7c8c6f91f21453e0978717205545361b2914b85320c828a4c1590271451e1b281691d75451620985b4a28701ec03f81b090ef195c32f8876a2831b0436387790cce0cd289fc6a5044a21da89ec4ab09b544ee1d884d6a27301e424f5137853a0b5a89ac32b02e544ce0aa8134a2631e9c3c4512f80f2157a896c21f066944ae14e86dca253087c88e512784524496115851aa24702547db5121839e094a88fc3d508d144761a68fe2a2371c7c34e8776a2330db486e51178de6419288ac6170e813ce679c84ed1cf9444e7f9875ca2231a84306510f87360f5a41cc75d207a0c82416c82d1071443634e871f07f61024306510b8d3a1c7c30a860d2213082431f51078956135a882c1791d0d440e1b89046a203040c15e811ea1ff0efc23450fd8756202c03350fb90f243e63948827904e21ea877c71d0a86020c040807d0dee12ac8488fc3080643ba87bc74f06d20a5c3b9886f113143d617a82d4a1e71bd483784090e8943c637b854d0e8943be26e851921db03f409a50eb8f0621f2874c10521cf055c09a50e5835e3ea2871c2150c71215e371861b0e55207610a863c889f1044253885110ae105c40e882d0ad6113c0c684f4a1c309e413d822303d5437e0ae811ea1bb089419a47f986d21fe435e50db852e0c8286cc1c70fad1f56081811e850f1e2c3ea8286a1af186c7ddc67f1f75225e44b8f76a1ab04c43d88780a1a701fc2a290d18c721d22867c09901894336245841308d1432e38c8776a19315243a450c7851a0a2c04250c58d4a4082446c3dd1119430e1b8877d8d4a1df2860c1691d8142fe3908faaa17b1a243b350bb8d46408285cc6890ebd42de07681b0a16b13ec2ae50b386a23e22851c6a30b621dda845cdf50306378a83ac1fd060d41be37a8742a0c3084c31c428f85220a3c0425059820e04d2826c02d026940de0828134a0271b9429587289ff3106c28984b302693efe37a875e9f770ea42f94fb9842618f27cdc7191f1b1a8c3bb446b8cca11aa44bcf3d0e4e3dca447c39b07b5222629187288faf1bc43eb48878e9e4182440c03520e921fe3a9904c90b7103442d4645807a3ee2321c6450c8521e6389903690ef1d5c7fc48758ea63e32439c3671f3521b62f290a290d71b3484548698bca41ba430c21120b1138601c84e090bf1d3c8094127807a049a427c15d1f7521261be8fbe86471d4c19145f38bc617ca089c037022517f62f285fc839700e40e541cd807207320e4c03903910eae01d83aa875b00ec1d640ab806a02aa053c035014d02a601a80a8815b00d40564131809204c208bc037022d02fe02380be83c7012c0f141e18096078208cc03702310ebe01d83ae83cb012c0f24115806e04521e4c04d07910f2e02683ca878f01341e343cd809a0f323b7c74f0edd17fe2f285fe908b223c4244791912e1e42413c897109d208e44b88268f67225c3d9401390c2004a404c86110111f1643087c48f3721843cd481190c2208a403c879100d1ea643c87a8900321e440847dd90021f72416c84510591ede42287b690bb21ac42f484b90d621a2421c88110fd1f6644087d89083220442547ff8ffe2102405c7ff101520de3ff8836904b1ffc41248158ffe20523eac8430fa91f2e42187ca8f8f210c3e34805911220123e4c8870f911afe43b86be907321d435f479390e61afa3c8c86d0d7d195642e865480cf1e4c033478b8f22019a3c4c78b00cd1e063c4806680271e0400947f98ff2200445087728d7b168c1b4816906421af43a783230ca61ae432687731132223c41c856a863f1d4c18f43278ea60c9a190c75306410c963a983248ee71d3c3b9456b8ea215aa2fac5e30be917de2f185f6a1430154850409d809e02727f2c0511fc940e60279038a0431d5c8104feb80a63faa059c0e701653f9e02a8fe6a013087c804455980a215627ffc7551ffd400e34d90029fc71d647f14fd784063f5a7e4c03f1f913f661048fd89f9b00fc7e64fab8eae3eaa0f5c05303d50f6e02a83da87bf01541ef43d980aa0f621ebc05507ad0f7602a83dc8ef71d5c3bd47798eae1de23bec7570ef91dde3ab87768eff1d5c3bf41d58082075219ec759067902e601e80b8816b00f405a41bf8bde06fa092c03f0249048601f8120823f00fc08f46158bd618527d0c03f1f4104de02881368277014409d413980a204e2062c04f018902de01e80b6817700f405d4123807e048a09ac051026942c601f81268c2717ac30946118bd61842307c5eb0c1d18362f5860c83a701040e941db8082076a0ebc04103ad076602081d8876f010c1db43b580860ed21ddc04307750ee602183b8877b010c1de43358eb20cd219bc759066d0ce63ac833886771d6419d4f818e9a3e023b2c7550ec91d7e3aa875e88a7013c229509b8e9a426a010c04100413de60218f789b73)) (q (ReplayFast.packedGroup 6 0x2636003805700b614bc1d68609901220d2165c2cb010204e2165d2d11c1a0134704804b1bf63f6470882cb026e054c0ab8dd71bfe1d2439384c313250b2e4d0804d1c1200b401580fd07b6375c30492bd0772381c2628993131a1c9c2f88dff059637e295ec04b1bf648ec6ff8727132613141dc8e068c130134704804b1bf6182436086f91ef24af47038df9098a17c44c652d1809a38240258dfb1fb238444d0815907f604dc2ad80fd0df23de439e8dd71c0e37fc16e8df9124f0ac42f889269343012c6fd804d1c1232a465389a102b2140c1fd92cf826e00b492a860b07b54b1e92a8134914b012c6fd804d1c1232a465388a503d600ac0de89db8a1204da452ce0d009637ec0268e0900a232a465386070c164b1c70892550e4e04dc45283d10109142628485110db926860258dfb009a38246548ca71342142428886dd24aa06f44be81eb00fe04d24bec04d1c1214347078ca71952144492a8e0d009637ec1ea8607258e446c708897d0e4e439c6ff497d93b616ac4be49a1809637ec0268e091342182c6538ca9259b495409d49a19c1a012c6fd804d1c12223c70392cd1f663f646fc8e110be226344d0852313993f1e040807f1f8d4b367ec92cd02ae1d22966c1371fb200ac3a492cb840e07aa964c0fd02a604da963c6070c161d02962c04d1c1216f42e785c71c16383c1fc91e90a1a00b409b80791f894b0e0a981571bae0ac46ff52c1836a074a95fc6fb2171184e10282130c254af60eb82dd041e183a95dc2a304520cd295cc68d04b1499e3719266a5431c64950443981ce03bc21c5159a2b2226a95bc7111fe90d5e37a8356a56b17ac39191978956465a959d1130ed521e62f28878a5631c843bd52af86de411a87dc6950bca188487d52ad82ae04e2955c89310961aaa8b5c36f22d54aa61ea87230a254a9e2d1903aa0ff1c3c83f4c118f1a3042952c6270e514a8e15685f4a1671bd485952a186de1de294fc1691cb54a761d285f2a537226c4218728a53341044508ff4a52f498c2fa47d181a60a14053905d0fa14a569318728a5273fd4326831ea5231f644219065056e12ec396528f8e56210c433528d838e1e4c83985f4a51716bc88d528990ba1e4a943c5b122353e6e2d88f9a9f1f0ef42018f8ea50b083c0ed528389ae136436684af21be1d12940c6cd095a1d0493fc403076d49f61e290030b4a227440d844aa4f71a4c33c84810d5549e610c831ea4ef1a248be52758c2e09fc35651c98d261c1431391c8a4e71bec7c451c9a3923fd2892c6db2492449419d5271891640ca87ac89d113641cc42185f50e56070487a526f8d9e0b5292ed25d113949b614e8f9305aa05740904865908a21928e9d1d3113549ae31385f524c61caa934c4ab0ab9499e31385f2a4cb42342f95263908a21f28c7d073231d498612d8257039e0884018525f8c3217ca92ec84b0d59496e37683430eb949667fd876aa3933fec35551b18e721ccc36e41338056009409991c89fab0f6c1eb8fd52361495e0ab873d0e6e04dc92ac109020e1b72929c09101ba3edc05a91dd24a3104c3539216a49f1a8413a524da2b605ba925c0f3022d10fe21f865d086d492615182290675491e0898301248b1fac3d6524387c60e5c08a9215075549060ad8120a47f17ec0f1523d81b22084242844123b948ee0ab8207062d07863e481e0a47310b41db523781a200d402480f3246b1e24919c7a7022948c632f866f087548be0b080df206148b682e80ab045a076a238c3fd0c0e18e2235c46b08e148ae34e877ea453173c7b952278756202c3cf522580fe1572911c0ef093d488603c855ca43f03a424e521d801e078290dc6c10d9a136a90cc6570cca10ea90bc68d22e9485640587aea427058c2ae52118d523dda907c08300f61272906c73f0c79482e0828fe4a4130fa43c65207825e46d474852058cba19bc12951838d16460a901c429086219c2900c1f9007201240a1902ea3ff0854204873f0c7d47f626484cf0db947ee08586dca3f303cc08a51f78586047a3cec4d10241018e031806100ca07243e387ad0f3a47d60898009014d47ce2818136a3e3138c2ab51ef81fe04828f6d1a3022947ae07a8114a3d3115428683d6a3cf024c05a51e5813e05c28f1c39b077147863908778a3bf022405f51dd8122037406246b58d6a1aec8edcff523b33e1418f51d78416075a8eac57714a140c60219030a3a7210c39551d18f2221ea8e7d06d0be5473635c831ea397130c08a51c9a14e145a8e3c70d201e401c43451c58d9e1b6c28b488f87ee223a8e1c843113547060d981c8a37f091c0ea51bd82be42c28ddc21f067146e6152833aa36f039405d51b582aa04e28d9c37d1e6546c634f8670a35f024c0b851ad831a37ba8d5c33d054a04ea8d4c5e51059469e1b98225107a1b3c19e44f3894613ca8d2c67f22dd468e3cd87aaa343089419e519da05e46728cfc7050edd44fe1b9913ea33b20d429843578d160d5c3b3519b820a04da8ccc29505e1465e37f86dca32b01e409051938d1646461ae8766a31f07042fa518d8d3e1c8c1ea860ca317102431f5189838e1bc42fa518786d6217a8c2c653064d44b61a7912ca3071bf43b3487786de0d448a088770ecd46063839064a2ff03ac0d8517d8dfa0d6c3b3517b8686283a8bcc21b04ad45de10d8278a2eb) (ReplayFast.packedGroup 6 0x48d43cc84b5015210741da425b88124d32128c2510cbe096a9a6c16325f94d2e2fc81eaa6931824297534783d63fac30653458c0e07aa9a1c0e501694d060728fb6a67f0e6c1fb83b4a67b1a9482392cb04e94cee06a842101514ce621180a8a66f022c054477f8e4216cc3bf53219042207c400905d26424cd61f283c6a667085404253318cba11ca997c04308020212996c1651f9d4cae3dc81aaa653107c1d553278122037405a5325841e3f0a991d05d100a10941d59321801a02a298fc0930c894c760269208a637005c00f8084a633040c090531787ca110c24251f5a0ba47d2922d24502314c5621280a8a6270e741db5311823e3f84081530f809a0e5c87e42bb8576075a091c123057a0b3436e530d8d3e183a985c2c721bd025e0a391ea812b025404b8670a60313fc9805309806e06ac3dc87bb0f4e1e340028114a60f100c1dc52c184064b0291ac03724694c1601b814b07e248d2981ca3d14160d0c55a43c9872e17ec1e4479d81fe1e72980c15923354bfe06e8fb6a5fb00f40728084a3070f8c1cb83c707562014407477f8d461dfa85dc41317d71a9c2344be38dc21d725edc5b321750d7e1af9182873f0e7c1dd4bd597c62f6c5f5857b0afa2f525f1cbe317b53a6674c92fb25fa15fc52752fd94ea4bee2ba857714950986130826d0ce14be607a92f7898e490a97ac0f50562044a814c07f010240a2979c4030c7d4bc60ac84ff026d1e2e3c587eb06014bbe07a814b09864bb608a90690a5d141e2838109026d4bae23283d69f3f01f47cf52e983de06cc0e652e788ca433a972c4ab0a761bdc26e52e387ee11948874fa581de3e92970c03b07da40ba8c8c68b0d864642422c84510a14b7e06880ac8607053418152dd8132401248fc91f15454b6e9628d251a9a0acc65a52d981963282961ccaf0296344a58fc5fb163d41de157814902252cde2f58b33166e188459a4d2da58641dc69652d78566470265ec14f028e32f296ac041007a0962967c66b0db217bc361825704a6144496752d3a05e1c9c3f48308a5a3022c05351d78bde475a967c2d703ad2d060a980fd02412cf65a08b3ca58b4b1465b82ad19614b1615782b11a4d4b0e0fd81f51a41321e06880d9190d38367068aa8a57b1e343c4879923eb1e9c8fa4d4385923f1a69cc6c30ecd34c66988d4303e234e2698c1ff03ea34c24dbc3fb136d495e42e87f5064948ee4c98d98a39319d48e449938bd6264a4edc0ff0249264e4c989db155f18843138aae968318645a051f3966a186c59d4fd99f9a01ac288405b82a6016a7e3c5ef0c1538362f58e07189e189c62a4e078c3618846284dd7804a02d26c5cced19ca0ac46564d0d809a012466849db8bd62ae430d8ab0939b17bc4e0c20f03ad26f668684c51a2526e622e91dc936f17ac2f684fb07b522b645688b1010926866c88d870b9e346a4cac3ff076d144601f8510932717ac4c6cab31582186455d497d82ba42c2495c5eb14fa29ec30c8a78924f0ffc074842f093d247e5528619154d22962f589bd137218644e048a383d609d23c7c2dd04e9182e10681d68bbb35f46c584ed19ad144607f809320091356040807f0c710f46077849c85a31a4c3828ff480af012402b8de285971e3c29740579952329c026804b1c1237ec16886070c160b2c02b87410e86140c92b405780ae012c6fd923b1bfe329c654804d1c120b4430582cb24aa181c70882dd1bf20f44706872712564b0c158811f1bad0f460258dfb194e32a40268e0905a2182c165925507a10b2e0268e09009637ec16886071c22182c02b82cb1952329c36386f724760b746ff8df909aa38348fe84d31c0e249c6eb42d1809637ec0268e091952329c16881eb005606f428885091f8e04da288c04d1c12012c6fd82d103d600ac1e88e0d1f6637e402b82cb0dee48ec6ff84d51c220ff431d44d58dee17743938e07125613541588dd687a305648f942d1809637ec7d98df9009a3824041807f05a2383428183db005a04da168c04b1bf6081c6ff82091c2201fc02b851f0e4e1d2449582b11bae016e07e811e80af01347048ca719520b2c02b86ff0a22495409a804b1bf6329c654804d1c120b2c37f80570a1206f4281807f12fa07aa02bc04b1bf60134704805705a2055c0ac8fc71bfe383430387271c21015e16582a9096a001402b82d1023a016c6eb88310f4e045a168c2d105961bfc0258dfb009a38246548ca7259d016e16584b500ae016c0aa81591bea3834962853485a30b440268e0907f60fdc04082cb0dfe137425584af026d0b4604082cb0dfe01347048ca9194e03f41688dff057a276a168c2cb009a38241fd8083010201f437f88a48597013470483d10596478c70342cb85a2375c1e8804d1c120b2c2818e0d0a1a383c27189a1009637ec26288a31326247c4ca898d05ba37e42f882b11c2237fc39d923a932b01442e385c51bea382c0aa80ed010a3f3c1018dff056237e24c9c4c509c6001c002805700b60aa437e8117132a1eac3d78809106e0eac2be852e85a30f440268e090596140c70689a1009637ec7d082d1059a1be46fc8dff23c6381c2ee8e11041240a22eec7270be227321e8c04d1c120b2c2818e0d0a1a383c271804b1bf6020c1e883fd07f20fdc7d981eb1c22382c7038df9005617142f8898d098a375c92085dd136d))) (q (q (ReplayFast.packedGroup 6 0x1852a0dc6912835511638582952521510e2ba8a9aa0bf417c24245ff8d22188438385fea88341cca1e543fa19e09e2a18c0f5022550be31087070e55501634a86aca4c71794a18507d805a00bc83e48898dca2222442c6e528091f6e372942e8e631b943ed82b70986131c93187308fb71b943ed87dd20e6221493384c10e6150f61d49266a8770ee421f5439804a0482444c709111150de040926b80fe18fa35cc67b038e189c93585f50d7241eaa1ac6950c4e19d41d484792867499c432c8650d5550c638990648cab210432a542f8bca1c1c9f9542d8d3a1c7c307542b8ea620ec41f90652082194419352918dca4a4291ec78d2479113e1e2844f10f150662099418a853010401e8250a4c7498c933542782d22a7aa12c48b2159504e1d49412a84712ec3c854218d0e2172a0fc21f053a0d4c19d541d958e188455e541b8c421ab2a0cc48b08dd505e1128338a3430dcc8d04e8b878a3a2a935c67524d5505604a80b4a82719d4313926710ca1ab2a08c791108d503e07380baa81b195c3328434873b0e741dd540b88020ee2a04c71b0c1d402e014900aa80f019c4128484a80b1c24291872ca807020c2ad540181d24dba635c61918d54ffe13a82730d4e433a9fec159026d316e3108c5a821b04340b853fb84ae4c9c13953f984ea40e413e4fdd9fba3f9428e53f7805203129fac2a3279e0cf2413c7070d2218842ff88270e5508ee33d823aa3f7108c8fd53f38ea2129443750fb8dca43ea9f8c09301714fbe3c38862a31f189c371867524ba0b4413f889d231e094a9f6cf07046e3712937c6c124dd448610e9120a7d741cc42585f504621ab293ac6a104ea49d430753e9844a3f8a9f3d2ad0272054c16b53e58b5e43129f1c67d0dd217d27d6c4931f594f8633a862720e6212c933841f0d554f7e3ae903d0fdd4f761a289e6a7b7087c12953d9a79e49229ebc62727ab474c16852578ea6495a92ec6930cea0b44313925ca3b71c643bc487f911619348ed46b78b4605a43b8876f0c9a192c35b887ea7a70ff41eb4ff38eba3fcc8c353d18de2189c9e253cf804e00ac0b853cd8eca3e2432b86c10ef14a3e94786aca7971a043788627278a498c8c447618d16087c3b053c9a3860b42889d1131fe94f1e33b86ed0e0a0b44313889d1136226483988430f0617d439582ad0eb949e614b834124f14f1617b870b0e554c260a3930888e3082423848878bca221a9dac677276947ee06a91faa0d3052c834530f87c64c3a091c15d02454b3e32c92cea503132494052478292491a227c5a1089d216e33c885aa5331c4494c53c380f247ba304c3e70c114dae382936aa6470344991413380e604ca91bc141246d457e07e915ea4fb1a6c93e46b58c921ad2279c71709e51fe62d187f8a1a7020486953b785324eda95bc693256d4e661fa9398a72705249c9505780a2415a97ac14925e90f261f783c8a5af07bc96b53c1828e0452917c215245d48fe0fa923ea41b085490653bf8b2e461a8eac57123a9215e3838856a473101c91c445787fa115a9dec3ff24714df61aa937c8577083415d479d82be1e72979c20f25e54d161049344a38307bc8e052678cea499a43cc69910f14eee0838fe4a3d30fe48f451df8192477a8dfc20b237d21b6386886c90d31c34434412782b6049a427c03f109d4bfe04892fea773056c8f74057808e015a8f1c3f723c548ae38f922aa21f0fdc88750a187f242827f3c3f71fcd3f5e0208fd6a5330d9c94c8894a76f08641b3831ea7130a849c453b5a2264ada976c14b25d9476e7ce831e8c83190432391daa76710242af4175842205d2308c6a10c2102de1db8029016d4ec610581d2a75f084c31f4609828a0e5c27683ad0c1214c2166c15d21620b3498c53498b924d229d6c0e901754eae202855aa753100c31d53a78d4e47729d2c049028a1e329d1c0e308ba433a9d0c65d08dd4e7e2a0841aa39703d40a591caa73b05443c6539b824242c4012931b03a23eda9ccc1510e4e14d29cbc03b100e1e34003c00707554e56073936ea7270ac408c5391a0ba4d7a3cbc79703554e3e20e8496a71b442c31a538b8cae199c1294fa584263e92050c0a1013e19c2301c0ed093d115e301845707b14d460749350a7130a7c0185387805e07529c2c0e3092d415e0aa9056a6930fac260841f26920eaa895c75922554e0e37a90b8a7031b14366874490d7106c38e886b0a2530161fc83d897fb30145fe85a1186130162d3859d1809488626c84d70dfe3f3213dc07d244109ce13d866704e54dfe7c486f50dfa28429becfe30dfa197c3b3537b91421dc28a5c8991f06452a9bcc29d069a3e429b4d36908694d969b29320a2830dbc8a05373868a28ea21bd1e3086d4c869908a94a6cb4c849b29372a6ef17b41dc525f8cea497a9bac0df219d4dce9908a74a6e303949b7c0931f6d4c86990856d0ae22a0287dc7130a4643ea9b6c67724b54dae37092b2a6d31a347db843ea6cf1b343628740a6cb15ec54f536386ce2872990caab0aea29da8fcc13f23f14c5e2868136a3f74c5c2219320906b40bc41a8532876b0ed499f839d08d1043608691faa6c3108c9afc089019202a29aec3fb01094d6e7038ab8a6b3037c98d535787f211641eb535588ca4772834c11520d214c29a9c81500cd4d4621780b4a69f117407180c4a69b) (ReplayFast.packedGroup 6 0x4724933906501b60bec17c8483073243f280cc1cb20324a947f7836705a2226c4218a0327a229e2952c1cb1ffe0d9c14c87dd20932a5c2b98a52a033072c1b3870b05321d947c4868b0dbe1bf4273946920323acc2b28a9aa0330c640b94c3da4ce2ca41d2851f09ad2ca637192a4964b15e452b4b1d8dc62c7257dc40109bd2b4608e80848fef0e9426f47858a6e16b42ec44e793e60d04507423d8436094a0e5c33f09ce215c56887f703962bec2c58785204d072e19f836705321c2c82488430fc21f6411e82f70dce4f1415b82b505e20bbc0fa81cb0f5a47e20e5c1b303951af661e90268d6f1adc35e44e7867e215c2738ad10fee2bec0b48ad109ce0cfc42b87f715f60a641b383210d6f410445086b695f72ca41ac8afa8fef0cfc42b8ad106ce4edc82088a10d6e2a7a3c2c8991f062c94509464ba08222843fb8785094e166c3b9864b0ad52c9619f93b706b227da577c5170e463f9a42bc70b0dc2381a273c6e709cd1f1e310887883c712ac29b92a883971f2c3e381e310ae072a568c33f06ba0d6c56886e715dd2b461ad835d067e0d9c14c870b2092210c3ec946909422b4437d8aef05ee406415b4aef93ba086494c8693141d2b4619f835b06ba08f45778ad104324a643498b24a0331cb40889018988b12048e44aef86ba0cfc1b382990e16412442187d9047a0bdc15a8367188a2bbc9e88af0988b52340e38c1e89cf0cfc3858367053251a482488430fc21f6411e82f7278a0adc39682f101e60fd427392ec91d70f5428e423d867e1b94a5583670e160a6411e88eb06b251cc57d8c4526a70864a5448eb847a0cfc37283670e160a64a3986e529564d4c594423d8dca0cfc1b3870b06ba0d6ca57889905a22a6c47788eb141e27cc252823d156152be1b382991f061aec9db84a513d552b634d859f0ee552ae3858e0785320d9c320875d1c0e4c82a54c693253151ae03d8079062d092611f82490ce15126a359448a94b0e4c131838ca8d751aca218a9ea8d70d9c14c87dd152d447e2d6911ea89351242ba8a44a8932eeca1ec575147150ce3918516a76b1cbc511519985ee46627abc8430dca178c7ab53218c82444a703c88b0c9a3e7444a472f8e5e381c1b88aaca17b0d6c7f7c6fd1f113d5ea2490649c0f4c84a5283510e161cbc1b186e5154e52ac55182d105260a5433a8627295a2822628c6e528d5313e083813a8ca716743294c3b8dca0ea494a4c398d161d92619c62728652c9e34993b4963b189c9f54af78fb20ad2397c72f14452ba63528fee8ec30a7416d80ff24d91cbe397932106a21d849908b270e5e0d4488c86c7154e42f457b8ae90ae62c749e58be4964f1cbc9be932095ef30e45938c3b27962bda5eec16103611cbe5118a3b05321c2ca5786e50e4a12d454a94b10aaa2f746298c511866411c2918635189e381c3ed8f5710a221f439785fe97bb52c454a84a514760a6438594af0ea64c8437285e327e61e44428887d108e2ab48238bdd18ab1a24a548faa97bb1c9431a84b50aaa1c2c3728c550c4e50f45ee8be70a4617fc3978f56a96352bc85f8aac8e5f0b8439754afa94a288aa46d48d05a152b637e90f4a6a70bdc1b382990e0a1d4c82486b52889435e9a9933498ab31445f490d718a952ae5538aa30fbb1f7416854a98d821d7a946c6812519529e10c929895d315cc57454a594761c14372949b1529528e310870b1fe2210c2ff82e10e5522262f28621111152861a39112a93f101c24b549d9f6609d2a24c6e50c4e512225ec4bd252b189c94a9266a8431d4c10c840d2841435e37290d6a937168c329c36505321d4c2528169285615ac327c6530c9e3e8c43a549985ee3cdaa15c365053205a4a1554978e0a409224dc49b20fd5256349907ea9270f5420d48898dca128c44453438bd618d46cc47cd8f9a08e2426c09326850ae60e39189109a0ae2a48c36924f11f7631385e30e0a1d3c372889d113641cc421944920c91afe382874f0bc6189c946423d852e0864382874f0bc61a040e387930d7e41cc3e787dd231208e411e82b50c5a18ac06982ff050d523e7ce8846a91b22647c19278a9171de43bd86a30b6952263338256a52718dc7ce9292a90f22643c18f80a90b0a2412b91dd22ed180634b8600a907189c62754818cea2172a3fc0df018951f67a58f4f0e4e3ccaa3dc7210db951e652883a9154551de10c93dea8eb0ffc2345411808200fc16d516f85a24234a1e4c2d8b5230b233fc67f282245baa39c4a528d151c6421942ea8d31d3ca3446bb8ea63e0c35d546f8c6e0b42a36c6930cee444aa35c62724ce130439450498fe64122a34c6b50d7e4194820904991364a4a35ac6510d69301e824856a97ff301c2d585a317fd301e61f85a1180d519e349936aa8cb3d2c7a284c51c7902ae04480c901554c8625a932089630ff420d43d98a2e106c25883d8a8c74a4444854619e9a3804a2fc19b1cfd1aee35d886ea4d74ecc204926aa1bb0dcc86e545d8d3a1832444c70923a222228bac68b232245d2a2dc401077946062f291808a1301548538509021d51663d48820a8af01ec31d545587ea20d2931c6eb0e9a128c93146bb8ca21aec18f545382d22a82a28c3f30f192c0e2ba8aa096032c0430c8b02a89f1c6c306544d8d8e1b3c3a3544b888617f2a24c7290972499aa23c05300aa)) (q (ReplayFast.packedGroup 6 0x6ac81683009723004c5164b6986d251240098ae10e0a41543b78c5114512d262ba89ea95c3512457080130dfe2872570cbaf28922da482a915b0dfe2b845a4833f175619f4a4b86930c4e2274839884b24ce4f8c35586ad074a107c0e0847504fe2e44902868d08692d2682a867d0dfe1b7c5a44bafa2b61bfc5d78a3496933fcc5a44bafa8922da482a87050dfe0d14844888b0c6e4d8c3b74b698dfa1bfca24915b175e004c5b451c38e0a525c8e18b28a8d31c3c547545d868a381a8e6c7710ede19348e646538e2e194a7d1c7c50fd122563a782991f462252a24d4490df22a72a25c6351eed512637c86ff14fe15d437c86fd158d51163498770a80708641a293dea7eb186443c51558ea60a64097871722a9113e389844ea7bb512c35553c58e22381a82ad0550dfe29e2999c34d066d4bee3528778a0ab415497d50f98e0e43e443653038d36167c3b552fb8dfa2ad2628c89d113641cc4218c50a3a71c148e99496a53b28e420b8a20a45f1524906c6f70e8931463828c50a3a31a4c2d4870f0ed546961fd83daa313468c8fc51858a9245928bec407266545ee70781811d2545d63879024a2e71c143b5512f880e438a87ac4ab0a76145a83dc24b2729406609c81350e3a49527ddc4010086013c07081749f2f3ca471884c51e45363e0ad8fcc9aaf0a9419e4cdb8f56045a62ac8910eb92bde57b8890966b03cc91a4af5881e217235bc3690d6d2bce11493f4826701ac09941e38b5a078a575c6ef23491806386860095cf1d548ba4ad18dde3eea4b9c681231123de027922e9113102490642bb8dee45ca0dcc1b90575221637190f4907f0a241c9423d851208f241dc07b0c7d1fbe3409189038e41ea397c61b18bd13ce38f945c864b20ec41f90652082194419244bd8802156a20bc88909e61d4c14c870b097a105c39782f70e6327fc2b98a068e5f148c25186e5096a1c94398441789e612f420b872f0af2293220bc4f3097a105c548857f1499105e25e888909e6281444288f705ee1d4c54485e3288a0dc486187f3279a16c41ae841704321fba442c33f06821d9434589e889e7222425e86e5096a1c2c39282990ea625cc251852309e60bdc398c88510fa21bc6ab8d8f02ca500c18b44f389e622243988a1292e713cc25e8a910e63315439848fb8d823eaa47bc4bd00262a4a475c341160d222644484b5217a3a62444c8eb09e715d425e801316062a1427984bd150a0a643a9911b1532222454d48eb897a49dc54888eb09e7161427948eb897a49dc54888eb22360a643a98abd11122b0a475c01324ee2b2a279c523094612f4372870b05321d4c09784f3105221bc6c7914919b52366310861b166921d62608e4490e301f489747fd90961f7225ec7fd0e621c2c14c875315364f94397852b097a2a5a3fec7fd0ada1cba3fed3e50e63004c3988aa08fbb1a5423e86aa8e6315d400982990ae62b2c5628a5d0d123ffc8be833f156e285431382f70e611af63138ab6897b1b9425e85e323a22ca22fbc0131541105e5758af515e650d4573434b8e4623aa179c39b076d05ae7c184172309004e80c80130b7a0bcc35e836720320bcc44c816b1f060d2c54f4399890219e435741cb8d261aaa0b5c2f3002616f480c86bd06ce40641798ab50436072c0b5868d231e2b0a0b5c2990e160d9c80c82f3156a226c3f0816b15860bcc009901906ce0a6462287dd12e60e6217dc56f14b50bce17982fb0025179e30b929c85f715c454d42f98ae2281a179c70b00260d9c2b88a9705a2226c42191c90b922ca2009c013152a17dc1b380130e5e0a6438582d111361f840b588d905f22a8a0b5c04b00920bca009c16b02d20bec37085f706ce2c9c14c870b02d615dc33b82d111321e0c92d85e700263e0c44e9073113640640e58753064e085c32890650942129c3fe86ff10e2238452988e515120a24346853704a6095c0e880b10bd11ff625a8319115622bc17c930285f705ac00984b50bee406447d88f7156a0be61b382d11136210c44e90730e160a643a985e30dc649749eb91c924ce2ca483280db05f60be41f684a7059517a637f84d709b60ecc56845e780260d9c2fb82d111321e0c44d889d20e61c2c14c87530bce4f1433b925b13ba1bfc43889ee8bcf05ac1b385f705a222647c1901906970a644fb816d843221d20b5c01306ce17dc16888990f062274839889b0e160a643a994a90cee496c50386ff10e22a5a009c3670bee072c7cb948d002615d497d868d0436463c53c4013a032004c3728a80802740648bd82a9045a2a041b382d111321a4c80c870b053212949f9946911f623dc1a586510bce17a43fe887302da05ac009517b94261b9c385949b15013e5e2fb90190e160c647cb86e5293651227cbc36715021b849ee8b268bef2a9ca5585f728e5215e1f48c108bef215c9e286e103961c2c14c875311e223b44f9917b0dfe086c1448ab10bc619f454d857714ae1a3412982570382073c057851b0b46409c44e889b20e641942fb84a7074a3e5c5465185a30a15aa4e0c1b5138152ae80c8ac2a953406454f547394fa51cca46d0190632512453a54738e161b94a4d53c5868a215a438c84310e11996332843c90e3178c371887118794a9637393c4a033072c939901887330d9c168889d20e6226c38582990ea6178c371925d27ae) (ReplayFast.packedGroup 6 0x2ce430e878c967f2f1415a8d4d0db217ac2f786c300920b940a18d3303d609c41318fb303da082464e8d3f05aa3584066892f16722cfc30e8286978b0ad42f585ef05522f1469981eb04e23ecc03f8c9d25b643b4667818d1f9a33c25e2c2b51a9a0bdc15485ef05ca333c5e2813500fe054c0eb92c4978b0aa415a8d4d0d9617bc36180fd020a4b1467889cd03ae358404185fb1aba538c3a38c4b02d22f22580cb010db22bfc88c8bc195ca2852595c16916552b965658343148d23ae5728bcb11d62d12580c2b50db21b0c16a8b010db22f0488c8a4697832f045e286c30cb21d9c5654bc5868a27e25e0c5eb0d860ad436c82d51f660b5c33581d105124b3c19d915f160a2cc6a298a46960b339c66282e519d92c062f58fb30cc219ac2f7806d009e0754144827695ff196469c49a18bd62afa15ac9a11b322c0459882b5061a1cba15ac6d929ee19ac1bd833504fe1b0c32c876705ea475c57f8c5f178a2d0c1448343056a2c12598cb010d861964a7b8767210a19ac2f7872f18da0c4c18694f503ae2d0c5e282530686314c6934b018d861964a7b8767210a198433585ef18b60c4c18681d7167e53d4598827504a60d8c5e08b0096631b0c32c876716620a245728d62a9ef4214a7b4c6d966231b2a7bc6610cd60e041ba8274a9eb198433586d922320db41c08274a9bb152484f4cbf9a2a32fc644923719ad319630c8d608e5f316c2f58ac10e5e3192631cc631b3142162f585ef259534ee5418acb0af62ab2631cd3b0bf63602598c5eb18c526f64de8cae92fb0b1c4be4b079b3235dc2f88d2e934317ac58394f30e7e438c20389a10706177a583cb0729e60c344e685eb21c6101c4d0873f0cd61964361876704a62cc4a6e4c5398be42145a14b318cd61b6419a837d0bbd2c1ea7985eb21c6101c4d0873f070e177a57fcb4517960a2458349a1a9ee198433585eb0bde08540f5827513422df462994f30c2e0bd436c86590d860c341c0828916621d9c19a8aff052a1bc462b8ae50fdd2686a79873f0bd653d41be89a0a9eb17ac89794f4a9ef53cc30b82f50cd61964361830d06f60dd44e6876704a653dc6298b7d1662315c57f82950de20d1c3f754f7a9e60df439f85eb134344bc4d054f5a9e60c344e6873f0cd61b6432c86c313420e0c1c38767066a094ca6ecd6329ba34baa79c5eb0c6953c64fc8a47068a2b2aa77c1731b1553b64b9948f24f153ae2f794cea9bb2b94a6e8b4495cb2b941a3834516354ea62f5821527510b160ea82c504ad2d2e5a5872aa9d33314649818119c1537e0fc81fd1a452f065e08bcb29ba537a5e0cf81068e222c6938f9d038e49e45e054e78d961b0c3a254e5885e0edaa71c5eb0bda140c1ed54e189a2318283cc34720f131ae2b78c4c98c731ac6314b07a9ba2c1ca6fc3411a4d537663181c7160d2cfe2f58b3ea9b70ac49234b3f9672186459f54d99a5e351c1198c8ca9af361c2e68d1aa9ab17ac634c07d00f618e262dc5eb18b52c062f58b0098c310049bb4c5b98b6189c30c8c6898b717ac62d8c60a9a71aa46a354d18bde0914a67c20b03a942160e38b04856b0a5c3788219038e08e484282b4a99b19a436b86590bda1b0c1ff84010876136c1dd53c180124f02a65c61b268553262f586350d961b0c1c994c78e8a53162049060a5bb041496e54c3881218e2a60c871297f101424e54bd880e18eaa5dc5af0ef5413e202904e8c0340ec8038600a9734ed455453a18cae4e82a5bc347115952d629d8740a663195c99854b3891611aaa58ce0b08923d9aa23cf6f1ed61114707527d881a49f28b9c69b22e51ff633e903b0c321ff444e469d8d3a1c7ca2354afa1563bb2a55c371295316c43be532580824c92a50c02d07ad3f763678fdca4e30a2412a4fdf8d1a49c2228c3f91fbe12642288670a6bb01549ae549ba8d60e22999c29d266552360ab919aa9030d6c939547386a249caa25c10b02e1512683185349fdf1a14a50435586aa3fba9f1c17b1c05192e8da8390864f166c253864b02d60c9c44c864d0ee521b6807900710d94f2638785a90ee54dfe359875ca6430cfc1a0937ea3b31c343b951178d0a500a7fac4a5222d1db62f194808c7717ac31d46b18eda1ac435991d88d633fd4358876ca40b0d149db51b986ce4ada875c6770eb930e610d8c38a0ab085418b503f841e0752114c2a304520cf2628ce7f030238024edc12513b646e261cc6a5207d2f0e049803097670d7461c487f8c824c8443f875c970b1be4020803f05b10b3637c82d5059a0b6a5b7cdff1cfa060476a462b8c562dba47dcb85082e2f0a315c417176517ce1d3862b0be51bfe25381690ad51bf688d944a8df323ec37f86f90dfa2a0a5b1c6351e9d1bf637e86f916c62b2a5f1c66f08692d8e37c8b02969743ac5f14ae18e0a481237ccae10b46456c5b18ae10b0a512482a93c91696165c2d485ab06d64ed45d88ba10df228fc8078c51176d4f26a24936380262882902d3c9165144262ba8a8496c7512457086ff2212004c2d18b62a2132b8437f915b0b462e9a37cc6a70df21b1436092a907aa463429f91090c2940b62ba8a209fe73dbc2eb8eea96d314ac9da4ae1a0aa51245708ff316d21bf45614ff398a2525a5b4d4490e0a2b845b490550ede3144a214b6995c215d45b4836b1697456c5a54baf829a)))) (q (q (q (ReplayFast.packedGroup 6 0x15405e86610cd21b5c361846f136e299c26d8511196e3382533c6690cb210ea3e1cd0f07ee478c2f58fe70dae1b0c22a8d150336331ca71915f09b509de6bb86590bd617b413b83ff01da316c9bb83b70f862cfca1288cb14d2299ca6e894f1afd1f0e2f683ff076e17ac7f3848b01da2cfa13bcd770f8609dc6bb84030bd618e213bc0bd0cc219ac10982768f8702f4330866916d611b46bf85eb14d21f0c5334c6d8f36029a5b5c6610cd217ac7f3846f136e03e684f923a817f35dc07c8d870bda0ffc1db841d017e2daa5c6c7a123bd2e0e2eb8b3e96ff312c07686cb0dae538428985d503612cd609f8b3496d7316c6464b3f98da06c2465c6cb0bd61b0c2eb86351193438c3a247958bd6418228ec3e7273902fe04480c901521e543d080be81f30efc1f28d77167e147407c48618dae17b436183bb16fe0eda28ec669077e198405e847508da35dc32c85eb0bda299c534851d08760edc52484030846322c3e1c61914d514766bb8669077e198405e847508da0f94067804701ca1474531886111921f0c5b548c98ae233523e1cc6d11960ecc97e81ed083a23242f58a6914ce1b5c3618a65090a20843c687c3195a136c0a4854919da29b49d4861b1a051f0ea7087c319f5218652480bb0aee464453747c381ca010c20e83b3090a4bf441081ed0f861e349d28151198a33b402d8d4310c23f3c15482c719ca33a46738cf1046247025b5ca630bd629a453385ed07764c1c52f8d030aea186c537938314d9147633483bf0cc202f423688cb1aee1b2c36b86c326e22f2c288919114de147426d8b6b0a32297c530857b0bba29945c684ed213e264c6c6451d94ce1ba46bb85eb14d21b2c36b851f18c22e0c28e8a6314c215c43898a650a9229b494a8a6a81f319a433080bd08ea11b406780470bd633846998bcb198e299c53488cb0a2203e465780f1027e34e42008c61096a48d40f6861f0c72345a69cccaf0dae1b0c26d8d130986297a699c0cf08ea19a432c85ed087631e41db8089084602a4200879f1a2620942e484849a4f15c45314d0b89fe16d213bc20904ed33ce2bb8a62967f19a40b383bf0cc202f423a846d0cd61b640c98b3f067e0cec519816914c52cfe6b18b3f1a35335632c86c30ebe29ba65bc0bd0cc219a42f58fe7111e11bc28687fc993b19843bc4c959b32534c6c34c6d80861b5c2f6808100fe01ac03c816326ee0edc2f486d70d860ecc26d815b2636047a632cc5b1b0d317e36b86c309b5316e2f683ff29c9314e6c184451af917762ee8c5309d213ac6684c539af613bc66a4c4b82aa466a5e5c051020a03e25e4c5d1178b03b45e1c16303612e3636b86c30ba6136c9bb806f299a03e40828cdc97071b5c2f686c317060edc26d8b8b8cd219642e9816308762e1e07281b097071b5c3618b7f8802136a5b5c6d70bda1b0c26d930696b7056c0d84b51888e11246bc4b45a1c648ba5a1c38329cd2ce60af84050ab92cae0ad90b6961f03f48024b05a8723eda17dd1d505f62aaa3f3c025248117ce54f857d149d073606f81b0839314bc5b4853281f317bc2f6803d178503de04580d3014d003e43e8728800b1eec3f387b90f821e9c0a4803703f20ac49c9811306120c04002800f01f203dc38586e50f1a07240e687910d02211c2f94add83fe4c724d0c2150e7e52f2182c3051f4607224a9c6d90d86534416b91d681670244059494f8c361864560492f8302324a3fecb390e5f05e40bd8c908c3b164c3fe43078d5a3ff487542b5860e0d8c15a872f1b32198433585eb125e09d45808634860f18745bf82b50d961b0c58289a10e86185c595830723220d6c1a88add161e53b45a843078c3a2e3430e8b0513422cac19f86cb0d860ad43a1874508121c942f5894f12a619a432c85ed170e18e40f68b43168a0c1c5be922f16d64c1c2bf843516b50c1e6a38d591a36361c06b814d09060c1a5a2c5eb17061a445bf867d0c2e11d495590889687187458289a116562cfe1bc8d7296571b2c36182b50e861d142048b7f0cd61b6432c85eb0ece2e3431c820f04a60b5456e9079161d26862f5861d13412c1630e82b5160217ac4d0cb8316fe532c5c5461d8c3a26841bb8d7296031b2c2f586c3298e1d0a57fc5eb0bde08140f549a18cd6198459589a10c3a2c0457f836d167e19ac330909d1266187415a86d90d860d8416c915f16622c1259fc61d16022cfa57fc72f15fe2cfe1ac8a1495ff0ad436585ef0d8640fc57f4b39998e063464a4b2b84ee24bc3978d9896032684580836d148d268639789a0960b2cac679827116092cae01f85ef0bda026407f803096030aa433589330c3a0ad432c831906c21cbc58089cd125e49c4595945329dd2cae15a805b1fb2514c5824b01856a1b2c3618aff8e864d0a4d0c6610cd609d44978d6e8e5f0ad436586c30c2e1d0c39749338cb21b0c3af492f8bd617bc3e9c20903d518764d08b011ab62bfc30e86d92231187615a86d90d862cfc667861d22be0b5a30ecbc5167e333c58d8b431a7e187406b8d0b02aa04d40828b2b19e1187615a8d4d178a2cfc6678b431a7e07f45a28b390cfa1ba458d861d0fa651dc142461d856a35345a18d3f03fa457c65b8149126624bc3f387a90c3a1e341848d6107c21c9420b863b022e01fc078813496872ce415a837f299231945a1461d925e) (ReplayFast.packedGroup 6 0x2bfe6bb80f908021964a7088610cd207bc21d8795083a318425a80bf0086322c471935f1a06329402793a325ba24be6c9818519b1246e02680bf028e00dc32c8d7701f25384430866903de10ec077841d18c212d4200804307d20b8459a8789246a1e9c004811901520aa463a91d700a231ec0ba939319010b8632c8d7701f25384430866903de10ec0778401008608040fd81f505c232049968c7c85c335dc07c840129c221843ca841d017e4d7c96f822d29d634b41328c96814735dc07c84010cb25384430866903de10ec3ca8c61096a02fc0d280430bd6170c051804f0f8609947dd89531a5a0b849d192dd1b2635f41f48cbe85c335dc07c84010cb25384430866903de10ec3ca80a304ca3eec4a98d2d0bd61f0c59f872f017e051c6bb80f9080207bc3ca8c61096a36646468d051b02034417040a3817e1cbc0f78d7701f25384430841d18c212d449789b71236028c6388c9311c7034404b87eba3464cda051cd770cb203e4a7088610cd207bc21d84010f2a02fc471872f028e03bc20e8c61096a010c06587eb00a20564051808501e207b408a92350f561e6c9af8c8b07d23212497c0bf0b86365248dc72f1aee03e4200865929c2218433481ef08761e540778c61096a02fc02189b726021fac6388ca5193e32441f49237040207d464d932d19311fae3978d7701f21004a70886103de1e5420e8c61096a02fc06587eb26be1e643d491f919b91fae6868c8b190a31d41f48b3503ea2bfc63e472f9aee03e4a708cc283df07bc3f580be85c30fa447741ef85c241ec6bb8c5b01f25384430841d18c212d405f80430dae1b640f780d9167a32ec67c804f0122025c80287af021e1ffc0ac85810ac6246c6c141ef85c241ec6bb80f929c202fc3978cad03de05ec64741ef8bde46fc6bb80f929c21cbc6588c5b19760b8483d8b3b10c2107420080bf00861b5c36c804f012209947dd9005196632d4087804b03de0534a718cb907ca48f2397c2e120f6039c6bb8c5b01f21004a7080430cc219a436b86d90e5e013c0489005021e0564a7180c508d2246e27f81388e5f0b8483d80e70bde46fc6bb8c5b01f2100405f8043123605d4397892f02f633142f791bf1aee03e4a7080e7008610040ba82e120f6362c62d8cf90db21b0c16c86610cd217ac0ac94e3010a11b4109820519ce33dc6818445163d24be05f81471aee03e463084b50802326c6498ca1192e32440fc94e3193e01341f288ee8e5f02fc094872e923702fc028891b0e5f1cbc497491b817e32440bd8cc485c3039c2f791bf1aee316c07c840129c202fc02186610cd21b6436182db18a60b847dd8175167a014402a846d18ca32dc6638cd11922332466784450566246a663c0bf028e35dc07c8c61096a31e48fc4cb7996e02fa632c051017e319465bcca10302334a632c5cd017d0b8605f82e10fd717346328d768f5b0fa481742e19aee03e463084b518a602fc0a385ef237e538496d81190f5a1fac62d8cb700be036459e8d5504ca0c0469b82e104d2359a65bcd7701f2318425a8c53017e051c2f791bf29c24b6c657c11918f31e9c9954c539aee03e4a7085ef237e2cec0738c5b080202fc0218cbb0b9a0364629805102b2538c0ba8085197232d40f6804d07ca05346084c53817e35dc07c94e118b632ec06c85cd0bde46fc6588cab18a64b6c65a8aff03f232cc1728bae98a702fc6bb80f929c23eec619c181191d0b1633586590bde348c1628fc697170384867491fa10a2cfa477c0f52469239e32c85eb284a247a471c5eb008e238c4738ca50c3223ba5c1c21520612dfe55e8a7b0aea2a62587c051161d0ae637882b896d70fc424289d30a5d2d4606b80d118fd2d160bc8c76967f01340258d34967b036496c4b3b806e00e46584b3799b20fa46684b2b943e004c51b47778bd62cdc3bb894f0c4e2cea1ddd10915210ad620e83ba817f02fc15a8d1a94d308547ed42cf859e2732465d4d31b310ad66bb80f9056a23262eb8bc48f8711647f342b5a9c2218463086610cd219642f5843b04ee174c29b888f08d20ad213bc0e5178503e66bb80f908061b2c2f586c304ed1dde2f58b3d166d0ad68ee8ca684ef2324a7940bf9aee02fc13b8d77056a4ddc1ff85eb08823f9c2f693070f86318436586c30e82264a15acd770cd219642f682b50eee056c53483b7087603940d88a690bd611047f388cb0d9617ac5a294dc94d317ac2208fe708061f0c4c986cb21211dde36b86c30eee136a533c1f1046a1f423bbc5eb08823f9c5a8877718a5232e31a89930f8736142228d7e8eef17b42008b8b076d18ee4fd801313f9177646088f5002622e215acd77056a1b5c36184db01da2e0a15acd7718b617ac2208fe7017a010c0ad82b500a203f45bf80a2856b35dca7085eb08823f9c36b86cb0a320ffc23a86610cb21b0c31d85dd0f861d7c46594dd0eee0ad434d8a8915222a34547867d18651f0e0768441093918eea7085eb1fce1b5c36585190baa16d2224c5d5165509de2f584411fce1b2c36b85ed1a1e11142248d111a2a0ffc62d9377076e31e425a841d006a03249af87990f52418c13b94e11a260f9c8af8cc70a3213b49d28145151607b429886250e4a18ec68b4277896a1b5c3618caf09b647e42e88d0b198d02fe6bb80bf04ee343c3e185ed07ee0edc8f185eb1fce)) (q (ReplayFast.packedGroup 6 0x24fa497c56d136113c61e284f092371c1c31090128033240400c91a686e724fc49082f71361006603a86a506e6089400c891b04fa411c0f54923929a24b417b89d69237005c81a48ef92a226644ec841712cd239e4cf859b1355232e4b4859b12d5215e42b89a70b2625da430c9311246162c49048578b16167c4bc481393a216944bd47cd92e60d043e647cb933616944bb45998f96166c2cc897e8f9726942cf89748f7f0a24a144797807e010c29b84d88f2b086c34592d48eef4d7c222905e878f0e5c033930f102a12d48f883c685e70fdc179472f8466399a143c6a907e60a1a380cfeb22ed17868de86f92631144626584d30db90f26a5c8a7685c32e4456342c58af228c20f7ca3b03c315c451c40a38d82028c07ccfab148d028e0518a430dea291437b80bfa87a28d2059c6270d2619f438280b32049028e0518a350df6291451e86f913fa29049e3836b142d02ce44e936b23a641cc95140a3947a12d439286f913fa1c045208627176627844b9907311064a9450b405f86b242c202ec6690cb210f2022c0d1019601746438c71008a31d45a293a3030a3222022c0d100ba011464380bf1916032c638826518fa03e464285fb0146013c96e805e814700142f58041138a17c463d405f81a2017402280cb18e231dc0be82691905017602280d901462cf4059804f04ca357c69b805d00be33e4134817d1acd017e2f791bf1a56144465d92d7045a4e5202ec0d9014617bc02291bf1a562cf41328d370366013c01e8091200a03c4059805d00be1efc3e287ab058a334c0f081ef05ca359c1bd8d54858b357c01e8b0f19760acc08941ef80be0bb40f040a38196028c65340f988b203e2051c0a3008a0a249ca41198e220a6419340f98bd617b460240a38122028c81c80448147011405f845d014603e40bf8d0281f317bc02291bf0882117422c80a302fe09940028ce719ca33dc1e481b310261f2c91f40a3808a028c67f40bf880e1e52051c17d04d235aa04bc397078d011606b8d46800b35dc05f8045000a2d4462d80a2800b02fc6bb80f929c2046443080050e5e011420e8c61096a170c1708097191a238c0f781ed03fe08040fd82c51a790b8608c872f1aee03e4a708861083a318425a80bf05c2238c64489b719090b8605f8d7701f2538408c865910c219a421d8b1f030235dc07c840105c235f4a718cd685c326dc668930119ed025e05f80050b8635dc07c94e10232025c430872f028e00dc20e8c61096a01343c483e9191a238c0f7c1ef0f321ea48fc8d9519ba4c0468241ef817e35dc07c8c61096a5384430841d0e5e1964334843b000a323447185c3008a17bc9af92df045a07bc81f94d883df340c65293a31b2504666bb8c5b000a02fc2e68d86812f35dc07c8c61096a1cbc05f87a7012e0014a708861083a0b848fc811918b607bc5e585cd19a507be00280bf0b9a33e208cc00501f202fc63b8c750b864c046444005817e1cbc0a38037008a35dc07c94e110c2107463084b5000a316c5a881190bc207bc3dc87bb05c231fc56e8c8483df02fc6bb800518b601145a881ee8bc304640028d7701f253844308c610bd63f9c447848b0a76383208cc0bf1aee001462d804516a21cbc0a385e10eee4cac05f8d7701f253840228b510e5e051c430841d18c212d43d382e10232320415482b1139a31ea3bbc0bf1aee03e4a70800518b601145a8872f028e218420e8c61096a322c170932a8bc303e400289a11b310b8682e87a7278202a2002c659000a028c6bb80f929c22184334843b0bc2215c1708777009a0f943cb4857808a17ac2f781ed03d634c23cbc0bf0e5e051c6bb80f918c212d44778b351a062f2c66c42e185c2264a3bbcd7701f2100405f8d7f136e538c49745e185c200144c98d8485c3361c6bb80f918c21524022800511962a9a002c0f91aee001439f93a8800b028c6bb80f918c210042f586350c7214ec0f6820f111e001405f872f028e35dc07c8c61096a06ac98487b907ca1e9c3bb400581461cbc2f08c6f1aaa34ac00282e08eef1cbc6bb80f918c212d469493931aa50b8605180bf03df1cbc0a381aa8147011405f80d901ae3502022cd7701f253844308401008619a432c81ef087603bc3ca82e11982028c65c8045040207d465a932d1965028e0f78d7701f25384170865910c219a421d80bf0bd61f0c61988e6808b02fc1708d7701f253840228cb5029a07bc63980d1006a10043ca8cc10146013442b4045817e07bc6bb80f929c20b8463980d1006a100432c88610cd210ec3ca8cc101de10740218fbb02ea323c028804500aa4d7c6558cb90f32050490442e1814635dc07c84010cb25384430866903de10ec3ca8c61017e1b642f586c305c203440658c8b18e21f0c1328fbb190a31f44a982d9190217ec63d82b1165a15243bb42e185c202fc0a380a30f2d239e0518d7701f2100432c94e110c219a40f7843b0f2a31842f58fe7111e538c245853b1c1a3362170c0a31aee03e4a70886103de17ac57f891b05c232144738fe685c32bfc48d82e1017e051c6bb80f908021964a7088610cd207bc21d8795083a318425a804311c64d7c05480870006002491a8b1f030a2cdc02894e3200a041467b4b378bd62cdc3e18c90963f03e46bb85eb16761f0c58f8cf69677327c4db8ca2963f17ac3e193a31af9) (ReplayFast.packedGroup 6 0x19243888043003600fc972874f0f2e3e0414a86ed11224194250874b05bd166600c87110086006c01f92e511ce1daa262c0191f061e0c9028f810f2d12ee0248b348973262c019c033119a420400d40338066233425c8941127e15bc49b92bf0ae2253225cc8db00321c4400d86f70e9e12e444c84bb11f24afc46a856f118512ee2f1803f00861ba48448571067e137c25086db10de504414a89208973010c00d803f25ca0b7a019c01b119a4204019801b008600fc972888b0c6e0b7e00c82df056f0adc4ce858b13350b7e8c38018856f163c2cd89a68067006c021803f25ca222c31b8019127a00cc4a342558dee45c2019c69320fe24fa00dc019003600cc3e586e104aa0adc16f893b002625648ad891d1f020d1c0e382f7052a2bda16fc2df00660dce2ba893e85bf0954019807300e201d403b82df296e456c3e58019002622f216fc0190e9e00cc3e58705056e178c00986e12112224425c82df20ca12942cc80330f961b8400c8705056e178c3a79089112212e416f9065094a0dca16fc7cb05ea0adc01980190e9e1c1412a85e3098a1b8414982df170a2c9c49444b98f960adc019801921122244421874f0e0a09542f184c500261b84395872d0c4e12e4832829309762e143ecc575124112ee0398075062e456c4b144b9807e010c25d84b91c8913167c0834705ee0a54a3142b784aa006401987cb0dc21c1400d874f00e6010c03a88131122210c42b83171316250c49282f7068e1cb43ec82f7052a4a4415b84c51aa1215e3e5801b22b6262c4a1841712bd204e01982550d0a1f2c3708f810eba0d143cbc92522b6257a12ac7cb0036006412a890d12622564009893a84ab095449888a684ab1f2c00c8255067e1efc3cb425580661f2c370803d0082204c484821b0512258c12a90eb0d1a224c4aa944112bd204e00c80330f961b84382874f0026241c3df894706b243ac48b889311220a5c4a190731ead1f2e4d88033003615d44c84797920224223b7c21b0d1a49c2019c03311f10ba63888894806700cc1748fff11850ba6479801906a222f400988b4806723e447088f30b0e00cc1d48073007e0104021807505d2241c20b890922b60d4418b890505ee38d477d82b31e610ba645a80330752006401e804300ea01dc20b82e922b60d6c4b1863f0d26189c3cb42e98066105c1d4801900e600f4021807500ee0c5c3b7891906a218fc49482e90d261e5ea098dc7046a3d0a3b7c04100860bdc0e38efa8067006c00c89911276004c4ac915b123a00640098959131624c448693cb131d006e019801b11a916668ad895c806700cc47c42e9924a189c494401b8aee006a019c8f3003200fc00b8015008601d403b863f09b2147c1748bb328e6244c487891102ee00ca174c07500ee18fc00c88f300361a1c021803f0df6137c25084d9002e0054a40947302ee0ba44d589af1242257437182970d7d0ba628f88ed11c200ce31391c30ac63b1200dc857003200fc01e8041008601d403b801b12e216644e5401b90ae0064174896d096a1da40398071007e00f4019801b008601d403b84d9087e1e5c23a85d1091618fc4e4899f07ae204c6e68ff31eee392c7b18f6b028e0344317930e85d3215c00c803f007a0104021807500ee0ba42ccc4d9087e1e5c2e8848b0c7e16648228f768b331da42cc87ca85d31b8c2f180190e0a24e428f853705d221ec594896e85d325a400c874f0c6e208c4b588cb094e40ac3b7879105d224da42bc861118623bc42b89351289252602490d4928b2184038807500ee18fc24f803d0086373c7b284211ee1215e47088ef003215bc49c851f128a215c8e189be928b01cc03b88e111de15bc49c855d0a3e1b8c00c870500ea2514394887b0c6e25244dd863f231925269538018928b185c30d918d137524e601f804309b12406009890691df2184554897111de15f44eb48ef8df623ba430d2bf10c2240449c89cf0c4e275249cc861120224e44da8627137d24e643089010ae224d64d786271355240695f890092470d1c9b54861a57e2184480caa913ae15c44d84861808201d403b863f1e2200fc72692bf00321c1443089d5139219f44808939125121860208f11007e393401e8dcf257e218447786f9124624d2430c0190d261c1433b890110c224e637c88ee90c300643b4886126d60cfc11b87bf120924d60398075062e3cfa480c6e105660ac45a548ef80e600fc021807709b249a426f4019803223bc480482d894e20b48a74931869e1efa477c8ef1f5524be36d84de91df00fc02188298d821b3426f47958db61372329ce97235a397200cc0191f5e24022c3c35d0f29006600c88ef0032161c00b801502dd161e00c858712b2194c4c3807300ee157c49d8365105242fc4c0482980e6005c09a893b1322149409783711d01194e49d8073002e4f9409b8981025e4a7c4c145878b0e20a44b2894915524f944d189cb13621bbc3294829917a105c45a458780e6006c03b85bd0abe24bc2c3882909c60f5c49a8417127224c48818944926314ac498493580ee006c27183d70a56255c1b8904712c224c61e28f68905324c485f895a8b0f24bc5ed8587127a105c4ad4587925e14ac498895d0b0e24d43848073002e2f6c09b807100ea01dc1b890471f6225848a8812f10523a0473682e70fb524c629584172182))) (q (q (ReplayFast.packedGroup 6 0x1c247f88843230217f427287288e571b8c42088430bea1cac0e082f505a9262e17b870b0e590cd61a886f50ece197c19a82a50d9e0ce495d86f50ece197c32b909502e2026413c827d0516262c4c781ea935f0d441b68762935b4fe404c827c9357020489c49a7841e085416c49a595f6136a4d1c0f529b526860799076933f037c973499d81aa4cda4cdc7050b161daa4ccc5e5078a216a46dc34311b5265e349907f27c22272443d33b0842489a143c1ff050d0bc6388871d0a7641c425584bf05ea185c1788129110d264e112836d04f126461fc84592709262e14688191315263e38d86312121262e37a906f0e8a23e41c6498786b6283a34bc69723b126160a8878a9307101c24f49818ea22bd205cc0b9017600948ca497f82ce0db419e497b8dee152443cc7190e8913d643c900720050bae41584a324c60bac27a49798b523e9a4aec315062625744b785de92ef1cfc1c9497581fe05ba00ac015209d25c600a935c8bd300542f44509802a14224b7c0151f5925b600a905692d700549c44969802a3e924b3c01524c1259600a912692c700548924961802a429a4afc015218d257600a90e4851f0054147495b802a424a4acc01520d5106600a8418882b005420a451b802a146a4abc0152009255600a8fce92a700547e14031802a00c2042c015010925463ac8172929b27944f8844f13d5251e11a82311b3925166e182331e051fde36b87f70009250e3ab947a92831b5c36686d30d8a4b3249fc015080a410a49ed08b0332061c732493b828a13b42228b6a92731a0458e46bf8d021afa477c0ff11dd24de3a88ff48fe7058c3f945e182be178228ec04d0a390c9e3878326926b1b6c7ee493196062b2a15cc6810571132e36984ca8f9b08643e6492d82aa06c2227c699089d242e2ce914e920b1b8c485439f920a0e7a089c13f022524a607a90768f2f038c3cb409787c6025a1a9c29d06a5249639094ba92430dc461c490186e2240248ec6f9226d246637c912a85ab1be416a42db8df20b6a16bc6f905ad22d625588b4910b1be444246bf8dce1afa48bc21b2909245610d93fa922719d49f546b98dce1ae2488c6f927cd243e27192068fdf1bc43f747618df21d82486c70527a9242e38293d6921300ec98749078df249b2482c6c52501240610d8ae891f30054204821320b5044e0798112800710849cb87990152000c006807291e703fc81a48ef82b649347e648ed8df20b72473c8e71dc23bac0cf8df491cf239c7ad81871c1d239e0c581891c0923861a38a1491b71e0c7c1829724b6191c18f48d58dea1d9a466d497211a499a465c8cb0ae2265a465c9850af626ca461c4ab0a76163a236c6570cba11b245ec4c701e604fc92148b580aa014429d871d0a31229e24590cd08d64e9c90c446788ce118c33842d98df20b6244ac4ff229121860ab81350272143c92a485781c6127207bc23501ed206600a8fa8902700548be47f3a02e1572288c15f0a2217823eccac714b21f5e2bb8a9c875b0e5c1f183ac8f9700d406487808f7f4d4426c479788b20312296c1450b7e0b2a126d3ad016a093404a4521809a14b429090d68edf1d6414e92b48ccb01f4a2b46498e121a541e28621089717f440c844a8b331b843758c168b1f1bdc26d458781a24cda265c15f099617822bfc4af02e113162628c6b18ad13162be8aac897f1c7437b94b489730a248bb82731fd24e2a1a9c6f906a60b521b9c6f50c2e18643a0871b147d0b7e112827482eb1a2c1288257036e075a03bc015010a05d4109874280eb00540778fa502ea1d0a039c03b08420fac87e40718cae1992020d279038e3e743eb403f9e3e36f411b8ef6807b1be47c940338dea464a00dc70f0b1e4aca00cc3450d61005600d8015114e01c401e80410edd005600c80150e2201ca00ac015006600fc00a868500ee0d1c01986eb00321a4c889807506d624fa03bc0150fb200ca03ac0330aea0052038c015006615d400a80330afe25aa01fc575135d006e039804100360c3401f82d306b20cfc8ad8033002a1bac00c871100e2381c484407180660054375801905be01c2039c01506e600ca038d15b1179010e7ce86370b2e0da48e640178ba210fa00ac8f900860d4480f8017002a05c2021c8bd116a12e40388073122600cc4e486ef0bc6166400c8711007e010410c8043125a0d040e38895098a12fc71240438b3200cc00d804100861bd43b38689125225bc1a081c707523c02039c07100e6272419f8019276e1fcc14c871100661d3c2f186ef20ca12944d7407380e212e448940718b0e12e44538599003246e400c836700e601c403a807711323e0c93c88ac8b33006c01f8041211d161e00c869309720cfc2c3835b294e24522c3c33f00321a4c25c8587294e24422c3c33f003600642c385990c924e0c48a4649a6a600622ccc693294e242a2c3c33f00321a4c2cc88470b0e529c482459980661bbc2f1829900321c443a78f9d0f224edc252890e8b0f00cc1d48f7f114d131648a892d276e523c7bf44b98b0e23e216fc71128b90ade34986ac8067006c039807100ea01dc01984b912860adc4d692bf12da15bc84089b4856f00cc4e780190e2200cc15b891112621efc1ac895f067e24943768e06856f006c25c8043007e4b940198019098a226416f902721020ada16fc0190b32) (ReplayFast.packedGroup 6 0x190c3a986f521720a9c16286930cfe2a2452685e3038e2bac4238787081e2a1233fc70f054e128c32182970ea61bd485c86f30d02289450c85e3038e19fa340c0410d263e2c19f93b7208222844bc464380820b147c5835b06a20cfc0198a150d2627f44ee8a0513f61c3c9db8367208222843b9859b140d0a9e02082a715060a9c7c5803313ce0d4451a833f10a501065148f8b06a229047c58041130d0ba62f182e880830b145468ac50e2e00cc7c5833f058a0a9c1a8835b22a61a0425186f306ce1aec44c80411572179434b82e90b36086457c40418e2e1bcc25183670c861c6c4f983670dea010455846818dea2bc461493b720823e7445089d118421c6c3408c1e93a30d9c60686970b3630524cac4a30e2e4582399c5731471135653e857315350cd60de81ea854f3e2c1ad92bf09aa152419a82a7073e1d242c7838321be177c016899489ab3ebc26a82c50bfa16dc7c5835102e64afc7ad8ec306f222d4775873302f23a4a399c139229226ac4e844d5858a17f42db8f8b06a205cc26a831502722bfa26ac2c50bfa16dc7c5835109aa1d248a48e930bfa16dc0b9873289ab0d8c1628f8b06a2135438d9099027217f42db817315ff3a4c399c18f1d851cbe3978e7489bb3ab470d82b11d4113567c5873309aa0d6c15386f515fe2c0c9c084dc96070cd42a691430c712bfe7c5835b054e1ccc0ad8933023e12bc08086f50eaa46c426b473389aa0a9c37a839115fe1b3439984d695ff084c879863889ab0a9c37a873f09ae1cfc39a8f8b062a0d6c15387550dae4c4426c43358dea152494142a79f164afc93f802d073e0d6c1d2800506a21bd43aa82a7066a46c438d84d5023e486a57dc3f10a692bde070808495bb16dc2da86a323b52b4e7618f5b02fa3baa45aca3b02d22a522fec5fd15ba30d42ce8c3e8ddf369c6df82b11b6d0cd61d2927f000a41f2162c3350dde0b1438e8f8b06b60d4401986f51406279c51a86871f5e2a0c1b4804114f11bbe9c186ee90a74d4c50e46ef858a3e2c1ad8351067e00cc52589ff1462278c25f9071052e185c17a87ef14a50cd638e8f8b06b61d5445a84bf20e243bc18a881929aa4c4446142c59f160d6c9c182c513fe15e442942c590a615e438e8af715a60b1437788530b7a4e0c52981c715f62f6c19a8a5c95f716f424a8a4908fa3c2a57bcf8b06b600cc0ed9285062641ba569c85327062c92162c85327063e2c1a882c490a73e2c1a88ad314764e0c7c5835b0e62150438e86f50e8a0bd442986170dde3e2c1a8833f142e0a543f78a3c95a74e0c377871d1f160cfc37a8ad310a6150430b874505ea2bdc14b87ef20912bde7c5835b0e612b4e9c18a510ae62a52568cf8528892b3e029820901091bbe56784b50e3a3e2c1a880330dea27844ef8753052e2b4485c88530a82278c30b874506ea25f449289f906ce1c443774ad1806627b42b689ea959f3e2c1ad80330dea42e4567857315a51bbe25a89ef1f1e178c37783a915a238fc7a89423108d0ef617994750779114e229909695eb49cc51a4ae9a22a072a020c2970682010256fc2a502e1114e38e841b08a61d041ea90e295bb168c6164ad78ae627aa4ecc5a313af16ac53149d58b36167c53049d1a4523dba240c48108ee29aa4e7caa714a211e4532416d853205b24e6c30d24de0b4c2f0916289630da425849cb954228e41b38a2093930dac56b4947868228541b389fa905b27bc1a08a0a8be308dc2f889ee8f271c7487a46f19d523afc3548ec48c1f251c6fb82331b3d12c62588b7c8bfb165c2c8858d1861162e0ce8e5a89630d945df44538e3a12c43a04335866a0d9c50c4373a582076c1458274866b0cd444c837300663e0c93c89e286e70dcc1498295168e0d4488c437380660dcc8598ade86e70cd41b98a57113a41cc8598a3f0bfa2e621b9c373135e2e621b9c71b066a226c3f0889d20e618dc15480330dea071c3408973067e185c3b3906f0cae0bd4189860f03b607744e782ef168e0db478342ef8e220bba19ac2a91392272c19a89af0b161c6c4e68b9d17362e647c68bdb0bc61bc42c28b9517261d442538453168e1c5c41687930a3e41cc1b98972939b1c6c37a8297068249e47ce86811f5e2fca2c5c335139e0a5c19a89c90dea0d0493c8f9d0b162fdc5fa87190cf643645f7458b866a162c7d78bf88b17272419a8faf17e61864a76433593920cd414b834124f23e742c58be90cf627348078be6939b1bd438d89cc8b1749e47ce8341052e1bd44e88be10b161a5c55c871b17e21a0634090d893a30d0434994a713a90cd64e883350e2227565ac8b550b16511219ac9d11fee2f845cd856d17b20db419a49d197d21a4c5ab87110ee6168c5ef49cb9392272c5e689d116ae1c44a568bde93a32fa433d86f5135e2fb45cb8719052e0d0493c8f9d139b43645f249cb93921bd44e58297068249e47ce89cd17a219ec4e88bd30e3243645e749d197a21a4ca538b52939b27347d78a5c9397272c4e689cf935e3ebc5ce49cd8d36164ca2287730e222d624e5c9af171d272601989e2854f00b401782a688a72d1c14a8b1084df09bc2298670938b185c15c49bf852e4fca4ddc6ed06864f124dbc597288926d677f8f2f056238ea14fc29f03a926ce74791b51dcd26c636e84d7074a0012420d14b237117f630c897289cb)) (q (ReplayFast.packedGroup 6 0x273c6298be9195609c4a164cab99561bc265acc9113563eac36086cd0eea26946599149103a314e62989ce9967174c90949ab880a17444d5855c903b411c40e8390996339343548e46995f05ec7024cada3ba2fa2655c179131a3a52629c6f118a6268c0be86a91ea92bde1088af6994f19647df8e98994b19647df82fa992300cc6484c299be230a40bd81791bbd292e263841f1495326e71884c71e4532661458af68497092ca074be997d2326464d4c9199223a62651c405093d32862f594c31929327e7df8bd4993737b40c08e5a993305ec0bc8de2992f038403b493d927a3aa2649c633010932462a4803305f5273e7e08ed08c47268c4e78622991f047c98880251f6e0172645c91918b5268e4d18eb902f23a12644c61913e131866308434990f10fc01483b8866b3ecc19a82d8990b31cc63a4c83a21e442a21ac6590cd210d214fc29f05ad17ce1158030853f0a7c16942fb85f617cc54a49578db21b5c4ab4c8192d60b5a63fcb3305660abc7794c7d82be47ba63bc08318ed31ee03e80790ab531de03f855a98eb059418b4c7381064892288c5110582316a638ca0915560d0c51d4c6f958e290c1a18a10934705f40c18e588aff024c2bf42598cb219ac12c46239c3e188c76389a31da531ae32c866b04ad040e0af810323ee1442593d36901692abe32b9488801f1b9c437800e939f3b7c5938e628903273c240847d14912636557898c87bb0fec1ee4c6588020eda62dc15f0fa9316691586a5293910ee346843a985b086492b4b298cea1b8c94b8b2896673bd478d82b11c5d13262648c2d076d236646c86271665268e4d18e9c98af19dc9558c3f8dda43aa5f6cbed187d314e629817d02f239ca629cea703063942619c4090c7e4e3403f8c32986330c40a0814d1ce21aa473d4bed81ae2fb261fcbed01b6034c6d84c39806e00e401a8da4986b0594106831698670fec85a4c178b9a30423fbc6c30fed2c9e17182ed1d95194e5938652925f1b1c4974be38cbe2f8a311c635182e188c7694c318282053473c4957821e255a616c5ed20f930a66f481811ca906f60de8030983f012460f4b258d4a4382329c653164a37940cc8e4e973305e40c181851d6d2e360fe82af17311f2e5c687ca98430bcc1cd8fd4983f01340258e6a982f07e41008ec683f7305c71b81fb1c45305e0fc82011c512fe66fe8ea9031a39da5fbd19b1d512fce7688dfd030239da49eced102f239da314c93d1c0a3b840c08e868007108499d80030f3218a440383ae8447088c10d81d4972f2fcc5cb4b7d84022df25fac0d501b236ca5efcbdf15512f9606c8be4910f0fac44346238c5e18a43118c5895ef013c57b4bf397e605ec0bc8dd097e738540c68dd4964f2c945938187030637625f8c1d106160b4a5f7cbef1ee20fa47b34bef87e60f947b64bed97da034406c8dba97db36bc06a8ece8b03158c2c04be99d3e37d40c68e6497cf382c0c08e8e97cb032c7054be18b9a3d525efc62129052f660a38cae97a710242ae4bd18b9a3c9a183c6770dc20c1a5e7c1911e552f3632d866d08752f2e84486e9239d2e76172878a8fd338e473e8dc10fd237fa5cdcebf1dce05e47474b99829249141844b979ba638640c08e12850b45b41424b9580aa0fdc0424b93866a3ecc16d40ad846a02b25c7c0f302610e8e1d184de970b3a540c08e108fd3022458f47ad809a1eb2003c03b06121f943f48805000e40ba5bec3f525a52d66074849e96af143409d4b558ae22a825a9c3fb0a0605642ae4b51870e0b548df8247004e4d025a5c41f25f12d1e1f58397110d0b0e37c82c30db92d1678a81f11e392cf615782b31df12cee90a83ac85c30b845224b378402514249ac2a512692cd6391851885df0bdc1774b2d8c4e53b2593ce531d2e06046f34b25964a064c0be818f1bb52c96329817b02f2377258fd189014d2c76263842514952c465888423083e3722588cf5f084a372a222cdfd088a3c9257fd447088e110c7044af583f207f477b494587d6000a01fc03f1b72251256bc01315891e460198a2a857f0afc3638f888ac30a742b08a450d8e42e451c8a3106b615cc57a4561853a02fc14e8a3d053a2bfc52186e1142e2b5c52387110e9a03e436d82930d8e178c2b0884710f630f452045618e2218dc3c8885f0ac228e257fc29d15fe28ec36d86cf0d8e152426d82bd245d2c3e2bb8a3896070c349174ad786e22b5a57fc29d03c12bae5758a2c95f328b45118aeb8ae2288207cc0f915d60da4578c365145d2bae1b18ad78d9e4bea07cc29d0d9e285c1b580f893a323041a288fc92f30d1410c868526fe0c7a08cc169023125362ed85d91143058407688128033086400c485384320d1494c483581fe46ba3c3c14509da14ca00ac04f0029045e0a180f3055e045a3b9c3f504021c9c41a4001883e0fac06a84851042207c403905d00024c5237ac6c70db6135a340c3972651027e04c809f04f119fe01b92bc8c874e1c93f441581be4bac23293f684cf0ee41db84b5083a238a124c1b504ce014c2018fd70492105498942c582c6155a153c94d13d100ce7d782a71f160d4401986f5008342e43998a3080671bd485c82a70066010456b89e28083190c14b87530dea42e415386f3058a010452e8a93156e0ea425185e31efe211c3c88717145d010610c80410cf6) (ReplayFast.packedGroup 6 0x2fc2656c15b170d190e107864289971b34265452d809214b2284c02b0a1101d6202807488971a64225407381aa01ca3bbc0d50eed0a1e06d828681671b9c059430583f20c12655cf211d52065c7954ca19a3e341c0bf8d9699230cac1c84ad186d22b424d5c0330a764d92121c9ab1ea9025604a824295a32b4419049c39dca460c77149a98eaa24cc288456d8ada0f22240c4810b123dba239c6630cda11ca26fc6fb0ebe137c989865705e611a24c4c9f513c2004c4ef48cb919626244e1857513511276076849c91ff392c47f8f3c991310fc17d4c8797664d9263dc98d17092ffe7908e7705c63c725fec0e3297d16265ff85890b2e29c22c4c5890b262a824ebc6f70e8523fe1588f0e8fd703543f5424384863eda432cf6f24223caa2fac8650be922ce47f88b3002622ea2eec5dd1205184688886111fae49ba4eacbfd13aa275a5b8c01316e131e67fb8c619ff60ada628d3271fbe4bfa61cc6570cbe09d2619c67726d5307e7cc912306790afe16982bf05ad0f4e1058b38837b015498683d30379305e92c86ae97eb19d433d89ee973732244f74b39853e076a1abcb3906ae05e40bf8e9296733a7c73281911dd52cce6eb924092eb024c4ba4aff831206146f146a9a4a61aa252fcaff2962511a4abca5f14de15d453148a3819e036c6fe4017802e430a3bcc17317d11d9e7328eeb033637d239ec0d301aa3c9a345c7671d31156e0a3814d1c710d5e72d81851d8504363b382fa80bf19848fe8070802f017c08680ff235e0d5c086815f18f6005c2ad93ab182d005e2688017167110ee48c817283f7314476b410d80be1d5c08681fb08764e8c8ee85b118e6494c4ab868a89e72e6c599443b80be42bc21d85d300be4c04314443b83f6043402f85550fee0d5c8a2843b080a487c35184f3280110ee1b8843a89e71a347e88172887704342aa835700be4c043bc8401196618a20fdc10d00be0d5c45181fb274630ca0fdc05f215e017c45181fb0b6205cc9e7873c83f7017c45193a306ae043421f92e309e6100465993010aaa31cc8a2855d096a10ec09e8165279e40d40f581d501e2307c61c8bef131a3dc47768bf503f530ce21f8c33171616c48874c17880210fa451c10d00be05cc4519301190d2e165c28eec971710249c648df97de4c241b941fb982e07ec08a85cd18f10d5e1ab817300bd228e2e987f286af0d5c2e9836f0b62017c98093cf0e7a18a2414ce7703063c8239ed047219e2e2c03d86a5044a228a1abc87705f5043602f817300be31ec04988df0a92174438c875719221cf41ab8c6102191aa64e78b8517e61aa44144c9180be237c2e88c7b06ae024c38c854918c21d5c64887390219324602f88df0ba20d5c648871922821d0a648c5490656402c8ed940b28190d5e02f88df18f615249f883571d31321e1b7862898f7237c2e88c7b0cae3efc90c8c838a923a6263dc05f254205ca5f3c0cb01a2368a151c2a30061237e02f8719215e522a414cbe71dcd099e46b88df0ae223f202fc05f105216c42e985d104ce31ec3ba87571906134421f91dd25922fa2641cc610bc131fe76a8e6505ca3b3263dc82904ce057c2e885d30b62017c63d8c7f23ba10fc25ec4d1097931fe964865298f71d5c38c854923b619842f04b25a08e2c92133d1491052174c13385b11959099e02f88290ba210fc20085b10ba6099c7d78c8718f603142ad81591052174c5f44c77877629ca133c43f221e10042a483b119064e344c68dcf1dda39341338ec484871a34121867098a704fc0a48e7c986300cc9b24b9b98fe38b41568e2096732ce4268843e92af1d5c9298269194120a61b888288ffb1ff4a744091809e494c04889569053522c38c91490fe6161a3bcd40d10521de25cbc68d04ad2bde0a0814d1cf92b9e74a8e770d523a3a4d5c6a91eb9268e07680e52431207617682e51e6d11b618682d4858f0634759405f80be0b1c1b893cc858f3a6402f82c70ba6152c2a3846d22920dc41c68af70ca5188e23c8cf288db0dc41c742c780be49cc17d407781ce01da125c9cf0de205e45cd893d0d523a5202fcc910496057c02f82c70aaa16c42e992c90242009481c846c858f0b1c2a385d304964b2402f815f06ee326432945878c463a7c732818f1dc10b1e1258c9102be157480b910d17a64b2402f8377017326344d18edf1cc6063c74f405f8496057c64889ab0eae0b1c2de85b10ba6017c204855b103a53cc2698ae680bf4b240af8b970ab610042c3805f01712e5e96484d1195a161e4e786f117da161c82e87b90356314c1ba8c308b0f292c5888586963b134c2884ae78eea1442163c24b192226ac6398ca1058d292e6de8dcf0d52372a163c55509a631cc0af87570a221fcc3ba8391058e0c5a345c6cb2915188e3118ebb0306396a311c17d22090dce6588e308497324465583730aaa31dc63d85b10ba61a2c8c5824b207202741348265004e00943528ae7208e4ff40ea898d0702188a125cc9113560dcc2aa85d31956092ca2d9149172e30a458e8a4b1b5636cc0bd8da08d173a641b9c3730a8e152c6559149193232ac1c2846d86ee194a1b9cc9119560e144d58c7305f61bec2da91490ebe462c351865f0d163eac1bb8381217a1c7c4148373111e11b4132898d0c45118e23182609957324465a89ab18ee462c2aa85d32292))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cbe0c881971cb92c8e74f8df503263b8258ec17d02f23a0a57fcf5b03063a4a57ec51b227600c2525ca4b15550e261b6828922320e240dc825095db0dac80a4ae39136210c44e90730c4e221436d8c3c95af189c4424ad595564dcc4f644b189622efc1b58b4c949728241a389ec939f292c4e7834715c5292e5978b17068a2b524e7cafd06822ef24e3c4c71c91091e12383d28a5714ac2928a72935303a44d493ac938703e416b49a9a246480a4c1ce9b031e39824bcc6cd09ad25565228a13068227da49fca4115860d144f9493586d60da450b4489891a122440c44e789ce2902499c9e106ce277a493c6770cf627da470cacb11c227e241dc07d10751dee3bd85c90b963b62484c08f011a217246fc15116f91fa68b186cf1f211dee7a985cd1db51d9e20b8b808eab0d144c446a9868a0d1c4fe4539948a14e4563465f9b22172c68d449b8d26126c2b5465d98d2260a188cf830f0625e2187c311061d06de0db94ce843b087401846538ca61972166c1cf0599197677585cb1ee5194e2df85c31dd118567208f3505623c1226fc4df159117ce5608a4115ae28a229ccb911595144651180131475137e26f8a828a03043c11485f30679137e5238417145d0fbe00283ef07c635fa264c7050dce4efc17b9158890341049bd43d1809e0154235432b94f2279c0e38a02861f0c3c04242d985320a5c58540b998c6271a02fc05f017217ac1c08b01131a4d0a05cc32b01721bec3aa82d909fa13dc28884c9125d0b6619580b909020b6495f86fb095614e43af84df0cae19744d4850108d102e6240832b05b2017c13f838506ee0d74019835b06a232e48c6861507a213fc0b980b88c2b2aa49da8bdf18362ea459187cd15d9120624084fd1f561852264c6fb0a7213f43aa835b06a24afc26446158b721206195861505b2017c1bb92bf2562120204ec09d04c1185619582d900be0e1401983d10791184e0278c968b830b8c71c453d84d6098c30a432b80be4d9429e85391932017c1bb8385065613fc31443d187a23b9c2e18f6e87a317042e68eea8657017c1bb838511cd0b6616c832b06a205ca195c32b05b2017c202909512bd0cae29e936485b3017c1c2837705b20d5c63d865285b3017c202922309fe056428182d9270632dc2af42d980be0564028893f0a0a140c309896905b214145a084d30a2214ec19542d980be0564028893f04161014147850309fe0ddc1c083d1244603bc16c83610cbe24d460f465f8eb2140c27f85050cbe24d48fe93648cbf104c21e865f126a0cf216cc2d905423f92218c1951bdd10660ce819f1bc50f2e1e58419031e064c6f144199bda066472d43cb9c0a3a1c0c68eba86e729c45368a330026286a190c39707c60f2a125c41917d50256149856101f20c8202fc05f0bd6025464a86350a7600141d2843512662f5204ac05f000a0e9420289ab012a09dc02e8602834f00141d2921f00ba125204ac933000a17ac6a38d1b268607fc0228e0d283a170c0d3857b0afa365448484fb1b01017e02f89ab012a450c8c5409580be0dcc4d5805f04960254935853d08621aa42828b53198232e48ee8a5f14ca349c53746a984960d5a267caff0ecd10c602f89ab012a49ac29e84310a0a330426782fa8863017c125835706e744d48ff8390849726ac02f84fb19722e2c2dc409580be26ac65d405f80be09dc4d5809500be2f5c65f8b5309fe14e425a84e3124e487c5ac8441231a10744e18bcd1942494c4c690aa812b02544aa8cc4812b017c5eb85391356025412589510d510256074921f16b210c4209918d08b60254195c98d1b35017e4d5837316a613fc2828bd70a7a017c1bc90b717861dec43280df08d6297c538859714c9017e4d5837316a613fc5eb84b500be273c5f688650b862aa465a818b22be05cc46f832b0c5e3d7202fc9ab06e613fc02f8bfd17b64634659898d1eed017e1b989ab17ae14f481b84ff16a632dc282853d194252bc96382fb0d8e017c306898c86e72f5c52583790706331c5e180df1992254457380c706e621940cd819d1c090dce57384b509c613f427d8b1d17de0dcc25d91f90f4a1ec45c78bff050207f43f44cc995ce1bc40c6818f1c09331e5258bd70a7a42da525c9551496331666389ce949725545258bed09f613f44e78bd7096a2fbc57381410496254458e8373246e47e43d387b9035617347b881ff17a12bfe57f917a92ab2f5c29e8539198a33240b99135065a0e4447380e312aa4ffa664c357198b26ac27e84fb18f62e14888898c98f711745fe4bd7935621c463d8bd7178632fc63d8bd71356273c1e485cd1b121aa25ebcc7b1356331427f815910ca157c2008bd7202e273a5ebc43f0b862aa49da8bd6998f21940c28ae6998b31ec4d588711786273c1e485cd1d1e05e43788183226a3d5263dc9ab080a157c0b1816507220564a60918d226a0d5c22e8c7a99831d5437d92c6997f32d45e6c105235d133e0ac8505087e2f3426792c697af2c445eb4cb7a57e1bec24a8cb7194532e68c58cb90c6932ee31a918b241e32e6104900c996f1d7c0719330996b273c378824b02fe13fc4324cb399662ab42d18a94996716342cb8aa0928b03544a2477787ca1dda08cc36702312f2e33e8bca8f0f0f9c3c3416d86ca05b2658c13f24952cce0728b32971f04fc5c74bf186b2) (ReplayFast.packedGroup 6 0xb541298c8f192d0436a7380e9808a02e407680e9080a2062074c04502c202e40768813213d02e605c80e881df07f44c240e9800a0e9421a86d10dae329a03bc04500ee058c4d580e90bae1014076855716b61fda074c077017319647df8005074a10d417d86591f7e00141d28435190501de5a18045808a2c0402281df0d961b0c0b2873f042204346a1807701de421403a8971000a0e942f58b07017101de186825903be1cfc03b8d1b1b32361c2e688a480ef077c0b286cb0d86011439f81a7021a46f42a68d4300ee03a212cc1df021a1b0c0b280450d9615042a485510c264b248f787fc81d30964074410d834e196436181df02ca011400283a50d9619a436c85ef021a0b6c8df87f7087a0e9c03a82cf29ae3322167c045059e077a086c1a70cb2077c022821102ca00141d2866923ae043421c8435080a0174456410d808a475c0d381df0e7e0434a0780e8821b0a2402240e9800a358c6cc8c8d0be234ba02ecd6319860acc6974045834e0e4c18681df02ca011400283a5086a017407481a70cb21b2c33586d11f8e094c64781a703be19640228005074a10d402e80e9080a23543fb810d11962062086c1df0e7e421469885eb0bda16f42a091a5123e0fbc68d88dd1985011602281a70cb21b0c086404589121b2c36183c70e86077c002803b0bd617b42de8541234a0fbc48f90851a62346c0228c1102824b2466e44898fee1b0c32c81a70d150f1e0d3897703bd069e0d386cb0d8641442f581df298a069a167c551059d0e9e6628004859f1fdc00285eb20c236641d38cc2834f077c49584050cbe26ac36586590d863efc1678743034e1c4c3fb82fb2616007c24442cf83be24ac202865f13561b2c39f895702be155c330841d29aa260c2f585ed234a2cfc1678cbd02be10140d384411b02346c00283e3007601141e3814d1ab1255e32c8fbf0cbe325a495c005074a10d4330cca50cbf077c49586610ba2432c32c8fbf0a9217ac2f689ab234a197a495c005074a10d40ef8549194d2376002803b008a051c608465f8bd63a645bf8c77091627547f68956874f131c49541dfa9ce330400283a50cd21b4432c86d703be10f432f8cc883bf19640ef86d10dae25f446a83a701d2057466086cb0d861d044658812874f330400283a50da2196436b8435193d077e32f8c0f18be3304002803b0bd629dc55188dd154a26f41d38045061a42146088fc71412288c0ef81c51a41333e286813899930014a3c8a76998b239446883a9118d32f666294df03ee349260cc4c120cd303e65e92c2937b00141d289bc97f730645fd8c23089e303a663c20f05a93316a6f8d3c99831b2c2f586c30e82177c8978744997f007c0358120997705cc8f28fe281374034927809b28fd08ce6e28f0704663c8265ccec11d22063c7ac4c27828605347324b918a36136a5a2cb9116892c8e591818702fa37b205dd1b70176503ca35839097cf075c1284949984e2f9c4a4481d9e3220747434cb79e9617247a44cb590e22f0a22dc45b0939328601381d2993b03ac5ad4c99a3c216d2246c68d091a42b264bc7f726c932560728bdc99271c8464e8942966b0f5459a49ab8a8226aa645c037007639125f3cf3705da3c525c5cbe7171636ca63dc4ab186e455c20d4c278286309a635c5c51e51316e27e8c5a98c730dc89e451989561462087c4b3054a043a62bc43f281a3144a0c4c378d821b1428b4c2785c62522609c0271f6d2c863939454936326c43038664824b407409249d387e212144e98b208a8715142a180848c6318c46494291a3ce0a449f84b3d967a389c1568e3291f723ec613413387e20b2a092d0b1024a46f40994b2187e214ca58ad1f315811c4e0b2855689e31c4c2784b0b96422c5420b8b0a96e7304c20b8b7287bb0f7461b498b8dce262a5dac585292d2dc65b88bb48c6718cc5db4c418b7a0bea2fac6750be9126e253849a986f412c1ef4c2f8d2a18849ee4c0b874a497a600c6a104f10a46148949a96db2db46058417185d2d7e600841716bd2ca60e0888f8c4e2ca2319c01316e918ae61b862b181d0f3e90c843f111e43321dec69f079e18c4a2741e783ce18cca04439d873a0ef260fc9590e81306e30b847518ad2dc65b88c4097ff005c2ed400f852e003a5fec27f28352c0e38d8b02864b1b9c14b832497df1a7ca04456b8d9e1d12192c3250ad52fb6256913a92e7189c4b94b639e9639fc2758f4c88970f1422543258ea60c924ebc9d716c51b5e36586d697d718841834bdf8e2e0a648324bd78eb2322a4b2d42113dd0a160fe82848f971b6c4b24047808e1f2a5eac6630cda11ba5dfc6f905ae1b3c3a149d795522f7c9ad424384863c821d1d1a5111e0e8a4c1d0f1159e275a39dc9830e763b725decb2f1d2e06747274a678112299a5d4c037226224a25c8c1f303fa3c4a5c5cbe7019237d24d8c3fd20522b3a4b2c96506790b0e63582c304a11b5e36186d90dae26c25c0c20d03a52d665ac8b53031e37823c7c21b0f1d1f460fe87d096fb083c59c432fa4920cbc115810f006103de76180f71e552d660c98b5281ef37347258f4d1e7a24a48d180f69103036c0fe888093071cec4c14b539c063adc0c68e82969b100c5674b418f2e00a49ab4b1d963a05f49f14b1d9d6e061c6f5473b963a2e6472b818b1ca51cd639d87350db9)) (q (ReplayFast.packedGroup 6 0x1b9c349870f0c4e071c3e686b90d7e0ae444785f503fa0a0c25447918dc21c14a36471586de2b748b546bb8c4e1c149be829d06c6221416840438b2e0da41a1804311b6222c44c8f7c8d331c7437b84ab0d9501064d780408adb15cc510451194b20b662b98a9c80830b64051804114690b66019800f06320b642f942e994560ba455942d98066003c18c84df091a0b6433485730cd5112e00989fa85b300cc007831909be3ffc85c833f0dbe49dc349897d091a128c22d836927921fe444c82d90d75003e88190bf001e14440198a8b144e29ec37d92bf2326295454c89f1081e129c2ce8169180e05b2007c00f145242fc2b6800f0a22112c00b88771436287c34c8a230b6205cc510816912ed1a66292817321822882225c44b0cf61a442b685110432003c2f28753143e1f1c4288f7b082228822b6c00f0f21112e0078bb313bd003e28880330e2a003c7d58371218642fc3608585232627cc4fa89e90c42105c4f392bf13c615b422589e48adb52a44f6856f13d5003e28882190e2a21dc01990bf0ada1a64411800f12fa4afc526400f9f561b0485f8033094e003c85c94ab14ae2964524852b8c42113a007c5110ea600cc48592bf24ee29f453f83c90a56003c501490b8066295c52c8a51002e149431086351ee9208e53a92bf149d1a6685f851104321a64542851115361d4c85f8823152a0dc40198017153a14941b28f589047430c2c290bf29562a1454d899914c51a663438371043217942b7869913021fd40b646998d321a4453594a9154d15b686185851f561b0485f83710ea621dc01984b5082e25f456090b914b2266453694a90ada2a72288c8770066290c51f8a410a2228d450b899507922da448d887b217e208c51c890b12f9265643b8a3f00661444a5593e5132a25f2288c877142e21dc051919313c229040198a430c4249cc85e833f13fa28f417b851094f72aec513841714f521662f1862710b12c0617b8a2e95e306c45f446858d0a1d72192c5490a6e147c192801715362a345608ab1094e178c3719473148228a42ce9154864b14dc2a4845b0df63e2419f832515e22b04349947314861fe454e4af1864a1bec7c4833f0a6e147ca3980e115e229de53b8a9a95e3470c552ca970d6e28f2192c5370a92116c37d8f89067e4afc5648a5d135e0d6c50a8a471526038455084a7081e2cc41924a77958a1adc520445b88b62a4c3848ac8879f122c2d89287079d24467c0906d12e5198e2458413114e11bc9d08fd30cc6199c488940c92471a4c491421d844208724aac5ef12a9109e21684270ce11cee10393fe8967510c53e44539eb63b840c28e8684cf1cec229826684972de46248417177507a625981e9049529ce60a8bb71582105c5ba49cd96be2e821eccff907f2301482683d8937b1c2c8cc49a990c21d124caca41146a290c51f90fb146519a63348a30930b19e434389f29307105c5144697a11a1a5a4beca8f143e29cc20b8a3692ef16747614971a8de218a4abc02521cd250e93e8a989277041481b90e721a524ae6488392800b001462d47d5800a1f5248fc00517ad1cd60028734859b00141664919800a26a248ac005282910ee002843a88c700142314911800a3082081c005020509be002826e8493001412448fb800a2732430c00510c10936002824c88cf001423348dd800a250a265c0050995178600285e088a3001422848d5800a4062284c0050a11028600280a09197001492848a5800a2462130c00504c120fe00293109027001498c4123800a048a3fec005232d1fde00292548e27001492946dd800a3f5236cc005242d1b5e00291fc8da3001490144f7800a13da338c0050ce11b2e00286dc839719dc0e546c3800a1d6482c46a98e0e30ba34dca83091b123453f468b96da2ec22f5c5eb158112a625493048d0719dc3418a568cd74d8c54e46699432004c52c46618b462a6232fc7050e2228aa32ec13b0272009403c80c4847f0d3c11f901e8cb323ec5604633861a20fa309c34d123917c61b592b68bdf1aa44f0834313b917b62ac86288bd718cc623456b86e21a9414480bd22ed14b6002815d22021cd2290c0050eb224643ea4511852a1fba24dcc61207503860708a930b3a2a82070c5a30b522a1204ec00501c20272246ca1d002628d2244d15b12690a4604c924c801f1794310800e847f0db48ad834f052208fa133c73b04ce2ef45cc8e528897103423c844a88b71c14a34445383162ef2218c43108a6065c0c5819f1bc9114e2188b1d1d36064c6f9443188a6116c2188e9688b705fc0c48de688a72c7476e443d95e2291a21cc6930d3629aa21ac6c70ad50fbe1b18b2287a3122c62b43c78b36126a1d3c16716b1092e1e8824a8713313c48842eb8baa116a167c0b10919099e0bf8b2e847f0d3c1c441e78d42079a0dbc23f036d000e1f5800284b30f9429041df986e114a0dec71705d5069e275852c821b0e145a840e9819e24ea05ccc39122901de36781bc80331a1400c405d8b4e2652002c05d000a48ea03ac5111551017600294f2808b28fc4f883451579001602e80450172175c32c8fbf04ce001202ec6c30d961d14002806b003e01141c1830d1f8e22c408f805c800b02e4022810d0bae058c07480ed080a021403b865911aa00141d286cb0cd61b6436885eb0d8601d43a1820f0cba) (ReplayFast.packedGroup 6 0x108c5998dbc856b05140948d4b17f20ad42118186856b0fc4297883120ba2dac22091dd28fe36f404380a8849f05dc01d81bf0bb23c9c094824f17f211949aa947f1b7a021c99c424f8b7a05dc01d81bf1e5217640558e31000600347918f2707e20514754879920c614bc165824e801b3c9c1f88145025213049a4852f001a0e5c5fc88311e4a4d5482e8dbd0e7a4c52001cf2707e2051475484e309da3c9415a8dbd0e7a022c21180a90f3e20941278485090e3c8c22084c1110e000c1ca93d31e590ad62768f2502524d545fc40fb80520e8459340ab80763aa407d84c301563ca208bcc9b096a478a07dc03b1d5204fc07d81771e4e16f408a87ab0f3606fc79485d907e24bb427184ed1e4a093c791841f133a36f407293551146045c4cc424fa5c606346fe41bf80763aa4055c5d3179d00ee0bb8f27025202ac0df8dfd007638c409f80f3038636f408b8a1b049d00ee1d581bf1bfa02ac01d8f2302ee3c9c2de93b90f3a133479485d9106a36f421180e91e4a443c28582b4875705dc79381bf114637f4055803b1e4601242de8441075638c43ce8f29106a42540a283f11b7a00d421180e9280e3c940f683f713010eae0bb8f27037e37f4055803b1e4604a46a5813f01e6070c6de884d022e10ac2198a1b08de52cc2ec866707ee0e6c36e853723c506fe05581771e4e16f46a5871326ea02646de844111de1cf4718813f01e606fc79283e5038b108c2429459022906fe0bb8d4b0e264dd401d8f2308ca118479581bf05e61e141e780e0837f00ec79183f702ee10dc99f40ab80763c8c0bb8d4b096a4ee471884c31e52174c20080ab0e264dd435383b5082610dc45340ab896a4ee471884c31e52174c21d8f2a80770e940558c9b015638c4079813f02ee3c9c09485bd1a960f7c01d8713000236f201dc12902ee3c9c0558e31027e03cc1ef81bf07d600ec02485bd11461214a038821103e07b43d4880719620ebc1d582a9038a003477b922d03ae36f401591ae87bf11049ba8dfd088e3cac0e18dbd022e286a0e1d1ed26c102ae0bb8f27037e0e9402485bd02b64ee407f8d8f096a1be43cb8f2b0ba648847949107106a05cc9e784ad028a40d46de8dfd114603a479280ab08820f7c95785ba81570fac01d8485280e208440f81ed100e41741d780ab038608b40ea8ef68f2f23cc21dc19b1bf906fe20e8421034d05de2de85d50bae3cac79481771e460fb43f341a7909a36f20bbc5d51e56175c79485bd1a9620441cd81771c62064421d8ea907ea3cb491c84570142066c3cb8dfc82ef20441cd85d5025205dc3e193570e4640748f141779bfa05dc0c68ea882ef2044076815b172a07b41cd80550bae3ca42ea8f2b1a964ee407f8d8f096a20a46de80350192069c1fa8f2d129a48e49928b4d08ae0284018896b037e0b541968176905310bc42648118baa3cac2eb8f290b7a3c941f387e7887638c4061c19b032237f47549375018623ba21dc4eb098603cc97642cb896a05f403c8ed127723aa4094819117f23cac2d687e728fd0ad621d8d8e83eb01e4768417da2be39da047c455221d02364c489f880f3069403c893d17e60ad473b81851e564e8c793817d01322b740248829149235246a28bd118220b2c0d581f51b7a1ee43de842320ba204496f80a9090a121c33d808f011a501434a93ee83eb07d41388f12859701e40d2899517e50ad66a58035030f1c4c6de417d87e20f941f58f291e4a3c8c062c46509f6443a03cc0791e5606240bf8dfd1d5204148738099034a24ac0b7407994aa3ca403c81a502fa3aa406285cf1e4e4e8c6fe81871e42439c89a8392818b295479480c509c61434792915f1c6200dc47683e7009a292415a84c3059523b606c80d101963c9c6de89b91bf90ad652a80c50a1e01e415a8f1d168a080457a8f2d11da04d43a29436856b01e4873417d94aa03142868f2509c6289c79483e70b964bba062c13b00f329547948a49005a009407880fd020a3aa40bd817d1bfa3c8456e807908ba11947938f250b9e013406292ad027238c4794808104e22d1498284b507723e5a062cf2907e2110407e8e3101e200b427185ad25da4ed425a8f97056a274a03cc1051d5205ec6fe80fd1c62009452a8f29018a01e40718f270b9e0fc457dc13909c64bba52ac89514a92b7606380d9018a11747934a5582b23cac0bf90371d5129260a081471cee289e8af8e30932b352c389411782aa39dc6fe81171e4e1754127c19b1e55045e03f85bd02aa39dc0b18f2902b638c40b0813d01ca37f408b8f2517f2213420e8994822f3ca471884c307e2228c01b8f1d1cee015c5138ef7149232c408b82a91e3e3ef41278ca094930fc478e87ab0f5e40bc41b8b4504022bec79687251361289e07992010562336a50dcdfd106a38c4426841d01ca39dc45181b10b7a174c79484c307e203a47928999827e03cc25d811503da1eac3d78953172a202441b8f2d1e460ebc31690668ee705443b94995898603a24c0c1af035a0212227ca3f174a2e9c2278b9e92fb130c29749779bf60b946f1491b8b5e176a485c12f137921de3fb8fe490d32f6c2d88bfe90a304bc85444c781e6131c08a409fa03e4464144836d013e512a411c7f702751fe681d88690b0a43fa3e6c01722c91afe38e89ab0e8912a60b484a50b4605aa15cc2970682))) (q (q (ReplayFast.packedGroup 6 0x397ca1b918c879f463480682090a82462a1e6c4b50af60f221ddc6e315690ed637c896b0d950ebe2b087fc875728842bb8a1887432b341a28b0c86bf1fd444e91cc86571d5c35283711202086c144891708ce3164129431b883630dc2558aef220d0bf62c8902285971a9c4c942b59daa3abc0bf8f3c849f3b846578eba83eb037c5ad41c589922b0208bc033001e2ab403a803307924afc52886fb232627b4343800f155a2aa41a88a23154e2a8c08b86bb141106fe89991b50e421fda0d3c8770a0a4522096c53b002d048e20783c6822f00cc9e58aa882131bdc2a689a509b24d9c5c1938081870554055d15f026a0a8416b40a58d8225e203ccb3b022900ee5278169146100464ec8aa10b4229c2004c45d06e216e2001c0791da2042473b800300122fe4754818f1e420df478e814303223cac06f80491a96405c1bc8b5b17861c4c0a38f1f1c623ca46de8f270e7a0fc45d482711689002603c8ed1021239dc0048f2b033637f40618e3101e60674790837d1e3a09c478982e5168a0de40919246801301e476881091cee352c0048f25002200ec25a80a51bfa013c06f871326ea4e8c04c8dbd08823c9c39e88ef07ca108c718813f038a4bdc25d85c91e4607b47948163265d029601d84b500123c9403c8ed1000602947188cad089236f479383e508464d843bb87990b92201c79486810f3a3c8a052c0791da2042473b81991f6a3c740a18f2106f200ec25a801100123c940018111022a1eac052884d015603945e1841d1e4e3ca42e480e88157024c5e487be814b1e6c01b80791da2042473b81431b7a0224064935f163e4c54055841d045a00fc79186431e5900ee03c8ed1277238c4001914326ca00cc85e8bb3196a076c7948ef709860caa008c0091e4a01e476881091cee000c00880f3025a38c46568b5b089236f406f8f271bfa111499a88010f46477a004c0791da2042473b8003133e37f40528009002203cc7188cad16b611249e18dbd1e4e12d401d88871e45029603c8ed1021239dc4cf8dfd03323c8402a8003014a36f40728cad109a4dc4049837d1786450c1bc8e3117663c747948f1f055e4d942bf87bf0bd23c9c2e48a08814b01e476881091cee267c6fe81991e42000c0528379022e38c45ad8449278649cc644803b806a01e476881091cee01240cc8fb51e3a050c79380c926c21e6459b8f2d09a23ca401d84711689045e088811700f23b440848e77027e000c08a81c30f563c9c3cd80ed07f211549c7935e830f26ac8a4417d81fa439a0a3c45d10ad04260aa81091e4e000c85b41378e3a1d147bc886a82470abc78f410982aa000c0d8810906f23c840068ea901be064c6fe4109801a3aa48af8e3102aa06940018f1f0212212478e814912521e944068135236a00ac27181370a1a13fc7928f29009a0f9c8a181b1202e031c06f812317520f349a58b44826f05540068ea900063cac0ca81cd1bf904261c58f211e3e003475481550006352c09a91b5020e042419b81370d96324c4308505096231ac79541379e420c6c05141239bfa110422384451e564c5c28694a080c30944557878e8077032401a8c1d26c1000e01d80031e52052c0be8e30800700ec0018e771a96048c768814d028e3c7471880fd00c200ec0918ed1000639dc0a38e3101fa04f409b4123830e174c65581a50076000c73b93bb02464b249568e3102923c72091c03b000639dc6a585370a0a13e436586f91f4238c40a488491e39018629b850509f2048a01dc1f500c23ca40018e770076482c754403b800639dc0308f290076140c79284f90a7e141429b84e30ba63cac2eb8f270b7a352c0ca93bb1bfa1b2c37c8fa11c622d2c79191fb1b7a47749d390bb076905f6001817c80c3000c73b8061144d05de2038ace80c307d4030851f000639dc02885bd02ee253479683f5034e138c97790e91d51069e00192ad1ced05de0018e7700c2055c2de85d51e4e0fc40bb8afb1d5105de2ea8f27000639dc03084c3291a05dc2d681a680c301848e58ea9030f061c0fa41a7a6ea228a0c3c003001a39da0bbc0031cee312c2718155020a16f42ea93170b5a3c9c9ba844516d6107421181a6816f1eec17e944880c307d478e81771b7a130c2de87af106e4e6479687ab0f8a000c73b815501ca01840c3840712da2b3c0f6820f1e263bdc02582b125c24704791822d085e02da0c3c0031cee05542de87af106e3c9c1f8897d09c604e2030cf1d02ee36f40018e77098616f43d788370ffe352c030897d09c6312c75481871e4e1c4c45141878b7a17547958581083a4c9c0ca8dfc82ef130c2de87af106e4e643ff87ab0f8a1e6c0bb818700c20344064897d1da237f427185d516823cac2748f24830f3cb420380031cee16f403c8ed102aa1754076896d001a2b3c795820f1d523c4c2b18ef70b024b442c182b125d2109411b8bca82ef1ebc41b87ab0f36147c0018e770b7a3c9c2ef83f1084605544be899d09c62fda055c2010f5900ee00191b51ced00360829132800707d40bb8f271a96000c451873d030d000e2de8177007606fc79485d9015638c4001800d1e463c9c1f8815b1d52093c79282b5096a0b2c1d0835f1b7a00d40458777015237f43cc879f009e037c83193a5104a1e1c0f684870c5e40c4796435f896a056c0728127160a0d7c1dd43a1883a) (ReplayFast.packedGroup 6 0x42f49398f89176626bc051835b105a19521adc753081a1a5433c943510b208644f34351867e00cc311840d0d2a11e4007835106ba0d6c3c3865513c227f43968a3c8cab103434a86790caa1a542d5836923921ad44b2835e8cab1d4c4fc8a15156e08642f1865512e51e1e52189f514222b24559875304321db43fa94908cff441c7f385188c4733cc53787870e4a188c1b98cf3135e29ba311ccf3001e29ba23cc62308f229bc33f8787806629b233fc47914de19fc3b48725135e0dca33fc479001e29c2158c1171555018e348928e801701240fc82b10cfe044c03187ab001631b23bbcda91b4606046d945538e861d141078553099a02141c94771861a15249178b030fd21d2493780a5023a31a4107816e8e7315c454e47358ae227aa395c6e3152628dc1b88a1f150a05cc8a346e3951a1b8c502872b151e28dc0198a911376287a395cb2b22b628143958a910ed203840598a88808351cc020472d8dce189c0e385f48dcb2a14543857115211b8e3718a8f22b62caa371ca8922b600cc63b830d0dc62a443748a37143e46e444e90730dca2a1c9178549160602946058a8a8dff1bfc395c033151e26bc595472986d2006237fca910dcb15c454246e3965600cc54746dd92a22cc468346cb95961aee2bb8aa08d3b12ac18d805b05451a1e3438663935e198a343c931150519b60198a108cc72a0c498803309bd027e1a7809e8c87167437f43cf8b5a0f3c954460f8c1e208a318c5850cc62752307d14922be486a257c4af054a1b2a2f4c29322311206a48836909010ebe4fe8a37075e28d21cfc4db073e13621dbc00f147215dc522413ba592452409d813909b200b404083b68bcb0e9446645158b1a3b0a092c05b02490a3e057828e8a232364508441386d226da173c5430a22179417389310b5e1452173c2e70bca17a438285430dca14443ac85370a3e2a6c209860f0e5a1ca417a862115321c8c2f08613140e262c510460f95361da443d86370022525a209c7050a861b9429b851f0b5a005454c86210e523a64441887b0916104c42a86370d4e1fe2173c5e50bd21c142a186e50a3e183c56186310b5a005455e862106961ca487c887d0fb60b9c51646318a8617a438286e50bca14443ac85370a3e29bc981889b10861cb439482f50c422af439185e10c26284c4c58a2c8c1f15d42a145e98a82179456385430aea2a722f2c9af0a23144494585370a82137c2f986930cbe0f3c1b985e50a3e42f45d989890bd2183c8e1888f0b3e071c585460f944a28f441694a68bd3290c5159321294d17962a085112516150c29c85dd8aea4a7454e45118a8615042ee8ac11486144454e84a50bca15d456345e58ea62aec2f2800f24ee42e45648bb314221b7c3868ab3131a27d414b928c8a2315042ee85110a8517762a185dd130629022eec5430a6e15042ee85e914f6150c2ee85e9082e1b9428f85e50e0e1884318872910fa183c516800f24ee2a844df8a148c631c1c2a185dd0bd2105c28f86310c8630ec516800f156d190e52d800f14b918c631085430dca147c307c369069517a628f80a3148a28fc38390b9146230ec51e45dd8a8650f42a184172059150e29b854327ca2a0a2a1c5430a8214dc53f851f14f22b8453e45838dce1c147f745438a6e0dac50e401587aa0052296c36d22b6146e144850b89721c4c030450188ea18dc5da85d8807b087ca0f803d106a4ae227cc5490e36263c25fc445245d09f638e827d097d13ce37c8ae289d30a6418f427d89561bdc838852d1185042e04e827c803b007408543b5803a0ed2084c01d0211133600e8980843b007410e44c9803a228225dc01d172112c600e8630895b00742a14473803a307a197c01d065d11c600e87ca88d3007457e430f803a0c3a233c01d0a01118600e8c80888f00744a64445803a257221dc01d11f110de00e8a68886700742f4442b803a25ba20fc01d12d50ee600e92fc84b7007412d42bf803a25a2147c01d12cd05d600e896282df00748184131803a258205ac01d12bd021600e828e80df00744ad406d803a2562035c01d0a3500c600e803080d300740424055803a2062029c72b10cd01465f08ee0809f066472b40238e3a26ac8b140218d26305a00fc7b10f924874098401d803e23f40078033003a0d442ee401d803a007c47e8023009e014403792731ffe234447283b9118e0ea484a8c28803b007c47e843300d601a4029801d0046013c036806f06f20dfc1be92731ffe234465f88e5077202d446383a9057e05d44568021115213cc30781c71b6a3c045338eee803f01ac034804f00a2007c45c842b003e10cc21b841f00aa01441b685dd273e408c469401f88660db40358069003e0074027805102de2bc400f801d02de013c0288be908660d8c20f890311e21a4c46084370ee2226446d88b100da01bc2e9837d0bba45a48684437883e240c2d188d68867013c0289095079510ae0d884ce883f23c47d788f50d3a23a4348875b00a6013c1b889210d4a09cc13e88a904fe08944e88bea87ef1cd482a42a3a436136417985128217042c151816e87bf16ac2d08c4c86971c1494d82d084133b8475d817f1eb500561e7918d002a4034104918a802b1a7c8c6900d04120f7c1a581590e720fdc00a8473034d0fde234866d11a90f7e8c684ab07be26ac9d943df89f2)) (q (ReplayFast.packedGroup 6 0x3c0a02cc059016e03c46e180c901aa034c7008f491e3e117413685d506fe32642dc40f1816e01640aa8d65075a1c4c2ea8e01019e3d2205bcf4b01e2370c8af8e3d09860fa47598e3d01ea02dc799815104023d1c02683e7246a07f40fc8f1f048e3c0a100c3e91d6603d402c80e5016e3ccc0a8815526aa0c8402b923503da08044a98f4e81e302dc7998f4b02a20fa4759805902aa0afc7a3850d06424c5c964802d01e238f48f48f4907ee14642108f450aae092491a43f7806a3ccc7a58151096a51942ab92e304924cfc7008789083a4e4215fc3e91d6600d405b8f331e96054402683e7057e40bc3d5915f239638f215fc3e91d66022c05b8f3300b205540fe820122be092478f8f4f05620afc7a443e9801a01621d6c095216e32da0c9c8610df21b1c3608507040e439c66783f700564d1a05bc0b71c0201641be8f4103260cae0068eb2816f01646b280df0e2624b48af8dc30baa174c71e8f491e96108c0a584c3016e14642d68c4b1d650ac67a29465168d02de02c895728fd016676b8059112a172c7a5405986564ab41f48f4706563b5c1d68f33029a0ac47a58321085211949718b4123ba4b247a294651e92370c05b8059128910a61f48f4705623d2c1908ed706560eb402b92c9016d0ac61f48f4726023acc1fd832b1dae05ec97882b11c010fa644a832b25923d2c1f38ed7009a0cac1d692ad016d092679981f9049102de7a58e3d09863b5c01b814f18223ccc76b814f035602dc5ec424984923c0a195d15f09fe3d2c2868f471dae0eb42e58e3d1e960f9c76b814f09c60caa1d6c0d901a2032c7a48dc313723802190c3f1036a47a47a44261828a13b47a28f4f07d200d402482611e3e11841d686091006202c40683210bf6189478b842900cd11860248f4f1e8a13b40a282611e3e147c1f4803508c22034417853128fa18b43c080d1070e3b5a230c2611e3e0fa401a83210bf6186c30f8f17233a10a613280c91c0109861f4803501a607fc3c48781233a201440683ad0c360c8206bcd6501b2035c0658f491e3e380499392ff0d1a10a413042499e6635940f981fd04023c5c78f8f4f049200b42304557809a015c9718f468a37051c70041c19c7a00e40e08f3321060b4c0fc92f5115e44c2150c2a105a911864e0930704920a8408d82d6836b0f9c1f68f4707363d1207ec0fd036a0e1c79940fd81fa03fc1328263079506d617a8025005a06d4105846103ad14663f591ea895f05340a08ccc858b10142eb82c4854712ac15144a18baa051a23cc4d127710e7e2ab871d0abd06ee1cd845724724d1430381bb214219c2195c83312f9084e109816e856300b4975423fa286405c0aa9359226505f65a98117822e06540c88ddc822f379c0cd8e52812b05f41588117047e2b5404a423f856208fc04ac09511164224551409580ea085c1cf87210eae12bc7ce80950ffa3ebc1e4423f80ea085c553833f17b60cac096868d14a1085e10b833f154e01d400b84af02fa28ec158867722ca0d6455489ed0dc2086423c4217954e01d400b84af02fa28ec1588677042e27b48b2823e842f2a5410b80750eae0ac42bb88cb14a1085e553812d14a21a341958075955a288c388851902fa28ec5538693022e21cc32882992372226c158874d042e0d9c4208ad5095e0cfc55186e920ca12841448075152a0bec9b283270d1a2e5c543823d016214ec0e884328a33288c5518aa7155a05f451d91b911361c4414c82b10e9a178c37490650aca2a52257ca0905622a9c0be811718e230fc4458f9d1476288c1cf914c88f34f7c511439f916a05f61ad89ed06a21d6408b839f0e3a05f437b84ab0d3214ec46184af114a0a4c08890df1412292c3a389c51545016e38e84ab1186229402d439f86a2045c1cf894122924b242c79364873f0e7c5328a870b4e288c09783510b6a11e438a8aac88f3288c1b5836d1d050e7e1a88a230eb2045c17d93650dee0e7c2238a870bfa16dc3079022888f1bdc3ac871d09561a6429d88c3220e12bc452852100b6437c1d9807f166a18e4a26439f86a21a8c950435b86da44a41a787590a350d468ad835113da0d3c3ac836d0a350d465118aa9154e045c116915b1412292c17b86b9154508fe55486e12806288a0bec11726c90216042821b0d1a2e5c12980b103a201a2096c47906a204b40be835b083a0e7c2bb8a9d1442004c51c844713d60d3c8ad836d047e0a2480f884d00c1111e311847906a204b40be835b073e15dc54e8a21002628e42be8a950d2a19e420e8e9922b6281c1a3936b0b0a2754173869c873f11e41a8812d02fa1aec1adcacb158e28b41b591c91569072e17385da82fb0d6c1a8812d0d9619542a486f7083a072c46191070e3a152483882f302fa14620e5c6550a921bdc1a8862308f219e40e58a91200649f444e8abd10961c6c57441cb8c4615dc32a847903961c6c4a18a84839715dc54285490dee400c44e884b222a072a15dc97b088e0aea096c35b0c9204b432a87190dee48343ab841d230a0c543ea839e8c9319241a887d7158d192686183510c4611e435a8585081a10748818abd0c922a442d78c4105611ad623c86230d6a19561a886548d6b16142d7840d0aee2a1432491031531195620e82fa86b70d4420e8e9886a3003c16cc35100660d6c16c927314fd0d6e1a8862308f2) (ReplayFast.packedGroup 6 0x63428d8f4c800f002401e8f451052370c0038067083a10b420280ed02c601a40f6804d1cfe001471e813f006e01cc7009461019206649af84fb1e821e647a3837d0f524c7408980fd1e9d01ce0268e7f1aca4e8c9ba845f1e9a09bc038c19d1e81019e2028602807b002400380051c7a013473f80671b8600f421288bd1e8e13ec4c89460807b001c0048067083a0e94271804d1cfe001471e813f00e2131c45e87a51e8e203427d8f4d2042518401e858880cf01346b28bc90e26518201ec44108b2025c7a340099dae013473f81fb030a4e8c7a64007800e00242aa827b257e328a004cf8b000f001c9d1804d179207ea003cf4d009a39fc0038f4709de1b92003c005000e3b5c2e18216800f10140b1921301da0b1403486f703ce0e8a002c0b7000a3d240038eb30892019a003c0b7000a3d240268e7f032206340c78f4d1c023d042ea8008800b02dc0268e7f000a3acc01e80df000d00f601e80b702b601cc2e981b080e73d3400281c91d6500f67a583f1009a39fc0a280051d6611d405b815b009232dc01e8dc3006a108c06a93370f321e7c831878d104a07b4243806900e612d4297853509da18bc7a383fd1e9d01ce7a583f11b8603542118475196e001475993370f3e2094242844100e63aca074c26904e205240014073816e013473f9241004a0634a3f8e00807b0014759804d1cfe35943898007831a3802002c0b71b1e4ee407f86f900ce001c5ad85d3000a370c049884d26e225d423481cf0079001600380ff016e019c6c782911c02033c5ad85d31e960fc40268e7f028a16f49dc84b50df20aa4002815b009200d421180e91e8e412c03983fd1e9e32ec46f91b280e701a41eb81ed0882501a003c0b700ce4ee425a8d8f0df20aa4002804d1cfe01f406380eb01be03940018e011b8600d4211807309a2174c7a287f307d61c941868f33028607f40034073896a11d40268e7f00923d2c65b814507e203a47a3904b07b60f5c2208141280d019e05b8f4d01fe363c0268e7f03360a447004005816e019c00280731b1e08049dc4073809a39fc759807302fd040e2df8f4c80e73acc0338f45000a3d2c1f6804d1cfe051427180b7038216f4260852f029e20c46e1905d02dd00160338f4503ee13ec7a383970222134c6b284f709fa14dc25a804d1cfe001408182bd1e063ccc0a181f9016e013473f8049089232b47a480731b8507de0888537016e07dc0788e0083ef3d34026945e839301340c88e7e822335942f080b727723acc0268e7f09fa05fa033c0b7009a39fc03384791d6604442e9817f83223d32088cd65016e019c268840102b60442033c17f009a019c20d8f4d1e9602dc73f85bf03223acc9dc879306360f544eb417f809a019c7a68e7f02fe0644759417f816e0134033841b0bb24ee418d848b05e5019e0268e7f1e96051427180b70092053c6e1803502fe019c2de85d51e920fc406a81330a5e0924418838720ba000c0b781f71d66213c781406782fe053c6e184e31e96013473f81c9048e3acc0c6818f1c02019c7a04247806a013473f8145016e01246c784491e92327406a8133000609240fb82c91e05072605b8449196d05fe25a817f0b7a02dc9dc81c19d6602dc0268e7f031a2d6c06f8e0082ff02dc25a93b91d66053c6e18035009a39fc7a5814509c601240c6818f1c023d040bf80670baa05bc7a482690f320354138800302921e32033c0b702fe00d40268e7f028a01240e4837f06fa20dc004873d0492019a0bfc3e107e212847a4416f811617547a4842301aa02a20a7c04d1cfe35943898e01106a0b1a0a0c1ff03e23d3c3038f16816f3b5c0a0817f028202dc76b804d029e17347a48405028e07ea0a7c095028305bc25a80b7009a39fc76b81410b7a035c0e08dc3029e13442e88f451e920fac991932a829f3b5c0268e7f0bbe080c9d1814e811f023c7a24203809a07ea0e0ced7009a39fc41a814e82df013473f8ed702de053a0bfc1c11e9505be0b78f4b1dae05fc0e0c5cb012905fe02680b702de177c9d181fa82df3b5c0268e7f18fa053e0bc8eb282230e7c2f040b7809a39fc76b81851e9901662618e3c809b01647a6804d1dae02dc7a585c70222025209bc14f01b22dac9da89d281af034406b8dc28223013402c85db016f482c0268ed700b23d340bf8eb2809b457c02c8f4d001a3acc6b2804d1b861c4c0ca8e00809b02dc8da84e31e9604447a483f100b23d342e28e3d001a3acc07a92ed28ca12d40a5803701aa05bc99b841d267e3d1c02681971e820df47998137038209245908f0325e63d3a0b7c799016e3d2c0888f4907e246d427180591e9a171471e814b20c614cc0068eb30f5250c407a92ed28ca00dc0aa8197032a3d04700837d01be3ccc841947d05ee05bc7998f4b0406082c1078f1700063d3ca3e804b01a60fd483a4111822203b44964111865601648da8f4d0b7a02dc7a5811122be38f2100c6f9220d04462b181110986472c53a87af05461ffc20e8580829307c478b40b7a2920b9c0aa90b700b23d348a485031e8e3d2422183e5001a013428284e31aca3f948af802d020e38f401b820106fe000c06d82471e8a025c40a837d1e6602dc0a48066848f1b5ca0542019e9a3acc0cb8f4081fb083c84140f181be2f0a02cc89500b102de79981f303fa07e478b8f1f01fa)))) (q (q (q (ReplayFast.packedGroup 6 0x2de075804517860a2414580f1070a0e1c1bf8749019e02da07ac087148502de1e9829f016d03ce1c28387177e10ec3f440f1870a00041c2838713860a2407880d7070e03cc1598efd01d24ec478a802b05da44cc73e40f3870e0e140798e7d05da3c5413281991bfd03c606b8385070e0dfc171828901220abc07980f10c264aec80f913f27624dc44e48e69046e36a2078c387070a035c04882af01e60b8c02280f1217e3ebc7d586cf05ae28441b28b1716322c4c00b90a881e3024406b82af01e20e1c1c289c281e700348da80c3203e42fc078c36b06ca2c6a06bc0d7008a03ac49640e985124b0206bc37f1c86385c1c385c081ab40b450e408f811e3a1a067cf371eb21c9c7ae40cd8d8e1e5205bc0b71421031619b82a5226502de59e89b4812f25540004093a0360b5a047c2e51e31021e29c875529e101160d680b5011e151c04980450922021a022c09706fe0e1404993e9018a0a2405b8009127e53c40d680b5011e151c02285d9091e031e0968668808b0a248db809706fe0e1404993e9018a02dc004893f29e206b414580eb070e16142ea8045162219a2022c92704fe084c5ca8611008a263424d40c5835a02d40478547012e024c144828b070a03ac1c3837f0eae52a435292fb208e1b3493784331f661a3c0db810a816f06b405a808f0a8e03ac1c3922f0e92084c05240878766021a047c289035a024c1458387070a023a04bc09305120a2c0d68385070e49cc047409381220e140499273051200cc1bf827f279a1d8c2738f89014620b4343836924ba4c844fa40938122025c21d8289070a0e1c1bf89552576446480f913f276210d49b88092812f0a24145838501d60e1c1bf809112aa4aec88c901f227e4ec436386cf26e211cc049c8e10126025c4ef89dd13ea0daca4c4097868e4fb41b589fa812727dc516836b27d902461c28000811f0a7c090802b299e0a82043c43f0dea0432036c1e7096201b43a4407986fa1d12039c41f076a1ff4166813080e30e6c07d406782be12f2032c6c90da6145a02cc6cd0956204a026c409159d00f607a9246803b07cc0d982ad09c23e8c18040018002002406b8ed6801300040638d650012380406780c9019a3d246e18f1f003a175401e901705d500f648c824d04821b4200ec0670013359438980011b86034c78f80d51e92013473f80091e9a0dfc038400988ba175480b88568003000401e8cb7003a01340fd80591e8e0fe4032803d0b7a03b424b841d001200747008001009a39fc0028e3d01e604fc08a818d0f563acc3cd935f1b86024c9b887bf190d0166032801d007a16f40008f4b009a39fc0028e3d01e604fc02483e7001248d410180ed00b23d140008f4b009a39fc27683e7000a38f4079813f20d2490c03c841d0c5a527c7a7406580023d2c0028e3d0986007402680011e9639fc0398f4709da11040028e3d00ca07ec07680f3027e012491a80591e8a025c919880e80e700f40008f4b08aa040a032c01d00023d2c02683e71e8e1154a30401d80023d2c01e801d020501661ff80c4803b00f42de80011e9600741f083f1028e3d2200ec03d000201947a380731e92429402c809902e6402c00e911880b3037c0008f4b009a39fc27680051aca3acc04384410122370c02c808f00b200f40008f4b000a38f40268e7f018a03cc09f80370092022c91a80b7072a0962043c0df00023d2c0268e7f09da001471e947f23ba00a40438dc30562023c05b80c583da09240b08068816f03cc09f803700924e949a6408f809a39fc0028e3d01e604fc01b804908063d3c1438f1f070e09a4132824912923d02039c0011e96013473f85bd000a11748ee81471b860ffc203946504c1019601e85bd00ca0fe40a34065807a000465b40598002013473f80051c7a04fc7a294650842146201ec0011e96001471e803d098600047a5804d1cfe001471e80f3027e3594976811507e20fb41fa83e7036a1e947a48f451e9e3d1c91c87b108ae2e3c0dd8f1705da0b947a08f3304de13240fd403d80023d2c0268e7f000a38f4079813f0092138c5b184ed1e8e002408a87ab007a4c14970808f1e9100f60268e7f000a38f4079813f001204543d7883700023d2c2768f4716c6138c03285350e4a016476b803d1e6651f40f989b11e2d00f60f6803d1e9e07fc1c38f1e807b05840268e7f000a38f4079813f09920ff47a48415077200f202cc1a5009a39fc0fd818301d23d02004c0011e96001402c4001800e000476b80d70b7a013473f80051c7a04fc01b804903f6060c7a08269000601cc60880011dae013473f81791d6600247a481851e9a07ec1f283eb1e8e03147a2407383e209c478b4001800e16f40268e7f000a38f409f8037009235940b185d70ba63d247a694610322067406f8eb31e821c4c9ba826904e2370c22080031e2e0354211800103e2501c7a283e507e63d1c7a788f7264a3ccc781803f0015001e0038f4d009a39fc03981851dad01ce078800700cf0134a30403d9c02070c6e14007809a39fc01e8163000e3acc0c68072800f00f40b18b871b86013473f80051c7a03cc09f8067022a1eac40480071e9203540b180490386380406f899f1e8e0f9434092351e8a07b4200806880e707347004067807a12d46188cb4807b001c7a48ed70b9a0252003c405000e3acc0268e7f0322) (ReplayFast.packedGroup 6 0x2e40a7821f04a201fc6c7839280ff276c924833b02ea075c363807f0a4102e60a7891d043e2e5c12882dd06da02e20a7c251037244620a4c511162904067e490df02020cda0a3c66914b905163fd8348826f0abc07f4131898621d2088c5490bbd03ce8b180f2821b27cc086813100310436088810d13f205144f28f9b0b6227d409b89ee828b051408689f90882440c5cd82a6828b044408689f9096a16bc2a189ef057627d409bc6270df9044600c81110b422792088c10d13f200642ce8bdb13d1043600c85a313e64afc4fb89270d2627bc08689f50e0a525c4668627238602cc9b583a50a3e03fc19f86f5110904360888095028a04dc4f78111012a4afc4fb86e913c204349e289de826f27cc3ac84f904fa27c45cd8136828b27bc0888095257e27dc37485e313e600643a889e5028a22643c190eb067e043422389e9094e1c3c2f4886e828b525481d89e9223e27c20a0c571003104de27a89e88223044400c4131812a04462b892bf13ed043619f877112a903a68ad80fe80b728a45358a8d1562442c9c6812f1572253c745401980b62a7c00c800f1541016e4f58a9b00b62a74074805b153a1b844f5810d1441006654d89eb00b62a7434992bf153e0064074d15b01fe3e04449907312e62a5a00cca9f0ed227ac51c89cb0031016e54d89eb1f5e2a8402d811114422a6c2f88aa080b7298c34a92bf153e03a404a84f90a922a6451088531472016c54284f50c322a5a02dc6f70e3a016c33f40e9a57e2a7c37b867b0b262a5c30e813115320d141a3871b147203fc8b180e926f104c60198a9f0dd21a5495987111441044654b89eb00662a7c3748693113a22643c18f81211203fc19f8913068a158423686170c323f5c5f78a98821b445c51c40afa54a28ba035c6f917da1a3437c912100d6088410e811b097501ae346912104a6095c0e880af016201ac21940ff81fe285450381131402167c09089fd02060434501811113fe283c0848a1109f228344fd903b05320d9c44e889b10aa1f8450593f505e22812088c1310222284a086ca070aea1cc4509812113fa03fc50a93830219040e04a8103026319b4084c1090243048408ac115142203fc50a8a070226280450786770ae215d404a8a030a921bdc09886cf0db6406c37a89fb0a4205741d28711289a282c98186170dd24992098ca07141e03fc50a8113140215d45018115142208943ac84110d3228144bf83c6822b283c0898a0101fe28543828a07135e284c2ba8a030dc24c0c44c87831136210c44e907321d60cfc88c86c70db630f45054113822627f408a8121935e284a08ac115012a044c4fe8a0f01fe28543498a070e9e19dc09085770aea27fc501848b1416178c0988a050e1e166c25394952566227444d833f20ca0a4c09b83a51fbe2f8c21f89dd067624e42bf88350e96284209bc0ff142a283c5038131140a525444e90730242045404a8575140615dc4ff8a0b24ce497c50884f9141904c608a8095140e15d4501857713fe282c08989fd141e03fc50a85ad088e0f4450883a50b462332090c6e91415045608989fd135e040a089c113022a284a089ca070ae2044a08ac0ff142a00cc0864113812a044c4ff80ff142a04545088319141e281c2d186b7292e0cfc44e8fff20e625547ef83a524ce282a08ac31901fe28545038033142605cc35b81691a0e232c2f74113812a04445098a0f0cf2281c20780ff142a1a4c3a78033176628444ee8a0b0432265c42c8a0508ea16b417385d8822315dc503410d88962842085c5710129042607f863b142903ce9178315088a20fc07940ff93f6281c07f89fd06ca0a640848a05025e129c2ce816902e605ac3da81a10346069405e8371049d03fe5078769210e03fa084d3e5012a003c081c2f9142503fe5088a1501fe188408140ff942a03fc081d2af141903fe4fd8a15142226bc50986e10cee0dbc34888ab115e20f43678721218644fc8d380ff225a281400b8585067e059c4ee8f59060e43ac14185270a4a14a4140888b18221ecc7c340ffa27e27ec19f94a318a903f652d812d158503ee25180f4812f0d8404b40f98b9e04da07ac75317bd03ce03e810881e30da425440cf8652033a02cc6c500b103ae3ab81be81d3132c48f40d7871600241c6409b813609ca067c333065d023e012850880a725dc6ff40458a9a153c034400b80161d6c067834706862b62005cadb169e0d04586400980a60e1489f8053008a0dfc1c380eb036205545ad83850012002c007808f018a270c79b80d7055e390a06bc0eb1e6e3a1c78c814303e60c043f287a713422d6c72140cf87422c22029c0530016011457c4053935e002c50b800b145e00cc32f8a2b070a2894004827f051228a44ef8bf50d26497431389470d5a03e402940c9942e28b41a289de818b285c4fd8343145902de35e8ac88017002c0ad804522fd023e102838706fe411c007833505122552005c0d7070a0e1c1bf80f1011e184c04880091e6e314c743881d04ba099407483390512381478393711b8a4fb4064800a81230034062408f851203c406b8045070a03ac1c3837f0362405c5e18155016e033c04887251f72411c0048d751e6e3d6456a808f055e14945b48605010e0eba067c033275d02461448385012203cc04b4091816e011480b828906fe3ee482380f50121)) (q (ReplayFast.packedGroup 6 0x174c41a8071058a477452f8a6114c616740c6cec31d260634707407187f601c41ed83d707a231445ea93a10d3e2452162cc5108d50afe5aa820284ab10fc13d408b846a022c3e84083810601f4037840704a9050604a814103910596204816500d106ee3a284c90e81003e00781ba812f003c04b42bd801e53c2043c00f010d032600780c88017003c00542bb801e1962062c00f018903f600780fc8573003c1dd42b3801e2baa158c00f0a710a9e00789548497003c12542a3801e238214fc00f17810a4e00782e08523003c5fd4287801e18aa141c00f127d0a0600789ce84f7003c17d4277801e31ba138c00f0fb109be00784c484db003c5724261801e23aa12ec00f1a75096e007942684b3003c84d4253801e3a62128c00f1295093e0078ba2849b003c5634249801e2f1a123c00f153d090600789f68467003c516422b801e2a42110c00f1489087e0078a80843b003c55e4217801e29ba109c00f14b508260078ac2840b003c5bd4203801e2b2a100c00f171107fe0078c5c83f7003c1b041f7801e2ad20f6c00f185507a60078c2281bb12e406e806083170824569818b032e3a7a0f3c5af17b6446c1738721035a0f642ec404d82c601320edd3a326ea177a0ebc3cf201a0f542d681e8839f003c6338767147d07260079364838f01240a18b9c80e700cc4f1402f805e009c039412b845204ac19e407780ee18320e1c367276e3e1442f40638e0e018a0e0c71914e504c609889c71ec1029690687490bce02920dfc69312e21aaa031c62100c506ee1ef8c030b4630220dcca5d0b5229320dbc48b0f0901768d4805c833b06740dacaff1dd506760ce818b1cc905fe006920b0bb505f620380ed00d105be3138a24827f0a641b2813e8297236c3ef89bc827f129c3278643094e50aa089c67d1561013e1d3817d009e37aa086c1650e7e2f4a080c13f050d01063b485eb15c22dc2019c10d13cd003e020800f0066040493b83550cd104060208101022626bc5184113935e028c85c41019766052c0848041001e0da4080868914ae294c59689e28203003c0a580130eca0cfc35b8a208083052c0078041135e028c00986fb006615b42464041808226bc8c9800f0ed20b6420e814b087229ac5588a41020226144f9840d0ae629f4939833f02fe261a020c9af0082003c3b480330be501060a5800f008202543b486930226189c622927b10c618dc4cd89af1395044e0a5800f135e05ba020c041001e052c0199473290249cc192811323260cfc0da8aa51312189c34986e712e6071c42385010be906d63b485f282ff086414b85e30dce1c143a78c2d251221742b49000808342f40078769029600cc02083c902fe26bc2f9417f821215e453c862724f6219c42193d1143901068c9875f09aa195c0a58109083a003c02085ad135e0e740bf81b5147a278431383a9038e3d949428f08836b004c512836922dd05fe4d7800f00661232020c14b0212003c02086e302fe233c53c89e7057228d20bfc7050a4630ec0b7ca3d00262892007c00f0cc626bc0078a47029605bc084817f006606d47ca89f8836b2adc05b829706822c043f7417f801e2b120b7c00f135e00cca4084de8297052c3448765029626bc019927714224afc19f835d001e29fc4fa8a43153a2b2437984a504320ba20a5c14b00662b04a4094730df6464c0078a5915921a4c54e840f0f0d052e0a580331539052e0198a7f006615cc52c4101949e04b454d40c7818e04042f94145810601ec4d38069086e331a095c22b0061031e06385f2823f006452e4101825a297205dc383035e0df405d81b327d20df41c1800902c2505c112819302de047c18b40bb870600041be80091aea02ec95d93e901fe040472182b31e0e2e0410681b502fd02ee1c180010012000c1be816101760c34095808d046a37149a0937125fe009487383ca82570584004838306fa02ec18584cd07c20c341548d750002000c2de82f5045a06d46e282510be6034c1648e43029647d441881b71eb206e40958e87206e3aec96891a3286104ae097812b0a5e14cc20b8144837328bc5158905144906de2a3853f08120b14121414b829604fc7ac8e870a7e452205dcd750a1602ea0dac713097102ee07f8097036a00cc7ff9273041a02ec26f8233131106d6000809724e642c40ed8e4305663c1a0d9c9350879064ea0b822527fd06161f7824e82af055c0c941838956237208bc117033a067c0cb8dd882ff4aec5f3417584e64e9c13a416f80f61cea0b5cfeb1325047e004837d257607ac112901f18024dd406f83bd00d102e603f821f0052047c0b580e5263e02e495d91290c16035a05cc07f043e00a408f816b01ca4c7c1be8749041e0cc441a8f91017105ae19c833b06fa10d208fd01f00fe039410f931f023e05761b680d6829f225c4328ac0823f05841be820d22520c5a014c07f01ca087c0a7802906fa46ec8948c35263d00a60b1807f01ca087c0ae93db06a61914804931f0d1a00a4012833b18ca047c4978e9882bb407c06b807f0eb21c4c426816306de2e1c0ae82e70c61057603f8163170e0574464800d10ca28a4173902315190576107825a829f446403f80e5043e053c1be91bb03724c7a0a7c6cf0d8e00cc0a785490aa2154c9ed868d1d31053e13b807e81734f640eb407f80fe1b3c88c407fa2b6) (ReplayFast.packedGroup 6 0x1112042c2210082025400280750146150438e8a41147204b45188575146a441c1d984be80f300140208095014629040428a4700b61c640f3801700f1021603a800500820254520812d146206bc0d68a3301461da42d580bb01d628fc81d889b01b620ac2e980850e921c7430b84f50e55036e0028041012a036c2a884910bb103ae38d84b10e85036e03a8a33000a28fc81d889b1056021438e888d0e55021603a8a33000a010404a80a3245e1d1451a851f0a8213c4395407580820254002822100ea152405f40758082025400280eb0e5601d47cd84410e4a22fc45d85df034a06b400480bb142e04e40978e7d1366000c487815103fa036c1f894070e66414a03ac041012a08842458074800b088452186e1008202545208085146600cc87588931116215431b80050e56400c3e38a47220628fa002c2211482290c3708041012a021401990eb111618dc51980a3147215d42d08a350a8645cc2558a47227a237439085af024a0b040024085810a1cac075ca390082025411085750aee28d40db8a30810b29040428a470d26290c38282210cee1b848e885a925660cfc03180ff0ac22b5c51e40859482010404a80a30b622f6c4348a170e5603ac0978e930b3a28e2020c1e1044100ce0198a33142e1c2c020805d148d010651c867700c603fc19f8575260628d42798a3c80671c9402e8373116602cc1a2803300c603fc19f81b3010a010426f8013116e05bc0774041851206cc392806b0a3e0104550408581660d14019806301fe0cfc392857505121a6c03585470a960212019c9df082e00ca077c7050dc219dc0df890d18f20d2c23f847b01dd02ce0598725018e017413d40b381661c9409981470aee28842fb8a38826704cc1d580b28267018c07f833f06e2016c3bf80950e56005c1c4812f0a4a3a041b283b7146102ce03180fd0e4a0ac411982130442094c07f80b30d9e428c12a809481670ae438587530df2060c115813f048d018e099834300c601d65878a3080c70aa415381330686018c51f910304da1a340598a33017e28e42b8807503c6122c3959033147a166c2f240b382660d0c0318a3f220609b451c859f016628f2099c13303b60dc413641db8e4a0a4a099c2a9054e0cfc39282b10eae0a2403087131201018e15481e9055217e4031809f04da0a9c373882703ba2482031c3430266018c02d81ee80c704cc1a1867705520a9c373826d03d2018c13f821b03b507a617b80c482670d0c45f88bb0cee1d3438386210d221b9c1b1837104da0b444368c79037e24341a581e9113607c42e480db05fe0aac272813283d31d3431086e705a224341a5889b096e0aac8c041db8c42209ca1791d303ba220c13a885510961a9c3548a32813f087431081e903b608848ad809f01fe085c2d591d305ee08ca04fc1db013e08820f6c855109617fca0d81dd04fe0b7a04fc7050d26091c2d1876b113a215442585ff03ba0db4353809f05be2fd45fe41e98e4a1b9c07f876922b60ac20edc0130465073e46d88990686071e8e6903d1ef907064f582410aea15dc03940ed83e6071a071caa90e72093202ec37100b7038c02e8547208e070497d86c1124a52a41ee87570c1e1a948ed805a81c71a948ed904701da18d407140ed85924bea071c05d25f61b343be86c109ae1a94a54875701da0ffc9a780e30932089c21340eda9521df40ed805d25f6070435291db15821b04492904707ba1d5c30785df28fe00240768027044e4cf465c8a8d0e4e3ce20e0d2fb0d821df449294a9208e01743ab860f0d4a476c00b82c903b6161c2ea86350012090c378818f15cd03b67ae8e95031e3b1202ed2fb01da1c0c3be86a523b6411c49294a90592070400b81db00ba0a1c12581cf052207a431081ec839f073c100824921f6093a100c1691d763b041b285230401092e1258a7480bb096415d8a750d1616644e684a3059a0b645bb8c430532017216cca7521f62dca166ca3f21f62ee215dc2bb059a15d45d642cd947e18842ba844e857705a475d83650aea2d945b38b5d0a562d820e0c2590e062b0451482bb184a07041668417027e3032166c57517550b26492812701da05ca163ca9b041215dc52b42c5a1d2355c873423583ce246a0dcc36f01d904562f6818481db06e403e94a90e3e1a9411280ed15e604520dcc6cf2341049e0c291b5079502be79b92ad1d0d01f605782b30d9e049c03e8141828209ea0a1c57d1f0215ec039407d8e3209340a1877500fa1c8429281b9046a4ab4104801710a109562b78246846b1c8479d8017041106e617a82f701ae0d34081414380fa1c643908209049a005c29285911ee5049e1b7912c80fb01f439086cf06de44b44f4411583d626b2076c07b051650fa057c71906a101f638c8721151e1c7c3908a8b00fa1b8439086cf21ba456c19f8685143e0454546889105ee51c203ec721045501c60578ac880cf0afc04a402d805a01f40ad8067035e1572033c02d00ce152426880ed01ca0952033c02d035e3e7a016c15b16b6019c2a48551005a049c582924127360c3c1ac82a0805b2d6c0338549248200b42eb85512876094a033cb5b0bae174c0338009259201c421f8b110006084c5268a59118a1b84384868314ae005c05d8a5d03723cf43498f631ede373474992b307d608d40a1888080e32d6c96480670bae))) (q (q (ReplayFast.packedGroup 6 0x5c579816b04e5009e7ad8e0f03323a4a002c00505ce005a003c19f1bd900161738027000e0de40168009005201ac0d785d30bae0014017832d01c246d401f804d27fd00fe4328a29158a2bb4546402fa36a184c07f806b001208a407081c103b2185426e86ef031e1cba013c00706f200240148759035e4dbc3898126800f0574002c00506fa016c05d4005978a0014016816322fe0df4003904725f61b3c38c8c73190a2c941c18b9300c1001e1c180050fe60c34003816322fe000c002802d005e0df417a803f04e630e406f831300d2064c2008c8b004e01ec11e826106d6002a01fc73702c645fc017837d007e081c95d901f22320a949658feb02d6026403b947e80f702bc7aa8f5d1c8601240804061804e0b6a01fcc9500c2025a002c0050706058c8bf837d007e01ec06f80dd04e6025c95d816a807f001485f8383005e058c8bf837d0a3e00fc10682070626026c61c8193000208f4005826105020dac7ae8243038a052201fc4ad18e900160b181cd0009009e61c822304ea05d412b86a703aa009ca3f400582c606c41be83830972058c8bf8273217e00bc186800122b60c2c0728871000a0a0c15e8fb3048600fc499402f842a059406f840902c61cfc2af810d08760df44448383062e001600090470e461dbc00282730366021c3808d75005d01e648e837d22b900a61a785d3005101c614680c1059501ae1b7805a80bb0674229405981324042022c5af0a6e079c2ed403b88ee4d7a00bc0170e5500ce00b872b008a00cc00c8ac48067005c395804522ce0104019803b00b2277c10c8369046628a433b86930d61016600b872b22ce011401980c90077025402093bf007622647c180e3068a05b4123403b812a4efc44c8f83276e1adc4f54033802e1cac019803a808b26ac8b2403b8412459c08c4033802e1cac8b38095061a0d6438e8725045a006434986f90552010424485970826227444f884b0f6e01140b9803b006604a405581a3034204f42a280cb0e8e185c93d82b70fba1aac07c82851d55011633b867503ed00ce019821b0512005c395916706b21c740228bf11f221b6c02c827b119602c42dc84ad0a2d01665cb827a808b0a2400b872b22ce0d6438e8045195a056c02c82c2808b0d6431940338512005c3959167012a0c341ac8725045a0aa432d86d512a245e47c88cad006600ec6778ce3095e06a4142403b802e1cac8b38095008205a412d857b0afa29d4022803a8067332c67581791a11006600b872b00322b248b380668033080c02086e1003227e415e82190d0a222c7ce8a2f036613a200cc359000202cc3468725145e137c385828900f2147c0354017802e006402e84e301aa116c5648ac500660254292807106b20004059868d00f30d6411e8b29156d00ce00c80d5002e01745628ac900e20d6400080b3040601e4019407180ba005c56280d5016e005c02e8203008203fc9b68891108601c406ac01700ba019c02e801709c6035451791b5025e005c02e8b3102e6396a06ac01700ba080c562867701de29c40968a5d01aa152408884f90926124455b8abf00aa1ba49fa8845014903be27180d50a9204442ed848b08ba04ec3bc40d580ba005c34340bf8bc607da02ec0bf048e010402e80bf8e1e005c02080ef017e03fc06282970dda06cc43f40bf81de02fc00c80d506b21dc4159809481df03d4341825301de295c2bb8a9a81df02fc02089bb01fe0c341b3870f1fee227444d907301de2a5c374827b0a920292077c4a70aee03bc52940f580820d9c387811309663fdc44d80f5023e2a5c53a85e301f5047e1b380f5278a1c3c7fb889d0d260a643a98575064e159c53c831d0ed904660858a9a8227010400c80bf1376011407f40318d1a44841478030808b1a341ac828922f208f405881d1008a01aa07ac6e90dd629e2077c5e30dd203d2075c0d701760e3a05fc0170562006402089350b52073c07f83590436005c2f980bf0026046454e40bf945628943c8918f0d1a02ca04fc09f0499006607580bf008203bc089821300ba0062089c0ef0412010405f824702d2048a077c0eb01de044c0208345002e29da089c0bf00821a4c39440ef896a0904039857713d503ae0778209017e1a4c0208241043203aa077c0bf008203bc4f38a7d0d26214c50e40ef817e1c3c00b84e300821bac2ba8a9b13d61a4c33b834501c24aca05fc017057a080c05f9089156d02fe00b82bd13f2222c7ce8a2f0082086405f84e881d708cc12d887281c71cd412040bf802e10f2051c095040615c4137811f04b9017608c8232802f005c02e8094802f0acc05f812f0e2e01041b284e30146005c3a98faf06e2016c04a80e30dc2052c292813f222e03fc74089eb06b20e2206dc35900e502fe097804106ca138c05180171f5e0dc4126805b012a1494740855904b63ad2051c20900821d4c7d78a290e2e2b0454d86e1027d021633b811280f31b7446540758a8208d2020c005017e291c0208095010a01e403a80a3148204b400b8a3110f2177c2488444817f01e403a80050082025405f80db0e6e177c1898315148210ac0968a3081b702143958005017e1c6c51f807514660f1450b85a5008202541108a4122ea13d4300889b0c2e06f48648a34817f01d405f8a31025a290205fc041012a00141108079017e020e2a4922f0106) (ReplayFast.packedGroup 6 0x10407f8297002606cc15886ed0cee30fc41c888b28a6197c9494069812a03fc020801700d201ac0218571218a2a82035c04102e6025412d8515048d01a60b98095008203fc00b804700020a9c1a1806304b609347d785b904f60724465853b19fa172c67140478b0a025402080ff002e0cfc0fd805d0b6601a412d8217048e011c40b8f8321b60d94119404788221a542b5804680d304b43ab8c3f1126206c48086a50ae202f45318a4f0d2a1b64205804680bb0afc14b804304b62b4202bc00b0005014e35381ec80a31b843768a1080970bdc126404788fa1654226401d84620072022c93b0ab100ee028803b0632012c0238a7d008a005a01dc03b158a29041048a9b0ae201ac04a4051958a00ee1048a9b1452168c3b48051158217cc8c3875911321e0c01d915b13e63e0408440518412014454d82c715621ba4042804b14520dac2d1876909f2014c34b8ab880a7152405280bb062a0c4c215811080a3011c53e404b9536042c104401f803e0e4a023d443041100ee1a7852c807305140be4037837220f200fc00b01ad004e020829f018a004c13b400b806e002c144820b06ee0dec044400b8512012c004807b184e0ddc000837b051a0db4135825f04c609a45c5803b008e014468c8d1d007236cc7668df51452002c4ef803503e60aa40cd822f060203b43f187e50f42007c82e91df26be0f0442d40519716309c0c08da300a637ec01a800b03e60aa42678301175e03b43f185bd0f92007c7e281e507863822023cb8b00ae309c7328de31b52337c737803503e6133c023805d0b7a17440d58e910f761ef428e92e11d1a3a24028839b277901761f08cdf1f8a127c746842707c63a22023c0350f123044023905d0b7a11049af841d092900ee004804b04d22e2c02b8263051a01ec613803704160ddc1bd805d1cca378c6d48e6f1d1e00d40f980690f123044023905d007501a61f083f107e601a47488b8502be2df202ec009009609a45c5826306da01ec613837700020dec02e80390191017602b81811b46014c6fd8e0b006a28a400581f305521e2c2418bae809700dc0738c13299d00e61318c7e806f0ddc004803706f600e416994a50096457c63f404b86ee0dec01c82d5053a000414480c8807301ec00480371d920ddc00082ad01fd00de03d8377000200dc15680ff00960ddc1bd82d5053a0b4c03e803700f600040048269010202d48af897507c200e2025c37706f60b4c08e805c8073015c0fc8039029a1e240258776810309a41bb837b00120b4c8af8be880fb09a40048b8b05122f940658ca904d62462025c7c120ba0ab411b8fcb014d00de03d837700020dec1318ef1009609a403e8df90302025c734808102a6056471580871e1a00dc15781050ab2062446f8f0f1e22143c5ab853d21a63ee2043c0871bf1025e0c08e69206e021e0bd8ea280fb032c1348df880bb0ddc1bd82d50daa0dc447d805c80f70dec0048ed504d237fc0bd8eaf06f60024043807b179a370203dc37b00123b5403e808700f622542e58f3a80f73b5479e818900f501f61bd800900fa021e1348b6e80fb0dec1bb800100123b54068808703561ee482e807d046e3bf4105822d0113457c59c40878ab6457c57b407d814e022403dc2691bfd017602e807b00020a24043407b80ba010203bc69b0bba0ac202ec9070ec20a841bd933280a3109c228401b81ae006c1c8404da55a192a00ac5fd0b120054a49403f8e92053a00dc01b00ba00fc1a780a2807f00fc00d805d148e0a245648203145e27e43709116807f006c02e803f0702097483885b680370134020834f069a00fc2c28377001209fc19f801b06a20484028836b14521a4c5fa823300c34dac515405180a22b0410489f3290e467a028c9b70d262fd444e884b00a21aba00dc34f069a00fc2c2838106ee002413f8121012a006c1b5871110be22643c1814304122fd4010805188ea014200dc33f145208cc34986770dda017c00d86fe809b00fc030801306d216141c08377001209fc19f8f371dc20d7c8cf884b11323e0c03b86930f2201ec02681851eb2059c39383230c8e0ada03dcf37029a35d413f826500f63c64339804b03e61abc356941b01b20fcc0f287c904a21e0203bc33f0b0a0ddc0048369233e22643c18d7500ee1acc10487f10eba059c339818500f7118c04e4077a33e22647c18705067e190418f864d26d60822030c061049a0da41c083771e6e0024770814d00c200fc03b8095041201ec14b829b05320c147838245048101ee2c2833f06d20d7c425827f08261a4c568889902ce3e0c2c3831f0c8e1abc23a81870ef501de0048377070200fc2c2833f06d20d7c6b88ee11e6e018413f8219038601ec10281a900ed01ee10c836906be1f3c24082390d2607fa03bc84b0f9e1d3c19f83030fca417410486930cf60e6411d8909015101860308369007e16140e78077155228441e6857d01b501de01f858506d2073c18c8033020501861b4803f0b0a0cfc1888899038d017e33b833f13561afc3a486df0c2e43ac7fe82b680bb0ddc85f92fb00fa005a026c6292602061201fc00906ee062c1bb8009007e0164473403f86ee002402e402f800a0024014837902c606c406f80e5216e017c04a82090afa295c4d1923104f100b60c78e928053005c1b6800502c606c406f91430012)) (q (ReplayFast.packedGroup 6 0xac0298a98802b456c009c0130082007400c866b001e00bc08585ad002900be017810b001d00be009801d00321a4c020800f05ce1ca4017400f803a00cc00780238046004a007c7590066003c13e81c88067080c01982b0801f080c00782930067093412385a3292e226c3f0889d1096027c391869306b62fd4112915b06da03fc93a8233052a07741b582ee801f150438e8203048e459c01a803301fe08cc07e800f0eb21c448c3829501e6226c10f80bf126d00d62d681df02fe001a018cb4900e500be37c8077011a031c25584db17da046c0218289006100b6009803701fe00a64fc8029159100ae8c68c1b03ad009e5178a2b28ce08ca010cbf51542091c54e892313d5002e02a892a800705cc4a8800304fe4e8c2ea892b06da09cc0ab86288007000c01093a30ba217540b9803b006e254400581150c5209f4082915f21d201140b882530d0e035c35080a1085a017c013402180ae016c0b993a30baa11d42c2803b0c5204148f2911d00420cfc031402181fe0d6c0e080211592080c014c911156d00861ad8bf500421c14388805d049900065fa80210001009e098821e804b01443ae40018546000200fc027083238140cd8e86803b42fc01b8016802b05cc003c03b0052007c009801500c200a400a837906fa0024003801d032206540158de3000639f40008713011636a200ac01f0052001c00e819703220054743805b00260aa4004915f0006390c02080bb01d600640b48f3700861a4c4f5824703fa214c01e401f86da00a4003801d032e064401a8e86803b00a400e915f001200b41be802f06f2007c8998025268203da017c02d003a00a40308012805b3d6c00a805b005200740038035005e010200ec007005a3d6c014837900020634014837d1e7a00a40048003000e022c01587131b99001e761801d000e162c75d4007803a00e475d80071d8500e600e8029006a004c37c802b22be002400a8005009a44cc89e8025020e023ca3f88a704a500d6112806a803b00a41bc837d001200540d68005005616f400e86cf1d823abc0018ec30bb200fc8af8e5b0092066c2758ded0e260db46d68013006a034c01c87731d8900fe0008eaf05ae04dc70e401d80520de41be8009002a06bc0d680050bb23b0475780030002054401f804b0e4e3b140bb817d041e3a9475182ad003a0b9472d806101fd012e0fe81510b7a09c420e836d00260aa418487e50fda417441b8c191d7a10bc6d680d3015900fe0008ec10e4a06ec7f08e1d09862e32015c7570da61b243ac8029002a005c05d8005006600ac28983bf007e00441e7804b036633d2025c75900821d5c0cb8b3102d235a46a78661153a1c9c8e3403f802a00a4015875900821d5c6b68d01005f0da4598402b8eb2005c0098757017600141bc80c300c900a601481cb002900a600d8013044a00a41b68012805346ac133401ba2b6005a00ac015003600aa00ac02900261be400a804f034d00a600d801500524524015c653012900a60e486c3203e0d3402180370036025465980ff005210c41ba81410566012c15a4029839212d400d8015009e457c3898ec31dd63734725802911c5006e00a915f2286002480b8155047e25b41dc802b006e01d400d924900fe074c09a8091020e0df419d86670cde11bc2c488ff01fd006e01580152286405c4b681c9001200bc1c1837900361b0c01d863f04861bc40cb803e80eb0d3403c402b802a013c0e48155047e450c0098009027204d40158107256a07ac139806186fa0de4061404f9b2e1d5c6594029883a09ea00ac35700f6004c0e4807d002a42dc464811d02c2024a00ac07d06ae405c0049143039200ec030802903ea00543c98075009d005631e818d22360052027c5fd031900a60e4807b00260d5c027837d0012018416b82d3010200a45e18793107502063f492f30199013e1ab804f01ae037c5ee407d86ae01ec0e4802f06f2013c0fa8c63002d01ee1ab807b00fa002c0e487932286405c04088c9007618fc030408180f601f41bc800b03921e4c2559433238a0cec040815b16b642dc01d866500c102062558c7b019d01f60e48267009e037c0fa8bc3021e31ec8e2812a80f701ec0e4836d04ce013c01481f52036136423383b104f501ee0e4836d08e101d601d87cd006e004a00dd1b50035013e08b804e80d700346ab913280d32b7c04c8063806e03ac06b8009058a18a2030c8650de20644573405d8d2619dc0304047951e08ac6198a9280870d6402140338066004a021c34f0025007e1a780b9003d004e01d806901fe010400b817300ba004c12d8247049a018c35b820303ce025480b806b008e16cc10b849d08fa3ac2009c0ff0082005c0098095008615c485f8aa080270174034801703ce004a02ec017008203fc034807500ba079c1a1871d187e222c0d781ad017618dc036922f0d0e0da40e7900f0cc101761a180951f5e32cc02e40759f5e091c00b804101fe01a403a80950b1a01ac02e85b9054e072413d88c3059e2d6a03ac71d03ce00140d781ad0176080c83887450e9202fc34985a3043e1b7c25884a5043a1c3487b406980d2005c03d854101fe01042ed80750e3a0a5c2c285ad025a01f41b481cf288a091c07e8899010603c410f407d84062a8452e857501062a0a03dc069002e01ec2d7801280f701a40e580168027) (ReplayFast.packedGroup 4 0xec0038001012a000c37f8017006e001415940078006005c01b800100cd00162db80070ab20bf2000c003002e0034007836d044a000401b8af3000a002c0048114801746ac2c340098d4e01c41b6805900120b7c1c8800b077a4b2a002c00500250026004828b036a1174037400d801e000c00b836d044a003480f80692231003e0018017006e0382006c33f0006005c1ad8bf522b603fc01b800d0052080a006c003002e00dc22d915b002a03fa000c003002e00dc006845b06b62fd44ea800f01fe000419f8011002b1a4c3b58047113622643f08783004a0934013836b121500460018017006e0d6c01682028003003c0018017006e2754006835b08b6004407580d704fe0024108800108ea31d42ef401180060db400b400f8006006a006c003002e00dc4ea836d001a00145798012801b045432e85bb0369000e0088023001e0d6c0a0836d15e6004411280370eb21c741738035001a004c2ef80030b0e0cf436389a880270db411281ad001202ec0d78749086a01b419e87d327fd003600385db26ea003400f4011802a004400785a30aee1a4c009835b0cbe00c43b588990f063e04074401580260d6c007801500590046009803715421a4c1ad89eb153a003c33b801501fe00842c18f81068e32cc00883631126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29866 : (runProg 6 (evenMask 217) (s29866,get4 s29866 0) p29866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h91 h96 h109 h114 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29866 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R (R Z4788 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),(R Z5729 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,(R (R Z7000 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z172 68),Z3861,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1195,(R (R Z4866 u14 14) u78 78),Z1195,Z1195⟩,⟨Z2044,Z5986,Z2044,Z2044⟩,⟨(R u53 Z2760 53),Z7260,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4046 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1415 u32 32),(R Z5182 u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2223,Z6284,Z2223,Z2223⟩,⟨(R Z2998 u114 114),Z7523,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u15 Z710 15),Z4554,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1643 96),(R Z5501 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u46 (R Z2370 u14 14) 46),(R (R Z6650 u64 64) u128 128),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,(R Z5779 u120 120),Z1937,Z1937⟩,⟨Z2671,Z7083,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z219 65),Z3886,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7317,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4282 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1470,(R Z5374 u109 109),Z1470,Z1470⟩,⟨Z2243,Z6350,Z2243,Z2243⟩,⟨(R u121 Z3037 121),(R (R Z7659 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4599 u114 114),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u65 Z1698 65),(R Z5534 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u15 Z2416 15),Z6725,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3749,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1105,Z1105⟩,⟨Z1977,(R (R Z5825 u109 109) u114 114),Z1977,Z1977⟩,⟨(R u53 Z2721 53),Z7142,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u87 Z317 87),(R (R Z3996 u14 14) u78 78),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1320,(R (R (R Z4898 u14 14) u78 78) u120 120),Z1320,Z1320⟩,⟨(R u46 Z2147 46),Z6162,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2930 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4342 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1505,(R Z5412 u120 120),Z1505,Z1505⟩,⟨Z2274,Z6470,Z2274,Z2274⟩,⟨(R Z3099 u128 128),(R (R Z7740 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z864,(R Z4660 u120 120),Z864,Z864⟩,⟨Z1770,(R Z5576 u114 114),Z1770,Z1770⟩,⟨(R u46 Z2456 46),(R (R Z6838 u64 64) u128 128),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1158 87),(R (R Z4850 u14 14) u78 78),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2016,(R Z5861 u114 114),Z2016,Z2016⟩,⟨(R u117 Z2742 117),Z7199,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4026 u14 14) u78 78) u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,Z5105,Z1346,Z1346⟩,⟨(R Z2188 u110 110),Z6234,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2947 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4402,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1551 u78 78),(R Z5464 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u46 Z2296 46),Z6562,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R Z3206 u128 128),(R (R Z7811 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z4754 u14 14) u78 78),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1818,(R (R Z5683 u109 109) u120 120),Z1818,Z1818⟩,⟨Z2507,Z6914,Z2507,Z2507⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R (R Z4792 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z5752,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2658,(R (R Z7021 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z176 1),Z3868,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R (R Z4870 u14 14) u78 78) u114 114),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2057,Z6018,Z2057,Z2057⟩,⟨(R u117 Z2787 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4134,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1420 u32 32),(R Z5313 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2230,Z6304,Z2230,Z2230⟩,⟨(R u57 Z3002 57),(R (R Z7545 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4564,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1653 96),(R Z5506 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2403,(R (R Z6672 u64 64) u128 128),Z2403,Z2403⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R Z5785 u120 120),Z1954,Z1954⟩,⟨Z2679,Z7093,Z2679,Z2679⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z3980 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1288,(R (R Z4886 u14 14) u78 78),Z1288,Z1288⟩,⟨(R u57 Z2099 57),(R (R Z6100 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2878,(R (R Z7342 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z493,(R Z4298 u120 120),Z493,Z493⟩,⟨Z1475,(R Z5395 u109 109),Z1475,Z1475⟩,⟨Z2252,Z6374,Z2252,Z2252⟩,⟨(R Z3073 u64 64),(R (R Z7681 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4624 u109 109),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1729,Z5544,Z1729,Z1729⟩,⟨(R u15 Z2420 15),(R (R Z6763 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,(R (R Z4838 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1995,(R Z5835 u109 109),Z1995,Z1995⟩,⟨(R u53 Z2726 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4005 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,(R (R Z4902 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2164,Z6178,Z2164,Z2164⟩,⟨(R u121 Z2935 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4358 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5421 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2280,(R (R Z6491 u64 64) u128 128),Z2280,Z2280⟩,⟨(R Z3103 u128 128),(R (R Z7758 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z885,(R (R Z4678 u114 114) u120 120),Z885,Z885⟩,⟨Z1788,Z5585,Z1788,Z1788⟩,⟨(R u46 Z2465 46),(R (R Z6862 u64 64) u128 128),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3829,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1163 87),(R (R Z4854 u14 14) u78 78),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2024,Z5867,Z2024,Z2024⟩,⟨(R u117 Z2747 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4032 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1353,Z5131,Z1353,Z1353⟩,⟨Z2194,Z6246,Z2194,Z2194⟩,⟨(R u57 Z2951 57),(R (R Z7482 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4478,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u15 Z1569 15),(R Z5471 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2308,Z6584,Z2308,Z2308⟩,⟨Z3211,(R (R Z7826 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z4759 u14 14) u78 78),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1828 4),(R Z5689 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6924,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R (R Z4796 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z5761 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2662,(R (R Z7036 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z202 65),Z3876,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1222 96),(R (R Z4874 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2067,Z6034,Z2067,Z2067⟩,⟨(R u53 Z2807 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z440,(R Z4166 u114 114),Z440,Z440⟩,⟨Z1436,Z5328,Z1436,Z1436⟩,⟨Z2235,Z6326,Z2235,Z2235⟩,⟨(R u57 Z3012 57),(R (R Z7566 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4578,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5522,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u15 Z2408 15),(R (R Z6686 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R (R Z4814 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1966,(R Z5795 u109 109),Z1966,Z1966⟩,⟨Z2700,(R (R Z7117 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z270,(R (R Z3988 u14 14) u78 78),Z270,Z270⟩,⟨Z1302,(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z6114,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z7356,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z517,Z4310,Z517,Z517⟩,⟨Z1485,Z5402,Z1485,Z1485⟩,⟨Z2266,Z6402,Z2266,Z2266⟩,⟨(R Z3078 u64 64),Z7689,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4638 u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1743,(R Z5551 u109 109),Z1743,Z1743⟩,⟨Z2435,Z6787,Z2435,Z2435⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1123,(R (R Z4842 u14 14) u78 78),Z1123,Z1123⟩,⟨Z2004,(R (R Z5839 u114 114) u120 120),Z2004,Z2004⟩,⟨(R u53 Z2732 53),Z7176,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4012 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1334,Z5078,Z1334,Z1334⟩,⟨Z2177,Z6206,Z2177,Z2177⟩,⟨(R u121 Z2939 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4366 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1530 96),(R Z5430 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2285,Z6501,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7771,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z901,(R Z4690 u114 114),Z901,Z901⟩,⟨Z1799,(R Z5659 u120 120),Z1799,Z1799⟩,⟨Z2485,Z6884,Z2485,Z2485⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1172 87),(R (R Z4858 u14 14) u78 78),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2028,Z5954,Z2028,Z2028⟩,⟨(R u117 Z2752 117),Z7227,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z387,(R (R (R Z4036 u14 14) u78 78) u120 120),Z387,Z387⟩,⟨Z1364,(R Z5153 u120 120),Z1364,Z1364⟩,⟨Z2210,Z6254,Z2210,Z2210⟩,⟨(R u57 Z2955 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4502,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R (R (R Z5482 u91 91) u109 109) u114 114),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u46 Z2351 46),(R (R Z6597 u64 64) u128 128),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3235 u64 64),(R (R Z7842 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4763 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R (R Z5694 u114 114) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,Z6938,Z2576,Z2576⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R Z5766 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2667,Z7053,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),Z6050,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2818 53),Z7299,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z466 u14 14),Z4258,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1447,(R Z5336 u120 120),Z1447,Z1447⟩,⟨Z2239,(R (R Z6345 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z3026 121),(R (R Z7604 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4586,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u1 Z1668 1),(R Z5526 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2412,(R (R Z6710 u64 64) u128 128),Z2412,Z2412⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1098,Z1098⟩,⟨Z1973,(R (R Z5817 u109 109) u114 114),Z1973,Z1973⟩,⟨(R (R Z2715 u114 114) u120 120),(R (R Z7127 u64 64) u128 128),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z3992 u14 14) u78 78) u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1313,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1313,Z1313⟩,⟨Z2138,Z6142,Z2138,Z2138⟩,⟨(R u57 Z2922 57),Z7368,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4326 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1497,(R Z5407 u114 114),Z1497,Z1497⟩,⟨Z2270,Z6442,Z2270,Z2270⟩,⟨Z3092,(R (R Z7717 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z845 65),(R Z4652 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u114 114),(R Z5563 u109 109),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z6805 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3801,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1127,(R (R Z4846 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2010,(R Z5854 u114 114),Z2010,Z2010⟩,⟨(R u117 Z2738 117),Z7186,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4021 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1338,(R Z5088 u91 91),Z1338,Z1338⟩,⟨(R Z2184 u110 110),Z6226,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z2943 121),Z7455,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4382,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1537 96),(R (R Z5450 u91 91) u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2291,(R (R Z6530 u64 64) u128 128),Z2291,Z2291⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7790 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z915 u114 114),Z4726,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1814,(R Z5668 u120 120),Z1814,Z1814⟩,⟨(R (R Z2501 u110 110) u128 128),Z6901,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3854,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1179 87),(R (R (R Z4862 u14 14) u78 78) u114 114),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2033,Z5970,Z2033,Z2033⟩,⟨(R u53 Z2756 53),Z7242,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4042 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1403,(R (R Z5168 u109 109) u120 120),Z1403,Z1403⟩,⟨Z2219,Z6270,Z2219,Z2219⟩,⟨(R u121 Z2976 121),Z7513,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4526,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1635 96),(R (R Z5486 u91 91) u109 109),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u46 Z2359 46),Z6630,(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u4 Z984 4),(R (R Z4767 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),(R Z5704 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,(R (R Z6958 u64 64) u128 128),Z2613,Z2613⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R (R Z4789 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),(R Z5730 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2645,Z7006,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z173 68),Z3862,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1198,(R (R Z4867 u14 14) u78 78),Z1198,Z1198⟩,⟨Z2047,Z5994,Z2047,Z2047⟩,⟨(R u53 Z2761 53),Z7262,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4048 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1417 u32 32),Z5186,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2224,Z6286,Z2224,Z2224⟩,⟨Z2999,(R (R Z7530 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z711 15),(R Z4558 u109 109),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1644 96),(R Z5502 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u46 (R Z2371 u14 14) 46),Z6662,(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u46 Z1939 46),Z5781,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2673,Z7084,Z2673,Z2673⟩⟩,⟨⟨Z225,Z3935,Z225,Z225⟩,⟨(R u121 Z1279 121),(R (R (R Z4883 u14 14) u78 78) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z6090,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2846 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z490,Z4286,Z490,Z490⟩,⟨Z1471,Z5375,Z1471,Z1471⟩,⟨Z2245,Z6354,Z2245,Z2245⟩,⟨(R u121 Z3039 121),(R (R Z7666 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4610,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u65 Z1700 65),Z5540,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2417 15),(R (R Z6730 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1110,(R (R Z4823 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1982,(R Z5829 u109 109),Z1982,Z1982⟩,⟨(R u53 Z2722 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u87 Z323 87),(R (R Z4002 u14 14) u78 78),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1322,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1322,Z1322⟩,⟨(R u46 Z2149 46),(R (R Z6166 u64 64) u128 128),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2932 121),(R (R Z7396 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4346 u91 91) u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1507,(R Z5414 u120 120),Z1507,Z1507⟩,⟨Z2276,Z6486,Z2276,Z2276⟩,⟨(R Z3100 u128 128),Z7746,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z877,Z4668,Z877,Z877⟩,⟨Z1773,(R Z5582 u120 120),Z1773,Z1773⟩,⟨(R u46 Z2458 46),(R (R Z6847 u64 64) u128 128),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3826,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1160 87),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2018,(R Z5862 u114 114),Z2018,Z2018⟩,⟨(R u117 Z2743 117),Z7200,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4027 u14 14) u78 78) u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,Z5108,Z1347,Z1347⟩,⟨Z2189,Z6236,Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4406 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R (R Z5465 u91 91) u109 109),Z1553,Z1553⟩,⟨(R u46 Z2299 46),(R (R Z6566 u64 64) u128 128),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7816 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z4756 u14 14) u78 78),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1822 4),(R Z5685 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6916 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R Z5753 u109 109),Z1871,Z1871⟩,⟨Z2659,(R (R Z7026 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z180 1),Z3873,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z4871 u14 14) u78 78),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2058,Z6022,Z2058,Z2058⟩,⟨(R u117 Z2788 117),Z7276,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4142,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1431 96),(R (R Z5319 u91 91) u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2232,Z6310,Z2232,Z2232⟩,⟨(R u57 Z3003 57),(R (R Z7556 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4566 u114 114),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5507 u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2404,Z6678,Z2404,Z2404⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4810 u14 14) u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,Z5786,Z1957,Z1957⟩,⟨Z2680,(R (R Z7094 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z251,(R (R Z3985 u14 14) u78 78),Z251,Z251⟩,⟨Z1289,(R (R Z4887 u14 14) u78 78),Z1289,Z1289⟩,⟨(R u121 Z2112 121),Z6102,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2880 u64 64),Z7348,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z505 15),Z4303,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1476,(R Z5396 u109 109),Z1476,Z1476⟩,⟨Z2254,Z6378,Z2254,Z2254⟩,⟨(R Z3074 u64 64),(R (R Z7686 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4626 u109 109) u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1734,(R Z5547 u120 120),Z1734,Z1734⟩,⟨(R u15 Z2421 15),Z6773,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,(R (R Z4839 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1998,(R Z5836 u109 109),Z1998,Z1998⟩,⟨(R u53 Z2728 53),(R (R Z7171 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4008 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1329,(R (R Z4903 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2166,Z6188,Z2166,Z2166⟩,⟨(R u121 Z2936 121),Z7412,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4361 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5423 u91 91) u109 109),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2281,(R (R Z6492 u64 64) u128 128),Z2281,Z2281⟩,⟨(R Z3104 u128 128),(R (R Z7762 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z887,(R Z4682 u114 114),Z887,Z887⟩,⟨Z1789,Z5586,Z1789,Z1789⟩,⟨(R u46 Z2467 46),(R (R Z6873 u64 64) u128 128),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1164 87),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2025,Z5868,Z2025,Z2025⟩,⟨(R u117 Z2748 117),Z7220,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4033 u14 14) u78 78) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1355,Z5139,Z1355,Z1355⟩,⟨Z2196,Z6248,Z2196,Z2196⟩,⟨(R u57 Z2952 57),(R (R Z7487 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z618,(R Z4482 u109 109),Z618,Z618⟩,⟨(R u15 Z1572 15),(R Z5472 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2321,Z6590,Z2321,Z2321⟩,⟨(R Z3232 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4760 u14 14) u78 78) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1831 4),Z5691,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6929,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R (R Z4797 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R Z5763 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2663,Z7037,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z206 65),Z3877,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,(R (R Z4875 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2071,Z6038,Z2071,Z2071⟩,⟨(R u53 Z2808 53),(R (R Z7291 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4174 u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1438 96),Z5331,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2236,Z6330,Z2236,Z2236⟩,⟨(R u57 Z3013 57),(R (R Z7577 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4579,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5523,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2409,Z6702,Z2409,Z2409⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3727,Z35,Z35⟩,⟨Z1088,(R (R Z4815 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1969,(R Z5796 u114 114),Z1969,Z1969⟩,⟨Z2701,Z7119,Z2701,Z2701⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z3989 u14 14) u78 78) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1305,(R (R (R Z4891 u14 14) u78 78) u114 114),Z1305,Z1305⟩,⟨(R u121 Z2125 121),Z6118,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),(R (R Z7361 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z523,Z4311,Z523,Z523⟩,⟨Z1487,(R Z5403 u114 114),Z1487,Z1487⟩,⟨Z2267,Z6410,Z2267,Z2267⟩,⟨Z3086,(R (R Z7696 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z814 1),(R Z4644 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1749,Z5557,Z1749,Z1749⟩,⟨Z2444,(R (R Z6792 u64 64) u128 128),Z2444,Z2444⟩,Z3460⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1124,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1124,Z1124⟩,⟨Z2007,(R Z5842 u114 114),Z2007,Z2007⟩,⟨(R u53 Z2735 53),Z7179,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4016 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1335,(R Z5080 u109 109),Z1335,Z1335⟩,⟨Z2178,Z6210,Z2178,Z2178⟩,⟨(R u121 Z2940 121),Z7442,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4367 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1531,(R Z5443 u91 91),Z1531,Z1531⟩,⟨Z2287,Z6506,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7782,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z911,(R Z4692 u114 114),Z911,Z911⟩,⟨Z1803,Z5662,Z1803,Z1803⟩,⟨Z2487,Z6885,Z2487,Z2487⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3839,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1176 87),(R (R Z4859 u14 14) u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2029,Z5958,Z2029,Z2029⟩,⟨Z2753,Z7229,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4038 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1367,(R Z5159 u114 114),Z1367,Z1367⟩,⟨Z2212,Z6258,Z2212,Z2212⟩,⟨(R u57 Z2956 57),Z7501,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4505,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u87 Z1594 87),(R (R Z5483 u91 91) u109 109),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u46 Z2353 46),(R (R Z6598 u64 64) u128 128),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3237,(R (R Z7847 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z5697 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2581,Z6943,Z2581,Z2581⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1913 117),(R Z5768 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2668,Z7065,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1253 57),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2080 u120 120),Z6058,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2820 53),Z7304,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z476,Z4272,Z476,Z476⟩,⟨Z1450,Z5339,Z1450,Z1450⟩,⟨Z2240,(R (R Z6346 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u121 Z3027 121),Z7633,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4590 u109 109),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1689 65),(R Z5528 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,(R (R Z6712 u64 64) u128 128),Z2413,Z2413⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,(R (R Z4819 u14 14) u78 78),Z1100,Z1100⟩,⟨(R Z1974 u110 110),(R (R Z5819 u109 109) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2716 u114 114),Z7128,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3993 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1316,(R (R Z4895 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2140,Z6146,Z2140,Z2140⟩,⟨(R u57 Z2927 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4330 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1498,(R Z5408 u120 120),Z1498,Z1498⟩,⟨Z2271,(R (R Z6446 u64 64) u128 128),Z2271,Z2271⟩,⟨Z3093,(R (R Z7726 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z849 65),Z4654,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u114 114),(R Z5564 u109 109),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6823,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3803,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1128,(R (R Z4847 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2011,(R Z5856 u114 114),Z2011,Z2011⟩,⟨(R u117 Z2739 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4022 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1339,(R Z5100 u91 91),Z1339,Z1339⟩,⟨(R Z2185 u110 110),(R (R Z6229 u64 64) u128 128),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2944 121),Z7456,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4386,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1539 96),(R Z5453 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2292,Z6534,Z2292,Z2292⟩,⟨Z3158,(R (R Z7795 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z916 u114 114),Z4727,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1815,Z5670,Z1815,Z1815⟩,⟨(R (R Z2503 u110 110) u128 128),Z6902,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3858,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1180 87),(R (R Z4863 u14 14) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2036,Z5974,Z2036,Z2036⟩,⟨(R u53 Z2757 53),Z7246,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4043 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1404,(R Z5170 u109 109),Z1404,Z1404⟩,⟨Z2220,Z6274,Z2220,Z2220⟩,⟨(R u121 Z2978 121),Z7514,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4530 u114 114),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1637 96),(R Z5492 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u46 Z2360 46),Z6634,(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z5715,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,(R (R Z6970 u64 64) u128 128),Z2623,Z2623⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),(R (R Z4790 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R Z5731 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2648,(R (R Z7008 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z174 68),Z3864,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R (R Z4868 u14 14) u78 78) u109 109),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2052,Z6002,Z2052,Z2052⟩,⟨(R u53 Z2762 53),Z7263,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4126,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1418,(R Z5189 u120 120),Z1418,Z1418⟩,⟨Z2225,(R (R Z6290 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u57 Z3000 57),Z7536,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4560 u109 109),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1646 96),(R (R Z5504 u91 91) u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,Z6666,Z2401,Z2401⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u46 Z1942 46),(R Z5783 u120 120),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2675,Z7085,Z2675,Z2675⟩⟩,⟨⟨Z228,Z3963,Z228,Z228⟩,⟨(R u121 Z1280 121),(R (R Z4884 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z6094,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7331 u64 64) u128 128),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4290 u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1472,(R Z5378 u120 120),Z1472,Z1472⟩,⟨Z2248,Z6358,Z2248,Z2248⟩,⟨Z3052,(R (R Z7672 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z758,Z4618,Z758,Z758⟩,⟨Z1712,Z5542,Z1712,Z1712⟩,⟨Z2418,Z6734,Z2418,Z2418⟩,Z3412⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1113,(R (R Z4824 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1984,(R (R Z5833 u109 109) u120 120),Z1984,Z1984⟩,⟨(R u53 Z2723 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4003 u14 14) u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1325,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1325,Z1325⟩,⟨Z2151,Z6170,Z2151,Z2151⟩,⟨(R u121 Z2933 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4350 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,Z5417,Z1509,Z1509⟩,⟨Z2278,(R (R Z6489 u64 64) u128 128),Z2278,Z2278⟩,⟨(R Z3101 u128 128),(R (R Z7747 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z879,(R Z4674 u114 114),Z879,Z879⟩,⟨Z1782,(R Z5583 u120 120),Z1782,Z1782⟩,⟨Z2459,(R (R Z6855 u64 64) u128 128),Z2459,Z2459⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3827,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1161 87),(R (R Z4852 u14 14) u78 78),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2021,(R Z5865 u120 120),Z2021,Z2021⟩,⟨(R u117 Z2744 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4028 u14 14) u78 78) u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,Z5114,Z1349,Z1349⟩,⟨Z2191,Z6238,Z2191,Z2191⟩,⟨(R u57 Z2949 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4410,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1565 15),(R Z5468 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u46 Z2302 46),(R (R Z6568 u64 64) u128 128),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7817 u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z4757 u14 14) u78 78),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1825 4),(R Z5687 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6917,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R (R Z4794 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),(R Z5757 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2660,(R (R Z7030 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z181 1),Z3874,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2060,(R (R Z6026 u64 64) u128 128),Z2060,Z2060⟩,⟨(R u117 Z2789 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4150,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1433 96),(R Z5325 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2233,Z6318,Z2233,Z2233⟩,⟨(R u57 Z3010 57),(R (R Z7560 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4567 u114 114),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5508 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u15 Z2405 15),Z6682,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1076,Z1076⟩,⟨Z1962,(R Z5789 u109 109),Z1962,Z1962⟩,⟨Z2681,Z7107,Z2681,Z2681⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z3986 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1299,(R (R Z4888 u14 14) u78 78),Z1299,Z1299⟩,⟨(R u121 Z2117 121),Z6106,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2881 u64 64),Z7350,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z506 15),Z4306,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1481,Z5398,Z1481,Z1481⟩,⟨Z2255,Z6394,Z2255,Z2255⟩,⟨(R Z3075 u64 64),(R (R Z7687 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4628 u109 109) u114 114),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1736,Z5548,Z1736,Z1736⟩,⟨Z2432,(R (R Z6778 u64 64) u128 128),Z2432,Z2432⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,(R (R Z4840 u14 14) u78 78),Z1118,Z1118⟩,⟨Z2001,(R Z5837 u109 109),Z2001,Z2001⟩,⟨(R u53 Z2729 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4010 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1330,(R Z5073 u91 91),Z1330,Z1330⟩,⟨Z2171,Z6192,Z2171,Z2171⟩,⟨(R u121 Z2937 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4362 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1527 96),(R Z5424 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2282,Z6494,Z2282,Z2282⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7767 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z888,(R Z4683 u114 114),Z888,Z888⟩,⟨Z1790,Z5656,Z1790,Z1790⟩,⟨(R u46 Z2469 46),(R (R Z6882 u64 64) u128 128),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1165 87),(R (R Z4856 u14 14) u78 78),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2026,(R Z5871 u120 120),Z2026,Z2026⟩,⟨(R u117 Z2749 117),Z7222,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1358,Z5150,Z1358,Z1358⟩,⟨Z2198,Z6250,Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z619,(R Z4490 u114 114),Z619,Z619⟩,⟨(R u96 (R u87 Z1581 87) 96),(R (R Z5473 u91 91) u109 109),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u46 Z2349 46),Z6592,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3233 u64 64),(R (R Z7832 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4761 u14 14) u78 78),Z970,Z970⟩,⟨(R u4 Z1833 4),Z5692,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6931 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R Z4798 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R (R Z5764 u109 109) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2665,Z7038,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z207 65),Z3880,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z4876 u14 14) u78 78) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),Z6042,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u53 Z2809 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4182,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1439 96),(R Z5332 u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2237,Z6338,Z2237,Z2237⟩,⟨(R u57 Z3014 57),(R (R Z7587 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4583,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1659,(R Z5524 u109 109),Z1659,Z1659⟩,⟨(R u15 Z2410 15),(R (R Z6706 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R (R Z4816 u14 14) u78 78),Z1090,Z1090⟩,⟨(R Z1971 u110 110),Z5801,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7120,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1310,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1310,Z1310⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨(R u57 Z2920 57),Z7365,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4314 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1495,(R (R Z5404 u114 114) u120 120),Z1495,Z1495⟩,⟨Z2268,Z6422,Z2268,Z2268⟩,⟨Z3087,Z7702,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z840 65),(R Z4650 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R (R Z5560 u109 109) u114 114),Z1760,Z1760⟩,⟨(R (R Z2449 u79 79) u109 109),Z6798,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,(R (R Z4844 u14 14) u78 78),Z1125,Z1125⟩,⟨Z2008,(R Z5843 u120 120),Z2008,Z2008⟩,⟨(R u53 Z2736 53),Z7180,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1336,Z5081,Z1336,Z1336⟩,⟨Z2182,Z6214,Z2182,Z2182⟩,⟨(R u121 Z2941 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4374,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1533,(R (R Z5446 u91 91) u109 109),Z1533,Z1533⟩,⟨Z2289,Z6510,Z2289,Z2289⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7786 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4714 u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1808,(R Z5664 u109 109),Z1808,Z1808⟩,⟨Z2489,Z6886,Z2489,Z2489⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3840,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1177 87),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨(R u53 Z2754 53),Z7235,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4040 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R Z5161 u120 120),Z1394,Z1394⟩,⟨Z2215,Z6260,Z2215,Z2215⟩,⟨(R u121 Z2973 121),Z7502,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4518,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1633 96),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u46 Z2354 46),(R (R Z6600 u64 64) u128 128),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3256,(R (R Z7848 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4765 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R Z5698 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2582,(R (R Z6945 u64 64) u128 128),Z2582,Z2582⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,⟨Z2669,(R (R Z7067 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z214 65),Z3884,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z4880 u14 14) u78 78) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2081 u120 120),Z6062,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u117 Z2843 117),Z7305,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z482,Z4274,Z482,Z482⟩,⟨Z1455,Z5356,Z1455,Z1455⟩,⟨Z2241,(R (R Z6347 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u121 Z3028 121),(R (R Z7642 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4594,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1692 65),Z5531,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2414 15),Z6717,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1101,Z1101⟩,⟨(R Z1975 u110 110),(R Z5821 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2717 u120 120),(R (R Z7136 u64 64) u128 128),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z281,(R (R Z3994 u14 14) u78 78),Z281,Z281⟩,⟨Z1317,(R (R Z4896 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u46 Z2141 46),Z6150,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2928 57),(R (R Z7376 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,(R Z4334 u91 91),Z546,Z546⟩,⟨Z1499,Z5409,Z1499,Z1499⟩,⟨Z2272,Z6450,Z2272,Z2272⟩,⟨Z3094,(R (R Z7731 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z851 65),Z4656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u114 114),Z5570,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2454,(R (R Z6828 u64 64) u128 128),Z2454,Z2454⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3805,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1156 87),(R (R Z4848 u14 14) u78 78),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2012,(R (R Z5858 u114 114) u120 120),Z2012,Z2012⟩,⟨(R u117 Z2740 117),Z7193,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4023 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1340,(R Z5101 u91 91),Z1340,Z1340⟩,⟨Z2186,(R (R Z6230 u64 64) u128 128),Z2186,Z2186⟩,⟨(R u121 Z2945 121),Z7458,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4390 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1541 96),(R Z5454 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2293,Z6542,Z2293,Z2293⟩,⟨(R Z3180 u64 64),(R (R Z7796 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z917,(R (R Z4752 u14 14) u78 78),Z917,Z917⟩,⟨Z1816,Z5673,Z1816,Z1816⟩,⟨(R Z2505 u128 128),Z6908,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3859,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1181 87),(R (R (R Z4864 u14 14) u78 78) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2038,Z5978,Z2038,Z2038⟩,⟨(R u53 Z2758 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4044 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1409,Z5176,Z1409,Z1409⟩,⟨Z2221,Z6276,Z2221,Z2221⟩,⟨(R u121 Z2979 121),(R (R Z7521 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4543,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1638 96),(R Z5493 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u46 Z2362 46),Z6642,(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u4 Z987 4),(R (R Z4785 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z5724,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2634,(R (R Z6981 u64 64) u128 128),Z2634,Z2634⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),Z5737,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,(R (R Z7015 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z175,Z3866,Z175,Z175⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z4869 u14 14) u78 78),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2056,Z6006,Z2056,Z2056⟩,⟨(R u53 Z2763 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4130 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1419 u32 32),Z5192,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2228,(R (R Z6292 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u57 Z3001 57),(R (R Z7538 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4562,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1649 96),(R (R Z5505 u91 91) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2402,(R (R Z6670 u64 64) u128 128),Z2402,Z2402⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1951,(R Z5784 u120 120),Z1951,Z1951⟩,⟨Z2677,Z7086,Z2677,Z2677⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z3978 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1282 u91 91),(R (R (R Z4885 u14 14) u78 78) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2095 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7334,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4291 u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1473,(R Z5390 u109 109),Z1473,Z1473⟩,⟨Z2250,Z6362,Z2250,Z2250⟩,⟨Z3072,(R (R Z7677 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z765 15),(R Z4622 u109 109),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1726,(R Z5543 u109 109),Z1726,Z1726⟩,⟨(R u15 Z2419 15),Z6745,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,(R (R Z4825 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1986,(R (R Z5834 u109 109) u120 120),Z1986,Z1986⟩,⟨(R u53 Z2725 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z334,(R (R Z4004 u14 14) u78 78),Z334,Z334⟩,⟨Z1326,(R (R Z4901 u14 14) u78 78),Z1326,Z1326⟩,⟨(R u46 Z2154 46),Z6174,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2934 121),Z7409,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4354 u91 91) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1518,(R Z5419 u91 91),Z1518,Z1518⟩,⟨Z2279,(R (R Z6490 u64 64) u128 128),Z2279,Z2279⟩,⟨Z3102,(R (R Z7753 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z882,(R Z4676 u114 114),Z882,Z882⟩,⟨Z1787,Z5584,Z1787,Z1787⟩,⟨Z2461,Z6861,Z2461,Z2461⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3828,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1162 87),(R (R (R Z4853 u14 14) u78 78) u114 114),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2023,Z5866,Z2023,Z2023⟩,⟨(R u117 Z2745 117),Z7212,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4031 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1352,Z5129,Z1352,Z1352⟩,⟨Z2193,Z6242,Z2193,Z2193⟩,⟨(R u57 Z2950 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,Z4418,Z599,Z599⟩,⟨Z1566,(R Z5470 u91 91),Z1566,Z1566⟩,⟨(R u46 Z2304 46),Z6578,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3209 u110 110),(R (R Z7822 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u87 Z950 87),(R (R Z4758 u14 14) u78 78),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1827 4),Z5688,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6923,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),Z5759,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2661,(R (R Z7035 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z182 1),Z3875,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1219 96),(R (R Z4873 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2061,Z6030,Z2061,Z2061⟩,⟨(R (R Z2805 u114 114) u120 120),(R (R Z7282 u64 64) u128 128),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨Z436,(R Z4158 u109 109),Z436,Z436⟩,⟨Z1435,(R Z5326 u91 91),Z1435,Z1435⟩,⟨Z2234,Z6322,Z2234,Z2234⟩,⟨(R u57 Z3011 57),(R (R Z7565 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4574 u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5521,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2407,(R (R Z6685 u64 64) u128 128),Z2407,Z2407⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1084,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1084,Z1084⟩,⟨Z1963,(R Z5793 u109 109),Z1963,Z1963⟩,⟨Z2684,Z7108,Z2684,Z2684⟩⟩,⟨⟨Z264,(R (R Z3987 u14 14) u78 78),Z264,Z264⟩,⟨Z1300,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1300,Z1300⟩,⟨(R u121 Z2119 121),Z6110,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2883 u64 64),(R (R Z7352 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),Z4309,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1484,Z5401,Z1484,Z1484⟩,⟨Z2264,(R (R Z6398 u64 64) u128 128),Z2264,Z2264⟩,⟨Z3076,Z7688,Z3076,Z3076⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4634 u109 109) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1738,Z5549,Z1738,Z1738⟩,⟨Z2433,Z6781,Z2433,Z2433⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1119,Z1119⟩,⟨Z2003,(R Z5838 u114 114),Z2003,Z2003⟩,⟨(R u53 Z2731 53),Z7173,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4011 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1331,Z5076,Z1331,Z1331⟩,⟨Z2176,Z6194,Z2176,Z2176⟩,⟨(R u121 Z2938 121),Z7428,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4365 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1528 96),(R Z5429 u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2284,Z6500,Z2284,Z2284⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7768 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z895,(R Z4686 u114 114),Z895,Z895⟩,⟨Z1797,(R Z5657 u114 114),Z1797,Z1797⟩,⟨Z2472,(R (R Z6883 u64 64) u128 128),Z2472,Z2472⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1169 87),(R (R Z4857 u14 14) u78 78),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2027,Z5931,Z2027,Z2027⟩,⟨(R u117 Z2751 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,(R Z5151 u114 114),Z1363,Z1363⟩,⟨Z2207,Z6252,Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z7493,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4498 u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1583 96),(R Z5479 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u46 Z2350 46),Z6594,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3234 u64 64),(R (R Z7841 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R Z5693 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6937,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R Z5765 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2666,(R (R Z7052 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z6046,Z2078,Z2078⟩,⟨(R u53 Z2817 53),Z7298,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z464,(R Z4254 u91 91),Z464,Z464⟩,⟨(R Z1444 u91 91),Z5333,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2238,Z6342,Z2238,Z2238⟩,⟨(R u57 Z3015 57),(R (R Z7596 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4584,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u1 Z1663 1),Z5525,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2411 15),(R (R Z6708 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,(R (R Z4817 u14 14) u78 78),Z1093,Z1093⟩,⟨(R Z1972 u110 110),Z5814,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2714 u114 114) u120 120),Z7126,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨Z277,(R (R (R Z3991 u14 14) u78 78) u91 91),Z277,Z277⟩,⟨Z1311,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1311,Z1311⟩,⟨(R u46 Z2137 46),Z6130,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z2921 57),Z7367,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4322 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1496,(R Z5405 u114 114),Z1496,Z1496⟩,⟨Z2269,Z6426,Z2269,Z2269⟩,⟨Z3088,(R (R Z7704 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z843 65),(R Z4651 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u114 114),(R (R Z5562 u109 109) u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6803,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3791,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1126,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1126,Z1126⟩,⟨Z2009,Z5852,Z2009,Z2009⟩,⟨(R u117 Z2737 117),Z7185,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1337,Z5087,Z1337,Z1337⟩,⟨(R Z2183 u110 110),Z6222,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2942 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4378,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1535,(R Z5447 u91 91),Z1535,Z1535⟩,⟨Z2290,(R (R Z6529 u64 64) u128 128),Z2290,Z2290⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7789,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z914 u114 114),Z4722,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1813,Z5665,Z1813,Z1813⟩,⟨Z2498,(R (R Z6900 u64 64) u128 128),Z2498,Z2498⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3841,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1178 87),(R (R Z4861 u14 14) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2032,Z5966,Z2032,Z2032⟩,⟨(R u53 Z2755 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4041 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1398,(R Z5165 u109 109),Z1398,Z1398⟩,⟨Z2216,Z6266,Z2216,Z2216⟩,⟨(R u121 Z2975 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4522 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1634 96),(R (R Z5485 u91 91) u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u46 Z2356 46),(R (R Z6626 u64 64) u128 128),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3258 u128 128),(R (R Z7852 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4766 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z5701,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2585,Z6949,Z2585,Z2585⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u46 Z1935 46),(R (R Z5775 u114 114) u120 120),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2670,Z7080,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z218 65),Z3885,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u120 120),Z6074,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2844 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4275,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1469,Z5368,Z1469,Z1469⟩,⟨Z2242,(R (R Z6348 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 Z3036 121),(R (R Z7651 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4598 u114 114),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1694 65),Z5532,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2415,Z6721,Z2415,Z2415⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,(R (R Z4821 u14 14) u78 78),Z1103,Z1103⟩,⟨(R Z1976 u110 110),(R Z5822 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2718 u114 114) u120 120),Z7137,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R Z304 u23 23),(R (R Z3995 u14 14) u78 78),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1319,(R (R Z4897 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2145,Z6158,Z2145,Z2145⟩,⟨(R u57 Z2929 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4338 u91 91) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,Z5411,Z1500,Z1500⟩,⟨Z2273,Z6454,Z2273,Z2273⟩,⟨Z3098,(R (R Z7732 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z859,(R Z4658 u120 120),Z859,Z859⟩,⟨Z1765,Z5571,Z1765,Z1765⟩,⟨(R u46 Z2455 46),Z6836,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3806,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1157 87),(R (R Z4849 u14 14) u78 78),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2013,(R (R Z5859 u114 114) u120 120),Z2013,Z2013⟩,⟨(R u117 Z2741 117),Z7194,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4024 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1342,Z5103,Z1342,Z1342⟩,⟨(R Z2187 u110 110),(R (R Z6232 u64 64) u128 128),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2946,Z7459,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),(R Z4398 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1544,(R (R Z5456 u91 91) u109 109),Z1544,Z1544⟩,⟨Z2294,Z6546,Z2294,Z2294⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7807 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z926,(R (R (R Z4753 u14 14) u78 78) u91 91),Z926,Z926⟩,⟨Z1817,(R Z5680 u109 109),Z1817,Z1817⟩,⟨(R (R Z2506 u110 110) u128 128),Z6909,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3860,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1182,(R (R Z4865 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2040,Z5982,Z2040,Z2040⟩,⟨(R u53 Z2759 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4045 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1410,Z5177,Z1410,Z1410⟩,⟨Z2222,Z6282,Z2222,Z2222⟩,⟨(R u121 Z2982 121),Z7522,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4550,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1640 96),(R (R Z5498 u91 91) u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u46 Z2365 46),Z6646,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3263⟩,⟨⟨(R u4 Z989 4),(R (R Z4787 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),(R Z5725 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,(R (R Z6991 u64 64) u128 128),Z2635,Z2635⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29866 ok29866)
