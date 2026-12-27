import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s25420 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 139653010145376) (lf 155659) (lf 155659)) (node (lf 91277957943850287122169894) (lf 8560081961807954444302) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436448785) (lf 7674638258362913259556) (lf 5436448785) (lf 5436448785)) (lf 2056379)) (node (node (lf 3288473613) (lf 1022421579755667488) (lf 3288473613) (lf 3288473613)) (node (lf 846776247694688404) (lf 7305703368091958116372) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12691792317210438467608) (lf 104465416306736) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162395)) (node (node (lf 5973155865) (lf 1022439175163199568) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 6789194535126662774806) (lf 8389107765) (lf 8389107765)) (node (lf 827491) (lf 7674737355146901635140) (lf 827491) (lf 827491)) (lf 3473755)) (node (node (lf 98967322140834) (lf 8191147079233580695564) (lf 98967322140834) (lf 98967322140834)) (node (lf 5973286981) (lf 17181130778) (lf 5973286981) (lf 5973286981)) (lf 15906676941) (lf 2080894))) (node (node (node (lf 598041) (lf 1022413881831981068) (lf 598041) (lf 598041)) (node (lf 8781505959783715618958) (lf 127552879132686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698586323) (lf 7231979450987862016036) (lf 14698586323) (lf 14698586323)) (lf 14093884496544902529086)) (node (node (lf 1204243) (lf 15235055652) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 104463537258516) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002650) (lf 118759067680816) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3375405)) (node (node (lf 1270064576834265098) (lf 7231763265011608305676) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 139650796044470) (lf 103364159832086) (lf 139650796044470) (lf 139650796044470)) (node (lf 130307497435301) (lf 127556637229126) (lf 130307497435301) (lf 130307497435301)) (lf 3260777)) (node (node (lf 819750800968704162) (lf 114358605185036) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 6107537483) (lf 7305658338692754096160) (lf 6107537483) (lf 6107537483)) (lf 7047094321) (lf 126459138850916))) (node (node (node (lf 9597722763) (lf 140752723230734) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 6789095454835348815892) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 7674638259462424887334) (lf 119311307415701) (lf 119311307415701)) (lf 141304291885280)) (node (node (lf 1220629) (lf 1044959919931719728) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 8560262109091584475156) (lf 12416639145) (lf 12416639145)) (node (lf 140202833862875) (lf 7969930289725995352120) (lf 140202833862875) (lf 140202833862875)) (lf 3440955)) (node (node (lf 12684894349) (lf 7231799293808627335180) (lf 12684894349) (lf 12684894349)) (node (lf 11953868503918762827842) (lf 6051252716781923729434) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 7047274569) (lf 3187075)) (node (node (lf 11342766245) (lf 8559955861018387841038) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082829) (lf 7969822190140798730272) (lf 114912724082829) (lf 114912724082829)) (lf 2056371) (lf 112162266251316))) (node (node (node (lf 112159850864778) (lf 1022435872735952918) (lf 112159850864778) (lf 112159850864778)) (node (lf 33538661720085) (lf 1153009475469443092) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 8560262118987189125158) (lf 119311441748119) (lf 119311441748119)) (lf 3162383)) (node (node (lf 118209782145171) (lf 1044959920737026108) (lf 118209782145171) (lf 118209782145171)) (node (lf 105016045559963) (lf 7305631311597431685142) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401054597152) (lf 8560172059089269456956) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375437)) (node (node (lf 2617548835) (lf 7969714092754625363980) (lf 2617548835) (lf 2617548835)) (node (lf 1468220762355195970) (lf 96767358402586) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1958125) (lf 1425454)) (node (node (lf 12550791339) (lf 87970459942926) (lf 12550791339) (lf 12550791339)) (node (lf 14027382927) (lf 7969930276531855818784) (lf 14027382927) (lf 14027382927)) (lf 7986667575) (lf 8412679167994082541622)))) (node (node (node (node (lf 1161964990027153418) (lf 8412670172889455689804) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 97318524477583) (lf 1153022669206519822) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206733) (lf 6936804524210208047140) (lf 15101206733) (lf 15101206733)) (lf 208915598884924)) (node (node (lf 5436219409) (lf 1022435873407041568) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 8191147083631627206676) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272279) (lf 107763951239216) (lf 15101272279) (lf 15101272279)) (lf 3244321)) (node (node (lf 14563877015) (lf 15235481688) (lf 14563877015) (lf 14563877015)) (node (lf 138551150198964) (lf 7969786155846221561878) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 8560226106682844512324) (lf 1859779) (lf 1859779)) (lf 3375457)) (node (node (lf 125356406538405) (lf 7674674273965792755724) (lf 125356406538405) (lf 125356406538405)) (node (lf 7047159881) (lf 6789140497428692369440) (lf 7047159881) (lf 7047159881)) (lf 1040495) (lf 139651667968076))) (node (node (node (lf 1384593) (lf 1022425976460066828) (lf 1384593) (lf 1384593)) (node (lf 401449) (lf 5903633724897170210836) (lf 401449) (lf 401449)) (node (lf 14430134467) (lf 8560181053094384680996) (lf 14430134467) (lf 14430134467)) (lf 141304358887647)) (node (node (lf 1812127763) (lf 1022413883576811558) (lf 1812127763) (lf 1812127763)) (node (lf 855785096552431766) (lf 1153029266679037972) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1126021967331868874) (lf 1153043562209460272) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3457327)) (node (node (lf 14698111115) (lf 5903624713299868942348) (lf 14698111115) (lf 14698111115)) (node (lf 4765294659) (lf 7674728322658879438870) (lf 4765294659) (lf 4765294659)) (node (lf 1062975421309026468) (lf 8560262142076933308496) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375473)) (node (node (lf 1035927981531652258) (lf 8560262104693537964044) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698520779) (lf 6789194540624220913696) (lf 14698520779) (lf 14698520779)) (lf 974965) (lf 102266258800686))) (node (node (node (lf 10403045515) (lf 1022418280415428628) (lf 10403045515) (lf 10403045515)) (node (lf 12550856883) (lf 6051252713483388846100) (lf 12550856883) (lf 12550856883)) (node (lf 117112082825364) (lf 6936804525309719674918) (lf 117112082825364) (lf 117112082825364)) (lf 3383707)) (node (node (lf 1243039680132456466) (lf 1022431476971077688) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 833265998702641304) (lf 17181081620) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202699612375) (lf 1153035866164822072) (lf 140202699612375) (lf 140202699612375)) (lf 3350935)) (node (node (lf 103364831690892) (lf 1153003977374351372) (lf 103364831690892) (lf 103364831690892)) (node (lf 125907840311491) (lf 8560009910810986151962) (lf 125907840311491) (lf 125907840311491)) (lf 15638257893) (lf 3416479)) (node (node (lf 11879653541) (lf 6936651389728249266190) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 7231970441589584003104) (lf 130306155323533) (lf 130306155323533)) (lf 137454121795762) (lf 126455917625396))) (node (node (node (lf 1215997189231337482) (lf 140752723296278) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 101716973740197) (lf 7674584206371291693076) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 7231952435987167510576) (lf 122609976631447) (lf 122609976631447)) (lf 3326223)) (node (node (lf 117659959230615) (lf 1022431477776384068) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015911276715) (lf 8560009908611962896406) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345490641) (lf 114361826410556) (lf 141302345490641) (lf 141302345490641)) (lf 3342673)) (node (node (lf 12013838499) (lf 1153009474932572172) (lf 12013838499) (lf 12013838499)) (node (lf 14430052551) (lf 1153022670011826202) (lf 14430052551) (lf 14430052551)) (lf 1941675) (lf 123157516910646)) (node (node (lf 837765199679471754) (lf 7231862345302922264590) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966939791) (lf 1153035864554209312) (lf 14966939791) (lf 14966939791)) (lf 15638143161) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 8486466160781729382484) (lf 1335443) (lf 1335443)) (node (lf 105015105904807) (lf 1153029266276384782) (lf 105015105904807) (lf 105015105904807)) (node (lf 123709085556937) (lf 8560118002699601379364) (lf 123709085556937) (lf 123709085556937)) (lf 140754468946156)) (node (node (lf 14026940559) (lf 140752723378208) (lf 14026940559) (lf 14026940559)) (node (lf 34638307581975) (lf 7674674278363839266836) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 108863462883376) (lf 15101272277) (lf 15101272277)) (lf 3260709)) (node (node (lf 12416458905) (lf 15235530846) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705583) (lf 6936804516513626652694) (lf 69823216705583) (lf 69823216705583)) (node (lf 64328208785445) (lf 1153043563551637572) (lf 64328208785445) (lf 64328208785445)) (lf 3514795)) (node (node (lf 10847144907794660253730) (lf 1153024868095590412) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15638012103) (lf 7674584212968361459744) (lf 15638012103) (lf 15638012103)) (lf 8523735087) (lf 139652339056726))) (node (node (node (lf 1646761) (lf 1044959917515800588) (lf 1646761) (lf 1646761)) (node (lf 11879694480) (lf 7305586274501646270484) (lf 11879694480) (lf 11879694480)) (node (lf 8043744303020015894674) (lf 8560226089090658467876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153061709118554334)) (node (node (lf 12013707411) (lf 1022439172344627238) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 8560181044298291658772) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 7674692312553558081592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473717)) (node (node (lf 10805797013) (lf 7674512144379207122956) (lf 10805797013) (lf 10805797013)) (node (lf 13624713411) (lf 7674737329858134196246) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 8560289163674697580624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023)) (node (node (lf 3825541159) (lf 5534689832924518449166) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 7674638256163890004000) (lf 1663115) (lf 1663115)) (lf 974947) (lf 125356003328046))) (node (node (node (lf 13624369291) (lf 15234924564) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 6936696429023057936404) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 103365233573926) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)) (node (node (lf 14295441557) (lf 1044959920468590648) (lf 14295441557) (lf 14295441557)) (node (lf 32439015923739) (lf 6493947550754970746902) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 17181376568) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 158331889188880) (lf 6051252709085342334988) (lf 158331889188880) (lf 158331889188880)) (node (lf 125908377215173) (lf 8560027925209495666714) (lf 125908377215173) (lf 125908377215173)) (lf 1049465172316979368) (lf 3539325)) (node (node (lf 15637815465) (lf 7674539167076483022862) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 7674701306558673305632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852564565) (lf 8486511179185817124916))) (node (node (node (lf 11745222795) (lf 1044959918455324698) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 6494001592850987663380) (lf 99517816152213) (lf 99517816152213)) (node (lf 972895731106496662) (lf 8560118009296671146032) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277077)) (node (node (lf 2214797335) (lf 140752723673156) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 6936714444521079078934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622460577) (lf 8560262131081817030716) (lf 123709622460577) (lf 123709622460577)) (lf 3424599)) (node (node (lf 8338730055520019054755) (lf 6789149493632830849036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503909063) (lf 7674728324857902694426) (lf 15503909063) (lf 15503909063)) (lf 1958059) (lf 1671244)) (node (node (lf 4093943821) (lf 7674593210272011567118) (lf 4093943821) (lf 4093943821)) (node (lf 999913480043151502) (lf 127554087092256) (lf 999913480043151502) (lf 999913480043151502)) (lf 15571026104) (lf 123159530176596)))) (node (node (node (node (lf 204817) (lf 1022395190134030348) (lf 204817) (lf 204817)) (node (lf 131404458745999) (lf 8560226076996030562318) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 7674692301558441803812) (lf 5839167571) (lf 5839167571)) (lf 2089087)) (node (node (lf 11879587985) (lf 1022420480512458788) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 7231970434992514236436) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272217) (lf 114361021104176) (lf 15101272217) (lf 15101272217)) (lf 3227943)) (node (node (lf 1269787) (lf 1044959923018727518) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 8560117995003019984918) (lf 140200551866543) (lf 140200551866543)) (node (lf 13134604253569890156580) (lf 8560226107782356140102) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506533)) (node (node (lf 127005338443943) (lf 8560172032700990390284) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335817) (lf 1153011675298037792) (lf 14564335817) (lf 14564335817)) (lf 2089199) (lf 139652607492186))) (node (node (node (lf 1812045835) (lf 1022425976594284558) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 8559964871516177481748) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 17181212708) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17249067261)) (node (node (lf 14161207443) (lf 1022425978875985968) (lf 14161207443) (lf 14161207443)) (node (lf 1405154423310975000) (lf 8191291198819703324692) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825498701911) (lf 107764488110136) (lf 69825498701911) (lf 69825498701911)) (lf 3277113)) (node (node (lf 12684845205) (lf 1153002877862707212) (lf 12684845205) (lf 12684845205)) (node (lf 8338874188302428700867) (lf 8560262110191096102934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044962122311188646) (lf 17181687902) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3424627)) (node (node (lf 7046766629) (lf 7674512145478718750734) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1153018272367902752) (lf 44535388872717) (lf 44535388872717)) (lf 811059) (lf 7822239241346715402292))) (node (node (node (lf 1207006482650996746) (lf 1022413882503069718) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 33538930286629) (lf 7969714097152671875092) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151174) (lf 107763280150566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195149)) (node (node (lf 1252030384833749010) (lf 1022431477239513148) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 94905178115550791936065562) (lf 6493974572352735019030) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287299617) (lf 7674701321951836094524) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 15100813465) (lf 6936696424625011425292) (lf 15100813465) (lf 15100813465)) (node (lf 1026937276696404162) (lf 6789194537325686030362) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 811083) (lf 3441023)) (node (node (lf 385067) (lf 6936696425724523053070) (lf 385067) (lf 385067)) (node (lf 14966989003) (lf 8560172043696106668064) (lf 14966989003) (lf 14966989003)) (lf 8523800663) (lf 123157516910646))) (node (node (node (lf 2214731791) (lf 1022408385615937568) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 6789194534027151147028) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 7674692308155511570480) (lf 53332287348821) (lf 53332287348821)) (lf 3211543)) (node (node (lf 3825410069) (lf 1044959921408114758) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 8560027923010472411158) (lf 1548349) (lf 1548349)) (node (lf 1013431976446263456) (lf 7674728344649111994430) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293529)) (node (node (lf 10773348927599102173218) (lf 7305703363693911605260) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5436416071) (lf 8560226083593100328986) (lf 5436416071) (lf 5436416071)) (lf 2056363) (lf 1835104)) (node (node (lf 1433647) (lf 7231916388498450808846) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 8560036937906308562980) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1007675) (lf 123159932829786))))) (node (node (node (node (node (lf 548875) (lf 126459138850916) (lf 548875) (lf 548875)) (node (lf 105015240155307) (lf 1153018271159943182) (lf 105015240155307) (lf 105015240155307)) (node (lf 6510223433) (lf 96768029491236) (lf 6510223433) (lf 6510223433)) (lf 208915598884980)) (node (node (lf 5435957261) (lf 1022424878290599968) (lf 5435957261) (lf 5435957261)) (node (lf 846777897163456660) (lf 7674638249566820237332) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12691792317210304249880) (lf 1153025970023153712) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3244315)) (node (node (lf 10268893333) (lf 1044959922079203408) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 6936768487716607623190) (lf 12685107381) (lf 12685107381)) (node (lf 843875) (lf 108864805060676) (lf 843875) (lf 843875)) (lf 3490139)) (node (node (lf 125355601207458) (lf 8560081960708442816524) (lf 125355601207458) (lf 125355601207458)) (node (lf 7047028805) (lf 1153049058291286042) (lf 7047028805) (lf 7047028805)) (lf 16980484301) (lf 117661435084876))) (node (node (node (lf 598057) (lf 1130500272888872972) (lf 598057) (lf 598057)) (node (lf 8781505959233624260750) (lf 17181032462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916739) (lf 7674728330355460833316) (lf 14295916739) (lf 14295916739)) (lf 14093884496544902398014)) (node (node (lf 1543675923) (lf 1022439172210409508) (lf 1543675923) (lf 1543675923)) (node (lf 855785096552530086) (lf 7305793440084505690132) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12765696388194831515674) (lf 122057602613296) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391789)) (node (node (lf 12550627475) (lf 7674485122781442850828) (lf 12550627475) (lf 12550627475)) (node (lf 139650796044462) (lf 8560136009401529499670) (lf 139650796044462) (lf 139650796044462)) (node (lf 1062977070778040516) (lf 17181491270) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359083)) (node (node (lf 1035923583082487970) (lf 8560226075896518934540) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 6107521035) (lf 7674593220167616217120) (lf 6107521035) (lf 6107521035)) (lf 202317522337872) (lf 139653412798566))) (node (node (node (lf 10403029131) (lf 1022405086275698708) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 7674539170375017906196) (lf 12550840499) (lf 12550840499)) (node (lf 118761551708356) (lf 96768163708966) (lf 118761551708356) (lf 118761551708356)) (lf 3162371)) (node (node (lf 1243022086067363858) (lf 140752723509296) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 12416639129) (lf 1153040261795479572) (lf 12416639129) (lf 12416639129)) (node (lf 15101321431) (lf 114361557975096) (lf 15101321431) (lf 15101321431)) (lf 3473723)) (node (node (lf 12684796045) (lf 7674521151578461880332) (lf 12684796045) (lf 12684796045)) (node (lf 11953940565910847266882) (lf 6493974574551758274586) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 7047258185) (lf 3219847)) (node (node (lf 11879653543) (lf 1153002877996924942) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 101165807632416) (lf 112713566560397) (lf 112713566560397)) (lf 1859795) (lf 116560312827956))) (node (node (node (lf 1171471) (lf 15234940950) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 6493992585651732906004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 17181229094) (lf 122610110881991) (lf 122610110881991)) (lf 3211535)) (node (node (lf 100065759912082) (lf 1022431477373730878) (lf 100065759912082) (lf 100065759912082)) (node (lf 103916399648939) (lf 7674566193072293806102) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025179345) (lf 7674737350748855124028) (lf 123710025179345) (lf 123710025179345)) (lf 3457357)) (node (node (lf 3422855203) (lf 87970325725196) (lf 3422855203) (lf 3422855203)) (node (lf 1468229558448218178) (lf 8560081968405024210970) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1941731) (lf 100067638165556)) (node (node (lf 11745452171) (lf 8560009904213916385294) (lf 11745452171) (lf 11745452171)) (node (lf 14966988943) (lf 114359947362336) (lf 14966988943) (lf 14966988943)) (lf 17248887001) (lf 8486529194683838267446)))) (node (node (node (node (lf 1204363) (lf 8486466156383682871372) (lf 1204363) (lf 1204363)) (node (lf 105015240155279) (lf 8560136005003482988558) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432081) (lf 7231952429390097743908) (lf 14027432081) (lf 14027432081)) (lf 1711436586065756220)) (node (node (lf 9731956877) (lf 15235022880) (lf 9731956877) (lf 9731956877)) (node (lf 65425170178103) (lf 8560081965106489327636) (lf 65425170178103) (lf 65425170178103)) (node (lf 14564384969) (lf 8560172052492199690288) (lf 14564384969) (lf 14564384969)) (lf 3277089)) (node (node (lf 10805780629) (lf 1022439175700070488) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 96767089967126) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1153040265016705092) (lf 1859747) (lf 1859747)) (lf 3408225)) (node (node (lf 1368103) (lf 101164465455116) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 6936714450018637217824) (lf 13490512069) (lf 13490512069)) (lf 909359) (lf 123159530176596))) (node (node (node (lf 1646737) (lf 1022431474018287628) (lf 1646737) (lf 1646737)) (node (lf 401425) (lf 6051207677487115059220) (lf 401425) (lf 401425)) (node (lf 14430134419) (lf 1153030367264423972) (lf 14430134419) (lf 14430134419)) (lf 141304358887615)) (node (node (lf 3422773267) (lf 1022424878693253158) (lf 3422773267) (lf 3422773267)) (node (lf 855784546461073558) (lf 7674737328758622568468) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1126021967331868826) (lf 1153049059767681072) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3195187)) (node (node (lf 14698373275) (lf 6124985642184786214924) (lf 14698373275) (lf 14698373275)) (node (lf 5033730115) (lf 107762206408726) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 122059750096976) (lf 1892455) (lf 1892455)) (lf 3408241)) (node (node (lf 1384489) (lf 1153040261258608652) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 7010555469509138186272) (lf 13758980235) (lf 13758980235)) (lf 958563) (lf 112161863598126))) (node (node (node (lf 11476787339) (lf 1022420479438716948) (lf 11476787339) (lf 11476787339)) (node (lf 12282388643) (lf 6125039689778361270292) (lf 12282388643) (lf 12282388643)) (node (lf 118761551593620) (lf 7674674288259443916838) (lf 118761551593620) (lf 118761551593620)) (lf 3178761)) (node (node (lf 1243039680132481045) (lf 1130517868027969592) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1531963) (lf 8560289130689348747284) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 1153040264211398712) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 103364428988556) (lf 5903651734897633214476) (lf 103364428988556) (lf 103364428988556)) (node (lf 125908377182403) (lf 6493992588950267789338) (lf 125908377182403) (lf 125908377182403)) (lf 15638257833) (lf 3441021)) (node (node (lf 12416524453) (lf 7231799294908138962958) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 7674692299359418548256) (lf 130305886822541) (lf 130305886822541)) (lf 8389566565) (lf 138550545711156))) (node (node (node (lf 148437156888591) (lf 1022431474957811738) (lf 148437156888591) (lf 148437156888591)) (node (lf 101716973740181) (lf 90169885884436) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 7674674293757002055728) (lf 118211661586583) (lf 118211661586583)) (lf 3178773)) (node (node (lf 117659959222418) (lf 1022435875822960708) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015911276699) (lf 1153009475603660822) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025113761) (lf 8560226102284798001212) (lf 123710025113761) (lf 123710025113761)) (lf 3424597)) (node (node (lf 11476983971) (lf 7674584201973245181964) (lf 11476983971) (lf 11476983971)) (node (lf 14430036163) (lf 7231970438291049119770) (lf 14430036163) (lf 14430036163)) (lf 1958115) (lf 1523770)) (node (node (lf 4094042149) (lf 90169483231246) (lf 4094042149) (lf 4094042149)) (node (lf 14966907023) (lf 118757993938976) (lf 14966907023) (lf 14966907023)) (lf 17181769944) (lf 123158993305676)))) (node (node (node (node (lf 1597587) (lf 9298140915524447191126) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 1153030365788028942) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556881) (lf 1153022670682914852) (lf 123709085556881) (lf 123709085556881)) (lf 1153060609606910140)) (node (node (lf 10805715085) (lf 1022408385884373028) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091763) (lf 101165002326036) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564368585) (lf 8560181059691454447664) (lf 14564368585) (lf 14564368585)) (lf 3309861)) (node (node (lf 14563942553) (lf 15571116136) (lf 14563942553) (lf 14563942553)) (node (lf 69823216672815) (lf 7231952421693516349462) (lf 69823216672815) (lf 69823216672815)) (node (lf 13134604255219359170628) (lf 7969930297422576746566) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3375461)) (node (node (lf 10847144912192706764834) (lf 8560145011103226118156) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14027399365) (lf 7969732118148251156512) (lf 14027399365) (lf 14027399365)) (lf 17114718439) (lf 123159932829786))) (node (node (node (lf 109962438312080) (lf 1022398488803180558) (lf 109962438312080) (lf 109962438312080)) (node (lf 97318457376912) (lf 7674521155976508391444) (lf 97318457376912) (lf 97318457376912)) (node (lf 1744981) (lf 1153035864822644772) (lf 1744981) (lf 1744981)) (lf 1153061709118554302)) (node (node (lf 14161191059) (lf 1044959919260631078) (lf 14161191059) (lf 14161191059)) (node (lf 11511025036863824265240) (lf 1153030366190682132) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 8560136028093227171896) (lf 1826911) (lf 1826911)) (lf 3178809)) (node (node (lf 10805797005) (lf 7969660049559096819724) (lf 10805797005) (lf 10805797005)) (node (lf 14161584323) (lf 114359276273686) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 127557845188696) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539313)) (node (node (lf 7046766631) (lf 5903624714399380570126) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 7969786161343779700768) (lf 14698504387) (lf 14698504387)) (lf 974931) (lf 138550143057966))) (node (node (node (lf 7453250302387237781643) (lf 1044959918052671508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6863008549520194945170) (lf 7231844334202947633172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106488855) (lf 8560136018197622521894) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 14295670933) (lf 140754334187576) (lf 14295670933) (lf 14295670933)) (node (lf 94905178124558541550665770) (lf 7674539171474529533974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690018385) (lf 8560289150480558047288) (lf 53332690018385) (lf 53332690018385)) (lf 3342661)) (node (node (lf 1297089471455625232) (lf 6125039685380314759180) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125908377247941) (lf 1153011674895384602) (lf 125908377247941) (lf 125908377247941)) (lf 909411) (lf 3359103)) (node (node (lf 15637881001) (lf 6051252710184853962766) (lf 15637881001) (lf 15637881001)) (node (lf 1062963875027697804) (lf 7305793446681575456800) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7852564533) (lf 8486529193584326639668))) (node (node (node (lf 95667176464522) (lf 738678306463055904) (lf 95667176464522) (lf 95667176464522)) (node (lf 103916265447589) (lf 7674593213570546450452) (lf 103916265447589) (lf 103916265447589)) (node (lf 999917878962077846) (lf 1153022671488221232) (lf 999917878962077846) (lf 999917878962077846)) (lf 3293461)) (node (node (lf 3825410071) (lf 1022435875957178438) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 7231862349700968775702) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345441441) (lf 127555966140476) (lf 141302345441441) (lf 141302345441441)) (lf 3178841)) (node (node (lf 1351717) (lf 8560036924712169029644) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 1153029267081691162) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1859787) (lf 1736788)) (node (node (lf 1351112876781551652) (lf 6789194530728616263694) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 1071971074081079438) (lf 17181179936) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1024123) (lf 123159664394326)))) (node (node (node (node (lf 335889) (lf 1022405085738827788) (lf 335889) (lf 335889)) (node (lf 8781505959783715651750) (lf 1153035863346249742) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 103365099356196) (lf 6107603027) (lf 6107603027)) (lf 69826975096895)) (node (node (lf 14027071633) (lf 1022421580024102948) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 7674692292762348781588) (lf 101717107859607) (lf 101717107859607)) (node (lf 8265118743802991411352) (lf 8191291214212866113584) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3260711)) (node (node (lf 1270046982567772170) (lf 140753059471464) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 140200551833775) (lf 1153022669743390742) (lf 140200551833775) (lf 140200551833775)) (node (lf 130307766132933) (lf 1153035867104346182) (lf 130307766132933) (lf 130307766132933)) (lf 3539301)) (node (node (lf 127005338427555) (lf 8560181039900245147660) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 6494001599448057430048) (lf 15638077641) (lf 15638077641)) (lf 17114718383) (lf 125359358771296))) (node (node (node (lf 1812062219) (lf 1022431474152505358) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 1153003977911222292) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 1153049058962374692) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141304359002337)) (node (node (lf 12013756563) (lf 1022431476434206768) (lf 12013756563) (lf 12013756563)) (node (lf 101717107974313) (lf 8560226080294565445652) (lf 101717107974313) (lf 101717107974313)) (node (lf 69825364451415) (lf 8560172056890246201400) (lf 69825364451415) (lf 69825364451415)) (lf 3309881)) (node (node (lf 12684845197) (lf 5903633720499123699724) (lf 12684845197) (lf 12684845197)) (node (lf 1613893) (lf 1153040261929697302) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 17181769832) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473779)) (node (node (lf 3825606697) (lf 7969660050658608447502) (lf 3825606697) (lf 3825606697)) (node (lf 1495239061920104516) (lf 6936804522011184791584) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 111830139851395718072385586) (lf 8486322028001467220020))) (node (node (node (lf 9731940491) (lf 1022420479572934678) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286613) (lf 87970862596116) (lf 33538930286613) (lf 33538930286613)) (node (lf 103366625961301253300994070) (lf 114360350015526) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3244301)) (node (node (lf 1252047977019793426) (lf 1022435875286089788) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 94905178124557991190806554) (lf 6789122477532624715798) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401457315920) (lf 8560145037491505184828) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260743)) (node (node (lf 15100813457) (lf 7231844329804901122060) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276964839618) (lf 7231916395095520575514) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 811051) (lf 3473791)) (node (node (lf 483371) (lf 7231844330904412749838) (lf 483371) (lf 483371)) (node (lf 14027415695) (lf 7674737335355692335136) (lf 14027415695) (lf 14027415695)) (lf 8523800631) (lf 8265060179407863906358))) (node (node (node (lf 3288473615) (lf 1022413883174158368) (lf 3288473615) (lf 3288473615)) (node (lf 846777897163571364) (lf 6936768486617095995412) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48934106603545) (lf 103365904662576) (lf 48934106603545) (lf 48934106603545)) (lf 3227927)) (node (node (lf 5972893717) (lf 140752723689542) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 1153011674626949142) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214564909216) (lf 1153035866567475262) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3342681)) (node (node (lf 99517145063587) (lf 7674638245168773726220) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286983) (lf 1153035864151556122) (lf 5973286983) (lf 5973286983)) (lf 1663147) (lf 1867876)) (node (node (lf 34637904994343) (lf 7674638246268285353998) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 6789194542823244169252) (lf 1712209) (lf 1712209)) (lf 2072827) (lf 125359358771296))))) (node (node (node (node (node (lf 286739) (lf 138553766936676) (lf 286739) (lf 286739)) (node (lf 97318524510351) (lf 101164599672846) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223377) (lf 8560081973902582349860) (lf 6510223377) (lf 6510223377)) (lf 1711436586065756220)) (node (node (lf 3288604689) (lf 1022425977802244128) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 7969786154746709934100) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 7305793455477668479024) (lf 123709622509781) (lf 123709622509781)) (lf 3178785)) (node (node (lf 10805780631) (lf 140752723771472) (lf 10805780631) (lf 10805780631)) (node (lf 16980091067) (lf 7231916392896497319958) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 8560181070686570725444) (lf 1876195) (lf 1876195)) (lf 3539291)) (node (node (lf 1026919682362613922) (lf 1153018271025725452) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5973352521) (lf 6125057710773940551712) (lf 5973352521) (lf 5973352521)) (lf 138554371768524) (lf 119860458373196))) (node (node (node (lf 1188989886728962064) (lf 1022418279878557708) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1450033) (lf 1153043559927758862) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 8560172045895129923620) (lf 14295916691) (lf 14295916691)) (lf 14093884496544365527102)) (node (node (lf 1812111379) (lf 1044959919126413348) (lf 1812111379) (lf 1812111379)) (node (lf 855785096552530070) (lf 7674728321559367811092) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 104576584825607806998102042) (lf 127555160834096) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3457325)) (node (node (lf 14698111123) (lf 8559928838321111941132) (lf 14698111123) (lf 14698111123)) (node (lf 139650796011694) (lf 7674701301061115166742) (lf 139650796011694) (lf 139650796011694)) (node (lf 1062977070778040484) (lf 8560289158177139441734) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457387)) (node (node (lf 1035927981128999074) (lf 1153035863212032012) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1679563) (lf 91270202834976) (lf 1679563) (lf 1679563)) (lf 202317522337840) (lf 139654889193596))) (node (node (node (lf 11476770955) (lf 1022407285298987028) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 8559982885914686996500) (lf 12148170915) (lf 12148170915)) (node (lf 118761551708308) (lf 8560081975002093977638) (lf 118761551708308) (lf 118761551708308)) (lf 3416479)) (node (node (lf 1243039678253408274) (lf 140754334122032) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 12416622761) (lf 122055723565076) (lf 12416622761) (lf 12416622761)) (node (lf 17114603743) (lf 8191291218610912624696) (lf 17114603743) (lf 17114603743)) (lf 3506491)) (node (node (lf 87971266199692) (lf 82472767504396) (lf 87971266199692) (lf 87971266199692)) (node (lf 11953940565911115726917) (lf 7674566195271317061658) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 7047258153) (lf 3375485)) (node (node (lf 12416524455) (lf 5903633721598635327502) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323589) (lf 8560118000500578123808) (lf 130306155323589) (lf 130306155323589)) (lf 1859763) (lf 123157382692916))) (node (node (node (lf 1215997189231337482) (lf 1022439171270885398) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 93091568025196665124454420) (lf 6789140490831622602772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 1153049059096592422) (lf 122610110881943) (lf 122610110881943)) (lf 3244303)) (node (node (lf 117657945956498) (lf 1044959920871243838) (lf 117657945956498) (lf 117657945956498)) (node (lf 103916399648923) (lf 7969714098252183502870) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345490649) (lf 8560181066288524214332) (lf 141302345490649) (lf 141302345490649)) (lf 3490125)) (node (node (lf 11208532131) (lf 8191075021639542636556) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504451858498) (lf 1153018271965249562) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 2056429) (lf 1474612)) (node (node (lf 12550758563) (lf 6493992582353198022670) (lf 12550758563) (lf 12550758563)) (node (lf 16040730767) (lf 8191291205416773091360) (lf 16040730767) (lf 16040730767)) (lf 17248886969) (lf 125356808634426)))) (node (node (node (node (lf 1335435) (lf 8412724216084984234060) (lf 1335435) (lf 1335435)) (node (lf 131404458762415) (lf 7674728318260832927758) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101206729) (lf 7674674287159932289060) (lf 15101206729) (lf 15101206729)) (lf 208915598835772)) (node (node (lf 10805715087) (lf 1022439171941974048) (lf 10805715087) (lf 10805715087)) (node (lf 31339772698647) (lf 1153018271562596372) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 1153029268558086192) (lf 14564384921) (lf 14564384921)) (lf 3326241)) (node (node (lf 12416393365) (lf 1044959922616074328) (lf 12416393365) (lf 12416393365)) (node (lf 34638576148527) (lf 8560081966206000955414) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 127556503011396) (lf 1876069) (lf 1876069)) (lf 3473761)) (node (node (lf 56628540203047) (lf 8560117989505461846028) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 7231862355198526914592) (lf 14027399367) (lf 14027399367)) (lf 8523735143) (lf 119861129461846))) (node (node (node (lf 1384601) (lf 1022435872064864268) (lf 1384601) (lf 1384601)) (node (lf 97318457376912) (lf 6493929535256949604372) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698569923) (lf 7969930278730879074340) (lf 14698569923) (lf 14698569923)) (lf 141304358756543)) (node (node (lf 10134659219) (lf 1022431475763118118) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 7969885233938512265236) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 7010609525898806263864) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3375413)) (node (node (lf 120409073868939) (lf 6493920523659648335884) (lf 120409073868939) (lf 120409073868939)) (node (lf 5570601027) (lf 8560172038198548529174) (lf 5570601027) (lf 5570601027)) (node (lf 57731273252903) (lf 127557308317776) (lf 57731273252903) (lf 57731273252903)) (lf 3441009)) (node (node (lf 2751782949) (lf 17181016076) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 7231916398394055458848) (lf 1663171) (lf 1663171)) (lf 958547) (lf 119858445107246))) (node (node (node (lf 13624270987) (lf 1022431474555158548) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 6493974571253223391252) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8560118003799113007142) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 12147925139) (lf 1022435875017654328) (lf 12147925139) (lf 12147925139)) (node (lf 34638710399003) (lf 1153043560330412052) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587351) (lf 122058139484216) (lf 17114587351) (lf 17114587351)) (lf 3195205)) (node (node (lf 103364831641740) (lf 6493947545257412608012) (lf 103364831641740) (lf 103364831641740)) (node (lf 117111747322053) (lf 7231862351899992031258) (lf 117111747322053) (lf 117111747322053)) (lf 15638241481) (lf 3473789)) (node (node (lf 15637749925) (lf 82472901722126) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027697860) (lf 103364830920736) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8389566549) (lf 8412670159695316156468))) (node (node (node (lf 96216999387275) (lf 1022435873004388378) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915996995749) (lf 8560027921910960783380) (lf 103915996995749) (lf 103915996995749)) (node (lf 999917878962176198) (lf 101166881374256) (lf 999917878962176198) (lf 999917878962176198)) (lf 3195157)) (node (node (lf 1253401) (lf 15235317828) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 6493992586751244533782) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490593) (lf 1153035866433257532) (lf 141302345490593) (lf 141302345490593)) (lf 3490133)) (node (node (lf 12013854883) (lf 8560027917512914272268) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 103364428267546) (lf 15503777987) (lf 15503777987)) (lf 2056431) (lf 123157785346106)) (node (node (lf 3288637453) (lf 8560027918612425900046) (lf 3288637453) (lf 3288637453)) (node (lf 16040845455) (lf 8560262115688654241824) (lf 16040845455) (lf 16040845455)) (lf 17181769912) (lf 125358016593996)))) (node (node (node (node (lf 1597603) (lf 8486529212276024311894) (lf 1597603) (lf 1597603)) (node (lf 105015105904783) (lf 7969930266636251168782) (lf 105015105904783) (lf 105015105904783)) (node (lf 1008921229187940496) (lf 7010609514903689986084) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140754468946108)) (node (node (lf 11879456909) (lf 1022413883442593828) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 8560117993903508357140) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368537) (lf 1153030368069730352) (lf 14564368537) (lf 14564368537)) (lf 3162407)) (node (node (lf 14564139161) (lf 2097379) (lf 14564139161) (lf 14564139161)) (node (lf 105015911309487) (lf 7674674279463350894614) (lf 105015911309487) (lf 105015911309487)) (node (lf 13134604255219359170596) (lf 114362497499206) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3424613)) (node (node (lf 10847144912193109426215) (lf 7674728317161321299980) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14564270277) (lf 90170691190816) (lf 14564270277) (lf 14564270277)) (lf 1958119) (lf 125358956118106))) (node (node (node (lf 1138699) (lf 1022405085873045518) (lf 1138699) (lf 1138699)) (node (lf 11879645328) (lf 7969669061156398088212) (lf 11879645328) (lf 11879645328)) (node (lf 48933972254741) (lf 1153040262869221412) (lf 48933972254741) (lf 48933972254741)) (lf 1153061709118423230)) (node (node (lf 10403111059) (lf 1022418282294476848) (lf 10403111059) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 7969930269934786052116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034775) (lf 7674701319752812838968) (lf 53332690034775) (lf 53332690034775)) (lf 3211577)) (node (node (lf 12684894363) (lf 81373255860236) (lf 12684894363) (lf 12684894363)) (node (lf 14161600707) (lf 8560226081394077073430) (lf 14161600707) (lf 14161600707)) (node (lf 1071984270166999238) (lf 17181638744) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3359091)) (node (node (lf 3288670245) (lf 6051198666989325418510) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 96767761055776) (lf 14698504331) (lf 14698504331)) (lf 974899) (lf 139649654702126))) (node (node (node (lf 1155085) (lf 140752723279892) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 7305631310497920057364) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 7674701309857208188966) (lf 52232641470535) (lf 52232641470535)) (lf 3326217)) (node (node (lf 954862087250813074) (lf 1022421581634715708) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 94905178124558541550665754) (lf 6051252714582900473878) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690018337) (lf 1153043562746331192) (lf 53332690018337) (lf 53332690018337)) (lf 3162439)) (node (node (lf 1297089471455625232) (lf 6493974566855176880140) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 954875284611965122) (lf 6494001596149522546714) (lf 954875284611965122) (lf 954875284611965122)) (lf 909387) (lf 3383707)) (node (node (lf 8560118009301034123428) (lf 6493974567954688507918) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062962225558880396) (lf 7674728328156437577760) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7852433461) (lf 102266795671606))) (node (node (node (lf 1187857) (lf 1022407286104293408) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 91269397528596) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917328870719638) (lf 7010609521500759752752) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326229)) (node (node (lf 5972893719) (lf 15235334214) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 7674584207470803320854) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345375905) (lf 17181409340) (lf 141302345375905) (lf 141302345375905)) (lf 3211609)) (node (node (lf 3557105701) (lf 6789194529629104635916) (lf 3557105701) (lf 3557105701)) (node (lf 1646665) (lf 108861986488346) (lf 1646665) (lf 1646665)) (lf 1859755) (lf 1753174)) (node (node (lf 1351112876781551628) (lf 6936768483318561112078) (lf 1351112876781551628) (lf 1351112876781551628)) (node (lf 1071978771065159822) (lf 7231871364596804927524) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1040507) (lf 126458199326806)))) (node (node (node (node (lf 598033) (lf 1022407284762116108) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 118756785979406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 8560136017098110894116) (lf 6107619411) (lf 6107619411)) (lf 69826438225983)) (node (node (lf 14027202705) (lf 1022425978070679588) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 103364025614356) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 8560226095687728234544) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 1270064574753816586) (lf 5903597691702104670220) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015844192430) (lf 7231970436092025864214) (lf 105015844192430) (lf 105015844192430)) (node (lf 130307766132901) (lf 8560262136579375169606) (lf 130307766132901) (lf 130307766132901)) (lf 3359079)) (node (node (lf 127005875298467) (lf 1153030365653811212) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638143177) (lf 6936723457217891975200) (lf 15638143177) (lf 15638143177)) (lf 1958063) (lf 138553498501216))) (node (node (node (lf 2885902347) (lf 1022435872199081998) (lf 2885902347) (lf 2885902347)) (node (lf 3959873587) (lf 5903651739295679725588) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 6789194543922755797030) (lf 119311307530437) (lf 119311307530437)) (lf 17249067233)) (node (node (lf 14161240211) (lf 1022435874480783408) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974297) (lf 1153035863748902932) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025195735) (lf 7674737348549831868472) (lf 123710025195735) (lf 123710025195735)) (lf 3359035)) (node (node (lf 10805747853) (lf 6493929530858903093260) (lf 10805747853) (lf 10805747853)) (node (lf 46734412161093) (lf 127553416003606) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 3252619)) (node (node (lf 7046832169) (lf 81373390077966) (lf 7046832169) (lf 7046832169)) (node (lf 1495239061920104460) (lf 7231952427191074488352) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2056419) (lf 102266661453876))) (node (node (node (lf 13758472331) (lf 1022425977131155478) (lf 13758472331) (lf 13758472331)) (node (lf 64325524332597) (lf 8191075026037589147668) (lf 64325524332597) (lf 64325524332597)) (node (lf 122610110882003) (lf 8560226090190170095654) (lf 122610110882003) (lf 122610110882003)) (lf 3260685)) (node (node (lf 1252047979033067543) (lf 12617277500) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 105016045559987) (lf 6936696430122569564182) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457315872) (lf 7674728343549600366652) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293511)) (node (node (lf 123156108083344) (lf 7305631306099873546252) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026937276964864197) (lf 7674638252865355120666) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 614443) (lf 3506559)) (node (node (lf 3959808043) (lf 7674566188674247294990) (lf 3959808043) (lf 3959808043)) (node (lf 14966988999) (lf 108862389141536) (lf 14966988999) (lf 14966988999)) (lf 7986798679) (lf 8412634131997808754742))) (node (node (node (lf 5435957263) (lf 1022418281220735008) (lf 5435957263) (lf 5435957263)) (node (lf 846777897163571348) (lf 7010555462912068419604) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 103971162662587912732344344) (lf 8560136023695180660784) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277079)) (node (node (lf 3825475609) (lf 1022435876628267088) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 6494001593950499291158) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214162190496) (lf 127556100358206) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3359067)) (node (node (lf 125906229436579) (lf 7969786150348663422988) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 8560262112390119358490) (lf 7047028807) (lf 7047028807)) (lf 9224444023323630321834) (lf 1884262)) (node (node (lf 26941189316623) (lf 7969786151448175050766) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448841) (lf 6936768495413189017636) (lf 5436448841) (lf 5436448841)) (lf 2089211) (lf 126458870415456))))) (node (node (node (node (node (lf 548883) (lf 138553901154406) (lf 548883) (lf 548883)) (node (lf 105015240155303) (lf 8560117990604973473806) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396644407632368042000) (lf 1153018272636338212) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1711436586065756220)) (node (node (lf 5436088337) (lf 1022431475360464928) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 96766955749396) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384981) (lf 7674728336952530599984) (lf 14564384981) (lf 14564384981)) (lf 3211553)) (node (node (lf 12416393367) (lf 140754334384208) (lf 12416393367) (lf 12416393367)) (node (lf 16980091061) (lf 7674638250666331865110) (lf 16980091061) (lf 16980091061)) (node (lf 1892579) (lf 114362363281476) (lf 1892579) (lf 1892579)) (lf 3318163)) (node (node (lf 125356406513826) (lf 7231952416195958210572) (lf 125356406513826) (lf 125356406513826)) (node (lf 7047094345) (lf 6493992592248802672672) (lf 7047094345) (lf 7047094345)) (lf 909415) (lf 123158993305676))) (node (node (node (lf 1253521) (lf 1022420478901846028) (lf 1253521) (lf 1253521)) (node (lf 401455) (lf 5682272796012252938260) (lf 401455) (lf 401455)) (node (lf 14698602707) (lf 7674737337554715590692) (lf 14698602707) (lf 14698602707)) (lf 115457101795695841518534718)) (node (node (lf 3422724115) (lf 140752723410980) (lf 3422724115) (lf 3422724115)) (node (lf 828762948696850582) (lf 8560172037099036901396) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245066907) (lf 17181311024) (lf 122610245066907) (lf 122610245066907)) (lf 3522861)) (node (node (lf 12550627467) (lf 1152999579327774732) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 7305793441184017317910) (lf 1597507) (lf 1597507)) (node (lf 1044961022799544484) (lf 1153043563685855302) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3285391)) (node (node (lf 1035927981531660455) (lf 118756651761676) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13758980291) (lf 8560036935707285307424) (lf 13758980291) (lf 13758980291)) (lf 202317522141232) (lf 100067235512366))) (node (node (node (lf 13624254603) (lf 1022413882368851988) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 1153006176934510612) (lf 12148170899) (lf 12148170899)) (node (lf 972894631594852500) (lf 1153018272770555942) (lf 972894631594852500) (lf 972894631594852500)) (lf 3514795)) (node (node (lf 10182981059645284720658) (lf 1022420481854636088) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 12416622745) (lf 127553281785876) (lf 12416622745) (lf 12416622745)) (node (lf 14967070935) (lf 8560226100085774745656) (lf 14967070935) (lf 14967070935)) (lf 3522875)) (node (node (lf 103364831690900) (lf 8559964867118130970636) (lf 103364831690900) (lf 103364831690900)) (node (lf 117111747289283) (lf 87971265249306) (lf 117111747289283) (lf 117111747289283)) (lf 13282128667113555558440) (lf 3391869)) (node (node (lf 15637749927) (lf 6493929531958414721038) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 1153022670414479392) (lf 114912724033677) (lf 114912724033677)) (lf 1728691) (lf 125356405981236))) (node (node (node (lf 148435143614474) (lf 1044959918186889238) (lf 148435143614474) (lf 148435143614474)) (node (lf 103916265447603) (lf 7231862348601457147924) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 6936804530807277813808) (lf 119311441649815) (lf 119311441649815)) (lf 3260687)) (node (node (lf 963870386017198226) (lf 1022425980218163268) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 103916399583387) (lf 87970996813846) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025179297) (lf 7969930291925018607676) (lf 123710025179297) (lf 123710025179297)) (lf 3260753)) (node (node (lf 11476967587) (lf 8560009903114404757516) (lf 11476967587) (lf 11476967587)) (node (lf 1468229559387750471) (lf 7231952423892539605018) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1941707) (lf 1490998)) (node (node (lf 12550758539) (lf 6789140487533087719438) (lf 12550758539) (lf 12550758539)) (node (lf 13624729743) (lf 8560226086891635212320) (lf 13624729743) (lf 13624729743)) (lf 17248755897) (lf 126456320278586)))) (node (node (node (node (lf 1597579) (lf 8412679184486756958292) (lf 1597579) (lf 1597579)) (node (lf 131403519221903) (lf 107761669537806) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206673) (lf 101166076067876) (lf 15101206673) (lf 15101206673)) (lf 141304224653501)) (node (node (lf 11879456911) (lf 1044959918857977888) (lf 11879456911) (lf 11879456911)) (node (lf 65424767508503) (lf 7231952420594004721684) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622493385) (lf 7674737344151785357360) (lf 123709622493385) (lf 123709622493385)) (lf 3195173)) (node (node (lf 14563877013) (lf 140752723837016) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705591) (lf 1153018271696814102) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 17181474884) (lf 57731139018789) (lf 57731139018789)) (lf 3490145)) (node (node (lf 10846928735012546469922) (lf 8560136003903971360780) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14564270279) (lf 7305649331493499338784) (lf 14564270279) (lf 14564270279)) (lf 7449927727) (lf 125358687682646))) (node (node (node (lf 1646745) (lf 15234859020) (lf 1646745) (lf 1646745)) (node (lf 11879694504) (lf 6789077440436839301140) (lf 11879694504) (lf 11879694504)) (node (lf 14698569875) (lf 114360215797796) (lf 14698569875) (lf 14698569875)) (lf 140203773386943)) (node (node (lf 10403094675) (lf 15235072038) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 8191246162823429537812) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020317460381850) (lf 7231970454783723536440) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3424565)) (node (node (lf 981886983751221386) (lf 6789068428839538032652) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 1153029266813255702) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 17181573200) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457393)) (node (node (lf 3288670247) (lf 1153049057351761932) (lf 3288670247) (lf 3288670247)) (node (lf 1794251) (lf 7305703374689027883040) (lf 1794251) (lf 1794251)) (lf 958515) (lf 123156980039726))) (node (node (node (lf 11476885643) (lf 1022435872601735188) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 6789122476433113088020) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 7674692302657953431590) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 14295408787) (lf 15235219512) (lf 14295408787) (lf 14295408787)) (node (lf 34638576115739) (lf 1153049057888632852) (lf 34638576115739) (lf 34638576115739)) (node (lf 1144037465621479638) (lf 127555697705016) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3260741)) (node (node (lf 1318945) (lf 8559982881516640485388) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 7674584209669826576410) (lf 125907840344261) (lf 125907840344261)) (lf 15638241449) (lf 3506557)) (node (node (lf 12416589993) (lf 1153003977508569102) (lf 12416589993) (lf 12416589993)) (node (lf 936861435992506508) (lf 8560136014899087638560) (lf 936861435992506508) (lf 936861435992506508)) (lf 8389566517) (lf 8265105214304626065460))) (node (node (node (lf 11745239183) (lf 15234973722) (lf 11745239183) (lf 11745239183)) (node (lf 103915996995733) (lf 1153011674492731412) (lf 103915996995733) (lf 103915996995733)) (node (lf 999917878962176150) (lf 8191183127821809025072) (lf 999917878962176150) (lf 999917878962176150)) (lf 3227925)) (node (node (lf 1677910037) (lf 1044959921273897028) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 6789140491931134230550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345441489) (lf 118759872987196) (lf 141302345441489) (lf 141302345441489)) (lf 3408215)) (node (node (lf 12013887651) (lf 1153011673955860492) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 8560136011600552755226) (lf 127008023044291) (lf 127008023044291)) (lf 1958091) (lf 125356808634426)) (node (node (lf 4094042125) (lf 1153011674090078222) (lf 4094042125) (lf 4094042125)) (node (lf 1071978771065159878) (lf 1153040262600785952) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 17181638840) (lf 138552156323916)))) (node (node (node (node (lf 106663500726410) (lf 127558583541864) (lf 106663500726410) (lf 106663500726410)) (node (lf 105015105872015) (lf 114358739402766) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 7231970443788607258660) (lf 1728595) (lf 1728595)) (lf 139105000063164)) (node (node (lf 14026940557) (lf 1022418281489170468) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 1153022669609173012) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 7969930285327948841008) (lf 15101272265) (lf 15101272265)) (lf 3211559)) (node (node (lf 7969822190145161576596) (lf 2097403) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200551866551) (lf 101165136543766) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134550210374361710628) (lf 8191291226307494019142) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3457381)) (node (node (lf 96218610196643) (lf 107761535320076) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012101) (lf 8560027928508030550048) (lf 15638012101) (lf 15638012101)) (lf 16040911023) (lf 138553095848026))) (node (node (node (lf 1006739467) (lf 1022413881966198798) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 82473304375316) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 127554355527716) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1148555359906676926)) (node (node (lf 12013723795) (lf 1022420481317765168) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423445192728) (lf 114359142055956) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 69825498701915) (lf 7674728341350577111096) (lf 69825498701915) (lf 69825498701915)) (lf 3227961)) (node (node (lf 10403094669) (lf 8559955859918876213260) (lf 10403094669) (lf 10403094669)) (node (lf 14161633475) (lf 1153035863883120662) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999206) (lf 127558247841886) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3391859)) (node (node (lf 3825541157) (lf 6493920524759159963662) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 8560081971703559094304) (lf 1679437) (lf 1679437)) (lf 811091) (lf 100067638165556))) (node (node (node (lf 5167521805) (lf 1022405086409916438) (lf 5167521805) (lf 5167521805)) (node (lf 29140480991253) (lf 7674566191972782178324) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 7674728331454972461094) (lf 52232641372183) (lf 52232641372183)) (lf 3178765)) (node (node (lf 1237015) (lf 1022425979681292348) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 6125039690877872898070) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332689952801) (lf 7231979464182001549372) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 1297089471455625232) (lf 6789122472035066576908) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878649893058) (lf 6789149501329412243482) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 909355) (lf 3408255)) (node (node (lf 1400875) (lf 6789122473134578204686) (lf 1400875) (lf 1400875)) (node (lf 1062963875027648652) (lf 107762877497376) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523800679) (lf 112162400469046))) (node (node (node (lf 1140973581) (lf 738678308073668640) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 1153012774004375572) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 7231970450385677025328) (lf 1777753) (lf 1777753)) (lf 3162391)) (node (node (lf 2214797333) (lf 1022439174492110918) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 90170020102166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909264) (lf 1153049060572987452) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3277145)) (node (node (lf 6778429477) (lf 7231916387398939181068) (lf 6778429477) (lf 6778429477)) (node (lf 4899528773) (lf 1153030366593335322) (lf 4899528773) (lf 4899528773)) (lf 2056395) (lf 1785946)) (node (node (lf 1351112876378849292) (lf 7010555459613533536270) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1071978771065127054) (lf 7674593222366639472676) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1007707) (lf 138552827412566)))) (node (node (node (node (lf 335897) (lf 1022408384273760268) (lf 335897) (lf 335897)) (node (lf 8781505959783715651726) (lf 122055320911886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 1153024869706203172) (lf 14430150867) (lf 14430150867)) (lf 14093884496544902529118)) (node (node (lf 7674638256168252850316) (lf 1022431475628900388) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642841239) (lf 8560136008302017871892) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002698) (lf 1153035865627951152) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326247)) (node (node (lf 1270064576834265106) (lf 6493893502061884063756) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1144019321196298414) (lf 7674692293861860409366) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 128108474179749) (lf 1153040265150922822) (lf 128108474179749) (lf 128108474179749)) (lf 3457383)) (node (node (lf 127005875364007) (lf 7969930265536739541004) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 7231871362397781671968) (lf 1663051) (lf 1663051)) (lf 7449944113) (lf 139653010145376))) (node (node (node (lf 5033385995) (lf 15234875406) (lf 5033385995) (lf 5033385995)) (node (lf 92484965266054652776169490) (lf 6493947549655459119124) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311307530389) (lf 6936768496512700645414) (lf 119311307530389) (lf 119311307530389)) (lf 17249050849)) (node (node (lf 7748434236364146507923) (lf 15235153968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 118757188632596) (lf 12416639157) (lf 12416639157)) (node (lf 15101321435) (lf 8560181064089500958776) (lf 15101321435) (lf 15101321435)) (lf 3391803)) (node (node (lf 12684894357) (lf 6789077436038792790028) (lf 12684894357) (lf 12684894357)) (node (lf 55531042086981) (lf 17181098006) (lf 55531042086981) (lf 55531042086981)) (lf 7047274597) (lf 3449251)) (node (node (lf 7046897705) (lf 8191020979543525720078) (lf 7046897705) (lf 7046897705)) (node (lf 1495239061920055308) (lf 7674674284960909033504) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2056403) (lf 7896044232040197341236))) (node (node (node (lf 13758505101) (lf 1022431474689376278) (lf 13758505101) (lf 13758505101)) (node (lf 31339638464533) (lf 8560009907512451268628) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 1153035864956862502) (lf 119311441748167) (lf 119311441748167)) (lf 3326221)) (node (node (lf 118209782161559) (lf 15235252284) (lf 118209782161559) (lf 118209782161559)) (node (lf 105016045559979) (lf 7231844335302459260950) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401457250336) (lf 107764756545596) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342663)) (node (node (lf 1335331) (lf 7674566187574735667212) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7969786158045244817434) (lf 1630279) (lf 1630279)) (lf 13355992208999971373098) (lf 3539327)) (node (node (lf 11745452195) (lf 7969714093854136991758) (lf 11745452195) (lf 11745452195)) (node (lf 16040730823) (lf 8560181050895361425440) (lf 16040730823) (lf 16040730823)) (lf 7986798647) (lf 9298077847537477845046))) (node (node (node (lf 2214731789) (lf 1022420480244023328) (lf 2214731789) (lf 2214731789)) (node (lf 828761849185206420) (lf 7231916391796985692180) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12691760790363645214744) (lf 1153024870511509552) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293463)) (node (node (lf 5972959257) (lf 15235416144) (lf 5972959257) (lf 5972959257)) (node (lf 8389107771) (lf 7674593214670058078230) (lf 8389107771) (lf 8389107771)) (node (lf 1859683) (lf 17181425726) (lf 1859683) (lf 1859683)) (lf 3391835)) (node (node (lf 125906229469349) (lf 96766418878476) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416069) (lf 127553684439066) (lf 5436416069) (lf 5436416069)) (lf 16980484325) (lf 2064508)) (node (node (lf 34637770711055) (lf 96766553096206) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510223437) (lf 7231916400593078714404) (lf 6510223437) (lf 6510223437)) (lf 2056411) (lf 138553498501216))))))
set_option maxRecDepth 524288 in
private def p25420 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a2309c5fb0c2525be2ff8e048c8707bc0f5896e8013190c0044c65810a02245df404b80e6012c026c04d0af9317e63285a118bd1ece11387b29cdf0dcc28483350b9139b62e480bf1ccd39ae2ba81e703ca1724734c4290856005a733c5751ccd38de07d8e369ccf15cc0298dd49ccb30fc633828d1605398e0a681471cc3010c03045318b1a14c23cbc17703e50b0e3ce84b70f2d0b0616182c081bf037c72d4499892e126272fc5eb0bda04541644e5d874a0fd272dc48d08e5396621085c89caf0aac1518e1701be0b0616080328e2f124c2f546c78d8e1b2c38b460b8be6182a704c4e10e8f38243a345b58be616d26ddc0f91b6d1ab628087130d5a1454131853d055a17b26a8c5cb0c0d1a9639886a48c0f17cc303460583ba35422dac6051b7616d266dccdb0a1e335a35ec4bb0c3d182e30586bc9c6f10d471b4e5588be1722729c2530b910c362fc81dd061a0b4a38bc75f1bc51ac638b87310d61394612082bf04fd393e0d688b29c6338c401246e18dc20eea726c7310e2d392e24884468cc31d0433080669c930c3c3b346e98b1a14ba327c73d0c9e0092346c6e902a61b243464e478ec20c443b54e458b96140413f827d02e60be428a86051c871c5439f874a9c8319843a08685016538fe08380329c7b081c0d14e3b8de619de3a086768933126401947378e921cdc2dd47bd85fe0c043de46518ca2009271cc1531c5338a433d4e379c6638d606286f58dea19b63a1866c9c670e042414e319c4e1932717c68902ad200605180da8ff320043fc84bb0fe5196608480e28243048432c47398e7e1ce42dd4e2d8d0a38ae3a086609c531cf43444e278e861962712c28d1b6d388e0898099006538861cc85ea9c3f19643a186788ca3194406287270ce138762418db3804a36cc37b4e1b812200ca70cc11500650b5e0ed82ff05ad1c162e686028c2f17ec30b44a585ae1c142524e1785560a8c05a810701c9377e2fe859b1bbd1c1636386cb0e0938562fe85930c651c3e2fc830f0e1d18462fd86109c2702640ae46f18e7e1bc26dfc09d00651d4e36586c68e3f1cc438f46218bf20c3c6df45b58ea61af42fa86210b6a0b4a708c70b09b9383e6b387449c1b1694112821a9c17107425a849e9c131d243854e078bae163430f4e058ae6170c2574e03868e005a700c3a50799375e1cb80329a8718046a182f51a8a093c1288dd69bff046c34286818e821a026fec68b1bf736cc0124d438c0215ec0f281e71a8537e634486b78e7a1ada37cc6f90d771c1c35d4def890a37ba392c5890c3d157e392855e9bef10b400b46458c8a1d1a6fac1e10af937ce30083190b3618da6f8c353079937be20f846e8dfb1d5437e46258bea18926f6c3711a7d1c3e2ed86228c8f191c3874db5804a36d415c4deb8b12176c30f42318846109400b422f846200a41174197832e088a6f4c5910bea176c18986209bcf0ec41d680169bcb17d43018dc11bc717d42eb858d0c4114ce28185329bc3141c2ca83710a7518362e6860c9bbf0c643194ddd863618ca6edc1c703821492391c5070a16068a324c6490e46157a6ecc55f0e8a1d5439147038c8e1c0a6e7c6011b9d1bfe3a486fe9baf0ed41d98016874f0eac1d380169bab142428580168dc71cc43714dd38b4a37463a387490e5537361d085f51b99373e18286169b9b1d5c32286ff0ea619243a286030b5a127a6e5c5891b9317d43104dc78a0a15fc2924dc582da09240d44dc383c2087a6e0cdbb0ea508060ec8227040136fe11e82d28c3f17d430f46e18dfa1d543704dbd8dfa36ee3aa87448d531cc43544db9815a03526dbc2b7004a36d635c8db38e4e19426d8c1c102ca06126d7c299059136b60e18207034136ae33681218e861a1a08fc1210002047a059c07f02a102c605980b10b9136a612182ee9b4f09041524da588ba17226d1cda3175206fc5db4da3837606f45e24da1817a10f425384309b3f367c5f6838717c1367e1c4838517cd36760b281829b37141428483569b27364c5ec837f17cd36662c085509b2f365c5ef837717b1365e1be838317a536560b581e89b270e1c1c18bd49b2316546c7c3a50af936366c68ba7035a2e5a6c6c1b303722e126c5c1af037a2e9a6c4c1bd03722e1a6c3c1c50065361618e859b0641360e09b813b14a136061c880329aff17f42e44d7d826204d41404d7b827a0504140468f8e861a3a6bbc1c11aed35e6088815c9aef05940d24d75812a025c5d84be997ce17945f44d73812602644ba46d58e821b52208c4110065182e32487450c151b162f986bd0d8a192432387450e0612842d6860a9ae30e6c0194d6f8b9a17d42ec84190ab7182c3a286490d7a1cd4169855b0b75356e21085ff097e356a6b6c027093535ae20c847908b135a62ce83f89acf1d5435e47098e12136a6a0cd410961353e28085d31a9d359623c84da8a4714142914d638cf61cf43324d618bfe0ea42574d4b8bfe352a6afc5fb0b06185a384cd470e1135762ff8427098e356e1d784a89ab317fc21384c7075e12c26abc50506a614a26aac5cf060218126a9c7570d7f1d2435f4d5184760b4a6a7c1770a3135362fa86fd0c921d143014d4b875e109c2584d498bee106c24f4d478eaa1d4a6a2c4af0b8e0bd26a1c4af1a8310b421780169a7f141c2cb819f0a7534f6013802d0469) (q (ReplayFast.packedGroup 6 0x32a7cfc2910a5a064a34fc52d03220d9c366869e9b1f0d641aa85811b1d3e7634a818f03f201ca7cdc51b078a0d5a7ccc07f1f2f028c3284f958ad215ec1e94f93822202346eb43f7873610521f8c3f107ed3e462c986368cbf0d04364865e9c430e6c7104f8f813a10527c6cf7f08293e2e06c8005031d39762cc8e5c9f1315842b783d29f0f1b2433a4f8586fa193a7c1c24105453e062cb819f0a6d3dfe1e083c90af93df60db80f31bf53dee00c801b1ef31aec15a4f77887a17227bac0ef014603147b880669ee70e941e94f4581163d127b8c66f0cc93dbe05d85c89edb028c0624f6b8ce61aec15c4f6982d206127b3c5810a493d9601485509ec7113424d4f61852a17227afc0a501893d7640086798cf219b40624f5b851a05840c94683806e1a0a331ce270cc53cce0618f3301b53d6601b80688d07019c7ac8662823b02a408e80db0cf61a0a7acce2700b13d5e34086569eab17141534f539aa60b4a7a8c1c90309374e6e986029e9f034c13e82810396060a7a6c0991af13d2e0788f3d0152199433d80da9e931ef43e58f4785f61fa27a2c04100c13d0e21885c89e83390c2894f3f80f601e45d84f3d8076019a79dc08700fa2752074c29901d1328665084d919311d061c587409e2f180478b4f2584923c9279cc41908713cde2ca819d0a753cd60618f338cda19e2313c5910c4d3cc611c8eec9e5f097c4ab4f2d84920a92795c1b91bf53c6612483171e323c6a794c249062e0bc2793c65d0ce13c9618a8f2383c20bda11fc23f0c993c8673582ee8557067c1554f1f816a039278ec5b30aaa127a78dc3170c653c662b882f69e2f09242e44f158b2a0dc429a4f1382ee174c28a4f1185fa1812397c59b0e5d3c3e12581a29e1b0afc2f74f0b84820afc13d4f0982ee098a783c41b09413c1624885ea9e070cfc28c4f018606090c1928eeb86063baa77fc0d304f93bf617285c89df71adc15c4ef99cd60bd277bc409074a3ae62ca8eb89deb16042914ef38ab2127a778c041002d3bbe08180e29ddb140c2ef87389dd7090c1784ee981a6111a773c53d0a6d3b9632a87449dc7021c770cdfd02a13b7e32786648d8b1b1416a4edd821203a276dc1c5034d3b6606984449daf107c2224ed5868e110a769c24304f93b46336864c9d9f16041ac4ecd8b9a180c6de873e9a8704ac6a14ecb83b60bec16c4ec98b3a15f2763c419086d3b1612185c889bb173423c86070e8e1372192c2f503c20c92761c7570c8a180a760c5cb0c053afe0f281e704613ac620d8eb09d7b04440194ebb875212a275cc37107dd3ade19983549d6b164c3184d4d9a9a127c2aa86031b82187a758c5cd1cfe353424f87571d613ace109857c9d63155430f4ea58a92376e29a85390ac2165c6ed8ea503413abe6e086069d5b05a40c04eab8dda1d3a754c091043d3a9e2c2857c9d4b05942924ea185fa3a82751c0d3048a380c2244ea18c0e383c16a4e9f8b260e3c1ce85349d3b107c2214e9b838e068274cc3411d2f1b240124e95871e0e442f54e9380960fca39bc7370ead3a462bf85229d1f01240394e8d820e038a745c1d30aa13a2623c8e119cfe3842743c30305e93a160e782c88443087c11081df03493a0e0f082ee9d0336f43034e7f8c8a1c1273ec33f08f210642e884369cf719dc3254e79881239de1d28df18b0237c273ac409074a0fba739c3a10e4d39c621b86ed0e3139662c083530a4539162bf86109c1736f43014e05875e12a2309c5830c2537762c186109b5f10746d0c3a1093d360e2cc84c50c6135160e885509a8302d4071475588e611b421580e28e930cfc28942db83ba0b6a3a1c5990c610fc62b783f08e830cbc1b9473f87423522356c5d30d591cf62f98e44894b17e4252455b8be6156a382c5f30e091cee2ff8d408e6b18046a245318a0614c2398c5ff1cb11cbe2fe8ddc8c0b17e430246e98a061ba216bc5f905ad1c9e2fb8e0a8e43041c6d742018b1608020cbc1df032d1c760998d828e2b11746d04711812a08d2289c5010a2514be281852e8c4717d431146a38e921a8a32ac7550ca91c1e3aa871c8d9f1c9c367469b8e4e1a6a348c7270d211976393865c8dcf1c9c39046678e4e199a36dc7270dcd1b6639386da8d331cf434c467b8e7a19ea337c73d0cdd1b2e39e86d88d4f1b2c35346ed8e221bb2372c7110dc9157e398855e8df71cc439746af8e7e1aba375c73f0dd51b4e39f87148d931b2436946df8d921bea366c6c90dbd1a76383869c8d271c1c349423f8e8608fa355c7430d9900263a080088d2b1d0434a45bb8e7616ea32ac7350b7508fe355823e804b195401246538ca60092326c64d0049192e325802485a717e416942db8bf20b6a16ac5f905a90b662fc82d88c0717cc30146098be61822313c5f50c4d127e2fb849e894317dc25044a38bee128a28ac5010a29145e28085168a33140428c4ddb8a0a376a6d4c6011b5136760e08d9c9aeb024c6ba46358bfa18d2319c5fd0c6518c62fe86308c6f17f431b44ad8bfe12b2255c5ff09550bde30082f6896317fc25844a98bfe12a2257c5ff095d18562fd861482e3142c0b843398a120ce229dc5070a75149628285248a4f141429345398a0e14e229bc5070a6d14d6283853485df180417742f18c020bc2179c60105e50bd630082f49aab17cc6aa45298a0a) (ReplayFast.packedGroup 6 0x352e1878d4b0c4101467b78051025d3f9618b8fe4a20b3b0c7fa50e9848e43a237ac0fb0de938660e78e18a2070d5c0078060a203072411a50ff853611840734dad852e36b27b3c3551ece0d6287ecfa5030543ee07a864ea1f3148c0c150f78ace0fd287ac59d07e543ce0df81010c9d43c60478e8ea1df097c06550ed842a15f2864c097219135c60e88d70a1d70144027857ca1d3091400b50e781360532872c015030519863308152a1c70e841dd4ec58c023b12870c245048e379a86fc127024637526e8cdd10b4d42ae79e80a92155192628185870c9143762a48f80a1b715fc30b50d98ebe1892767cecf07a50f3e1e783d30b02401286bcdd5065e17241278016a1ab092474150d38a1214141ac44c9884e13242544679814619e27b6c0ef1ed94346083829901c512066fd86f70901433e1f88741213e0e942ca83f4a19b0d5484f833107dd432e7139098a1930f1c03050c789e2057234fc07303f21a7a862c2b50cfe0362861c50f0f8d41de83b83729edf02f47b750c1806e43026abc5811aad42be0ff90aea18301dc02c50bf86fe37ea85ec38f006542ee04390b981e23b8285bc3b7213142d6276815ca16708442be4edf9dbe3cf2858c3831dc142be29681949c6300e40418e3121353dd601b8f74a15b19f436c8360a157358c06c4e358226418a23fce3508fd42a61948360a14f0e5c1ac50a587220dca851c45108f940968128150a1434224061509f865e0e2c1aa509d872a126a84dc0830772016284cc03900b1425e26690609c7303c471c80daa12b074c019509382264246046815c91df03cc0df80d9056e19fe35d867e8cf303bc33c88ee8d0701dc341508f806e01dc033508d9f660392845c1511bf20ada844c66d0d0e0542843c0a32095421605680e485270a4c2e44d81839a3602330c6610d09420e22b8f5ca10305a4129507f804e00a41498267059141f61988356a0f70ca474c426b81aa09ac2e450798e8241de2ca85369ebf03dc7af4047808a011c2be507588ca4192839c3990212119424d46f989061be415c50718a3e0d5a837c08700fa275a836c1c11ffd41ae3448150a0d300a40188061001e0d52833c0fb070a19421b1c3290a5a0d8a832c1091e3d418e04980328daf0e64277841486830ddc194836106821aac36b50618b3218da82fc3f1074a0fbc7c490398b3a40e282ec4cd1be5416e2668742a0b30ccc1ad420f840a083c2be505788a6036a82acf790ca5064e1be852d0ca61a740c9505381ea0e24795505181e202a471c80d88deb031437a847c88d311a405c80e4a09f02d432c4d6d805635b2826c00d00e506b60d6816102f13d7607780a31eb9412e0a98dab018935c604e8d70a09300ec032504780923752822c4531e9701e47a55043857e403a712c0fd1c4939263c08e490ed521164228897118e0984424504180f220ea81fc5a1110d40ce42180fb111123be05180d891d323a4477837f1205393e8198e4f114940f607f80f7109d40ee0459039808201ca81bc6b905713d46282850b1ea140d6044807b10751f3613087cc908b40d44258259108940d612d825f113140ce0dc81b3112523a61c3838311d120ae03f8087105540c613b900ea05f40bc46081af116540be0de81b3115140661c79018a05b19f406d502b814a38da814c8ff0b4222fa813c0f508a238ee06d8e3b08f91f0e3e187c7067e1f02090c12102a54096342867701b1403e282850b201d220e2878882a04703c406d44718b8611c41ee846ea0431714283850b034a068c18d82a4a03f222c47f84d912110616282850b039a061280ec8f1086a243a80dc883086a2222250c4b5083a128280cc5070a12118c1b9501787260d5a80ac8a510a6097c46846c9804a1b241a250138726025c1e384148d8f0c443638604a0231714283850b005a04540d182a6a01f072c0c2490b81ee06cc7cc486591ee242c2298864a01b02bc805c0431ba940262828507005e00b42a841258252049400b40bb80a202ec0974db39b6611f2803c5610ad2087a802c32f06b1400e1d783f488d711ac2e45001838a06926dcc1031b713ffe0b2818083cb093c0f282ee9d3714ec74d85349ffb14a40e685229ff7024c1e94ff9811a3a3a39dc3a90959079e2bd81e503ce1cea7fbc3170c6d3fd62ed8dc89fe7072c0c44ff1883e17226d7ce811b5d3fbe757861e9fdb041407242398472178432a4feb8c7237727f4c37108d91af62ec86bc9c5f193c7174d4b8ea61d7c6e444bd897a352a7f3c4bd1d753f9612482ee9fc7157c2dd4fe19c9a1c027efc4c10c613f760e681889fb7108c2f58fd9872e0d5a7ebc7030e9e18227eac5fd1fa709042e44fd183b60b4a7e7c4b71c0d3f3629e82250b493f2e0b281a09c0310247004fc987520ecc1ab4fc784f2112a7e2c1131f87026c0ae4fc1848e033413e4fbf8b020f341ea8523012e15362a7854d00653ef62108ed89b4f0afc6d34fbb8b9e0bf43034d61884e35827dcc461053f0a7c2e44fb7882a02441fc4fab8042008c15a8fab018d3ed603c81509b2336441b94fb3817202dc2e44669800e000403383610d9a19a27d8c4350146031a7d7c53b0aa10f5e1eb8567079d1a36043868d080d3eb612781e505e93eae35d86729f530ddc19480c51f0e0d027d3c52d03213e9600680609f4701fc07b8fa19da2))) (q (q (ReplayFast.packedGroup 6 0xf32189c31106261f52755c33f0e0a3aac76351d19c861c126f4cd471bd107de0fb808103e53ce679c84df010a01fc0fa4f398112020c0fa4df981fa055c6fc82b29e6f11e479c4eaf85fe3aba766c3110c493b068c583711d723cdc0708de687cf15ec1f3822299b73b043a586eb0e9a1b8c20d833f1d9a438c2698436982b336c60a43bf88020efc04085a68dc30cfc1d0873f07fe1b822a9c5db0aa545ce2ec9172a39f16243124eed847a3bb28bed17d0e0947363a48e430c0d472e05290a181ee42828e4c5db1d5d128e25191c79b7a1c128e2c3ff0e11470e39f8fe11e0547062cc83eea37f0fbc705c38f06e536862d985a91c163682899d0eb2265026604c8234a37b07bc4d651bb809204ba84ac39b212946e625c91b78bb21c928dac4b71d6146ce25b86251cfe1d5a0b5c16b054d3e2e20f848708dd19ee33d86991f15038e7d980e2a36311842e4514d825645328c4cd55060205dc8c4874aa35f020c83351ad8606034c7694ec983c23b22216c42d1c863b027e3cd5706a63f1a8cfc3a10abd463e18390da8cd30de433450ff8986463a781c5d11e0514ce2eb85328e9317443a440b9817243fa7efc63b1fbd1cd6182812b233e1cd234fc1b30d3d46ae07b86509fbf18442b08fde8c6b18c46c28634a353077c18e51219f964482702c4cb1c0908b6103822c877b02141de51a7860e18528d2c5870b45468e19d853d1d210c3611e830c9e67028c79951a183ba0b4a8cfc5670c2d46761978356a3370ffc2d34e3b81ea38ea2b7c56f07a9154e11e85f9096e106c2a95199872a11228cbcf45226246561d883f4a3270cec2244485883e121476c5191890a13ea8c7c41f090a3fa28c5c37108e9352e0ed8d4a9d5f0c3c303918b1d5d352e2c48d4a9def130c77b518d80ba0eac1e943498b020e9c1a480168207040c073434986920f328c5c7450aae359c3104ef984863be2305c60b05a546263578262a3030cbc87a511da23a14ea772c5011dca3b02882c36b06713bce0ed8d4a8e1f1d2c3a287390dfa3bca075cfb301d510be0ef842e8c3f162488245538e1e187c3ac85530e71383e0ed82ff2302383c169518786e23fa48278474a2eb162435e461f8bee187c3ac91750ead46160bb8f130d6209928c1cd670e250b5e17f82d70c1914ce2c68532a3030bfc3064fbb84763b947dd517f8b3218ca8becdbd1e0d45ee0a3814d008604ba8bcc1690b914526125914885af383c16b517784da17228bac7390dfe3bca8b9c4bb1d6145c6095873aa2df08dc30b82f905a508b60e1822ca2db0c146af4df58bfa166c6fa44c9875213228b5c4cb0e8545a6173857c9e6b028c0778f349cf739ec06d514fa29e3e428b3c11302b93a0e18c8e828a6b164c29a470d8df61c328b2c6e30775458e070842b017d45862b985c8a2bf43a42e4515d8a7a456a256c3af095910be0cd842ea2b70afc2f84e8784863a1a8acc3870c9d455e2ce83f4a2ab0e0424045df8bbe14ba0c6c18d0401454e1818d42877b100403f85a70aaa0ef2716ce2d02a53cd679a80d8a2a336ac0a947298e5216928a0c5032281453e259873ea29b0ebc25f84ac9ca7004c00a8e52a297109c2e45149849a005a8a3c5832219451604a8ffca2873d140a251418bba1ce2773c18b1dcd44fe2c98536a27b0e541aa513b83be066c0b84e9b9d3604ba89cc59b063618da89bc4091ee544d6009812ea2673dbc0975131812a0182897c0b521a10bce18c81e105e544b61e183cb0af93c8e18c8f228947106c1d084a28cab1954389512b8ac215bc1e65129872a0d62893c5831c0144962c585a4a1ab152429b4fcd862a4352255c4ab1f9a0d52192c33106a90bc619282f0a247152475291218a4a149c1c5832f0b020d5288fc10f01a944761b78016a237367410d822303921452394c7070e513a4e2ce821a8ae315c42ba857b1d253ff60e882349fcb106c2514df7813a08d219bc337086104b630082f70b923dbc0968df69f9b12ac01883970302149274dc00f086114560478234895714a47fe8180885f165c10d8fcd0a6d10b62e5851488270ecc09284ab095a10bc1da8016876710b41d984a8866b005419a8e9a8823104c2084f1b9e3615c47f24fe78c7a18ca706c5971f02067c29e8e0c8f2f109c7f34751860207641138d550f2e1a9c3a84eaf9d5e3722788cfbb1c1e3c427e8c23b05f63f4237cc1010df13e3604b8f8c9df3180477c4f218c023c82028c57700a1421e078908688ff03ec23f507b86ee41ea862c0f32189064e0d9819284d7043413551198a0e1722825c0f720953f6e21e8fda9cd718047354d4b8bb6352a879c38921e53b1e2e68ec69c7302a471c50af836642ba334c07d0cd13e660788f989f6b03f47da4f9f83663e7a744c4b51d113a6e2c98e9a9feb16247fa50ff821243fa877c0f921dd445e03e8f3c86c70e0c1b151158a0a3f4a82bc0f520ad444e07b80c49f27074c7c94fb181ea3ec27d3c1b31f4d444631e8f04a21f02548804f9b87363e6a886c3070c2d42160819084a0e7138c8395071872e41c2808c10920213e0e15f8f829eb301dc7ac510b8392060a79fc07d1e7d3cee0448f3a81d3041c07445318bae14c2400c0ef10011ba62eb86e89c7b070c71e471586661c52884c1cf0e2140e60459038a20f18fc6ee4fcb83823f2a802c38b2009) (ReplayFast.packedGroup 6 0x244c42c85070a7e201a42cc505100920963f0808d0ad615cc2e1850510b211148699005072642d41f747e1811a1f823fbc0410092052a1b3c88b03fe23b43fb9207104a13d4276836723ad20963fb882510b3170c0178113245120960ae85050a1200ac7fd47f7a1e60e4c8fc90d28f7f222c47685050a12429c3df91f911da07fc2f192528f7f07fc445808d0f7e1f8608984f302b91efe476888b21f6222c0ff88ed072e1a64282850906ae1794853853d0b86141c43283e10aa20f8c0e381cd0bc611b422290852466113c43c87f7104a171415385050f7e1f8444b88588f7f15d42e285cb0a261b4c3a58d511aaa0be417f82f504f61efa43cc13f1abd21064408875248e21e40b080a10082022c42185c30b8a215c05f829102763e7443f866b248107fe0ff88411121431e13c81849ff70d5c2b9856301363fea420c8ed1082044c89b809b218d44de2b1920b240e15cc1e98093022647f4248815c908323b42f585ef1f26210287dc3970ae6170c28285630a12434c1ab8445027a0f4a857c0ef1e6507fe0ff888b11da141428490fb072621941ab83b7215e1a0c41450af8a0a14241c9835721a6219404d8063081242bc2e185c50b7a399c0678445241a39b287dc8ed00c643cc031856b0ae60fcc1b3c56b0ae6170c282900507ea406422241ff91da495c1b381fea1e704f48f7436786ce15cc1af856b00c60fca868c5c308890d9e2e183930136434c868836708894346282850907260d5c432809b0216158c8684f9781de3e5a868d13702b942be2e1815d0262044c22246cb8ad615cc1f946998a0a141c6a2436789e2459a0ffc5050a0e1424443839310ca434c1ab881b076e00dc03b80590cb6195c715806903f207fc900887903fa351443d41ff8cde1b2c219888f06fa1a64444920b10863db442b81ff10fa03e40df864e83ff07fc14dc29b244907fe447837d06be48ac43c836703fe113407488808d330df434c85c308ee43cc222887d206221d40dc90fb10ae02b477790d1050a0a6c44090af10f1496617f86068877106421d52578ae60d7c2b5806307f60fca903c5c30a0a14241ad8357072a11128f7c5730a0a158c28483d306b60d5c8f791f9819e481a48dc91b23f2241292acd631001483e14488ee90cb14142848393241d217648888f508ae218a227c86524aa113c228885ca4ab23cc22b8860820b041478f500b816a402a929c5c30a0a142422290a6a4a315cc2b583f4a49f0e3c906524d838e17b2925c52d0fcd49260568dd48d3703cc146818f056e1a6c35c438d8a0e14241c6524783860824391524589ea17aa921c20b1d1d490613080c2a46f15cc2b19236a47f0f8c111523d8366193291dc06b0cf6199291cc0f3215548de1e68f44831f06c4146818ea3db2344452825911c122a6282850723da17b242cc859115148d6065837d1da148ce2858509009202bc00b460b83b6182a42cc28d10b13ff68ff8ffca463141c28581c7034948be032922d9c561a140a8522ba4562212486c37d06f62432915c8790a5a223a914c44521a5489e139900e91d70e0c1c488eaa3b704348ed52258a0e142c80048e791ce143c44e52238ac6185a80dc1cf1bed23c680d8842914f246c478850f114d47362e891cca41315d42e29208a30714142838e8a9e273c4c8c18fd0a44321ec0f5887ea03b407442a521f903621ec0f68874a43b3c4c369874b1aa9486e0149219805a057290bc1130bdd225e45081ed105d209645a889703da209290ac1b703762252909c4f11f894846282850b23a9483e1e38356a41b141c284846706e522ae449850f1155482e22091fca413437c17a4e3d8b8a141c28582a51c7a3d52441c88310e9481e09e81311ccd16ae2b985630b5548161ce8fae92df142c284896ea407158c308426384760bf41315201838e1c8a8ffc5050a0e3d960158f6492df04944b751fd872a434a3dac2270f6947ee09c80cf0286399a8fcc5a1118547de2f685f1091219028fac5050a16442a814d029122540fe447903f10f547ce0938016a3e3228428788eca3df15cc2e185050ac614241c9839507a611141ad51138002444a8f6c5ef073a3512823c0b5208d47ae1ce85509837096c12f8c1aa3d303dc0a84e1b8732386a8f3cb95176a07b44b151e5973225a40f68bb8a3c7089c3d651e197e634bc26b8d389a6b2fcc69a84d91a5d477e64f8c3303da269287bc56121ed477620f8f16a3b709d416451d9a29217228ebc40907e1461e2138ebaa2c316641d283f88d6b0aa412940c7871e0e641f7400581f20ae435a866d0d1e031c0028178a2af092c2e44661806e1982777c0ad1ddd33be21391868c43337c54e843519dd14663ab86bf0eb21abc3ad86a51c9a076c11d82fb0ba605dc789862103e6098c0fb82650a320e0c0de8dba9ea703f47174e058b2216d22dcc4211c0916de1d29156871b0e341b945b18476173c30545af8b5e181a1dac5ff0ae60ed48af44b18bfe458425845ab80ba0f522adc5b70b5616c42dc855a9bd337a43a24dc98e0a390c78145b58b6a37242d78f529b9337242d485b49feb0c3c7fa51d5839a060a8a5c34b0891353620e84bb0bb23532890c5ff22953b9e2c98535224214da100c58b0c061d34354822704023b9c6e941e785da079a8e9c4c308d947461d483cc9d8f47443a447d58af6)) (q (ReplayFast.packedGroup 6 0x210206bc00901ae21ec444884300f602240518835110e0f84442810b88a6042a06bc0db0b86171409980bf023e0654167883d08a6035a167c44d00fa01ec45d88bd071a114c45c40d7906e20e406b9034832b22fc03d88330146042c41e411f8a161424778410b803a018c21a847e81b720bc04088bf0216406c06d410b81b6217408f85f081b7047c06d882f010201dc041800900ea018c19d85c30b8a221c42f883b117623f492388ad1af2232471e828d02ba042c223884d23ea09fc21a889f04be1ee208fc82f0106047c00488870226020445d80db1c25047e03a80db22ce20bc0408077001220d443d83e307c2002442e92472456223c442885700c60cec2e185050a0e223423a8457102a47d444140db905e002406d811f09e2222a08fc0830012221c279890481b7170c06d84c308dd036e41780db023e0b3c484819510c50b3e031833b056715cc2b183d4832b134404080770012006400e80630a0a141c0ca883510f6221442e92470652114c91583651016205436a833f0de611f20cac4f51229047e417808311fd036e268882f00ee020c00e8063067615cc2e185630a0e14241c690a507a2217c41d88fd12060fac480845101b621ac9198447109a10d41ad40db88a2018c28280a91c761e3c19f878281af11c41c64009801201fc15980791032491c40f882b10ba20c41f088290a5a018c282850723ea20742878802801300241b38063067648da004c079107e002480580411baa028406b8862807f0984799403d80c60cec473852d1155002606d80411baa0284159924710ba142c282910b0032007403a80630ad613fc1f183e10f42065447c8867116621c4452881706524924451816110a618dc47287810c3618741b180c30cd619c436a868100121a441b0803f007a06b422a84bb0abe144408f82cf0b750d8e28585052216442480a41958a160acc282910b10ba01041f183e10f4217142e184b1248e006c03a8063067615ac2ba8507114618dc17b878100e607e43cd88ab0a1e239c1b1889b0a5a1b743f3869d061e06523cdc5050f2a12dc3cd88b188123d12451c20b00e51e86159924700c6141428388b1114623dc48c850f0a5a1e8242ec39b0d31036e0208dd50142035e06b8019003a018c1f183e110ba23d406d832921590ace04288be83ff033c224406391da07fc159806311c63e72031c1ff1bae03dc0a8868711da018c8fe84331bae07fc3368f5f2416481c1db890b1eda20bc437900b10c53aa61be8fa29217389c336911300b12196042815685670acc47680632416481c1db91fd086607fc6eb882f00fe3aa447a890b10ca21ba754c8ed00c60acc41785632416481c2b983d3076e0f84341883e921707fc4768063056620bc03f83952416481c34c89131bae03dc1db91fd08660df4485883f2182196c713866f1f0a48f47b681bf115e218c14d88ce921723b4031839505661a64489882f1bae47f421981ff248e411c457890b10c521967af8f2721310ace476806324162144159813b11da018c8fe843303fe2194820883f10de3d7c3358e2b222d21960ff80f7056604ec04a88ed10ca018c8fe8433072a482c2e185c50082375405080bf0212483401988f503560744754865106f20df4481504b814a412a159c09511da018c1ca8e1903fe375c07b88ed00c6482c2858505221647f42198845019619c41598ea92082135c45088cf122206dc80c88f520930de46fd504191da219447f4ffb86fa37ea754c8ed11c721940ff808711fd0ace476806323fa10cc6eb81ff01ee142c282910b2416211406586730d7602544328ea90036021c1b388c90082491c15988ad050e01cc10588e29d5323b403191fd0866375c0ff80f70a161414885920b108a395e8a880ca9baf23b4031920b10a12436282850b205e442c72748d1811e490a466d0cb0c9921660528650902314142838550901f06f40da81bb114a40c4468465783a6375a0d1c56b0aea141c28581c5034606946c38297013a3aa21adc5050a0e204429f880e81a3174c8c2406391da14142838063072e034443288590aa1034603188ed072e1a6445f88ed00c6141428485c3214e3b640c2889680c723b41ad85c30726434c22280cf0cae018c7fd88ed0726170c869844510ca399c1f0908507c611b2031c8ed06b60e4c86985c3088a033c28486570a0a0d5c068886500c6399c6a0840b0066233489785f0919b23340e285f0919b171472b465791da0d6c1c990d30b863b64282850b121a061c0ff850711da11c43a088cd1122219441788ed03fe01e4282850907260d5c1db80372182196c32b864f1c561c8c0fc8064921b23b41ad839321a6170c22280cf01a224327fdd233107d243647688650a0e11c43a088cd105e20fc0ff807f11da0e4c282850906ae0edc432850b0122005c0198035035624327cec08500fe2082486c8910c9a389c02c882e919b2434479838911f1224607f80f110c122062298db2900f03fc40348798ad615cc1f7435b91da0d6c0158859046a40a242cc03106b5209607e88cc900f06e4717472383561c8c72747bf9c5a41221b3c08720810d6e2e185050ac614248698357088a46340678dd483ff23b40ff888b0f7e0d9c412813f027a0d6c085808d09ea05721add2090ae614142b1850907a60d6c06988070f7a237a403c5630c2e) (ReplayFast.packedGroup 6 0x33b24f7ca971386291c51d8a7701e627ba78ec34b0a4d3c3e1c984148a9b15342f645af9e8a01041d38339002d0b4e17f81db0b5e0b4a2d1c6fb0dc60eec8d185a29e130c7470a44fb8a0e3f4a27bc4fb09ee3c1e088809b212936f67838dbd0c1916d60ed85b49e0701dc44f4ef182ce060225dc7750f0212ec3bb4ee592b607b45c64ec9871203fc26a8db29d83147c87290709d7b028c8114eb99f663fb275ac453014611fa757c11309353a862f98fba9d2311e48dc84b92389390e25d873e8d6308ec358400b801a002a61ac16d034930ae7378e4306e521665838b31165228cc042837710b12d06047803295f72e144e98ad5168227be14690aa8ff32bec4f78b9916a630ac8228c348f1b1e343fc4e819d0224c404389289d03020c03f8a56800b097c0024e7586763f640318e528017002c1294b7b82ee0cfc611480b838e00ca384c709239d1e660b481868d5b08ec17d86ac8e53103c20680328d63202c3588d4e8a5f1ca4297479196ca2dec2d08b828f1b1e343cc84b50f211e3625c84b70f1939c650d8f591349390e009801504a538b6018802d093538a60b085b09c4708541ed857c88df0aa423781c70aa1386612281829c2f0afc2f64747826a185226fc4df0e8e1822221c5c90886381619d80628c2718e43094dff8342071492644d388360e8419f8f03238637a438c84d30dca0eea6f4c33f1ce23c0a6ebc1cd03a609fa6e0c3ff234936fe7eb8e729b5f46642224d599bfe05420fdc1fb20d534160408dfa82ab0a240aa8e2901b1235e04190988f53109c6ac84c71a0a235a3d3c63920b50c4e18987a7061e1ea232fd09b0772197a3d5c2270f5535c631f8e448c4b14142e44623896e35c431186250e063c726c7c1af2475360e0878441213935ee03b8e2d1eb1189e18886269ae312dc3ae91ce9ac7449c80288848ffb358c6b8881f0ff935c62598eb50c7a1de26b1c77d096612d406f87749a2b358c847419d808e018206fc5951bc20dc478a819d038e341473483b11d720fe41cd809101be00ca682cf151bc2071c0ce83710b2a3b04236918b01c204246f38e1b07f11c3626d870d0b4533be113912499b717dc8cf4bdd97ba136468a43c7878e01741a44c1f851a0652609c4910c7a17ba1dac3b307692646058911e923300540b3912d06ad242e2bf86110bca3a4214cc1070531220607a8880920725fc64c83b9191124061bb836291ef26440f68c1e91df170c8c9806281d7170c2df80ea91db0e646df40d981e60362473c5d119b507ee14881fa8d3701fc4854195815206522d8c1b10d350bf617e85b09173173c8c445798b9622e22b8c5790ae123963008ec890230e6c40842638b9e098a471c50b22ad235e2638cee87cf16741f348c99fb64162061c0ef018520ee1bb90a88d030ec441d4315862a1a0245ec429220922ee12691628d3f0df434f48b98be63b92387c5f70e1d15c62b485709167434c6c740518ae60142456c39d03a2388a061c0a3018520ae1dc864f0cb60164001882a9157021c82448a38772213244fc0ef0146115c1a1902c913b1dfc17f876a913737a4301488f883e121c222488d8ac2159c1f948879c8a178c7484885881239d41f890391f111d2639f8fe10e9119ee3828dc123710fb61f683e90af907ee0fd81af0cf5220e0468d7888d3041c2348f6101c521c61208ff08f7f0df479546d980f2412a1b0c0790f7d0d0e33386d900ce000c1b0432986520ddc1a1486b80ee192a433c5eb0bde074c75e485f85523c3c152485387323e3a426c07f2131210e1bf83871a0920fe41f86369083425c266883f842e35a233fc393089503760d8828d056e19fc06e483d83b2089c0f942998532038a41dc1e300e2014a41cc0331c3207442f64837813a35c470c85ec906b165c86e90d520da448a419c5cd1d023f92415c3b906fe3a62414c31d0c65207e31e8d828d5b3f440bb8d670d59207663f898503e2301a40cc1ed1825205e31c88158c661584308480b8ba63c2206dc0db1966098454a4267852617241338e5e8fcf143c5fd47cd8c7e18523dcc25f1519036e12c80da8f370c443cd47a187fe34ba3cdc1dd1c0916d617f85b48f1f1734740873e8dbb0cfc36e47838bb63aba379c5890b491b766aa8e431a9d1b5625d8dae8d033c941248ded033e385a2d9c5b30e4918761d283d48c3716e409745bb971209845dd45118612053227fc5c7089112c60dc83831f3111be7c0819f0bd20aa222ac63f0c21111e11d85d51d410d9e120912086cb0cfc6a743638652009483d86cd08663d8c1b0435b87164672167c061028906560789024821713347f440db84be2a7a06bc3fb09ed00fe01f8862818b0a34477403f81b6002401f813d111500fe06d8009007e04cc445403f807e0024445403f8b86171405f80c501b60064031833b0a0a142c08981410892035c03e807b11fe13c41cc849b089a22fc885885111be00fc45040d7823e20fa062c0d7032a20fc2e280db01ae065406281410a1614148858d7b00fa23fc484850b0a0a442c2e180630676111c238838d10ba2144031833b0a0a10d408588f911ae227447387cc8217028c08540c5801200640318889108620d421a80a300fa0314443866b08e20e3433b90571109065628580db0a0a442c0048019003601d42e185c5023e02fc0998e8f0416)))) (q (q (ReplayFast.packedGroup 6 0x44ca3f9c415076e26ac3f949bb8c8222062cc91328fe724e434189c28577034c33f810701a638fc22282bb028a107c7ec440fa026112a15ec4910579103603d808112390af62068d5b081e121426881570df209cc18180d304aa10cc76c842514560af40a289ab110221944b0801b0fe5258649981bd13763e5c1c4896103da2e4a4ddc93b03da2b52440c881136b29240f68928935710948dd488197da0214268888107ba0d840de89ab136a26ec4df838908a236ca4dac1bd010a2b2a4d5cbed146a054c1c48dfc86c324dc0f68a6c857b055c242840f081a3b642128a2b0df209cc069844b0812108c1ab85250ace158426882f904aa10cc09d80611e8a3e9401a82bd10ca2b94065866b0ce238ac1b0822b00ce277c4e2905313a50d865a489e300f63cf215ec4d1057a29845148a3d14b2297c27480a9071238ec2288a5c857b103420784d1010a2fb45189079038a361c15e81a103f228e41b08efb0ccf199c03489bb20a626d21b0c9ab06c2289a51ccf4d148928c61fc84e9148d28ae0838d1e83f72fb451b8aa103f629d2499cb9703da259a440c4d107f628e40de8aad1b1624cc2748a3b15862204559493397da2ab40de8a2b146224cc6828efa946322046d98451155d28ae5158a310f7e3bee34581529d9305c41184e5786fa3e5a6c5c4d11f3a28a44408a549473297c51c8ac1156229b40428bed06f6114c0da8db29a3f38fc15d80e69997089c3d84cc1837a3fec6fd83891a3d1fce00e8cc089ab021426a81bd159626c44dd87f3137d2b2e5f68acb18c93326874801702ca0a02565cbed006e3b841c489328fe7114476444d5959628e4560845109aa1fca660cae5019619c46fd8d0500f62472572c0fb01de2b92632d22d00cd2fb607880ff14692ab61c4837d15592b3e6c58bed17be0dec6c74a47948e28ec5618ab3208a270a37cc1570df22b3c5e3c09b1af12b3e0ab86f9119613c42f54a09813604440698a09073213c480984490b8e0a040e58e349413034c76c844b0b8e0e4c50448cb813613d46bc46f982ae034c0a680970df20e6408a88cb1ec6171c504c281039600ca465c4910df3034c0a681470086432422541578df22b3c2d08cc31196026c0ab91670be11ebe11387ae91971be466881571f460c1c06986f9159e17c432083990cbe28240de82551526262c54b88cb04da07b45c448cb91de19042fe843311952a5e21988d381ee422406548cb9eee3e1c458cbbd1fc22b6a432c0f7019636ac432465f8bfa034c47790130892171c7dd827e82af034c47786f9159e16841128433090a055c66488cb152222c427984ed1982197c75c8b1508a23d72458c0d3159e168437c8a9109a209542198bbf18ca2f020abc48509a2034c47786f9159e10cc0ab84f509e213ac4698a971996335475c83891636028c22886f482af134437c80d304aa10cc4588a0902ae2f1c54b8bc181ee395a0abc6f91162282406984d104aa10cc277815694130214040895682af2a4c0ab80f701f62f020abc0cb0cda1a1c0ab8bc291633bec26880d3086604ec7eb8bc7152e2da436c88b114113bee0698efb029940562d089a503de33b27f4c93b12b63f861c18f969fb7024478746f988661be412a8acf037a38227ecc0b501cd3f5e27785f09fa716640ce4efb81a63bfc0a385c70086432422446f981a62b3c2d08ab71df6026c37c85f1092a05727e2ceff0b8e3f1476c4efb9df6034c52d4fbb812e105402e8599165e059c1184fb9848e034c22488ef078a43ac7514fa39dfe171c7b146f99df62b3c2d080d304aa10cc26886f91f3b3e7452c8ac309ea2ad237cc1bd07121be27cecf9d09e213cc55e4f9d94ae13bc5304f8791de19042f884951f0b223c7b5c5fd21193bee12a8acf010a03f40a880fd037a3bea7b1c0d3029a404c2244acf959e333a77dcefb0d112b3e0dd82550866382479944d589aa2b2c3168ace9dbb025c20a40eb890a03ac76e8ed89e9b0d844e04e318be2125424380e69b5f034c6d78e309e67034c5634e319c6a3b62704c0f91ed6032a6c7ca5f1f2e2ba2685ce090c05334e7cb864b086619dc24d844d100133360298016998b17f42fd864098df0dfc7184c4da10a3ee47774c459c56423a61ecccd0c5a334261ccc3918da06d46074c39836e06ec6014b7396e630e40de81af189930e65b98c3d036631c25b9c1b1037e06ec622446b88d603aa597cf7f00c12aa60658f870651284608490bc939306fc8ac49ab9392050c4d8465f98de33142d08cd283fb07f46c7400781e203bc52640019c6e10d400080070cbd20666bc921702b91d1e54d8a6903d62a0a318cd2f0c6226b2234c81f08d118c61dc8d0e88d318e42fd8747103204443088e450c2a15842b185670ad2160c0a086310c663d34234888302ba014c8d3813f005600a403a809b20fe062416485c9050a1cbc14b88c902e239a41188eaf13561eac65349ab9a5e26ac50883b9135928465088b7315522cbc07d90aa935726ac1dc8d0a9033206431c85ef02261844722858306b6057404d808d11191d1e31c8746903318e472285ef022605740148615060e062404d813f0282384c4d6881903da30e240cc639151a18e440c86110b0630e40f6825f12061f0240cc81918e523de0db81bb180d20761bf882a8c87207432188f69867327c53bcc3303d6) (q (ReplayFast.packedGroup 6 0x375c28f8d9d030615440b384510b2e08747d7821b07d60f8419084f91fda0a9a05cc0230bca02e223ec07b13b90a667cb8ae315a603dc42c4107848e171c02e8ea28173008c0698157060e23bc08380b90b7e0a646eb827f0a7a147c1cb81830aa224642cb84518f661cf46654107820e008a14cc5e3089507ee0698ed9089213bc809415780463bfc083c5c70173178c76c4023844a055c0fd80230172041c2d0901504e6477a083c9af03de07b461d827319ed02e60fd8949044a008c3c88157020e044406982550866050404984510b4206f455e80a5019219c405c8b3701de0a6453b81cb217a346c7fd807b1436220c166c48f1c690a6601185ea817311442d080d3004607ec4a482250f22041c0a08ced120e23bc049815708fa29dc0e58299142236bc7758cfb1a3602e41668c5f0a72492a23eced9084a107c7f644519a76008e2288023020e055c4a481fb01a610cc0a582730df21bd42f381bd0b4211f43f687f50712267c0f68c2c8feb3db433880ef1a0a26823f6c93103da29a223ec94303da2bd2228c1570bce034c08388ef02ae26ac0498141004606f42d08949022207ec2198ed9089616fc2e3828103960e2c4b489bf0fea03bc7b6867108a2344c7fd807b0fda2852228cf6d0cea1b7c07783891af21344276847d08a6114468b47f58282024c0698ed90b8e0a040e589bf0222112c1c5841f0866290c55a8aad155626a422987f4937f451c86d90fc8feb034c5558641057e14d46bb87f50a5a29ca4d4c4d109da286455c49698b4207ec59947eda0c640e41a8834d070b16140ce437b8fde10b43f642bd9dd238142e4402380460dec08381571292034c12a8433029609cc37c86f50bce022456382bd0ce219744df8969070a0ff44d488d716f926fe4a381ed15f11be62f38ed88deb044437c402382ae179c0ab810706f63ccc4d580930282022408880d308663b6422585c70502072c1c58b3d144e008c0d786f5137e318237acd790146134427686f508a611446924a2781463e5c83383791a390e2e1c58032943302a4813437b83f6055c1bd89a303de33ac0f6827318610dee12a843303f6034c55d894916f2029406486750dbe041c0ab89ab166a03bc1bd801d00f6286444184d109e613b469490a31a610dee0fd8157020e26ac59a8141012604442f380d3157610cc76c844b1a52171c20f828106f63e5c0d78c5d137f361c0b283511e9d0dee1ba837b1b0e41e468c49ab8bce044476c86f9884a107c37c4949820e07ec09a81331292405469d494982ae179c4d589490b42041c4998133026a07ec219822b037a26fc7cb838919ce07bc4cf49bf928607bc58f49ab929216840838133026a07ec0698a9b03de24c24a4c1570bce25224cec08912c225a61148f9692c30ff420187ea929307ec0838d2d1e6624cc099813508662cf405180890452419c4d481ef19e124ce069888f020921c6082887101c5041e0fd81071a761684697486594662a942a3c0f12161041e08385e702ad11fe0e58280820f041c0ab847f01a6053413983031db210940a2844b1f7a07ec112825508660b1416386e70a8e367c49985a117b62b8c52b8eb517c1151e04285470b422adc07b8a31019619c45988d1320a6309a373c38b006646ec04f4547936a21944a4410788fe034c76c841f028a041c0ab447f92d206f42d0896103f6055c06984331db2112c2118425083e0afc16380e7156e151c5718d9f17c2028c7cb8eb508fe01ec5ed845113ba0fac5f245478b42051c13982c7156e0b140de825501ee28c406586710dce1a444ce8a2b07161d04019852b00be016c1ad80170a1a057c2a38179071230b24cec5a113562ada4b4c96103f6055c069825508663b640a38425083e09cc8ad82c701ce25244df8bf09293252455d8a5f158229b45f68385136a06d470e496181a604ec0218ed9084610946648a270b423b6420f80d3089641e429c81fb02ae09542198107133a25845158a3115c62e8c4b48be0946306f404280f7246928ae5ee8d12944f07ec4a48ed9083e034c225907902ae09542198107159e2b1c4dfc865136b34b426c8d32820f041c15f8fd893570954432496190ca25824ceca73156a28cc555896988a614b43fa496195c62f6c6cf8be10146114c37a4949810a02245f346f9857e039a0fdc1fb01361be42788d7902ad1be60fd809b02ae35e492281fa8cff032c06180fb167513564a48e5713390af606580c301f62ce20fdc2bd02ae1be40fd85e709aa09cc11291e4857b055c15e81fa89ab055c37c81fb0bce09cc069825508660af426a80f7019619b4343808502a10af608a8399012e0aee162803283f70af40ab86f904e6034c20782bb00ea19fc0fd89b5086625820fdc43303f6095407b80cb0cda1a1c15d807502a11fce108831c83f7034c0ab86f904e619fc15e840f057602442058075060e10cc76c844b0846107c80b81fb09ab24e40f68a6e83f714942b0864122b607ec26a863683f7149411283dd0c5a376c8038edb03f519fe15d802701a60af420780d31db2051420f8f1e85770aec069867e8577055c15e80d30df2103c15d8fbd04e60c0c18382550866105422288ef089605142df83c513761fcc4d58ae5019619c44998bef15d62e644b4808120a526ae2df89bb0866095407b80cb0ce2021469d8cc107be) (ReplayFast.packedGroup 6 0x2c3c0b3c673051a3de2026c04d01d6178c069802304aa10cc0f984490b8e09fc6ce8167045e31cc5468c47036238220b3c0eb092a0e7402680d303e611242e3827f23aa00cc0b3800d1b3a10842128551235a165c037821d221e08a20f9c0eb073a01342a8852b092a178c0cd80d3111e23bc0118255086610f40f982470482091413680e7040e06841178c4718e62ee45468c07161e06c47ad80fd019619b434b420781a6223c01188ef01d6124424a843d03e609040cd8245046e17041ce804d0aa2178c23b830705f246b429e85970066103c31a8e15040e1acc2c2907d06b611aa103c30b0966165c19d8095040e051429d811906be0cbc0928451100a1fa416a86c30d82393437d86f10a2616942d685a90aae155422c84a5102511463fa87950d8a1dba207c321081e3924641440f9bee023c04a814505a63f248c0812485a7133c3c68d3883e7178c2e4827f118a443c6fb8538809b03ac2f180d3111e008c2a4854f009a08bc286839d11de095421988c518e62a3407c80cb0ce21a4436781f3089232342e383291cde32520f9c8c50a1a095421e851f1eee44546038c3500db06b4623404d8a92143407584910bc60e748d680d3111e23bc12a843300da11242df85c7084610942108e6f04fe14740f9872f0b3635dc8998145221e01320f9c78d099e33545668d271a2203e4554406d81d612542f191ad01a623bc1a5851b0a3e09fc2e0806d0b3611440a290eb21d101b628f8e5104fe15242a78c3521d215340f1806d0642167411140eb83360c1c17c91ad01a614f40118ed9089617bc2e3833b072e375c13f81730a3e47542a8816701d6103c320859305a6145c3fa87e503b607cc353873319de1ec2169c17322360c2c16985178cae16942ab88050a2e1c6c35381f28caf1cb43698517100910465ac8b5f16aa28fc5ae8ad1129a06c405191ae85a71fd43b781db03e61a843528d670e9a0b4a207c159081d03ae0698ed90b8e09fc225851f23aa059c00683971bae15442119071084a16fc2f78fbd03360c1c8d688ef01d619042c9865681d7034c76c85c704fe112c28f91d502ce00341cb8dd70aa2108c83884250b7e3ef48d688ef0cfe08bc07580330822017c04f8117a3760512075c0d311de46b47de844b1db216fc21284230b8e09fc838851f1b3a0e5c6eb855123aa00340b3867f182603ac1918f8281d7034c07581168f4329f45d586d913ed19fe2cb8657a25a08a609781448337034c1418eff0b8e0914224851f23a9055e5018bb9151a01e45e040b9992a2a3458790831951008e0ab8229004617a416382bf03a602e4069825508663b64225888f084a0e5c7c980e70336219c831815b01361ebc3d089ad14462b248608f270cfd066e11482bf004617a476c8425058e034c44780e702ae112c7c9839703a602e411284330336103c40c809b167e2b244ce8d2e881f056c019419b81a6112c1cb8ed9084a171c1a985510b2e219c831809b1f2a08746ce819b1afa0e9c029823082af08a420782bf0172195c18187ed0cae0c0c11480230bd2034c225840f1106109421185c30b7e3ef416381d3044a166c42c8157028a1b9c89991bb1119055e05c840f004608a4441841f0bd2034c16385bf0b86112c32b859b04e60afc21280e7234e0954219813b129223240ab8f450a1a152402387410462057c3fc81b502f21a44338867f148e298242cc3971f36235c89981448caf08a401185e901a6112c44185c7058e074c42c8656881f02e48d38229120e008c2f480d31106112c1cb833b0b8e3ef416381d30a7a103c3d9803310b20be43fa8ccb1f8e1cf242cc14d0502017c760440f817208a448380230bd2034c441844b072e0b1c2e185c70b7e3ef40e9822512320c0c139840f028a21642a8851b0b3a44ca42cc3970846171c89d8859006608c47cd806d013d103e2df85c70b8617a4069844b123209cc20f8fbd081e25244648f450a921d0426783f092930e5c1a983cb10b23a2a48cc39701a60534140851f1d163d3c2cb8918920f008c11485e9058e074c05c872909f9235e04b8032910708a401185e91db121662e3913b10b1187630e841490b3170c2df85970462011c87581448a7309fc29c8ec1105315942bb83d28feb35442e58f408fdb166441446b3848e034c0838ea3028a078c0248fb9043a027c40542298866095406980b919a208a45644539873a375c88c86250aa111ae8598fae88a3011c87442bd820e3d12114c1bb1c1102e601185e501710646279814c8173008c2f180b882af146c2c240b982ae0c1c011853d01a61fb413680b908a2147c22540b982ae1fb413685390bfa008c06982bd1f7a46b405c8190809b14740be804d002d06462cd81f9084a170c0e685fd044a0954219844b072e147c7608d9d030615447d783b7001a057c0b3852b043a086c1f0806f063604bc2358d8101da08a411587f50d66032c33586710ce61a5432e86bb03220ae45ab88d712e11ace359819114e91ace34b86951c4e1acc15c892f213229023fac7f5019619ac33986950d76064415c8c4a8feb2a4451985b114e51fb6069827f0f5b171c76c473d8f5e1ecc304874d0dc6089c3d587ad07fe438a37ac7790ee21dfc3ba8dbf0eed01360f1804d043914e60ab8307235a008c29e822501a619042428ed90896171c212839704fe))) (q (q (ReplayFast.packedGroup 6 0xaf47a28041036204ec29c817b058a09fa29cc231089202fc70141fb81a6179c662827f0b9205ec118404580d2001c0d8804503f6008c653851589220d06183802d01a623bc7c2864083f7008c0228ca7000e06c4183803100d207ec27786410bce197a0fdc023008a001c0d5804d01a62a1c07582550866234c2954045800e00c4034802d005220e400381c30052034c1c9810700c20114117804d039200c42e38449220614942b0822303620c1c0fd83410c8218b48cb4341809a001c06983930b8e07ec0e480290062112408391030a4a158403484e5232d06c601480d305aa041c731400780d2013406980230866001c0a6814503620d0429c855708d6145426cca8d04aa327c5dc8b0f010e1364061446b80920c0c05a907508d5155e6fb8ca68a73034c0a683070c82034c0a288ef0bfa3dbc024814d0606186a28bcc9d1ff6323a1a0c0d3000e008c1a08ca7045e2fcc56481f904aa10cc07b80cb0cd638ac4d68f5914450d06069802304aa10cc28b834101d62a1c4698bb48a572ec45db8ad9081f0e1c7cb43418a2e034c0268007029a0c1c0d880690bce3e1c117823500ea0d02032c065081e1142032c0f71782032c3358e2b00ca285c26b8a1e878b296c4de8207156e28dc1e284d715890f166bd8769125e0a34495434183f20954295853908a20d041e2893b15d22b6c7ac80f90a9b2724332453984aa2a5a295ca5b03f2081c3bc89bd0a360ffc34189348a3724c401b922e8a2f034c0268007029a0c1c0d880690bce12543208f870926008c12a84331bee2a1c28b862d0a3601d446989d512aa3dd456c451f93fe423c4bf451b8dae42f48b04517886600cc03a8a9715b2368c5d48bab01463e5c1448faa89b319c407b8c9f1956261458783871f323cac0df8c0704e631ca254c433178111fe024830301a623bc7b7846b825e0ed621083b5095111464eb89dd138a278c07c80c3037e0e1c768440f95ce0f16061866b1c5601aa1a0c95f15c63d647b880c2840f03f40788a2e81cf2a341038bb8800f008c02680690362001c3888ca6800f1c4407383070bce1904249865f000e1de45da805b9946135c64c4007892a124c0ab80d311de223c1a085fd0c5200cc02f805b000e171c13690e908923c74198835b07e5001e54380eb092612544778255086609fc2e48f77046205945b983c515b2364c0038cd2878b03ac4694341892a3daa073c5e701cd0b4e22b8340836312440344157811600ca073c0d3028e010c07340eb9e7e3cec4fd40e781a60a0c77f85c7048a11240c1834b21d101a6026802301a609547de8ed9084a107c2f8915b058a0b1c07380eb060609cc0ab81b1028a46ec06982550046013476c84250be217ac8ad82c5058e107c07380eb060609cc0ab8307036205142df844b1f7a23bc2198069081e0f1465082d2878b103c12a8a87078a01d407b80cb0cd638ac338845112fa423c4fe44519616300c8298ca4878b3c3c1e289ba881f2ecc4ea8955149a2b645db8d89071201dc7cb42d3840e2a2c542892d14c62fb41c4807f08fd01a612a80d30046013476c84250be2456c16282c7083e039c075830304e6055c0d88433045e37dc11a81f900ea01a4169840f15ca032c3388beb0cba11441ff896321822782228cbe915c6414c5c8440f81ee26d4065866b0ce238ac2078a1d1eb2269a207c4d91666414c61742d394b62afc26c8ab680d3034c0a28ed9083e10947de843305a607e42f882c722b6039c12a812f006a01a2169c1f901a6051476c841f084a17c4163915b01ce3ef4097803508a106c622582d3221206c43bc8a871616001c06186711942367c4ea8bb71b123cfc6fd415781a617c416282c701d609cc1818ed9083e10948ad80e708963ef412a8433222211ac0ab81452376134407387290dce2a1c097805121ea003420781a1040e3632252c3891d69055e225843305a604ec0ab81b181163d140cdc34d0065055e26881570642066c0d887a1000e129479a85138ed60c3c3c044a5950a2a0c53183891e7611fe0dc8e1c88d7134413983031db210947de80d304aa10cc1178df7046a023c88481f900ea0514097803508a201a65e08d9f15ca032c33586751c561b7c034848313bd11460698a5b01a62fb40a986850d163ccc715866700ce26c2036c06d180d103e1038d9f13aa2b6479f8f96872707240e7827e85ab034c23f8efe81d73b642e380d3089605340a38281008603aa103c0f7019636ac10342d38726235a114c0cb0f7e19c2103c15303e701fc03c891e836328b456c86d9138d066e5a18a3f16ba2b4479d908682af2edc5458a010db22d8a075c0eb00560d3473141179cb2398a075c423006608c402f817d06ad0136011804d0bca074c0d8804d0bca008c653822f009a034c01185e50bd2112c76c8ca70b8e16fc7de91a70a7a23bc48c82f90606442407581450b3644cc28d877f06761fd43bd40eb886609540698023009a17940e982c70bd23ef42258ed9084a0e5c44785c70b7e23bc48c830305a6134427e901b11ae045c0ab404d81a6008c12a8433033603ac2f18491009a07cc136820700522062103c09918e62a3447b8e0883e7013407585e301a6008c6eb81b18132329a026c0eb092a178c069888f00460954219804d0356071c6eb81d1048e09046398bb9151a311c07380fd0196) (ReplayFast.packedGroup 6 0x7040bf841106ae05f485b4045820a034c225800700ca02347a28045033501a6082800700ca02340344105800e041427980230192329a0c8c0ef1f2e0ff428b417d810632620adcd8521da0c72088c28d05690416003811321220192064c00700ca023402680d3045e08d4198830700e20d02032c00700ca01b60269213248a026c034c04d1af217c2032c00700d20264032804d0046034c12a843300da052c0648ed90896171c20f8eff05020414088897f00ee2a1c20786710cba05f44ff815b071606442768ca6832343041238c9d160e325c64d8c8f07123c0a0bec023194e008c03b81111db2107c08289ff02ba00ac21982550046103c338865d0cd638ac76c841f084616fc069844b009a23bc86083b706ae463c0be85210c820afc118822921d641e43148247193a2c1c64b84a5191d0326069806500da001c0348099004603240c88ca68193001c069806500da052c49980c880ef01dc04189fa8193008c00380690132329c003811302ba01d40698023009a0194034809900da052c0d88cc50bce2a1c036800700d20264032804d004610cc06489fb1402271c4f98125870e06fc7cb40c981a6052c0038099009a23bc0118255086646b41418eff059a0ed412082450cd619c448181831c56463c1a585210c820494899888f045218a483c8b730192091e1fe8b0b1922227c65141b1822623bc21989831046261443881fb037e179c4ba406d800e01a404c8065009a034c477802304aa10cc09a81b1090a05640ad806d1db216fc75c8a87081e0e4c4ff8077048d0e4e268898509da0e4a0d8c00700ca01a404c81b11db2107c2df80d3026a0134477802304aa10cc75c85f11af201d4543840f048e27fa207cf6d019603ec58442478cd638ac79e8b608363044c183804d0046034c0ae8075017206c4026802301a6329c12a84330bce3314123843d12060ed44fd89b71402271c4f989f9070e03bc1e2c1bf10550ed6860865b0cde0b345168a83151629e407989c8848f23bc12a843322ee091c4fd89b71402271c4f989e5059a0e1c7be8670848f2a1c12a8433020e0b32114c1a103f23d6205cc11302ba10cc4c189850bce3e1c6b981bf03f501a6003806500d2091c018804d01a623bc01184330452121427a84f109d63b642df85c708463ae41da827f038202e21a6ca85147e28b4545834d15110ed601881c5017341dc05c4393929a260c4be8981127a0d361c48a18848f00a401880d3045e0e4c19885c7048e04d476c84f1082a1a04751406980ca001c069802300d20b542e38ed92436064465383318392073c14142cd9eda032c07c8b00820f3114335406980d2041a0fdc1fb1259041e02682c50be101a6003813500ca013406980230452121427984e700d2329a064cb0701de145a034c1ab11de0954219822f0392073c0e1839303f217042e38eb9089241e403489c3127201dc4f74069820e01a405280c90cd638ac7ac89cf1426420c5124107934a249c4d7807d09a901a65a98b6916ee2e0c0348106845300b4014815d000d07ee48f898312f624f403e840e820f03e4114406980ee020c4e84065800e05040328a091f8a3bfc27887ac80cb011400380930282034c0348159020e3b6422585c700c9041e166800680db123c0194069800e024c0a091671db2171c6bc8efe80cb00cc1a8834d1f4a3d3a022c007012604cc0a0804d0046034c12a843300620b542e381070892440c286817f050607140e786f90f222a3405280c90ce21a440364007809a008c0698255086601a40038045029a05141838065009211ac1a081fb07c60cc426884ef076a0f8454380f7019619ac33b83c500fe2f021e2c93d130225e422b8ebc876b008c5dc433181a605141f1814d03560134011825508660f841988c95130a2ee45468ea919550cc618386410bfa11fa0fdc069092207ea136c26d00fe021c4bd426d92aa020c5d841fb809a001c0698045029a0c1c032814500920d04034846b004610cc26c83070682034c47786410bce33140fd85c7048e0904122826d1d4643a422481d51e3a0cc419785850a6a06a42cd8eb28683034c477822f03920e4c2e085c7048e3a8c87484491e3a0cc42c2820e8363329c073c5e71f0d0196022806900ca001c073849101a605340118341194d039e02280d3028a019405a8007009a073c1c982411c6101960698045000e01a40118255086601941da81b1078a134407343c5805200c420a83b714061a0c4c241b180d2001c022806501a60514026822f03860e4c2e38247048a11240d8848509c641e46f38d68836317040148031082a16740d843b581a6053418381450052008c12a84ef0dae19041db85fd0b3206c41c981f3057a2a5c54342bd93aa1a0c4aa41f383e6275403b89548363171c7dc4065800e01a40118065076905ee0bd82bd03610ed60168029006220e4653406580d212440698007035601340118255086601940758a87152e14aa032c0d3008a0534183864100d2223c2f38007009a08bc0e481c30726166c72885c7089241e4032862d044615ec1f942bd810601f448e406583f2034c47785fd008a05147b7814d0606013412a8433076a04bc1e2803500ca05ec3bc84050363257c03b89dc82f701fc0438079124501160bd80d3000e011415e839300d2008c6538515036105ee0698007008a)) (q (ReplayFast.packedGroup 6 0x6421f84410366006c06c808f168205fc0d580cb031e021c21980fd02f205840438d0d18b20e1c71240cb968206ac2938007026e050c0658b17010e036c0438cbb070e42e2065c0cb16562bdc5908b3d020f096486140cb968206ac04780870196036e1bf90b8819703f40bf808719be036c12c80ca81b3006c00385fd0366036408381918322303c0dc8cce832306dc0df8c36820f10cc083818f962e021c0788cb906fe20ac4c5417996560dfc4158944820f041c0b0c37f01fa3b8a083c0fd07f60f5c04389610c9e3d4c32d83ff132e430450740d98036001c2fe81b3026e066c06c8b17010e03c465c837f1dc1036604a817f01b22bdc07e808701b642fc3458fb513d5036e5fa8c1f16990366003817d012a036406d82591641036e07e808716560dfc6da40d981fa05fc04380db04b2337c85f867d16da3144054828d01b1036e07e80cba06e021c0c884031bf5006e00385fd0366006c047806502fe036c5e1812507f6364c2938433019625445c680831055032e1fd83d71b26032c04184050802259c4ad850f1019036e0a18bc315ce03cc06d81931729036e1fd8d93020e036c5748ad515ae2b7c0b0923d0a1e1a3c0bc40db831e2e345c290bf01b5063e1fd8d931efa1ae40888ba48037001c2fe81b300362f0c0c781fb836e06fc5cb41b39ea207248bc8180831f10cc5e1812507f605ec6c980cb92c620ac5eb401b800e04dc04a910f02fa0194293817f0036063c0658bc517122ef40d6c50f0ef5032e07980cb00fa2bec0c9c2591799032e4e9825913b1006e29380070036032a0bfc1c30065006e2938007020e006c092c0f315cd032e5e28b8921862ef200dc3fb1b262bec00d865315d22b5c56f86930a1e06b200dcf7d0d7204445d390c3173d006631c84950bce124c24384910bc6006c5a081ab0392070c0658019024a081c771412586fe0e1c1bc8aa720f22ac200cc3fb086628a45278a5f1492292c12380f3051a05840928e810032064c83c8a54824b293c0038031028e05fc083905481972d040e181c90356001c219806d0366021c065812508060dfc1c3837903f6309483c8c2883f7097c8438b18824b021c09240cb810e2d040d5808f019619c40c884031f4106ce219824703f606cc11480831f2e2b6c12f8ad484533cbc4a841b380da032c339866d0d7608a404181b2845324ec4ab811112a507ee0368007006208a40fd424787f6364c1c3837920f22f7a114c5bb040b096c12f8b8a83f710cc065866d020e06ce7cb8d8f247a2b5a083c007080a1f12018c8ef0bfa04ec1178f450612166c1028f23225a13fa00dc6390bce12442f18007003600c4083814d028a06c452d820703f608a44de864f0d12196c0d9422984522a540dc8a64845306dc0df8a6c83f70ff41c389c10d0624da0d9c15307fe430449a4107800e443c0be87110356070c0838a9314d6096454e417f8e3a293c12c8a48820f05fc083820700622a4c5358a371efa40da083c0311452293c52f8a49149603cc1c38f2b01b71ae4088403180fa021c4d9401b87f618e42f385e3000e10cc036801b006205340a2817b01b606c40838403070e06cc12f898d0cc2281a0d9c96d0cc227b2083c1250366041c58c81b915dd041e7b68671020e281c79589e6820f041c4c541b3836e06fc157867915f104967cb812504be2c5a0d8c1c9030208bc184906d03be166c1708222824b3e5c57b40db87f605ec5738bf1024a2f0a018c6390866443c0be80310e2206ac0d8838701b6304412d8c1c83633e5c58b825b04be2bc20c7cad515b6096456e403180fa41bc043825b13b1006e2f388ef07f618e424a84930922178c2fe8007003605340a2817b006212a41ff830905ca3ddc1eb87c080630fec0bd843300da032c338865d08a2063c7d081b107fe430401841b1800e1f120c7c3fd070e43044b3401b812a006c0c7419b83561c420c8c2250f9e00cc0d581c31bf622ac89f83870fa2161c2ee852e831f01b4003843300ca3e840bfc4030f89006e219801b1c1241ba0bec22f0e220c242cd81c303c20c641114077803601dc0fd4159872e0d6c7d741558ad2077c87c410581520552064ca4d17362edc0d9852a80db03e407b80ef15b501165418c9d190e31ac0228b06803f2a0c545892d14f2007c53f4069870e3e5c91e8afc80cb06ac019404d993a0e0c6434045837e3f82018c967037e255a011c161031d007e07e81bf070620aa00cca571b26293c514892914be294c07983c4800f006403680068033013408285eb020a3b6420f84250846171c2df80d3089603240038065011a0134477802304aa10cc03484d102b213b475c8045006200cc1c5837506a2007c3fb8f4f00e633240af81f902fa00645428a2d151629c454084530d3d0066207866b0ce219d434a86df003205fc64e8c8f1f4e31020bfc6db080e05fc65281b31885006600c80830906325a0bec92d12fa24f475a8978803f134412a813507260d340be840f0ce219740cd8273032242640bf801f194a3cac601419b84aa103c338865d04fe36745b9819b082100c606988ef1db216fc20f8eb909a2108c2e3844b009a008c12a843303560b5409a8393069a103c338865d006207140e5907902fa06440cdc17f213106465a58b6315a2414c5af417f83222c2a018c255081e19c432e803104fe) (ReplayFast.packedGroup 6 0x2e1c28783448037044400c86390bce124c24384910bc6001c219801b02c2066c043806d18da168458c8cbb01460dfc32881ab036a2dcc7ff8c108037006c0c980fd010e001c2198449031e171c211813b003a41b41848b7320ee3c8c03485a10f5e0ffc686907b1a4101a66528087070e01a47cb866d1ebe2b4200dc01b149a168452f401b8892108c1fd8d931b4610cc036801d0036059483b81b30112100456c8bad175e028c7d441b387f6363c2d0852a8363081470441118032179c24885e30bfa0cec80980631eee04446618c6d035b1684667419b94f2168454a4161975216845e24111800e05840884023804606ec704825b19d1008e64e8c79037e008a0b0c1690676018c2fe816083272b1c2d08a86831f063c679825b1c1206ec652418f810e16841c381bf1f2e008c5814161830e060472c852100523f4a00dc0071b4610cc8368187048e39647a2801a8223404c00e8c2f01b32adc0db8433032503266d18a5703262e42011c25b1c110076219801d010e008c61b85a1070e06fc5318f9715d9008e219802308662b1c018c1b70325008e04385a1070e2c2c0db8f97150d00766d1801d170e16845cb401d88662ed42d0819314bd006e79d80c90b42363a00cc639092a179c24984910bfa001c00c801b0062007401180d9087e110406781110292330c04e861d02fe16642dc85630ad217240c7822e8223330c04e817f0335036601185e30926125431c80310bce12442fe843301b204440a2844911de3dbc2e3842303f60532088cb151522331c65b8c0d0962262206cc5fd0676032e031814d01b20512011c5e30926125431c80310bce121c248809502fe05842938023087e033c0888cc7196e06b46064023804602540bf8449028e171c02180ca82c344fc220901320f2008c5488cb1198e32f46258c0d04c214b43e440318bfa443c0e48b41036610fc0a681b10289007600c8639092a179c24984910bc617f40038031087e1104067801d02c2027430e817f0b3216e42b185690b9208bc0cd8149031f0a9c0c782cd801604ba153c31b055105862938c2f07ae033c2fe800702c2070c81085c9054e34b467482b584b21f1c2878d06854f05b411783090b0a379c6fa4161800e44fc153816119d607c44d142a787ae001c09c85fd045e0c242c2859b1be63c8c0f083190b8a0fb4111401d8bc600c42208527019e10fc00d80190c7212542f38493090e12440038095026e050c0bf8111003a2bd45a78c3117ee02a4062401d812a05fc0038433003908a612c87c682c333a412c87c90a7e1f1a00ed13f012a17f4117859b05e6058458f88d919d617241c283b70039058612c815f8f7a1f2a00ec1b701fa007408b8c57183e2dc208bc50f07061b2200ec1f9003a01e408b820b055230ac129815f02c2143c1a287c70da2096434e8c4f19c63e7c66c41618b62315a08bce2913e100c600d80fd003218e424a84930922178c2fe8007086623bc018814d028a3dbc08b84490a4e171c21181fb02c22bd4534896b184630c4051807f070606fc32841fb813a18740bf856902e247cc184416187ae06dc0a2814d01fa17f40038433045e161418481f905ce37cc1f681610327097c704416182f6146c4dc411791de17f40188145029a18e400380d881b70df466940318c7212542498007012a05fc0118147008600c422485c7019708c40b881df045d00c62f18095000e18e40118117092612540a388ef0bfa3dbc0bf85e7087a440c1e183cb045e166c06d4023806205f200dc0190c7212542f384930922178c2fe80070036032c21f8441036605840fd802282c3255c5df8b89013a05fc0f881931775008e00385fd019610fc0d9801900361254249802312762b54571809d02fe08a40f88adc8047110400385fd0bc610fc0d98495092210cc07982a7045205240118b9112a22e5c5c683830b3208bc0fc82af02c2274a157c86b1c563d62011cbe310a60edc11781f9055e008c5e781f112cd008e2878383068a1b4434e802312a607c45ce42af92b607c45e44229800e110431c8493092208a2153c1c311da2f8a114cbe3033702740c9c61d0b3215a41178309031f37cc18c923e8197001c00c801b0c721254249814d028a032c0e48b410361032e2198491031e178c0fd80ca831f179c4ab8bbf15b6293c4298f6d076e1664338865d2182275c0b0c8d107c618da065c8ef0c7212542f38493090e12442f1843302c2112429385c70846032c0e1817f11da01d452b81799b263e5c57140cba27e0a9c83b80ca82c317f406ccf7705ca0c2200dc4950bce124c24885e30bfa0254887806502fe44fc00d843f019e04dc0a1811115c62e4406c8bbe8223214c1e0805d079216641178dd501b717f42e48df50afa080c0b786b481b32e8c5a28bcb051a02a412c90c48037124c24a809502fe178c2f38065090e1244219801b0892149c2e382a71cde2f0c065c0cb15d228a456a8adf15ae2b84287825f0a5a1f4a065c0f3019603645248b91171e028c42983b71f51036606c8a5f14962954287828d0a5a1f8a06cc0f304be3db433886730d9e1aec0888ba71742143c19440cb94a62f645c68b9f17a6097c146852d0f75006e83c901317b62b8c52b8bbf17ce2e445d1837d1eda3e5c12f828d1ef619ca00cc639092a179c24984870922178c2fe80070866))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c4ae401f8046006c00c84950bce121c2f18007003e10fc0518e59018a31b41eb8e59076e18e42fe8007086601e4083811701960e342e4879902d20e0c4c18b0d180a046c09c81f118f9046e4c1814916c6046c184416992ee2c145ff81f118ee04e41848b5b02370b2c01c80a9109a3d5c08d41178bfa0194083cbad15b22edc43d80f3022e17243cc8b86818b0f5c2fe803f03e6172470d83db07ca0f8c1f086370a6a1e640ea816d107e0a740d440a38032179c63684910926006400d80a30046179c2f1800700f22ed40328c8907063292026c1070099007e011801b003218e42f385e3000e007c1db83d7029a05140bc80c514f22c046388169037205ba062c43300f2031407e8a87086605a449e8b0d160a1a6c1c1864c82d310cc7cb80cb07c205a20bcc3d703e60f941f1863705c20c2200fc023003600642f384930922178c00384330146007c53c8c69160231c40368f6d070619c47cb8f2b02df04445fd401f8922124c00c801b0146008c2f385e3000e10cc03c80c501fa007c02286d701222c2c54381699eda19ac715851e8197032c64583771925032e1c1837d1909007e1fd8107003e3e5c034893c818b29345d68ad91fc22eda051c075082a09b203cc111018901a67cb882b1609008e00d86390bfa001c19d84410195006e00c85e7092612442f185fd000e006c21f8441019e04dc0a1802300f231b40d680a31dba396402e816900d205bc65981eb182105be04281bd216203c457781eb162105a62fe8063195e17243cc81788147021465b8b15198e03c40de90b080f3178c24884870926179c00c801b087e110406781370286008c2fe800700f2028c0b781b3010a3b740c781c911d20e0c2e48b3516f205a460f8181038231720e4c085037601920c7c06316522dc42e48c1f02d2315c0e0818082df02140dd80fd0bfa10cc29381c9076e05bc83d90b103f607ac4528af916a230c461485c9032a307c1e083c907be0f74142818f17f107ee2fe88e119d62dbc5918ce5032a17241e083c9183e0f7c1ee828518a6063e2be863705d21fca0b7c0850bfa018c0c785c907820f242cc857d02de07ec0f58b4d15e60654142828904a60ba461041fb82de2c745b58195050a0a2412982e919ad072676e8d2d0392308c15a8cdc83930e0c0e482b521722bd20e4d0b9163d063e61181eb19b9028e2fe80070146063c0d9ce5900ba01a20c7c5fd20da44fc0c781b18f32061c0cdc50b0b91063e7a283fb0c4a148c0b485610ace0604014806107e6003c1b940a38b4202140dd819b06fe028c0f5818e833730940f58ce083271f141ff87c0831f42e457c40a3a1722c8a03cc5e30922124c2f384950032006c21f8441019e04dc0a180230bfa001c03c81110146064c64e88c1031d064e2fe819301fa0e0c770803f0b921e6472c8edd1e8a03aa0c9c063190e063e2e48edd1cb21e62051c107014504460d58fff16e5041e1bf83871915028e04390b9161501e600384330a4e03140518ca5018a17f4083889518022bb45ff85c91dba0e0c85c859900f23dfc4f2816f07c216ba083c0c501fa17f4644850f020e045c1db8edd056a31e2083c03f00f21f1c2e4825918f227d470d83e103aa05b42d740c5836e06fc60240a3994a021c1c3806581fa3b82011c5fd000e368c0118161177e2ea443e8bbb012e172420a8e590f3207ac5c440238bfa001c2198bb5003a008c04b8415076e396402e859900ca01a63cc8dd50b9101960328bcf03d62e5a032c065012e167c115838300d221d456a887710e62e2c2e48b2f01e608dc0eb8e991b6e36d4196832b051e09747f14069870607ac2878add068a03cc74b4065971a07ac5e440238bfa40fc5718be717962d142e480a9004605a40c081c1018a2e8a011cbe717aa2e442938106803b16845f8401b803218e424a85e70926121c24885e30bfa10cc088801b003a008c1038065152229e454a8849151e025c04281bd089210541db81171f762992032c00700ca02140dd85fd089223bc0348097082a01742cc8fbb165e028c0c78193153e07ac5364193810a42c20c7ca6703d62a62034c865157501962fe8a83151629fc42380970892105472c805d0b323eec5978a630a1e1f1c12c806914f5008e219806d0046019404280d9012e166420a805d076e17f4219844911de3eec59780a3031e064c0de81b51821064e667808507063e5c08b8aee831f32bc0bcc1eb1815036665b8b15198e0e0c0de8f9680cb17f42198b0118d231ac63888b51eda0e0c04b86710892105436783b7068a3eec3f34023800e019421981bb1c12096c01880850bfa11244778023012e105402e85991f762cbc0518af1183a3f8460b4023884610cc01880850376001c011813b019241b483b82991a5a0e0c68340c995ea30c47f08c2280cb17f4219844911de032404b841500ba16647dd8b2f00d201940188e0904b62ff2064c433160e011407580d902ae300433c81c1051a310200ec5e71786006c08880190c72179c24984910bc617f422488ef003a293452b8097082a01742cc8fbb165e292405181eb14a1007600e8da30bfa10cc22488ef045603247dd81788193368c2fe84330192025c20a805d0b322cbc0d880a3800e01a675f8308803b17f42198bb115b22edc6ba887b175a10547b68383076e11243388fbb0d9e) (q (ReplayFast.packedGroup 6 0x23404d80750052384c23484930bc600ac14785fd000e064c1eb85990b72019c035862d03121614127843f026247e42e482211e520bcc6e2825102a60ada128c3d704a20a1e072890307fe1eba072c7c106020392128c28704a108860c483d705620a641428c35044201dc143c2af18f60a7414385a118a50ac644e8ce885330f5c03b825198f6168459e8a0b16de48e4659424f8892052c47784ff22663afc177422b8b3608720c9c003022613cc0ae808d013600a424985e30bfa001c19d843d0e82018c2e48ead0b320fcc44683a50a4a41f2034c0e702be0ad2029cbfd18ce097c53d402b890e1664001811309e60574046809b005200ac09f88ef1c2604d40a0828f029e17f423b80070bc611a4029830900d23ddc1158251049e0b8c1d28347199901a621984ff008a01ac7918ccb0f661ebc2e58d0a80a7000c279811302ba11a42cc808d013604fc477813502820a3c2fe8007061201a41d28f9507ae0fcc029843d1eee094486b406989e6044c0ae846906120b4c2f18599011a00a401588ef0bfa08ac27f8f230326258415c829902260574046809b00ea384c21980b918da2a1c03c82b100d108ae7bb8251049e0b8c7568de700a608ac78e801685a70c5c79642b98fae0ffc3ec42b799d20adc18087b6856f1ecc48187de856b2a6c33c8b1e855f31d460a8cca854f1ef47a3429d962232b41488c4880ef1ef4072404580ee011214cc7af07fe1eaa147c00309e6178c2438469210a3e1a144c0f71dc109b600b8231067109661c1837d1a010726184814681cf039c0e48a9b04be30620ffc25f1985039e0e4825b04b229a2072c7ef07fe1ffa001c0e7090e000c0848f6b01ca170c0ff40e78c7212442f180030882039a130c0fd211507266068a9104c232c2008c00d002105960b28ee2833706047b4819a838307240e0425d9a320ddc684406d80da28a40798a4e848f06ec7cb422b8676018c83e8ea6840f06ac0d38b7280f302cc03c420581e203f458085a1163107ee18c822e83db3dbc8dd41c9810a09b20e0c26d011202044af41b3801e44d20d4c3050c2e05340a48563087e0bac2e4418f844e1d820bcc16d053a094a0b7c3990c3905a641088b703e222520b2c379108501ae291852700d622320a9c153196a2c941468c5482a7054c58a828715fd054e144829118950046008812e82371094210917a822f15a43ea403b8076319205fc0bf1ba9041e2848e5281d71dec3b2877f0ea21d82051cad90b422ba200ec01d1769019e2cc83f507e20eb41b94059810e054c344868b0c9e22ac4214023810a03aa010c20f045d006600c80ea803f03dc103401b8bfa0b742e44019811211f2001c0070866178c24384930bce125400c801b0046007c05180b300ce0f5c001810700b2045c010838306ee263465f81ad07c2281a08bd0b9162d016672c83b7000e10cc65d8987162603c408b81ad00b1045e07888cd1f2e07bc5b38a8f027232ba083ce59076e001c059843301fa041c83d8ee10706045c07e83d7035a28841f08d20822f03f42fe894702a220c421986870d1219b435b8f6d05720adc49b8285051a0a2421f80cf12e6264c2e48db102da25b4129825905ba263a083ce59000e01944cb80fd035a343402cc3d70a82150c401913f1b62332c0f681991c3627a2001ce590866028c2fe800310fa255c5e288b1149e10fc2e481ed0f322e22001ce59076e10cc051810702d210cc57380f320f63a64327864d064e000c32d86ab00b20d144b3895d0a1e41dc6d88950820f2b7c5ec81070a82150c77288031b6244fa083c0f31dca41b40838db680cf001c2f185e70032008c00f80b30866006c0518067022d02ce0de81b5037604446084067892a179c24984870922178c08d802100ce0dfc1c183771a5a1b5c0148091016626340d68a068167001c21980b3035a2882059c99b124a054403586850d1225b471586b700623cf415c8361129e096409c898e80d7060400a816520ed019e010806b12822cb42d0837d16522c9c1f089cb006e3904033406b81661b5c048802100d606b4507406b804224840a886851c56089c03540b382f2063c03180210bfa10cc4b08d090a8606a40b7843f0b9206b450681b3005202cc142828d0512315c67c816d042e06820d9c18f035a283401981b301670adc35b8689016506ce146828918ae33e40e082170a4e332a0d6c037044e48ba0d4cf6d0cda1a1c8f4418f933216844ca411b823642e40c786d7012206a458b80fd018a27320d4c065127d063e0c781a91632168458a41a9886603f44158b32831f250c2d089468237046c85c8b13165a03f42d08b290dae024406289ca82f332dc2d08cba82df2a942d08aa68237261c4a080f31dc1045e219801b0046007c05180190bce178c0038da3022e046c0b4c38317e1046e00385e30bce006c011801f0866028c00c8da3022e17f408d8ae71b4605a40798bc282d310cc4158be30dae024406289e08237001c219881b12ae259c49d85a11fd203cc4af89290c9e37ec36b843f0cca1ae401480910b92247479e894b027225646db82b9051a09644a9895102da060208bc95b15be2f645de80f30b422f5436b809113b600dc03386650d6e3b9415b906d020f0a345cf40c5844e0aba051c075010a022403d8081123a256c49d895f0dae0edc1f183e112ca) (ReplayFast.packedGroup 6 0xb741648f7703861ebc3d984df03cb100c61e8b3f048e2b220e1c97f13fe240c34140e9811e20e2063c5c50b8601a420a8edd23fe17b40748e6c813f0b741844047813e09446c385ec807b18c41bd402b8ee20ffc3bc40158056043c0018287000600ac842810f007a02bc09c80d5002a18f408785990936031c1d78046802b0a3c2cc84cb098a18b424d8e2d0bce3a7c1c78235002a46ec0cec05107e500562cc8da9002a15c201ec003005600f42568047821e16642fe863d0936031c2b983ad076202c44c890e91e8500f6001828f0c7200ac08785990bfa132c262862d0bc6126c2f38e9f1c5a08d4087849b071e360c842803d074a0f5c7df824f022e0fcc0a189912076369c0e1403d9c5a08d4087849b071e0574814803d1e8a22340ce403d855e0522015c03d008e000c31c802b0b3218dc0d2c30b023205563b9877f01670b5c3b54047808e13bc1cc803d005616642fe8003051e3abc20a8637074a37cc17082ed1d1e0fe41c68f8d0299011e001828f007a00ac2cc85e30c7a18dc8b38047016601847478217227e382c1f783af00a10186801805107e9011e6f982e11d1e3974731403d800600f41cc84ef093604241478599005618dc8b384150bfa011c0308071042a02fc7bf814480c340ec0a24047805616640018639007a13bc31b830b0732126c084828f1c5a10548b385e70bc617f48b0838d00c2069480983c91f1a011c0b5814702aa0c240ca827e834b0a3c8b3814480c30e342fe81451f1a0b7c0a3403d8c7a166401580030c7218dc185828f22ce178c2fe8061007a0e941368e5d20be031c81d8217227e39bc0cac237011b1dcc3bf8e0f0ed500f60a28f4500790186001802b0b3217f46f9806104da40ec72e4061805637cc001828f22ce16640a2903b007b4654030402b80560f8c1ee84c500060a3c7168235053a419431684cb096616642fe808d007a087c8038575110100f61cc84150bc614d42f3885f034e065428585630a0a47f40c1816f027600f20cac3fb0bfa0654440408d898a000c2f1802b07ba14d41cc828f082a0fec71685e7053a12cc2cc85fd08ee437c0d281fd0312023414c41a58056000c14784c50b32178c1ee8535053a437c1cc841507b20fec25985fd05ce15f40cac58108ee0a62091c89d032900ae2628003051e38b411a85e70bc60a74832862d099616642fe82b100560fac0248e8f0a6a005409782451edd00562fe90df02460b4c0f0821b034a30d400a402b874a08d426291670bce178c31684cb0b3217f403483f31ede0e3c1e78043027604bc0fe81e505a6370c04681810342401400e802316e6007c0158ee108061ebc02642b1898a000c14791670c72132c73182af85f21bd214ec4c5096611dc001828f0bc6459c14e83dd0732105429a83fb028a404c77a82998ef21df414c877a854f25d434189f2853b1314001828f22ce18e42f184cb096611dc0a28147053a0fac81d853501570be43b987790eea1dfc3bb877d0b9a106c6de870509ba39fc2ee874b0e161c3c37584db046e02ac21c84051e46428412a8308853b1314001828f22ce051c17c8e2d046a18e426584b30b3211dc37a83a507e60d7c0cac7730ef21dd43bf8777083636f426e8e7f00461bbc22c845b0bc2065214cc5870a7e1c32147c63d1ad90a1e1cc84ef093509b61eb8f95074a0e54459832f07dd02362c085251dea3bc4896405b811a016a0c9cb331986316c50b80f3032507a61298c3503be08720b5c31d03d2092c0b54245a3fa093a007c3d7001e0eac76741fd83fa3f0413e81891dea09141e340158b92005421841c38436446c0e14259854e014a128c80b042e027a127c5630ae60f320fec1fd04f908861d38e0304d9002e477800a83fb386414140bf8b8a170c05f4103815a040a0e1cc3504f5064e14681fc8313459c0a64165841635a2073c05904b238ba06cc395064903261ca83331ecd02e61bc8387192502ce1d981b2811b0214770816504b234b203cc07901662fec0dc8c7080ef296c4b18bc317c62d1c5eb80f918dd007600e8be280db360c0a2406b82123daa01ec5c504f61d943bd877d007a47b2034d0190d95019e3be853f0ef5013e07e8db4808b070c61a402b85520a0c07381530ec500161188004803f007c036400b9eee0f5a001c5e7090e000a002d14b002d000e001811309e6178c033913f02ba026c0148469005617f4002843f026244640b6804500160ac2022cf2905e60682005c003022613cc2f18067227e17f4002843f223205b400384410262033c0ae8093011a026c03a8e1308d200ac1478253050a0a62002c0070006044c27985e300ce44fc83685930a0e0574049808d013601d4709846900560a3c2fe8433029616e400283d70a4e1614899824f06320114089815d0136024c1eb8e13050e002c2d08cf28017044c0ae80930136384c481806a800b019c001811309e6178c29a836d0b72141c2fe802b02ba024c0a58f6f000e44fc8368593011a026c7098469051e10cc7bb816d1bce005c1fa804f024e002c316821f050a01a419d81131c2610cc00283b71cb23d2403585a10f661fd4665406b82260574049808d013601d470984330172014c1da89f4800b0cec1ad850d00ee1cf45fe8a7b18fa319c0dc8004808b1d1c02280d9016600c406440678006044c279815d0126))) (q (q (ReplayFast.packedGroup 6 0x41d417080070612377412880291cbe0a143978053831e2c2c33c8a8c807b439c1284005800a00ec049839d00a6126c804801522fe132c31785fd1ede010c1ce812f1bbe0bac01e903b0b9239bc19b83f280a717f401d8005008623bc7b78053099604ba029c09300760054002806b0276125409984330bd20e7483a84b31bbe3b4c81d8095013e41b40298c32813f00640c980538032014c653400d894e3a6a002c4cb012600ec2fe839d000a3abc00a917f0b3200341ce83d71f2a002c0d988b2807b17f47b78ddf05d60c5c2e483350861003600a917f0b32024c01d85fd073a001424d90091ede3abc716800b007a04bc0068d3d030600ac8ef403d8a0a15247b791bb015500162658005012600ec2fe88ef1ede01ac00580070c5e0c2c00a91bb015615240ff400b85c20532002c06b0bfa00141d2800b1be23e5401d82eb012617f44778f6f092a384c234862f086617a483a84b3002a424c8b3802900ea04d400381791ed2087401e80531a5d00f612c815f0079014e0f287ae807b29ec6338053160630fc5fe81b721de03e40b34005812600142a58549007617f403588ef1ede18bc003803d094e1cc4095844902f2056201ec03b026a024c24a80050a9201ac4778e1308d218bc00a85fd007a1614899403d800e23bc29e85fd05d60bb40938f770b9208c401e8db1186618c40728cf4807b05c40b9803c800b00ec2fe806b11de3dbc24a8e130c5e00540028ddf0e5e424c8b38029000e02ac0f48730800b024c01d85fd00d623bc24a8e1308d218bc2f49075096600547fc8005026a02ac8b3802900ea027a055c1b32266382c446409f800e23bc21985fd05d60c5c7bb81a71a5e18c4072809f03ca31fa04fc7af1cca1f6a002c5fd11de3dbc39882eb22ce0c747b2812904960012049c0931c5a02ac00a8711051d024e00a85ed012600ec0558043013e17f44778f6f00d618bc09d8123025e046c003873108920a4c12991a92259024e0558093007635b47304093802a17b401d80ab0276010c04f85fd11de3dbc0358123025e001c08d873101260a4c01480e6824717f42f682eb062e0bb42e480071cbe072c0e28ec881cf3e9412940ab81ce02ac035803b0246129c71680150bfa25bc13385ec824701ac01d82e1002a02ac6b68e2d0c5e17f42f68051022a42f41f988d12376246c7b740ab8156039e04f814c808f17f47b785c905d6011a055c01500d6027c01d85fd05c223bc7b784cb008f17b424a87170c5e46ec02881b3025e0fcc00690771c1636b402382971e11027e035814f0076005409a81131c26246c31785fd0e2e001c2f69167212600a40498e5f0846129c78d829720ee0672035c01522fd00ee262803a80b3016471780e704b900ee03584b3002a11dc04f803b073241cc1ee849b1d5e45ac2cc8115021e048c1e4861122fe17f402e8147017e3e3416f816b042214ec0554123813e00ec1cc849b021e3abc0a241178ec21dac3bf8f110ec903b66328a228077027c6b68e2d002a08d401d85e9051d00ee2658015013e38b46b6806b046a091c01d859b0c66377c8b384b308ee03b41f5821702b6160415840ed9bba01b41af812280db0e9487a403b813e35b4716806b002a01b481d9167046600642cc83a507e642f4076818f17722d9401d8a0280db027c6b6916700da01aa075c18f194d01b603683d6813f01ac00a917f0926027c02f805d000e16646ee85fd103203ac1ee814b028e033c6ee81171f5a08820a5c143061223bc16f8f8c81d701ac04f8015000e3774075903b1bbe0c2408bc89d19e903ae0358e77013e017c00a881922fe125424980071bba17f403488390296051c220843f019e045c2e480eb1bbe05e4115414b8612329c6ef818e813f001c03580151bba17f48bf814b088210fc1eb82b30b92102c40c809f0291052e0a2814b22ce102c04f800a84d7021420641fd81e203f458d40238ac215ba00cc023003101ae262806a816317b4058826a80d701ac14340938bda0a4c72f406b802a1244249806b012607f40a44093892201ac00a909322ce026c049814b08820a763188a230d0626b20c9c193193107ee312852704d2072c756415382a61d9a035c4c5053a01ac7168d6d046901ae0358015053a17f421f81fb0c2239142b085630c661724003830b05ba07fa0fdc0d322fe07ec184429d80d6043c00a85fd053a0e6427183e304a2126c014843f0b320f748bf82af0c2239142b180b10b92001c182907f02f20ac690285ec855f00548bf810f0732126c21f85fd01a647ec04f85c8835b03c44d681ad14450a76262829c8027043c89e835d1d6e004c312826f01a90a7614e806b021e005424d839d051d0a7614e80151a5d0a760358491210a005409f828f17e625842f48cd1194e2cfc0dd90ba851f0a3c6974299860e2642147cca70b4234ea035c4c500d5025604a883882b716642fe83e900961cbc0ad406b80d60a1e00a8d6d038609461cc8414848f141c28291eb123507fe3b2877b0d5a1daa0a7cd6d22cd031e61781ff156d01ae00a8491092a001c0358e13045e1cbc74285ed228a0512035c49100d63d14849814480d7124400a917f092612cc2fe80c700d6124400a917f0926053c0a281fd9dba070e0158d2e829f001c24a849108660be42fe814f08d205048b38309005201d404d8f191bbe) (ReplayFast.packedGroup 6 0x17b476e84150ac215a47b280911aba059c1b8853b08ca36940238307028a3dbc166817908de03aa023c16d05ba092410f8dfe8077121c245803b012e404c76e83c102760f2402e88bd00a2190484b84cd0616011c05f8dd508ce22ec8b0903b20ba02363b5808d047a1d9a023c6410b32133484b85fd091a3f0c023857d07f20b7c22f915f039101462f1848b00763b748098ef5060e0c1431c8f151aba0142095c48d025501463b587790eca1e043bb877d0ef614647e7403b891a3f0c2438145023201448fe82b31aba00ec028848d1f86122c2b1848723fa18741598d5d00ea00a42b585730a16178c1838639030201e40b48fb708ce055600f921f00c605540ac8773067a3b820b4c4870966055628285070ee61dc403387770e921dea028c0510c8212347e1814502aa0b8484b4155891a3f0c0a280510c820464243909706160552028c48d1f8605142f185fb0c1e0c1c18280511aba44cc2ce848d090e178c78a8fc3028a0c146ae8011060e06cc30784ab031e019c65241598f0a1e2425b878680a312347e181450bf63574028412980ce012a028c3b71ede12347e184870916014400881b3025e44cc1ea80491ece06040d5859d02b2413c142818f02520af20acc18f02b104ae071846123b1039625b878081bb17f424680e308c23f52051c169061101ee5648cd1194e288c6918d0f01f201ec480409381ca04ac05180dd012616845d341ad810a021c64c41318bf6366c1ae85c90a4a41a475640db960e2a0c64780db193902ae48b81a480b7117c02cc0ab00b60162064c3950882434c2f1899104f209bc09880c91afd06a62b6857707f1069e6dc846104de245c2e441a58b9209bc4c840cb976a25fc64880cb191201fc0558362834715942bb83d4833b17ec14c8193a3fa0aca0b7c54f0bd905460a88170818f031c0b74189a2524014214847483073adc84f847482e334ac65185a11a6d05be55b90af166505ae1ca90cc82d30e6420a85830c3905864d68ac91446058459f41678bda39143088ddd0ac2159c1fa83f907ee0dc47b241619a2a20020acc44d076e05620afcb0f215e2a32088c3f124a2395203cc11100f1056e3008efc82b325fc58589ff150e430470f880082a31ebc3da84b723c504ae5f38ae3241e2f42073c0e7149a2ea407c812a829f3dcc7c4856504d90136011804d1dc101ae035808500f62782035c14b1dc201ac5bf837d16e901ae03580a502a242843428e2b1e7a281412f89ea82972d1c4f08d971dbd01ae0a88ee10d0a01ac7158f3d138104c61838640817302e4346412b803227545d88bb70a9a3cf2094c02304c20a9a091c2131b29046e3f08144822b0cec0318219042a44b2087c5090a0e15cc2b591be820b15842b4821a81e341b475682a281cf2d0c5a485a1168903960b08bbe8163026c0a0816e815703f40788b16813f02ac2d08b3d19fa08146678105013d02ae6408c6d16c22c2c07e8104813f2d842d08b7e81272eac9078bb680d70e0c1be8aa280a70aa484081d50065012e3b587651e261dea007c023194e003c5f940479c46012a01dc77f0ee61ddc2518770804709ac0f94015874220ca007c1ad167d003607b80f11475001600280150e85001601d8005026e003401d8005015e043c01180d5001e360c24d839907ad003e26084e3092e0f5c00782450e2a3b1409740238bfa005401d8005001a110421f82b30046172431982eb06160e941ea858101a607fa006c03b000a04dc01d8005015e005400680470092132c26291bb1ada377c0394047800a00ec057810f001a00542fe8599099613147168d6d0936094485e839d00d20fcc19b80b0801b00ec00280af002a17f421f800d246617242cc84cb0c660bac8dd400d800a10fc24885fd002a00ec049800d00d6014c31785850996011c8ff825100d1024e09c861480a7003400285fd087e189401d806b05d614142a4862f092612440298f8f0125014e002803b0bfa10fc312800d0882014c28e80150272190a049c4cb0155014e2a7852904e23ab2006c00501a6005400285ed021e0034117803d8e5e3a12006c0050076043c09880150bda17f4220843f03f60034035862f027218542c28493099600f4023857502d2068c115809e808f17241759132807b132c01d8005087e00540348046801b09dc7f9400b9de215f2002c4c5007600542fe80050732002c2cc84cb0c6600f408a849b11de003201ec03b001600540028399099616643198edd0792404c2fe803d00a614a4006850711de38b42a84053802a17b201ec3990b3218cc2fe85ed2422003676e83c91f1a0bb4899400b802a00140058d6d04a200ec0068ddf1bba16640d28632801b0054002800b1ada166431984cb04a20e6424d803b0bfa014c18e90111bba0e64716803d01263dbc899800d1b3213ec18440939c2e0c22029c63305c200f2005c00b002a45fc18580531bbe001c0ff4053802a00ec8bf843320ea024c23480e5063a0a14117805281cb17f40d44093800a024c00383090079024e0058015007600148bf862f0bfa0b8417683d911de15f4072858480170014049803b002a45fc1ec8e450a9e17f431784950732002c019800701361442005c50505da15f42c083f70136002a049c005012600f601e80e58816062204fc8a71995024e0358005002a17b480d84330076)) (q (ReplayFast.packedGroup 6 0xec2d3872b0d4607d200fc5fb045e080c106857c8007003400190970c82004624680108007007c00683991f1e0c2c1d28641000613341178df3041635a422f81951afd007e006905b1aba02741168de106160fec11282f908ee00ec023801f0f4a1c243ce40479ba21822020c00d07323e3c1d2846508ce01042fd8583045e00846b44041801a0e6402090970c82027408488388083119c232800d07323e3c1d28165045d00ee2c485870f4500e655e8e7124aa2cda01bc76b0eca1e043be86c70ec1007e16187a4803b47843c3401b81062072009c06924a100461cc8836801f0df41b1400d8022179c2f4828f0022179c48b89150022179c00785e9202612347e1844d0286004c5f98ac9194e34ec59f8d0f001a06f41c18ebd0cee0214325400f8022179c48a80110bce121c0078275122e2642007c0110bce245c2468fc3002217a42f3848b002626b45f98ac9194e34ec03f80f7037a2cfc0078cd307c20df46914013891a46c414a80e2802300440a1801320b6004c48a8011002604fc09c844d003a006c243845d0155007624380110026069a00dc9ad17e62e0469c8ca7167e020401c81fd1c72039408e4013802204fc00d86410026331424385e3028603240e09029003a264413c826f01ba06446bf8da500b5006e24380110026331414c80198bc640a2009c5e31e2a004c282801a80270064243848b0022178c09f8edd082a01d40488f15003e19042fe8013089a04e484b830b099a2644626827904de0c0c0c88d7f08be00dc5e18125029500de01b8b0b13fe3d2c5b040378c82063c89c808c803f04e42fd82990c72399c05687810ad615d42e28505060e0c14094830b043e0a9418940198022050c00c401b80ce244a00cc3b7002204fc24684870bc6122c0ce81930c8217f44c880c904f209bc06e85c91b4a117c1d291611c3606ac0ea8841031e032a008c01b006e070c00c8011006e007c2df85c708be0e94088903907dd007e00d8ddd0916121c2468037002200641d2824500ba017c82f803308ce0dac0b7818922560f341fa856520760a3c40580730b920b74082401b802204ec01b8cc50bc60064008801f0c8200ec00d85c71e8a044200dd0972052006c2cc8141008e010404582ce808f0124184403b803e190401b8cc5091a121c2f18019002205042458245212e39742cc83a52076055c1f7905d042e117c0e4917703a9007e00c8011006e007c22f803a803f00640088037003e119c01dc3f10116417c7a2401f806e121c00c8cc50916007c0c18887060e06c40158050803f00440a0801908ea183c31c84870bc600dc662848b048a0e941b583cd1ece45dc7b3906d060a01748ec832102a60074043817109ae027a00cc01908ca118c0088037091a122c0a08bf3035a007c6978ac919a2329c6918b3f03760de46694019803213343204019806e1234243846508c61174008848b089a04ec662803b1e8a01a42e4802b02823d1400c85e30c1e007c1838131110e01e43cc806b01b500ee2f181410c1e331412285c900760c141d283cd060e017402f80330356011c81d83ed022a048c02980a1003e024c0438ee108061de2023c3b7003e01b400c818f01ce02e42018ee08077178c0a0860f198a0c141d283cd048a007c02e805f006606ac01d903b07da045409182a902a500ee0368019031e036a008cd5d007600dc2438011122e26b45648cd11a5e329c48a80f90376011c7b7804d026a329c0dd8ac901f226b40408d2f17e647844b08e2e809b245422e846302b6348c8dd8379018a288a023cca719a206ec56480f9135a011c0a2909307e2427c14e4047994e34bc23184651a462cfc1bc80c52176288c8498bf2802300ec01b84870916178c6628f15002201343209029212e13342cc905d05c20b7418b801b008e4334103811108be424c03b81c100b101361828010808f1234230846710f2011a008c037198a178c0088641061240a42668599009207b408d4049822243841fa4011890e178c01b8cc5007618e43078307014601ec09a8011036607042558079030e0134024812f016a05547b7404d890e122c0d9835500f201841f8859d08ce054400f804d003901ee2468cc5089a046c0a283f102220574233807a818f0c8c190868123b1028e183860f0c7200dc66284870bc600ec2458465014604d400881b3095601e40c381c103660d5400e801f02aa3dbc89991bb0b3a063c02640a388ca11742468cc5089a046c0a28e6d02ba01ee0148ead0056031a028c7650ee21dec5bd87728077357401b8f89090e122c01d9093074a0f3c1f940479e2e038a01dc03707ae3e544148f89090e0914245814f116611740a28efd036500de023803b091600dc76e83b70782404c45e805d079204ec04b848d0bda202c6f0807306063efc7ee85510356014481d891511c9014630088bd089a01ec0288467025615ac1fc4051817e23940c7805080f71234245846300f501ce184803321d2375a01bc03b091a3f0c2458073082a01d404889ad15922fcc51180f7006e03b2039c03b081635742438193091a3f0c0a2848b0bda202c051812702b60b9c17084611d2601cc00740a3881617b40c98fc3006606cc0e6816f2252068c0518f6f04fe0904097904f0092003a028cc0702be1ee46394047807612347e1848b0bf639149018ddd0c22) (ReplayFast.packedGroup 6 0x31c80683d1019209ec0b9837b11fe0ee441740c9815e16f402d80d4818f02a400080630676170c72585f10b8a09f40c2884500c60cec282824f0f8502d605485f100021714282850b016a475413d40b5815217c40c280b50b7a016c04840a9816213442de85070a1602a408690310192032c057923302f6016c27e80d50bca0afc8008eef1c9e031a065c001029203260009223015202c426885070a1604dc27e85e5018a0afc800890d1dde00fc063c08f017503162ba85c505ea02fe7a488de815302a4000814c815302c426885070a1602a405a900b007e02fc8219001121a017a05fc0b5015217ac31f800100e3134403840b9807e018c19d88e11096226442d862103723e5a038c0431baa482405080ab00e102d60008146815717141408f488153179427e407180c6236c71b884a80bf02b40318dfb1c5e1bdc44480a91c650006000813900be17c47fe8070812336e400f40718002017c2f884fd016a18fc048923124023c9418480cd1baa01c47334091800202d402f85f10382431c268809101563bbc00f40ab812602c40318f55210a1134055405f816a000427e863f09a2179413a813900be02e2047c891011d02ee717888a817309d42de805b1b7200fc09c9031243e0c2444880bb23b606ac05c40bb912200fc7928723017302c471740b582860002049c093104a2222000c0b109a20002055d15501562222058c06306fe0e0447e40018002134409d807a815b40f481940378a0e00da055c0630c9a455471388fd10da228c416400180c6242447f8851000220ba054c063067623c2043c0630676243c80e89051186215407d8089010e3e82051ce9506ea018c19d890f203a23ec42a8eb510d1027e43a887f03e2206a048c0870121007e01f80630a0e1424484886f1142233c4318381036e3df4054867d003e415c22690a511e9025627a85eb09ee17ba049c10101fe21f2048d2151169023e44480f510ad023681781bd036a489482188a4810f06d40d78892810b0ddc1c088f28107000c0024081891217ba03fc1bf0372302203ec60122d101ee031885110de40ac4844053a212014c388400b9fba07342c0800a803b0c4400e91a080ef37346d0872480eb140c2c78cda80e714f4677406d844e07640fa40118a060042035c1990a9614da034c18b1f0501862e78ea0801f0c4400786048093354c024405f9a7a08bc1848f251d09017678b82491d7e0bda02dc5c50b86110a02ccdf72036014e0e885f080a31dfc1808764809b33d48de8ca680930c4416d40478ff61fc419f87ea808b14042fc823b0caa353a020c2d10e7100f616382ba80773d842f8403986f20dfc681402180c60e0c1bb88f8803f00fc43180f3015239ea00ec75321b100462fa85d70e6e381a007cd530c4d003625b84da8007000c0068021060e003c1178d3d0c7200f4454400f800600347fe8d3d0ae6158c008806306760f348fa848b003a179c0098d5d248e3d14727801f11fe00e42318063105e0ee4007403980c620bc48883b902b10076006800300220072010c00d000647d400885730ac6018c19d83cd00421414283848b1a8a00742f388cf122623fc8f88013099a4704923923708ce22bc4178e3d10c60ee414687dc8043190400ec48b091a03a40094011801a000c00883991f1e0edc42e809d00c60cec2b18d3d0bce37dc30e80b10b5606ac09d8143017e493c007c063119e222c47a891301fa00240074003890e0074006822f060a17ec14c80210c1e16746ae8003041e007c89983a52285000e00e80211aba0034117859d0c1e17ec14c8305000600e423183f300da007c89983b12262051201cc00d003a00842f18f15045e167431c85fb060a000c1f8811107ea117c1b5857b076247640228321044500ae86086631eb10086006801d0bf60a64245822f03f234f41828003089a377404a80e90f4e0084232802b007100862ce848b01d20fc4088806107ea117c1b8836b0d0215ec41c80c7229200a461a8222803b121c006801d0042425c320808f001a34f42458838803b007423184650042425c320800d003e000c226822f21ea01b401d401d890e008484b8641001a000c00e8041027643c40a78d5d0b3a05ac69c863102b1010600e8021212e1904006801f0006011c020820923c234bc5f98c63170233fc59f808705224142023c01d001a007c001846108ce08bc2ce83ef0aee0e940d29142803b008484b8641000611341f88467003a04ec09c8160803b000c1f883710042425c320800d003e01042ce85b707ea00742bd83e71e4a011417b4041845e0032010c00d003e000c226802108ca118c2668641045e082c87a806d090e00ee06c8a231a5e2cfc5f98d0f1a4601f41bf83430cd219f48114021890e0034010820b045d0086001803b0c8217f4315800d003e008480183f5022205f44c882dd0176051201dc00d003e0be4226822f0b3a082c80183f507e20e7c23391e114462cfc5f9878b0f261e747a588328043190431585fd0091007e0898e12803b357482d82f907e2119c8f08d2f003a1e7c3ce878b0f261db42008bf3167e17348e490510945000e0068399013a3e3c1d280031a7a05fc6f080410b06007c84b85fb07f6089417c8305060e3774117901b1bee008488084870bc6167411182a9032e371c0eb81e31cd2041c1ac83d500aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1d146a3874d0e3e45746f18531061601a2017c0011e2d00b62d486028053000401d401d8b220072011c5d3008900862118ed4803718fc04040198b2e01aa00bc5d109a5004e2e88de880130bfc305400180260004909800880270004004809b0026005c2f892191021005e0098001178e0022009c009000213ac04a4009803247d40008017003222b400980090b8a09ec031833b0a0a237c4678913114247c41144019802e006448a40178012000400985f1002e1a640178e13002617c42f78009002e1a641c8800109da21e200bc0630676093c2de805b0be2000446f88bf002e04f40f7882e802f233c03185c50a0a09f4428818518361f0a009c9150026073c04c800080271794814400980020024089801f002613c41cc849b027e23ba009c009003e00040898013002e17b4279813f11de35b40ae401780520022009c009003e00041ce813f11de3abc273810e8013000400480130be2232c2f540138002002404d80630676158c1cd8f070bde13d40a0861c8013000409f800900260004031833b049e16f402d91f50a0a0504484891311fe20bc42891f1077210d440440139ffa00268148001027e004c00485c5242209fa009c1850026225c45f401382820002004c0b10a0e142c2f2800904aa09d478682732002021a004c1d30bca00048c18563026a04fc3088309002e028a000c02d001200842e2800123ea09ea000c0210ac6185c000803100460024031833b00260e6404e861d026e0312009c0091ea200842b18617000200c448a85e3005a018c90480130292027c0578f49223e231c47088d900fe209c21980fd0035004e004803100023d4448a85e3005a00d4067811f002500d6031833b11d236e401f888b10c6064485c4031805a002401085c50ac647d413f8617241202fa011c001122a12242778022805b0004014c5e71229002601085c5001200a4016827d00c60cec2d580cd1ba900a600480630676093c159809700020e6401e8021201e00a2004c00911de034c016c5050a16061c010802991be22fc0f588a08013000448a85e70bc6018c014802d04aa222c45f8913119e00244078383009d00b603180791b7200fc44589130a8e218a014c0210002179c03185c50a0a09f43e188df119e096c428402389ca043a010c5070a12000400f8e0b00c6222c47a800906ee24542f385e3119e244c0df8064803f1224001400180c600842f88093003e008c0579233000200a4408901f026e37540bd8035111623fc4178121213500a62e2802d039a09ec064401f804217c42e285bd00b6007c40881cd000209ec04881470003000401085f1003e2044031833b0ac600a41cd861d0286008e01085f1003e20440e680631212233c4508851086a00c200fc001203e16f402d801e8043141c2858021021a40c401180370272032415f9001026e350401f8471011e0e340428047013e393c77040478bca245201bc037029216f402d8023004240c408682751b72035423880a1071a24542f28085011e00fc48488a11226218c47a8f2b0cfa415a01bc023004240c40a1901b006e488443a40378a0e142c01081430aea171417a89150bca00dc15f90012062393c4898eef00c60cec4758009011e3b8201bc8df0ac6185c7a44023911602c40109031001224542f2901f1212228440389128043222c48a8023004202b40008037029a02b40108023122a00242f285c30b7a1414283850b201611c41c6808500a6072c0cd904322160954800902f008d014e0008021004624540568037201611c41c680850bca02e490485630c2e02aa01bc56b0aea158c17c80530c72406c8868dcf12de0164238912f0536086c01b40598f1a133c4884053a44e002486f85e50612141c2858255058e0afc8008d411c9e11c41c68085008f19343368063121221447d888628047011c011888a808f014c0a24023922a179400480631212214443788bf070210d4052808d2355008680f800121a2007e031833b049e141402340178aea1714181872105ed00062e28001002e007c2f88811005a073401080c9027209ea010c01f0be2000440885ef0c7e005c2e28dd721be008480585108043007c2f88001102206ac268803f08e20e34042805e803f000402c8001003e043400b80c9057e3504238838d010a023c91985070a16400481884d1026e008c05485e51c9e38bc90f401f803e406c000401f800202a42f2863f015a005c26885070a16007c0a690df06120b1c15f82732002487c7278d41007e11c41c680211c5d007e05485e5000213a431f80ad002e13442e185bd0a0a141c285900b007e11c41c68021089e007c0e5819b20860954800890d0c9a1204336884f0186218200fc017027601c200bc0010b8615d42e2850b0a1201ec05a85ef0be2204431f863d09d2071c0e680bb0286031c0668e87002e399c34083e1064611b41518103003d031e2de805b1022073404840bb8b8a09ec06240b5800202a42de805b00f602d40a482751b7211c41c685e50042023c01f84d1018e06ac05d40c7800201ec0868728816b02a4000863d0c7e01ec80d85750b8a050c17a87810ad6141c28580c5057e0334800811f043a0c4c18f889d11a901ee268807a8153000428285070bd638847454085810a018a000c063067615cc2e285050ac6000405485ef0be218fc29e9009016a) (ReplayFast.packedGroup 6 0x11543bc400f801e1e0400886391c89003e3b980030ee2003c748801380321dda008c0110ef2005c3bb8013001e1e02009c6390025005e00b87650ee6000c3b880110ef2469c31c87811d22006200bc0110ef21dec00187710ee60d940bb8719002e1bb43bb8e7d003335743ba401380221de43bd80030ee21dcc009871906ca469c3b2401380061dc43b986ed1cfa416c3ba401180061dc43b9877b067e00443c08fdf0c761ddc8d3841b07421d941b281770e32470c00986e5096611dc06b83ba8023000c3b887730ef60cfc00887750832176431f91a70eca0d9401187130ed61bf40388e430eed004631f80030ee21dcc3bd833f234e1d9400d803d0f9a0ab43b582f90d61003e26880030ee21dcc04280890dc21dea001c003001e01c4007800322e200443bf87730b9a003c25984c701321dd2008c00f00061dcc1d484cb0b3200442c18d5f00d61cea008c77f0b9a166426583a90c0218dc6f9830b03ce1d842c5818f040200dc6e9858100cd003e00180190ee6003c00883a5099a1e9c84b859920ba3fdc3bf830b003e1d843b385cd0efa020430140118eee1e043bc916d0efe46d42eb85db0efa1d9c6f68641045e03aa007c7730032000c3bc87770eea12d400787810bb23ac48b6877e801f0e943bc87770eea12d423c841b05961664007877f0b9a1c147448e7f22fa1d2c3a2870b0dd61bf426d84391a92101407b80a507463562007c6010b06184c40b82df006d000e3b580190ef21dcc02587810b12000c3ba85d9097219ec8dc877f0eb2160c3788d6b06be185c17c85d9083217e488687651de6003c2ea823b0ece1d848a08d3f0ef9000e025878100321dac3bc8773005a1d942ea823b00061ddc20d80890aa600443b3877d05f600746f6876080071dcc00c804b005a1e043b58779076e109c024877f0c823d2467a879b1d76358409a813b000634d41f1802a80930ea43b587730032012c016876504761e042c191870c2e358425982f9023201243b081db02760b641ea86c30ea60cec726875f1a9e381c3bd8039906a1df2016c7810ed600b43bb805f0ece144c7fa80530eae1afc32287050efe160c0ed916e805b1e043bc8089005a451c3bf402d8b121dac2e6802d236646d42a986fb0616391c2eb876700721df2025c0190ee6012c03d877f0b9a1c143a586eb09921ddc20d83a5099a416c84b830b003e02443be84770106178c2f3808b086e10e43b2833b01820a0c77a817300ce025a048c77f0e0a1d3437d874b0b9a1dac2fc841b074a133484b830b003e1df4045876501223bb43b34091a2b644e429e8cef0ec1022e3b585f904aa3cc408b91390ecd01ee3b980190f4e012e7f587790eea11e43b5877f0b9a1c143a6874b0e8a1d3c35286fb0dd61abc37e86471e6e22740ed804b0eee12d42508e110e4e359479c91cb0aaa100c144807b02ea098a025c59909961cec31b811906160b5a00cc0190087207c3c040198ee6441c3bf85cd0be600643bb841b1a9a1dd4021840909863bdc3be85030bae180c6f2874b06161ce411b80911cd63c8409a82f680871dfc2e68d4d0eea106c3b586190efe173477b877d0a06175c3018de500c2144c3b28767091200c201dc30b0095006600c84bf0086358a00cc7970eea1dcc00c808b096600ea045c5890efe17342ec8fef05f2350c44e40198f2e12fc4428409095a0ecc80291d121ee0f5c099903b011613e424c80191c15010e3cb84bf00770ebc2ff85810e763aec700888508120f4c1d98043017a0d3c01d8349219e077c81d40998f021dfc76191b6812f1dec216877e812b1ddc3bf878f0ee1009e11e8008803f3c546f081c706e2007c23982a10b2a0fe410b81a10eaa009c8264035849a00d2049c353110d00b63a6875b005a1c92048c48909f1023e7928fcd02320be4419408d8c0e1d2c357874d0d4a08ec0bb81db243a22e400481f704ca150c2a2828b1b75017618b805c8067013401940858b120e84042807c811312dc3bc404f8bfa1334027909680d31114464844a809f107c0348f8a8093012402740879c8e1e02042c3a107fe168a032c6390c29007e1b8801e80c70424032404f8b223b32007c2fb001d00ae4d6802b144500f618287cc806718e42f740258c7217aa00fc5951e2a37840e3801f2316042406f80251c3606a401e402587de15dc027401f9e2a0e746f081c70b2a037c04380330bc602142f4801f08c2107c2e385bf089a009470d80971b3a09ec0318160810f118472d4025804a0fc2000c3a5000e39640008d56810b0dc475240818e9a1aa40c6407f9e2a00142f8407d896e1c043ad85b3093d01ee0dd81bf0b4901362438004807338340cf8d3f0b2e10bc0f1836f223a452407082aa804b118422f8429085611742df848b091a03a4243844d07de15ec4598d2f194e348c6878b3f0072022441d86cd009a06ac01280ef01e62b2466882c5223d0136246801f0916055c026403d807a1962014c5f100523a3203cc3b70676427c1dd839f07f23f6c1f740718e6a15a46e7400b883e11b2000c001001501ae000807c80bb000402e406980020a7a032c0012119018e000899080bf00041b3405b8002476202cc00123b9014e0009120809f00040714047800204b2022c001052500fe0008ff0807b00047d9403b8002364201bc0010af900d600085c88063)) (q (ReplayFast.packedGroup 5 0x3c5403f906d0eea0a5c139826904aa3cdc7e58e83239602ca008c773001e1dfc00487050e9a1bec00187710b9a1df42c3919b20c20c2c0c7913906321d9c013876a801300443b0858b00061dc43b980090ef60cfc3bc800f0efe173440f87810e0a226c7638dc90e9a1d2c3a2853d0a86151403386e30df61bac6a38f15077e1dd420c85d91d5610ec2bc8dcb08f6058c0538257062208fa008c0030ee21dcc004877b001e1dfc00886dd0ec90046004877b0ef21dcc007877f0b9a000c3b8881f0f02004412181e11d8e372429e806702e60c5478a913b0ece1dd430f91730616011c3bb40118ef2207c3c0876b00121dec3b9800f0efe17340018771113a1e0c8e687670a7a3e0403340098ef21dcc007877f0b9a00243bb85ff002200543b58017103e1e0438285890f0616d43b3830b00be090415f90dd054a1df40318030802f1d8400880150ed609543b9800f0efe17340018771113a08bc0c792590e9a1d143528d6700da20f4186805500ae05cc3b38f0b1ca20afc636813f187237e48f3401580221de400491530eed00463bc8015001e1dfc3b980090eee3d2430687451a8e1d943b5801700221e042ff8019061e1d9c86e877d0a06175c70380610966105c4718412803308ec3b9800f0efe111c6b78119097a1dd200bc0110eca003c3bf8761002a1dac0438f10802b00248a68776802318f4004877709821d0a004c0110012076c0ec876b0ec20c6400a40098022003c3bf877300120c2c00a87610e0a000c3b887730e9a1d1403a86fd229e1df200ac59b1fcd002600880030ee2003c3bf87730012005438287450dfa1cfc2598df2802b1dcc007877f0e0a1d8400880030ee21dcc3a687450df601d437e877d0e7e1ff40398ee6801312740018771001e1dfc3b985cd0ed6227492c8009012a1d3411e84b30ece44e43fe80750ec1004600187710742003c3bf85f30ee61e0400887610b2200543b5808703ba2274306855b1bb10056008801505f2003c0288781093a003c3bf80030ee21dcc03b84a30976046477c40158ec21e040018771001e1dfc3b985cd0daa18343ba874d0df6076403a877d1e2a14f40c786f28023003c00a889d0021005600b878100061dc41d0800f0efe1dcc04787670bb6005400c8fe502323c0402840198ee6003c8e3877e802b106c2e685f3002a183446e81190e961ce411b82f0802f000c3b883a10ee6106c007877f0b9a17cc17c860d0e960044181808f0eca1d9c798803880231dcc007877f0f02000c3b8860d0e961d342e686d50eea00541d0841b0be61dac008877d06e237b475240118a0616342eb80410abd003e008857f001e) (ReplayFast.packedGroup 4 0x3f441a98d571cb2153c485830b01e1005600185830bf646e470387750efa107c471805b006a165c1d381e3006d004e00180070eca004c3bc8d710f9a18fc01e877b05f201a43b580c10476034429e8f048027004c3ba80110eee1dc400180071ce61c0c3ae91b90f02019431c8025102a0c14722853d0075004e3b88003000e17ec0088777083e3b5c74e833b002a1de4009878100ca18e40198025102a0c1472280451ce900563e6863f098604fc8c8401387420ffc8b2807c802300442dc80028023004400980710ed5004e0018d5b0ef21e046ae877523721d5c35f83af084212bc08c800904763b2a008cd5d0eea000c6ad87790f021dfc8dc87570c8a003e001800d9aaa0026003876480070024007877f00061dc43b9800d08f21dd400880130ef6239c3d48776802700443b98009001a11e43ba85491e2900463b98009001a11e43ba8477001e1dfc382874d0df6134400187710efa370429e85eb0c821334008400d8ee6003c3bf80090e0a1d3c32387451a8e000c3b883ff002a1e048dc800d002500563b9800f0efe0024382874f0c8e000c268877107fe136c25980111f22164c270874d0dc601e400a877b11ce3aac3bb87a90ee90056185859300061dc4004800f0ee61dfc382874d0dc61bec1de874b0dd617342a490d50a4e))) (q (q (ReplayFast.packedGroup 3 0x43c085890d7a188c04487751bd6381c3b3877d00b237b40434009801e1dfa000c59900261de43bf80030e0e000431b830b00161dd400b8008801717f4001841f007e013c7c5800b021602dc3b3802906be1df429e85870bbd005e2e786fd00221ddc2fb841d0e4e15742ac82fd04721dac7fb876680031bf42cc85fd0022004c3bc80030efe1ddc2fb84cd0eea1074739872709421dc42ac8119000e1d942e782390ece01743b58f4900c20004046877a802b107c76b802f1ddd004e00180070eca00443bb80131bba357c883916d004218e417c87790ed61e0411d8089003a352c3b08767002a1d5c28c86bf0ef6) (ReplayFast.packedGroup 2 0xc0008745002600343bf40019a8e0004008877700161dd48ba80428017000c20f87071a8e000400980110eee17dc40f84c321fe474c3c08def0efa0d7c1b48de30a661ba4185818b0a7a019c8fb8e790ee2111400a83a11dde021c32482c10b3a075c03782228003004c008877700061de400487451a8e)) (q (ReplayFast.packedGroup 1 0x162435e87570dfe39cc3b88d5f01261dec00383050eca14643b5400b8002121c0014009800200443bb800300121d146a3804d090e1e048ba87748003) (ReplayFast.packedGroup 0 0x80110eee000c00484910ef2002c3ba80050f02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25420 : (runProg 6 (evenMask 217) (s25420,get4 s25420 0) p25420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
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
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h86 h96 h103 h110 h120 h122 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u2 := (R (R (R (R Z4069 u15 15) u32 32) u79 79) u96 96)
  have u66 := (R (R (R (R Z4070 u15 15) u32 32) u79 79) u96 96)
  have u3 := (R (R (R (R Z4071 u15 15) u32 32) u79 79) u96 96)
  have u67 := (R (R (R (R Z4072 u15 15) u32 32) u79 79) u96 96)
  have u22 := (R (R (R (R (R Z4908 u15 15) u32 32) u79 79) u86 86) u96 96)
  have u56 := (R (R (R (R (R Z4987 u15 15) u32 32) u79 79) u96 96) u120 120)
  have u54 := (R u56 (R u53 (R u22 Z2757 22) 53) 56)
  have good : Claims4 f s25420 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5637 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1151,Z6980,Z1151,Z1151⟩,⟨(R u56 Z2046 56),Z7506,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z346 4),Z6314,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1339 u122 122),Z7111,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2267 u60 60),(R (R Z7656 u46 46) u110 110),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3441⟩,⟨⟨(R u4 Z566 4),Z6662,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u22 Z1518 22),Z7227,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7797,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3738⟩,⟨⟨(R (R Z911 u66 66) u86 86),Z6826,(R (R Z911 u66 66) u86 86),(R (R Z911 u66 66) u86 86)⟩,⟨(R u4 Z1833 4),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2785 117),(R (R (R (R Z4990 u15 15) u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5982,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1180,(R (R Z7032 u46 46) u110 110),Z1180,Z1180⟩,⟨(R u121 Z2115 121),Z7531,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3233 u64 64)⟩,⟨⟨Z387,(R (R Z6386 u46 46) u110 110),Z387,Z387⟩,⟨Z1384,(R (R Z7141 u46 46) u110 110),Z1384,Z1384⟩,⟨(R Z2318 u46 46),(R (R Z7678 u46 46) u110 110),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3527⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z6723,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z7253 u46 46) u110 110),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2605,(R (R Z7828 u46 46) u110 110),Z2605,Z2605⟩,Z3797⟩,⟨⟨(R Z964 u67 67),(R (R Z6870 u46 46) u110 110),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u53 Z1879 53),Z7416,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u56 Z2878 56),(R (R Z5042 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6098 u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1265 121),Z7057,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2177,Z7572,Z2177,Z2177⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z440,Z6486,Z440,Z440⟩,⟨(R u124 Z1429 124),Z7165,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2430,Z7718,Z2430,Z2430⟩,Z3593⟩,⟨⟨(R u78 Z692 78),Z6756,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1734 u2 2),Z7293,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u56 Z2672 56),Z3866⟩,⟨⟨(R u68 Z999 68),Z6899,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1954,Z7439,Z1954,Z1954⟩,(R u121 Z2941 121),(R (R Z5340 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),Z6214,(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨Z1305,(R Z7081 u64 64),Z1305,Z1305⟩,⟨Z2219,Z7625,Z2219,Z2219⟩,Z3382⟩,⟨⟨Z535,Z6562,Z535,Z535⟩,⟨Z1476,Z7195,Z1476,Z1476⟩,⟨(R (R Z2480 u46 46) u64 64),Z7746,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3671⟩,⟨⟨(R u1 Z814 1),Z6788,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z7339 u46 46) u110 110),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u117 Z2737 117),(R (R (R (R Z4924 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u117 Z1064 117),(R (R Z6942 u46 46) u110 110),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2010 103),Z7474,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z3015 57),Z5475⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z5666,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1161,(R Z6991 u64 64),Z1161,Z1161⟩,⟨(R u103 Z2058 103),Z7512,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R (R (R Z3182 u46 46) u54 54) u64 64)⟩,⟨⟨(R u4 Z353 4),Z6330,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,Z7115,Z1347,Z1347⟩,⟨(R u124 Z2274 124),(R (R Z7663 u46 46) u110 110),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3471⟩,⟨⟨(R u68 Z581 68),(R (R Z6674 u46 46) u110 110),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z7233,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7806,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3758⟩,⟨⟨(R (R Z916 u66 66) u86 86),Z6833,(R (R Z916 u66 66) u86 86),(R (R Z916 u66 66) u86 86)⟩,⟨(R u4 Z1838 4),Z7400,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u56 (R u53 Z2808 53) 56),(R (R Z5001 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6002,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u56 (R u22 Z1195 22) 56),Z7038,(R u56 (R u22 Z1195 22) 56),(R u56 (R u22 Z1195 22) 56)⟩,⟨(R u121 Z2123 121),Z7550,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3245⟩,⟨⟨(R u1 Z398 1),Z6402,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u123 123),(R Z7151 u64 64),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2342 u110 110),(R Z7686 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3540⟩,⟨⟨(R u78 Z634 78),Z6733,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u1 Z1663 1),Z7266,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u122 122),Z7835,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3826⟩,⟨⟨(R Z969 u67 67),Z6876,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u117 Z1905 117),Z7423,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2914 57),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6126,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1274 121),Z7068,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7578,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3341⟩,⟨⟨(R (R Z465 u2 2) u14 14),Z6510,(R (R Z465 u2 2) u14 14),(R (R Z465 u2 2) u14 14)⟩,⟨(R Z1441 u96 96),(R (R (R Z7169 u46 46) u64 64) u110 110),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2439,(R Z7722 u64 64),Z2439,Z2439⟩,Z3613⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z6763 u64 64),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1744,Z7305,Z1744,Z1744⟩,(R u124 Z2694 124),Z3875⟩,⟨⟨(R u68 Z1008 68),Z6907,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,Z7445,Z1966,Z1966⟩,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z5347 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z304 u3 3) u39 39),(R Z6230 u64 64),(R (R Z304 u3 3) u39 39),(R (R Z304 u3 3) u39 39)⟩,⟨Z1316,Z7089,Z1316,Z1316⟩,⟨Z2228,Z7635,Z2228,Z2228⟩,Z3390⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z6606,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1484,Z7200,Z1484,Z1484⟩,⟨Z2488,(R (R Z7755 u46 46) u110 110),Z2488,Z2488⟩,Z3696⟩,⟨⟨(R u65 Z845 65),(R Z6792 u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1796 103),(R Z7352 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u117 Z2741 117),(R (R Z4959 u15 15) u79 79)⟩,⟨⟨(R Z1070 u86 86),Z6951,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u103 Z2018 103),(R Z7478 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u124 Z3098 124),(R (R Z5519 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1166,(R Z7015 u64 64),Z1166,Z1166⟩,⟨Z2067,Z7520,Z2067,Z2067⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u68 Z367 68),(R Z6346 u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1358,Z7122,Z1358,Z1358⟩,⟨(R u124 Z2280 124),(R (R Z7669 u46 46) u110 110),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3493⟩,⟨⟨(R u68 Z589 68),(R (R Z6690 u46 46) u110 110),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1568,Z7238,Z1568,Z1568⟩,⟨Z2580,(R Z7816 u64 64),Z2580,Z2580⟩,Z3763⟩,⟨⟨(R Z940 u3 3),(R Z6847 u64 64),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u68 Z1854 68),Z7405,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2821 53),(R (R Z5028 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6022,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z7046,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2131,Z7555,Z2131,Z2131⟩,(R Z3258 u123 123)⟩,⟨⟨(R u65 Z421 65),Z6438,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1397,Z7156,Z1397,Z1397⟩,⟨Z2347,Z7691,Z2347,Z2347⟩,Z3568⟩,⟨⟨(R u78 Z679 78),Z6742,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1692 65),Z7272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z7840,Z2635,Z2635⟩,Z3830⟩,⟨⟨(R u4 Z978 4),Z6884,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7428,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z2920 57),(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z6154 u46 46) u110 110),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),Z7072,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R (R Z7593 u46 46) u110 110),Z2196,Z2196⟩,Z3355⟩,⟨⟨(R u78 Z479 78),Z6526,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1464,Z7176,Z1464,Z1464⟩,⟨Z2454,(R (R (R Z7729 u46 46) u64 64) u110 110),Z2454,Z2454⟩,Z3639⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z6779,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1752,Z7318,Z1752,Z1752⟩,(R Z2715 u120 120),Z3879⟩,⟨⟨(R u68 Z1015 68),Z6926,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z7455,Z1973,Z1973⟩,(R u57 Z2954 57),Z5398⟩⟩,⟨⟨⟨(R u103 Z323 103),Z6286,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1322,Z7095,Z1322,Z1322⟩,⟨(R Z2239 u123 123),Z7641,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3417⟩,⟨⟨(R u4 Z551 4),(R Z6626 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,Z7205,Z1496,Z1496⟩,⟨Z2498,Z7761,Z2498,Z2498⟩,Z3719⟩,⟨⟨Z859,Z6807,Z859,Z859⟩,⟨(R u103 Z1808 103),Z7371,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2745 117),(R (R (R (R Z4979 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u22 Z1093 22),Z6965,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u103 Z2025 103),(R (R Z7484 u46 46) u110 110),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z5610 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5954,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1175,Z7025,Z1175,Z1175⟩,⟨(R u57 Z2086 57),Z7525,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3211⟩,⟨⟨(R u68 Z377 68),Z6362,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1373,Z7129,Z1373,Z1373⟩,⟨(R u124 Z2287 124),(R (R Z7674 u46 46) u110 110),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3501⟩,⟨⟨Z599,Z6702,Z599,Z599⟩,⟨Z1594,Z7246,Z1594,Z1594⟩,⟨(R Z2585 u54 54),Z7821,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3782⟩,⟨⟨Z950,Z6861,Z950,Z950⟩,⟨(R u68 Z1862 68),(R Z7410 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 (R u103 Z2846 103) 117),(R (R Z5035 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6074,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),Z7051,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2159 u46 46),(R (R (R Z7563 u46 46) u64 64) u110 110),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u65 Z428 65),Z6466,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1420 u32 32) u60 60),Z7160,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2407,(R (R Z7708 u46 46) u110 110),Z2407,Z2407⟩,Z3585⟩,⟨⟨(R u78 Z684 78),(R Z6747 u64 64),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1706,Z7285,Z1706,Z1706⟩,⟨(R Z2663 u123 123),(R (R (R Z7850 u46 46) u64 64) u110 110),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3837⟩,⟨⟨(R u4 Z986 4),Z6895,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,(R Z7433 u64 64),Z1937,Z1937⟩,(R u57 Z2927 57),Z5317⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z6186,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1299,Z7077,Z1299,Z1299⟩,⟨Z2210,(R (R Z7608 u46 46) u110 110),Z2210,Z2210⟩,Z3373⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z6546,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1472,Z7190,Z1472,Z1472⟩,⟨Z2472,Z7735,Z2472,Z2472⟩,Z3645⟩,⟨⟨(R u78 Z797 78),Z6783,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1762 u66 66),Z7332,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u53 Z2731 53),Z3883⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),Z6936,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u103 Z2005 103),Z7466,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u57 Z3011 57),(R (R Z5436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6298,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,Z7107,Z1331,Z1331⟩,⟨Z2243,Z7646,Z2243,Z2243⟩,Z3424⟩,⟨⟨(R u4 Z560 4),Z6646,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,Z7213,Z1500,Z1500⟩,⟨(R Z2502 u110 110),Z7770,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3730⟩,⟨⟨(R Z888 u2 2),Z6822,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u4 Z1825 4),Z7386,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2750 117),(R (R (R (R Z4984 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z1129,Z6974,Z1129,Z1129⟩,⟨(R u103 Z2029 103),Z7499,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z5625 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5638 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1157,(R Z6981 u64 64),Z1157,Z1157⟩,⟨(R u56 Z2047 56),(R (R Z7508 u46 46) u110 110),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R (R Z3179 u46 46) u54 54) u64 64)⟩,⟨⟨(R u4 Z347 4),Z6318,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1340 u122 122),Z7112,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2268 u60 60),(R Z7659 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3445⟩,⟨⟨(R u68 Z574 68),Z6666,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1532 78),Z7228,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7799 u46 46) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3739⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z6827,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R u4 Z1834 4),(R Z7397 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2787 117),(R (R Z4993 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5984,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1181,(R (R (R Z7033 u46 46) u64 64) u110 110),Z1181,Z1181⟩,⟨(R u121 Z2117 121),Z7540,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z389 1),Z6390,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u123 123),Z7145,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2320 u46 46),(R (R Z7682 u46 46) u110 110),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3528⟩,⟨⟨(R u78 Z631 78),Z6725,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7255,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2607 u122 122),(R (R (R Z7829 u46 46) u64 64) u110 110),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3801⟩,⟨⟨(R Z966 u67 67),Z6872,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u53 Z1891 53),Z7417,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R (R u56 (R Z2880 u54 54) 56) u64 64),(R (R Z5050 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6110,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),Z7062,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z7574 u46 46) u110 110),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3317⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R Z6490 u64 64),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u124 Z1430 124),(R Z7166 u64 64),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u103 Z2432 103),(R (R Z7719 u46 46) u110 110),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3594⟩,⟨⟨(R u78 Z695 78),Z6758,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1736 u2 2),Z7295,(R Z1736 u2 2),(R Z1736 u2 2)⟩,(R u56 Z2678 56),Z3868⟩,⟨⟨(R u68 Z1002 68),(R Z6900 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1957,(R (R Z7440 u46 46) u110 110),Z1957,Z1957⟩,(R u121 Z2942 121),(R (R Z5342 u32 32) u96 96)⟩⟩,⟨⟨⟨Z281,(R (R Z6218 u46 46) u110 110),Z281,Z281⟩,⟨Z1310,Z7083,Z1310,Z1310⟩,⟨Z2220,(R (R (R Z7629 u46 46) u64 64) u110 110),Z2220,Z2220⟩,Z3384⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z6578,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1478,Z7196,Z1478,Z1478⟩,⟨Z2485,Z7748,Z2485,Z2485⟩,Z3675⟩,⟨⟨(R u1 Z819 1),(R (R Z6789 u46 46) u110 110),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1788 u3 3) u39 39),Z7341,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u117 Z2738 117),(R (R Z4937 u15 15) u79 79)⟩,⟨⟨(R u117 Z1065 117),Z6944,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2012 103),(R (R Z7475 u46 46) u110 110),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u124 Z3095 124),Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1163,Z6999,Z1163,Z1163⟩,⟨(R u103 Z2060 103),Z7514,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R (R Z3183 u46 46) u54 54)⟩,⟨⟨(R u68 Z361 68),(R (R Z6334 u46 46) u110 110),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1348,Z7116,Z1348,Z1348⟩,⟨(R u124 Z2276 124),Z7665,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3472⟩,⟨⟨(R u68 Z583 68),Z6678,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1553,(R (R Z7234 u46 46) u110 110),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7811 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3759⟩,⟨⟨Z917,(R (R Z6835 u46 46) u110 110),Z917,Z917⟩,⟨(R u68 Z1848 68),Z7401,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u56 (R u53 Z2810 53) 56),(R (R Z5014 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6006,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u56 (R u22 Z1198 22) 56),Z7039,(R u56 (R u22 Z1198 22) 56),(R u56 (R u22 Z1198 22) 56)⟩,⟨(R u121 Z2125 121),(R Z7551 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3246⟩,⟨⟨(R u1 Z404 1),Z6418,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1393 u123 123),Z7152,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2344 u110 110),(R Z7687 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3555⟩,⟨⟨(R u78 Z635 78),Z6735,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u1 Z1666 1),(R (R Z7268 u46 46) u110 110),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R (R Z7837 u46 46) u110 110),Z2613,Z2613⟩,Z3827⟩,⟨⟨Z970,(R Z6877 u64 64),Z970,Z970⟩,⟨(R u117 Z1907 117),Z7425,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2916 57),(R (R Z5235 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6130,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1276 121),Z7069,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7582,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3351⟩,⟨⟨(R (R Z466 u2 2) u14 14),Z6512,(R (R Z466 u2 2) u14 14),(R (R Z466 u2 2) u14 14)⟩,⟨Z1447,Z7170,Z1447,Z1447⟩,⟨(R u103 Z2441 103),(R Z7726 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3620⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z6764,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1746,Z7308,Z1746,Z1746⟩,(R u124 Z2701 124),Z3876⟩,⟨⟨(R u68 Z1010 68),Z6909,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1969,Z7447,Z1969,Z1969⟩,(R u57 Z2951 57),(R (R Z5350 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z306 u3 3) u15 15) u39 39),Z6270,(R (R (R Z306 u3 3) u15 15) u39 39),(R (R (R Z306 u3 3) u15 15) u39 39)⟩,⟨Z1317,(R (R Z7091 u46 46) u110 110),Z1317,Z1317⟩,⟨Z2230,Z7637,Z2230,Z2230⟩,Z3412⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z6610,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1485,(R Z7201 u64 64),Z1485,Z1485⟩,⟨Z2489,Z7757,Z2489,Z2489⟩,Z3710⟩,⟨⟨(R u65 Z849 65),Z6800,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1802 103),Z7354,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u117 Z2742 117),(R (R (R (R Z4966 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u22 Z1087 22),(R (R Z6955 u46 46) u110 110),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u103 Z2021 103),(R (R Z7479 u46 46) u110 110),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R Z5591 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R Z7021 u64 64),Z1167,Z1167⟩,⟨Z2071,(R Z7521 u64 64),Z2071,Z2071⟩,(R Z3206 u122 122)⟩,⟨⟨(R u68 Z371 68),Z6350,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1368,(R (R Z7124 u46 46) u110 110),Z1368,Z1368⟩,⟨(R u124 Z2282 124),Z7671,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3495⟩,⟨⟨(R u68 Z590 68),(R (R Z6694 u46 46) u110 110),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1571,Z7240,Z1571,Z1571⟩,⟨(R Z2581 u54 54),Z7818,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3775⟩,⟨⟨(R Z941 u3 3),Z6854,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u68 Z1857 68),Z7406,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2843 117),(R (R Z5029 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6030,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z7047,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2136,(R Z7556 u64 64),Z2136,Z2136⟩,(R Z3259 u123 123)⟩,⟨⟨(R u65 Z422 65),Z6442,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1415 u32 32),(R Z7157 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2401,Z7695,Z2401,Z2401⟩,Z3581⟩,⟨⟨(R u78 Z680 78),Z6743,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1694 65),(R (R Z7279 u46 46) u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R (R Z7844 u46 46) u110 110),Z2639,Z2639⟩,Z3832⟩,⟨⟨(R u4 Z980 4),Z6886,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z7429,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2921 57),(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,Z6162,Z225,Z225⟩,⟨Z1282,Z7074,Z1282,Z1282⟩,⟨Z2198,Z7595,Z2198,Z2198⟩,Z3357⟩,⟨⟨(R u78 Z485 78),(R Z6532 u64 64),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1469,Z7182,Z1469,Z1469⟩,⟨Z2459,Z7730,Z2459,Z2459⟩,Z3641⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z6780,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1755,(R Z7319 u64 64),Z1755,Z1755⟩,(R u53 Z2726 53),Z3880⟩,⟨⟨(R u68 Z1016 68),Z6932,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1974 u110 110),Z7461,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2955 57),Z5403⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z6293,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1325,Z7101,Z1325,Z1325⟩,⟨(R Z2240 u123 123),(R Z7642 u64 64),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3418⟩,⟨⟨(R u4 Z554 4),Z6634,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,Z7207,Z1497,Z1497⟩,⟨Z2499,(R (R Z7764 u46 46) u110 110),Z2499,Z2499⟩,Z3725⟩,⟨⟨Z864,Z6816,Z864,Z864⟩,⟨(R Z1815 u67 67),(R Z7376 u64 64),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2747 117),(R (R (R (R Z4981 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R (R u22 Z1098 22) u54 54),Z6971,(R (R u22 Z1098 22) u54 54),(R (R u22 Z1098 22) u54 54)⟩,⟨(R u103 Z2026 103),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z5618 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z5970,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1177,(R Z7026 u64 64),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R (R Z7527 u46 46) u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3230⟩,⟨⟨(R u68 Z378 68),Z6366,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1375,Z7131,Z1375,Z1375⟩,⟨Z2290,Z7675,Z2290,Z2290⟩,Z3503⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z6710 u64 64),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1597,(R Z7247 u64 64),Z1597,Z1597⟩,⟨Z2598,(R Z7822 u64 64),Z2598,Z2598⟩,Z3783⟩,⟨⟨Z956,Z6867,Z956,Z956⟩,⟨(R u68 Z1863 68),Z7411,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2847 117),(R (R Z5036 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6078,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),(R Z7052 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),(R Z7566 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3293⟩,⟨⟨(R u65 Z430 65),Z6470,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1422,Z7161,Z1422,Z1422⟩,⟨Z2413,Z7710,Z2413,Z2413⟩,Z3586⟩,⟨⟨(R u78 Z686 78),Z6749,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1712,(R Z7286 u64 64),Z1712,Z1712⟩,⟨(R Z2665 u123 123),(R (R (R Z7851 u46 46) u64 64) u110 110),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3839⟩,⟨⟨(R u4 Z987 4),Z6896,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7434,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2929 57),Z5322⟩⟩,⟨⟨⟨(R u78 Z256 78),Z6194,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1300,(R (R Z7078 u46 46) u110 110),Z1300,Z1300⟩,⟨Z2211,(R (R Z7619 u46 46) u110 110),Z2211,Z2211⟩,Z3375⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z6550,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1473,Z7191,Z1473,Z1473⟩,⟨(R (R Z2475 u46 46) u64 64),Z7739,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3647⟩,⟨⟨(R u78 Z799 78),Z6785,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1763 u66 66),Z7335,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u53 Z2732 53),Z3884⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),Z6938,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u103 Z2007 103),Z7468,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u57 Z3012 57),Z5447⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6302,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1336 u122 122),Z7108,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2246,(R (R Z7648 u46 46) u110 110),Z2246,Z2246⟩,Z3425⟩,⟨⟨(R u4 Z561 4),(R Z6650 u64 64),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u22 Z1505 22),(R Z7214 u64 64),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2503 u110 110),(R Z7786 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3732⟩,⟨⟨Z892,Z6823,Z892,Z892⟩,⟨(R u4 Z1827 4),(R Z7387 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2751 117),(R (R (R (R Z4985 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z1134,Z6976,Z1134,Z1134⟩,⟨Z2030,Z7501,Z2030,Z2030⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z5632 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5641 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1158,(R (R Z6988 u46 46) u110 110),Z1158,Z1158⟩,⟨(R u56 Z2050 56),Z7510,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u4 Z351 4),Z6322,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1341,Z7113,Z1341,Z1341⟩,⟨Z2269,Z7660,Z2269,Z2269⟩,Z3469⟩,⟨⟨(R u68 Z577 68),(R Z6670 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1536 78),Z7230,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7801,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3741⟩,⟨⟨(R Z914 u66 66),(R Z6828 u64 64),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u4 Z1836 4),Z7398,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R Z2805 u86 86) u120 120),(R (R Z4994 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5986,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1182,(R Z7035 u64 64),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z7544,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z392 1),Z6394,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u123 123),Z7146,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2321,(R (R Z7683 u46 46) u110 110),Z2321,Z2321⟩,Z3531⟩,⟨⟨(R u78 Z632 78),Z6729,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1604 u79 79) u96 96),Z7259,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2608 u122 122),Z7830,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3806⟩,⟨⟨(R Z967 u67 67),(R Z6873 u64 64),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z7419 u46 46) u110 110),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R (R u56 (R Z2881 u54 54) 56) u64 64),(R (R Z5056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6114,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),Z7066,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7576,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3331⟩,⟨⟨(R (R Z462 u2 2) u14 14),(R Z6492 u64 64),(R (R Z462 u2 2) u14 14),(R (R Z462 u2 2) u14 14)⟩,⟨(R u124 Z1435 124),(R (R Z7167 u46 46) u110 110),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u103 Z2435 103),Z7720,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3595⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z6760 u46 46) u110 110),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1738 u2 2),Z7301,(R Z1738 u2 2),(R Z1738 u2 2)⟩,(R u56 Z2679 56),Z3873⟩,⟨⟨(R u68 Z1004 68),Z6902,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1962,Z7442,Z1962,Z1962⟩,(R u121 Z2943 121),(R (R Z5345 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z6222,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1313,Z7084,Z1313,Z1313⟩,⟨Z2222,(R Z7632 u64 64),Z2222,Z2222⟩,Z3385⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z6594,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1479,Z7197,Z1479,Z1479⟩,⟨Z2486,Z7752,Z2486,Z2486⟩,Z3677⟩,⟨⟨(R u65 Z840 65),Z6790,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u3 3),(R Z7342 u64 64),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u117 Z2739 117),(R (R (R (R Z4939 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u117 Z1067 117),Z6947,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2013 103),Z7476,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z3096 124),(R (R Z5515 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5687,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1164,Z7010,Z1164,Z1164⟩,⟨(R u103 Z2061 103),Z7516,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R (R Z3184 u46 46) u54 54) u64 64)⟩,⟨⟨(R u68 Z365 68),Z6338,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1349,(R Z7117 u64 64),Z1349,Z1349⟩,⟨(R u124 Z2278 124),(R Z7666 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3475⟩,⟨⟨(R u68 Z586 68),Z6682,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1564,Z7236,Z1564,Z1564⟩,⟨Z2560,(R (R Z7813 u46 46) u110 110),Z2560,Z2560⟩,Z3761⟩,⟨⟨Z935,Z6837,Z935,Z935⟩,⟨(R u68 Z1851 68),Z7403,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2817 53),(R (R Z5021 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6010,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z7041,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2126 121),Z7552,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3247⟩,⟨⟨(R u65 Z415 65),Z6426,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,Z7153,Z1394,Z1394⟩,⟨(R Z2345 u110 110),Z7688,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3563⟩,⟨⟨Z645,Z6736,Z645,Z645⟩,⟨(R u1 Z1668 1),Z7270,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2623,(R (R Z7838 u46 46) u110 110),Z2623,Z2623⟩,Z3828⟩,⟨⟨(R u4 Z973 4),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7426,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2917 57),(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6146,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1277 121),Z7070,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z7586,Z2189,Z2189⟩,Z3352⟩,⟨⟨(R u78 Z472 78),Z6514,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1450,(R Z7171 u64 64),Z1450,Z1450⟩,⟨(R u103 Z2444 103),(R (R Z7727 u46 46) u110 110),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3633⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z6767,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1749,Z7312,Z1749,Z1749⟩,(R u124 Z2706 124),Z3877⟩,⟨⟨(R u68 Z1012 68),(R (R Z6913 u46 46) u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1971 u110 110),(R (R Z7449 u46 46) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2952 57),Z5376⟩⟩,⟨⟨⟨Z310,Z6274,Z310,Z310⟩,⟨Z1319,Z7093,Z1319,Z1319⟩,⟨(R Z2236 u123 123),(R (R Z7639 u46 46) u110 110),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3413⟩,⟨⟨Z546,(R (R Z6614 u46 46) u110 110),Z546,Z546⟩,⟨Z1487,Z7203,Z1487,Z1487⟩,⟨Z2490,(R Z7758 u64 64),Z2490,Z2490⟩,Z3713⟩,⟨⟨(R u65 Z851 65),Z6804,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1803 103),(R (R Z7358 u46 46) u110 110),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 Z2743 117),(R (R Z4972 u15 15) u79 79)⟩,⟨⟨(R u22 Z1088 22),Z6957,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u103 Z2023 103),Z7481,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z5592 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5802,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1169,Z7022,Z1169,Z1169⟩,⟨(R Z2082 u120 120),Z7522,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u68 Z372 68),Z6354,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1370,Z7126,Z1370,Z1370⟩,⟨(R u124 Z2284 124),(R Z7672 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3498⟩,⟨⟨(R u68 Z592 68),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1590,Z7242,Z1590,Z1590⟩,⟨(R Z2582 u54 54),(R (R Z7819 u46 46) u110 110),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3778⟩,⟨⟨(R Z942 u3 3),Z6857,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u68 Z1859 68),(R (R Z7407 u46 46) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 (R u103 Z2844 103) 117),(R (R Z5030 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,Z6042,Z175,Z175⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z7048,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2151,(R Z7560 u64 64),Z2151,Z2151⟩,(R Z3260 u123 123)⟩,⟨⟨(R u65 Z424 65),Z6450,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1418 u60 60),Z7158,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2402,Z7699,Z2402,Z2402⟩,Z3582⟩,⟨⟨(R u78 Z681 78),(R (R Z6744 u46 46) u110 110),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1700 65),Z7281,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u123 123),(R (R (R Z7845 u46 46) u64 64) u110 110),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3833⟩,⟨⟨(R u4 Z982 4),Z6887,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),(R (R Z7430 u46 46) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2922 57),(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,(R Z6166 u64 64),Z228,Z228⟩,⟨Z1288,Z7075,Z1288,Z1288⟩,⟨Z2200,Z7599,Z2200,Z2200⟩,Z3359⟩,⟨⟨(R Z490 u66 66),Z6534,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1470,Z7188,Z1470,Z1470⟩,⟨Z2461,(R Z7731 u64 64),Z2461,Z2461⟩,Z3642⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6781,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1760 u66 66),Z7320,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u53 Z2728 53),Z3881⟩,⟨⟨Z1018,Z6934,Z1018,Z1018⟩,⟨(R Z1975 u110 110),Z7462,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2956 57),(R (R Z5418 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,Z6294,Z334,Z334⟩,⟨Z1326,(R (R Z7103 u46 46) u110 110),Z1326,Z1326⟩,⟨(R Z2241 u123 123),Z7643,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3420⟩,⟨⟨(R u4 Z555 4),(R (R Z6638 u46 46) u110 110),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,Z7209,Z1498,Z1498⟩,⟨Z2500,(R (R (R Z7765 u46 46) u64 64) u110 110),Z2500,Z2500⟩,Z3726⟩,⟨⟨(R u22 Z875 22),Z6818,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1818,(R (R Z7379 u46 46) u110 110),Z1818,Z1818⟩,(R u117 Z2748 117),(R (R (R (R Z4982 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R (R u22 Z1100 22) u54 54),Z6972,(R (R u22 Z1100 22) u54 54),(R (R u22 Z1100 22) u54 54)⟩,⟨(R u103 Z2027 103),Z7493,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z5620 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z5974,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,(R (R Z7027 u46 46) u110 110),Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z7529,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3231⟩,⟨⟨(R u68 Z379 68),Z6374,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1378,(R (R Z7133 u46 46) u110 110),Z1378,Z1378⟩,⟨Z2295,Z7676,Z2295,Z2295⟩,Z3505⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z6716,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7249,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2599,Z7825,Z2599,Z2599⟩,Z3784⟩,⟨⟨Z958,(R Z6868 u64 64),Z958,Z958⟩,⟨(R u68 Z1864 68),Z7413,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 (R u103 Z2848 103) 117),(R (R Z5040 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z192 1),Z6082,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u57 Z1248 57),Z7053,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z7567,Z2164,Z2164⟩,(R u124 Z3296 124)⟩,⟨⟨(R u65 Z431 65),Z6474,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1423,(R Z7162 u64 64),Z1423,Z1423⟩,⟨Z2428,Z7712,Z2428,Z2428⟩,Z3589⟩,⟨⟨(R u78 Z689 78),Z6752,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1723,(R (R Z7288 u46 46) u110 110),Z1723,Z1723⟩,Z2666,Z3854⟩,⟨⟨(R u4 Z989 4),(R (R Z6897 u46 46) u110 110),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7436,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2939 121),(R (R Z5327 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z263 78),Z6206,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1301,Z7079,Z1301,Z1301⟩,⟨Z2216,Z7621,Z2216,Z2216⟩,Z3376⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z6553 u46 46) u110 110),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1474,Z7192,Z1474,Z1474⟩,⟨(R (R Z2477 u46 46) u64 64),Z7742,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6786,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1764 u66 66),Z7337,(R Z1764 u66 66),(R Z1764 u66 66)⟩,(R u53 Z2735 53),Z3885⟩,⟨⟨(R u53 Z1038 53),Z6940,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2008 103),(R (R Z7470 u46 46) u110 110),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u57 Z3013 57),Z5448⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6306,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1337 u122 122),Z7109,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2264,Z7650,Z2264,Z2264⟩,Z3427⟩,⟨⟨(R u4 Z563 4),Z6654,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,Z7215,Z1507,Z1507⟩,⟨(R Z2506 u110 110),(R (R Z7792 u46 46) u110 110),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3733⟩,⟨⟨Z899,Z6824,Z899,Z899⟩,⟨(R u4 Z1828 4),Z7390,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2752 117),(R (R (R (R Z4986 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z1135,Z6977,Z1135,Z1135⟩,⟨(R u56 Z2042 56),Z7502,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z5633 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5645 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1160,Z6990,Z1160,Z1160⟩,⟨(R Z2052 u39 39),(R Z7511 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z352 4),Z6326,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1346,(R (R Z7114 u46 46) u110 110),Z1346,Z1346⟩,⟨(R u124 Z2271 124),Z7661,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3470⟩,⟨⟨(R u68 Z580 68),(R Z6672 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1545 78),Z7232,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7804 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3756⟩,⟨⟨(R (R Z915 u66 66) u86 86),Z6831,(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,⟨(R u4 Z1837 4),Z7399,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u56 (R u53 Z2807 53) 56),(R (R Z4995 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5990,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u56 (R u22 Z1186 22) 56),Z7037,(R u56 (R u22 Z1186 22) 56),(R u56 (R u22 Z1186 22) 56)⟩,⟨(R u121 Z2121 121),Z7546,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3237⟩,⟨⟨(R u1 Z395 1),(R Z6398 u64 64),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1391 u123 123),Z7150,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2334,(R (R (R Z7684 u46 46) u64 64) u110 110),Z2334,Z2334⟩,Z3534⟩,⟨⟨(R u78 Z633 78),(R Z6730 u64 64),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1659,Z7265,Z1659,Z1659⟩,⟨(R Z2610 u122 122),(R Z7831 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3823⟩,⟨⟨(R Z968 u67 67),(R (R Z6874 u46 46) u110 110),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u117 Z1903 117),Z7421,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R u56 (R Z2883 u54 54) 56) u64 64),(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6122,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),(R Z7067 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u122 122),(R Z7577 u64 64),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3337⟩,⟨⟨(R Z464 u2 2),Z6494,(R Z464 u2 2),(R Z464 u2 2)⟩,⟨(R u124 Z1436 124),(R (R Z7168 u46 46) u110 110),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u103 Z2438 103),Z7721,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3596⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z6762,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1743,(R (R Z7303 u46 46) u110 110),Z1743,Z1743⟩,(R Z2690 u60 60),Z3874⟩,⟨⟨(R u68 Z1006 68),Z6905,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,(R Z7443 u64 64),Z1963,Z1963⟩,(R u121 Z2944 121),(R (R Z5346 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z303 u3 3) u15 15) u39 39),Z6226,(R (R (R Z303 u3 3) u15 15) u39 39),(R (R (R Z303 u3 3) u15 15) u39 39)⟩,⟨Z1315,Z7087,Z1315,Z1315⟩,⟨Z2224,Z7633,Z2224,Z2224⟩,Z3386⟩,⟨⟨(R Z543 u67 67),Z6602,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1481,(R (R Z7198 u46 46) u110 110),Z1481,Z1481⟩,⟨Z2487,Z7754,Z2487,Z2487⟩,Z3692⟩,⟨⟨(R u65 Z843 65),Z6791,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1790 u3 3) u39 39),Z7345,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,(R u117 Z2740 117),(R (R (R (R Z4953 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u117 Z1069 117),Z6948,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2016 103),Z7477,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z3097 124),(R (R Z5516 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5755,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1165,(R (R Z7012 u46 46) u110 110),Z1165,Z1165⟩,⟨(R u103 Z2065 103),(R (R Z7518 u46 46) u110 110),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3199⟩,⟨⟨(R u68 Z366 68),Z6342,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1351,Z7120,Z1351,Z1351⟩,⟨Z2279,Z7667,Z2279,Z2279⟩,Z3489⟩,⟨⟨(R u68 Z587 68),(R Z6686 u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1566,(R Z7237 u64 64),Z1566,Z1566⟩,⟨Z2576,(R (R (R Z7814 u46 46) u64 64) u110 110),Z2576,Z2576⟩,Z3762⟩,⟨⟨(R Z938 u3 3),Z6846,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u68 Z1853 68),Z7404,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2819 53),(R (R Z5023 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z6014 u46 46) u110 110),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z7042,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2128 121),(R (R Z7553 u46 46) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3257⟩,⟨⟨(R u65 Z418 65),(R (R Z6434 u46 46) u110 110),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1396,Z7155,Z1396,Z1396⟩,⟨(R Z2346 u110 110),Z7689,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3566⟩,⟨⟨(R Z651 u79 79),Z6737,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1689 65),(R Z7271 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R (R (R Z7839 u46 46) u64 64) u110 110),Z2634,Z2634⟩,Z3829⟩,⟨⟨(R u4 Z976 4),(R Z6883 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7427,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z2918 57),(R (R Z5240 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6150,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),Z7071,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z7591,Z2194,Z2194⟩,Z3353⟩,⟨⟨(R u78 Z473 78),(R (R Z6518 u46 46) u110 110),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1459,(R Z7172 u64 64),Z1459,Z1459⟩,⟨(R Z2450 u79 79),(R (R Z7728 u46 46) u110 110),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3637⟩,⟨⟨Z758,Z6777,Z758,Z758⟩,⟨Z1750,Z7314,Z1750,Z1750⟩,(R u124 Z2707 124),Z3878⟩,⟨⟨(R u68 Z1013 68),(R Z6916 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1972 u110 110),Z7451,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2953 57),Z5383⟩⟩,⟨⟨⟨(R u103 Z317 103),(R (R Z6278 u46 46) u110 110),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1320,(R Z7094 u64 64),Z1320,Z1320⟩,⟨(R Z2238 u123 123),Z7640,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3415⟩,⟨⟨(R u4 Z548 4),Z6622,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,Z7204,Z1495,Z1495⟩,⟨Z2497,(R (R Z7759 u46 46) u110 110),Z2497,Z2497⟩,Z3718⟩,⟨⟨(R u65 Z854 65),(R Z6805 u64 64),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z7360,Z1805,Z1805⟩,(R u117 Z2744 117),(R (R Z4973 u15 15) u79 79)⟩,⟨⟨(R u22 Z1090 22),(R Z6958 u64 64),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u103 Z2024 103),(R Z7482 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z5596 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5947,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1172,(R (R Z7023 u46 46) u110 110),Z1172,Z1172⟩,⟨Z2083,Z7523,Z2083,Z2083⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u68 Z373 68),Z6358,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1372,(R Z7127 u64 64),Z1372,Z1372⟩,⟨(R u124 Z2285 124),Z7673,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3500⟩,⟨⟨Z595,(R (R (R Z6700 u46 46) u64 64) u110 110),Z595,Z595⟩,⟨Z1592,(R (R Z7244 u46 46) u110 110),Z1592,Z1592⟩,⟨(R Z2583 u54 54),Z7820,(R Z2583 u54 54),(R Z2583 u54 54)⟩,Z3780⟩,⟨⟨Z944,(R (R Z6859 u46 46) u110 110),Z944,Z944⟩,⟨(R u68 Z1860 68),Z7409,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2845 117),(R (R Z5034 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6054,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R (R Z7049 u46 46) u110 110),Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R (R Z7562 u46 46) u110 110),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z427 65),Z6454,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z7159 u46 46) u110 110),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2404,Z7706,Z2404,Z2404⟩,Z3583⟩,⟨⟨(R u78 Z683 78),Z6746,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1703 65),(R Z7282 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u123 123),(R (R Z7849 u46 46) u110 110),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3835⟩,⟨⟨(R u4 Z984 4),Z6889,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z7432,Z1924,Z1924⟩,(R u57 Z2926 57),(R (R Z5314 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u22 Z244 22),Z6174,(R u22 Z244 22),(R u22 Z244 22)⟩,⟨Z1296,Z7076,Z1296,Z1296⟩,⟨Z2207,Z7606,Z2207,Z2207⟩,Z3372⟩,⟨⟨Z493,Z6542,Z493,Z493⟩,⟨Z1471,Z7189,Z1471,Z1471⟩,⟨Z2463,Z7733,Z2463,Z2463⟩,Z3644⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6782,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1761 u66 66),Z7321,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2729 53),Z3882⟩,⟨⟨Z1023,Z6935,Z1023,Z1023⟩,⟨(R Z1976 u110 110),(R (R Z7464 u46 46) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3010 57),(R (R Z5431 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6295,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,(R Z7106 u64 64),Z1328,Z1328⟩,⟨Z2242,Z7644,Z2242,Z2242⟩,Z3422⟩,⟨⟨(R u4 Z557 4),Z6642,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R (R Z7211 u46 46) u110 110),Z1499,Z1499⟩,⟨(R Z2501 u110 110),(R Z7768 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3729⟩,⟨⟨(R u22 Z882 22),Z6821,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u4 Z1822 4),(R Z7382 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2749 117),(R (R (R (R Z4983 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R (R u22 Z1101 22) u54 54),Z6973,(R (R u22 Z1101 22) u54 54),(R (R u22 Z1101 22) u54 54)⟩,⟨(R u103 Z2028 103),Z7495,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z5623 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z5978,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1179,(R (R Z7031 u46 46) u110 110),Z1179,Z1179⟩,⟨(R u121 Z2112 121),(R Z7530 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3232 u64 64)⟩,⟨⟨Z384,Z6378,Z384,Z384⟩,⟨Z1379,Z7135,Z1379,Z1379⟩,⟨(R Z2316 u46 46),(R Z7677 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3506⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z6719,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1601 u96 96),Z7251,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2602,(R Z7826 u64 64),Z2602,Z2602⟩,Z3789⟩,⟨⟨Z961,Z6869,Z961,Z961⟩,⟨Z1871,Z7415,Z1871,Z1871⟩,(R u56 Z2866 56),(R (R Z5041 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z6086 u46 46) u110 110),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1256,Z7056,Z1256,Z1256⟩,⟨Z2166,Z7568,Z2166,Z2166⟩,(R u124 Z3302 124)⟩,⟨⟨Z436,(R (R Z6478 u46 46) u110 110),Z436,Z436⟩,⟨(R u124 Z1424 124),(R (R Z7163 u46 46) u110 110),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u103 Z2429 103),Z7716,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3591⟩,⟨⟨(R u78 Z690 78),Z6753,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1729,(R (R (R Z7289 u46 46) u64 64) u110 110),Z1729,Z1729⟩,(R u56 Z2667 56),Z3861⟩,⟨⟨(R u4 Z990 4),Z6898,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7438,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2940 121),Z5331⟩⟩,⟨⟨⟨(R u78 Z269 78),Z6210,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1302,Z7080,Z1302,Z1302⟩,⟨Z2217,(R Z7622 u64 64),Z2217,Z2217⟩,Z3380⟩,⟨⟨Z529,(R (R Z6554 u46 46) u110 110),Z529,Z529⟩,⟨Z1475,Z7194,Z1475,Z1475⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7744 u46 46) u110 110),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3651⟩,⟨⟨Z811,Z6787,Z811,Z811⟩,⟨Z1765,Z7338,Z1765,Z1765⟩,(R (R u53 Z2736 53) u54 54),Z3886⟩,⟨⟨(R u117 Z1062 117),Z6941,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2009 103),Z7472,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u57 Z3014 57),Z5452⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6310,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1338 u122 122),Z7110,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2266 u60 60),(R Z7651 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3428⟩,⟨⟨(R u4 Z564 4),(R (R Z6658 u46 46) u110 110),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u22 Z1509 22),Z7221,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2507,(R (R (R Z7793 u46 46) u64 64) u110 110),Z2507,Z2507⟩,Z3735⟩,⟨⟨Z905,(R (R Z6825 u46 46) u110 110),Z905,Z905⟩,⟨(R u4 Z1831 4),(R (R Z7393 u46 46) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2784 117),(R (R (R (R Z4989 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z1146,(R (R Z6978 u46 46) u110 110),Z1146,Z1146⟩,⟨(R u56 Z2044 56),Z7504,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z5636 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25420 ok25420)
