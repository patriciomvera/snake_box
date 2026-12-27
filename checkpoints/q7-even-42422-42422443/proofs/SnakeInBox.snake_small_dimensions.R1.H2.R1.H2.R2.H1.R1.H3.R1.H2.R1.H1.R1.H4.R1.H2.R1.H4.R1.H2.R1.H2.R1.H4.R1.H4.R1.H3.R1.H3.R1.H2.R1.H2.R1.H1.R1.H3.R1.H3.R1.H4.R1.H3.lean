import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s33524 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 90117) (lf 90117)) (node (lf 12282290339) (lf 138546787385349) (lf 12282290339) (lf 12282290339)) (node (lf 7047028807) (lf 1135020364117229646) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110232232) (lf 1022431477373730878) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1646745) (lf 3309929) (lf 1646745) (lf 1646745)) (node (lf 12819161231) (lf 8043699245025388494892) (lf 12819161231) (lf 12819161231)) (node (lf 122609573945543) (lf 9298239996915272777818) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129454063665) (lf 8191327224318187470862) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 1080958477629521964) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 9371864822732938641460) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511405016791359471638) (lf 1022408384407977998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 8191201133424225517600) (lf 8523800679) (lf 8523800679))) (node (node (lf 103364428988556) (lf 112159246712908) (lf 103364428988556) (lf 103364428988556)) (node (lf 139100905971885) (lf 9371927874227233570870) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944728738332016672) (lf 1022408385884373028) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178765) (lf 8560289150480558047288) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1135032459349426276) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 9298194954321929224270) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 1044959921408114758) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686313) (lf 94564443144236) (lf 11879686313) (lf 11879686313)) (node (lf 62127843434573) (lf 138546787582048) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107210014928) (lf 1153024868632461332) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282159251) (lf 1026919680013271092) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 981883682867068980) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 1022405086275698708) (lf 1794139) (lf 1794139)) (node (lf 2072827) (lf 7969885242734605287460) (lf 2072827) (lf 2072827))) (node (node (lf 14966546575) (lf 1080977169327194190) (lf 14966546575) (lf 14966546575)) (node (lf 4228325425) (lf 9298239977124063477814) (lf 4228325425) (lf 4228325425)) (node (lf 130307766132933) (lf 1022421580158320678) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293461) (lf 1153049060572987452) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3424599) (lf 1613957) (lf 1613957)) (node (lf 1400995) (lf 1144040758250029158) (lf 1400995) (lf 1400995)) (node (lf 8043708269824413548682) (lf 8053850198) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 6493947545257412608012) (lf 7315693613) (lf 7315693613))) (node (node (lf 1216014781350232070) (lf 3416479) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12148170899) (lf 94566053838892) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 1135033558257041510) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056437) (lf 1153018271696814102) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 100064618528822) (lf 14563877015) (lf 14563877015)) (node (lf 101717107974313) (lf 9372026952319524274228) (lf 101717107974313) (lf 101717107974313)) (node (lf 1024097) (lf 1022413882503069718) (lf 1024097) (lf 1024097)) (node (lf 1720444884026638398) (lf 8191183127821809025072) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1319065) (lf 126452897726550) (lf 1319065) (lf 1319065)) (node (lf 13624729795) (lf 981896875395989580) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 1022439173015715888) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178789) (lf 8560262135479863541828) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335897) (lf 3490145) (lf 335897) (lf 335897)) (node (lf 103915460010125) (lf 810742497369554988) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1026940568519573594) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 1153009475066789902) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 810742499986800684) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 819754094670823476) (lf 103916265447589) (lf 103916265447589)) (node (lf 679957) (lf 1022418279878557708) (lf 679957) (lf 679957)) (node (lf 991349) (lf 1153009475872096282) (lf 991349) (lf 991349))) (node (node (lf 14698111123) (lf 927853682350473292) (lf 14698111123) (lf 14698111123)) (node (lf 1414164371881738266) (lf 9298086854736732602422) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 12913288357932669026382) (lf 1022425977399590938) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3162371) (lf 7231970454783723536440) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 1035947770123173978) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 9298185946023162839116) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500754985) (lf 1022421581634715708) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309873) (lf 8560289168072744091736) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 139646903238752) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 8855419053356566134862) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 140752723623998) (lf 893003) (lf 893003))) (node (node (lf 1006739467) (lf 3441003) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731369638) (lf 918828890037256236) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609439695047) (lf 9372081016405773746266) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577312605488242360368) (lf 1153049057485979662) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220629) (lf 1135001673158066220) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 8855364995867386429492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 1022420479036063758) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798647) (lf 1153025968949411872) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819112091) (lf 1144026464464650316) (lf 12819112091) (lf 12819112091)) (node (lf 1564735) (lf 100063611977782) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 1022420480512458788) (lf 811075) (lf 811075)) (node (lf 3293453) (lf 7674728343549600366652) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 1144039658134208519) (lf 12416524453) (lf 12416524453)) (node (lf 5302214723) (lf 1135020364117508174) (lf 5302214723) (lf 5302214723)) (node (lf 1958059) (lf 1022439175163199568) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833321) (lf 1135001672419557420) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 1035953266674679908) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464106941382832) (lf 7969885233938512265236) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214797335) (lf 1080962875676033076) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925158) (lf 1035926877187604532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 846758100450377748) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1711436585663037500) (lf 1153018272770555942) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14966841495) (lf 1135020364117164039) (lf 14966841495) (lf 14966841495)) (node (lf 4094107681) (lf 9372080996614564446262) (lf 4094107681) (lf 4094107681)) (node (lf 128108474179749) (lf 1022435873809694758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277079) (lf 1153030369009254462) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3277145) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 1144046255808168048) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996941) (lf 1080989262411497558) (lf 5167996941) (lf 5167996941)) (node (lf 16175177957) (lf 7969822179145682452492) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973581) (lf 3539325) (lf 1140973581) (lf 1140973581)) (node (lf 29140480991253) (lf 9298185928430976794668) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080978823225868432) (lf 1144046255204139120) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023651) (lf 8191201127926667378710) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 1026920779524898870) (lf 12416458905) (lf 12416458905)) (node (lf 101717040857240) (lf 918834385313693750) (lf 101717040857240) (lf 101717040857240)) (node (lf 1826911) (lf 1022424877619511318) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 7969849220534656024624) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11208532131) (lf 8926462038) (lf 11208532131) (lf 11208532131)) (node (lf 6778626117) (lf 981896877006602316) (lf 6778626117) (lf 6778626117)) (node (lf 135805189808295) (lf 140754334122032) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309861) (lf 1153035867104346182) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3424613) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 9297969755648862617644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 1135026961187078234) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 7674638246268285353998) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 918828891043889196) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025301) (lf 819754096281436212) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973254165) (lf 1022424876948422668) (lf 5973254165) (lf 5973254165)) (node (lf 8389566517) (lf 1153025968546758682) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684894363) (lf 981896878013235276) (lf 12684894363) (lf 12684894363)) (node (lf 1548349) (lf 1026920777310191670) (lf 1548349) (lf 1548349)) (node (lf 17114587343) (lf 1022413883174158368) (lf 17114587343) (lf 17114587343)) (node (lf 3293443) (lf 1153024871048380472) (lf 3293443) (lf 3293443))) (node (node (lf 125906229502117) (lf 1135026961187028997) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 9298194953222417596492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 1022425979681292348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473717)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1035953267547095140) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1026933971449806926) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 1022435875822960708) (lf 909355) (lf 909355))) (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176328683662) (lf 8043708252224643252268) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8191291231262545068174) (lf 1135032458745249888) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191877809) (lf 7231862348601457147924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147957909) (lf 819754097288069172) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957911) (lf 1080962874132316212) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901657) (lf 1022431474152505358) (lf 8120901657) (lf 8120901657)) (node (lf 16577781943) (lf 1153040262600785952) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966595735) (lf 981897977390645326) (lf 14966595735) (lf 14966595735)) (node (lf 8523341879) (lf 8855464076158700388406) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 1022431475628900388) (lf 1859779) (lf 1859779)) (node (lf 3244303) (lf 1153029269363392572) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 15637881001) (lf 126451891093509) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 1026940568519524438) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 1022439175700070488) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758472331) (lf 3449251) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 8486484153190006341676) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298454544) (lf 9298240002412830916708) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958515) (lf 8560262109091584475156) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 1135006071070359604) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 1144013269855109172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1022435872601735188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 1153025969352065062) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999903581619568790) (lf 119855693643862) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1441185969646010400) (lf 9371873843126332932172) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8707908163813707907236) (lf 1022418282294476848) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195163) (lf 8560262132181328658494) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 3440987) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 139647037456504) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436448781) (lf 1135033558256894038) (lf 5436448781) (lf 5436448781)) (node (lf 16980484325) (lf 7969885229540465754124) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731789) (lf 3441023) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 9371981911925203976236) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 1022395190134030348) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 1153029266813255702) (lf 2056403) (lf 2056403))) (node (node (lf 6107127827) (lf 100064484589622) (lf 6107127827) (lf 6107127827)) (node (lf 4228358195) (lf 8486421108292781178934) (lf 4228358195) (lf 4228358195)) (node (lf 53332690001999) (lf 1022439171270885398) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445881521099197104318) (lf 1153030368069730352) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8338730055520019054755) (lf 139646903238742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 1035940071327137868) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076843046387410583718) (lf 1022424879901212728) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309863) (lf 8560289158177139441734) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3359079) (lf 1187973) (lf 1187973)) (node (lf 12819243179) (lf 8043600165833586163756) (lf 12819243179) (lf 12819243179)) (node (lf 44535523106831) (lf 1026940569861783642) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974511) (lf 1153022669206519822) (lf 1974511) (lf 1974511))) (node (node (lf 1543675923) (lf 981879282806915079) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 918833285802065972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 1022439170599796748) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549861) (lf 1153011675298037792) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805747853) (lf 1026932874287022156) (lf 10805747853) (lf 10805747853)) (node (lf 4094074925) (lf 1135007169977696310) (lf 4094074925) (lf 4094074925)) (node (lf 6510338081) (lf 1022421579755667488) (lf 6510338081) (lf 6510338081)) (node (lf 3547567) (lf 1153025970560024632) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 1144034161046044762) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 9372026965513663807564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 1022435875286089788) (lf 132506789404873) (lf 132506789404873)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 1080989263955099748) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 8855464089352839921742) (lf 14564270277) (lf 14564270277)) (node (lf 13355938164704931299370) (lf 1022431477910601798) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 7583703085) (lf 8855364991469339918380) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 1135033558256894048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419314385) (lf 7969822183543728963604) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10256777027746147745798) (lf 98964972683316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669479) (lf 981883681256456244) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777816) (lf 140752723230734) (lf 1777816) (lf 1777816)) (node (lf 13872496543863466033208) (lf 7231952429390097743908) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403111055) (lf 1026933973664432206) (lf 10403111055) (lf 10403111055)) (node (lf 2089151) (lf 8855473083357955145782) (lf 2089151) (lf 2089151)) (node (lf 57731139018789) (lf 1022413883576811558) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 1153035866433257532) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (node (lf 352267) (lf 1135033558861054054) (lf 352267) (lf 352267)) (node (lf 14698537163) (lf 1144034160575987798) (lf 14698537163) (lf 14698537163)) (node (lf 7584194637) (lf 140754334449752) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 417827) (lf 9371927868729675431980) (lf 417827) (lf 417827)) (node (lf 132505178595529) (lf 9372081021903331885156) (lf 132505178595529) (lf 132505178595529)) (node (lf 811059) (lf 1153009475603660822) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 918834388467810358) (lf 5973155865) (lf 5973155865)) (node (lf 8120639543) (lf 8855473082258443518004) (lf 8120639543) (lf 8120639543)) (node (lf 745549) (lf 1022401787874983958) (lf 745549) (lf 745549)) (node (lf 2089087) (lf 8191327237512327004198) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 9060483158) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1080976068271849548) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1022424879364341808) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211553) (lf 8560181070686570725444) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204805) (lf 3277151) (lf 204805) (lf 204805)) (node (lf 103915728511141) (lf 6715425585324827770924) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 1144046255204073558) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 1153003977508569102) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436088337) (lf 100064618266629) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 1144008871808794668) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 729171) (lf 1022405085738827788) (lf 729171) (lf 729171)) (node (lf 9224480056518695862450) (lf 8191327228716233981974) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269899) (lf 1144014369366392837) (lf 1269899) (lf 1269899)) (node (lf 4228276251) (lf 9371864823832450269238) (lf 4228276251) (lf 4228276251)) (node (lf 69825364451415) (lf 1022413882771505178) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249059068) (lf 1153040263674527792) (lf 17249059068) (lf 17249059068))) (node (node (lf 55528894308389) (lf 119853210615815) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 1144026463994642508) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755045) (lf 1044959920468590648) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440941) (lf 1153040265822011472) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253521) (lf 3178857) (lf 1253521) (lf 1253521)) (node (lf 12819243151) (lf 819749698234925100) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465414) (lf 1035947769116541018) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 7969885230639977381902) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 1035922479140667397) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 8486421107193269551156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1022399588314824718) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 7969822190140798730272) (lf 8523817079) (lf 8523817079))) (node (node (lf 846764701211852940) (lf 1080976069681348684) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8389107765) (lf 8486484158687564480566) (lf 8389107765) (lf 8389107765)) (node (lf 6510288977) (lf 1022435873407041568) (lf 6510288977) (lf 6510288977)) (node (lf 3227913) (lf 7969930289725995352120) (lf 3227913) (lf 3227913))) (node (node (lf 10847144904496058220550) (lf 131950455947360) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 981897974504931406) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 140750105632828) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 138546787385351) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1144027563506188366) (lf 5436416069) (lf 5436416069)) (node (lf 1080992018976014504) (lf 972881979761164350) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1646761) (lf 3342697) (lf 1646761) (lf 1646761)) (node (lf 16040386703) (lf 918828888426643500) (lf 16040386703) (lf 16040386703)) (node (lf 131405666967751) (lf 9372026973210245202010) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992464) (lf 1153040261392826382) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 94566926450732) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 927840485056823348) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 1022413881966198798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 1153024869437767712) (lf 8523800663) (lf 8523800663))) (node (node (lf 103364831641740) (lf 1135019265209892940) (lf 103364831641740) (lf 103364831641740)) (node (lf 16980091061) (lf 1026920777310273590) (lf 16980091061) (lf 16980091061)) (node (lf 1859683) (lf 1022413883442593828) (lf 1859683) (lf 1859683)) (node (lf 3195149) (lf 7674701321951836094524) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 1135032459483644004) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 9371981930616901648462) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 140752723689542) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 1026915279752052780) (lf 16174686381) (lf 16174686381)) (node (lf 44535523155985) (lf 139646433427552) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818464107210014896) (lf 7674701299961603538964) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 819738705199775878) (lf 1035926877187244037) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505322647) (lf 9298140896832749518900) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087579) (lf 1022407285298987028) (lf 6376087579) (lf 6376087579)) (node (lf 2089211) (lf 1153030367264423972) (lf 2089211) (lf 2089211))) (node (node (lf 14966841499) (lf 113258624122958) (lf 14966841499) (lf 14966841499)) (node (lf 4228325409) (lf 9372026953419035902006) (lf 4228325409) (lf 4228325409)) (node (lf 130307766132901) (lf 1022424878693253158) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 7674728344649111994430) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (node (lf 1400971) (lf 1135039056419192944) (lf 1400971) (lf 1400971)) (node (lf 1679437) (lf 138546787385430) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 1153009474932572172) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171595) (lf 3441021) (lf 1171595) (lf 1171595)) (node (lf 12282388643) (lf 1135001672419639340) (lf 12282388643) (lf 12282388643)) (node (lf 8855378520966094717072) (lf 1144040757646000230) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007267) (lf 7674674279463350894614) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 981884783251111990) (lf 10805780629) (lf 10805780629)) (node (lf 101717107974297) (lf 1135006070466347060) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389402701) (lf 1022418280549646358) (lf 8389402701) (lf 8389402701)) (node (lf 14093884494345342271550) (lf 1153022671488221232) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1319057) (lf 131950321729622) (lf 1319057) (lf 1319057)) (node (lf 14161600707) (lf 8412697194487219961932) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 1044959919931719728) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195173) (lf 1153040265016705092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598041) (lf 3514795) (lf 598041) (lf 598041)) (node (lf 6936768500368374268044) (lf 8412526040109193527340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697804) (lf 1035947767908532314) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584211023) (lf 1153011674090078222) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 819749699107340332) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447573) (lf 8412535051706494795828) (lf 103916265447573) (lf 103916265447573)) (node (lf 5570600981) (lf 846753702403866636) (lf 5570600981) (lf 5570600981)) (node (lf 8121131061) (lf 1153018271965249562) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698111115) (lf 927853682484691020) (lf 14698111115) (lf 14698111115)) (node (lf 1414164371881672730) (lf 9371873831031705026614) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 140202699612367) (lf 1022435873004388378) (lf 140202699612367) (lf 140202699612367)) (node (lf 3187075) (lf 7674692312553558081592) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499043) (lf 1080983766396960858) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151012419) (lf 9371972922318135263308) (lf 56630151012419) (lf 56630151012419)) (node (lf 66528037642341) (lf 882808887701962812) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375413) (lf 1153043564893814872) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 139646433230855) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 981897976518230094) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 140754334236734) (lf 892971) (lf 892971))) (node (node (lf 1812045835) (lf 3457387) (lf 1812045835) (lf 1812045835)) (node (lf 1071953479747289230) (lf 9298077842039919706156) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 113813078204559) (lf 1035953265466703968) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312604388730732592) (lf 1153003977911222292) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3556974613) (lf 1144008872278605868) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407855638) (lf 9298086853637220974644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 1022421578547707918) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 1153029267484344352) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966595739) (lf 1144026464598868044) (lf 14966595739) (lf 14966595739)) (node (lf 516151) (lf 1135007169977778230) (lf 516151) (lf 516151)) (node (lf 811043) (lf 1022421580024102948) (lf 811043) (lf 811043)) (node (lf 3326221) (lf 7969876248729490063420) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 1144039658738401380) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 1144027563506466894) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 1044959922079203408) (lf 1859787) (lf 1859787))) (node (node (lf 9887797121270128132100) (lf 3375481) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132503030833297) (lf 1144008871808516140) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395921) (lf 9298194966416557129828) (lf 53331750395921) (lf 53331750395921)) (node (lf 9445818463007429755056) (lf 8560181044298291658772) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3825410071) (lf 98964972961844) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925142) (lf 1080962874132398132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 1022424877485293588) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224719037) (lf 7674674288259443916838) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14966841487) (lf 1135020364855738446) (lf 14966841487) (lf 14966841487)) (node (lf 4094042145) (lf 8043708269816829296716) (lf 4094042145) (lf 4094042145)) (node (lf 134705543946405) (lf 1044959919260631078) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293463) (lf 7969930293024530235454) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3342681) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 138547391594616) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448837) (lf 125352379449430) (lf 5436448837) (lf 5436448837)) (node (lf 16980517101) (lf 1153024868095590412) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214731791) (lf 3359103) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 9371972904725949218860) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 9372081028500401651824) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 1153024868766679062) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 1035927978779656246) (lf 14563942553) (lf 14563942553)) (node (lf 833265998702641304) (lf 8043699250522946633782) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332690034775) (lf 1022425977131155478) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445881521099734106334) (lf 1153025970023153712) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11476967587) (lf 9060679766) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 9298140910026889052236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 846777891659677752) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 8191327255104513048646) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3457381) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 9371756731943835041836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784587) (lf 1144034160576036954) (lf 52232238784587) (lf 52232238784587)) (node (lf 16175194343) (lf 1153018271159943182) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027071633) (lf 927836090298646572) (lf 14027071633) (lf 14027071633)) (node (lf 103915996881045) (lf 9297978767246163886132) (lf 103915996881045) (lf 103915996881045)) (node (lf 565269) (lf 1022425976460066828) (lf 565269) (lf 565269)) (node (lf 958565) (lf 8191327230915257237530) (lf 958565) (lf 958565))) (node (node (lf 10403094669) (lf 112159112298572) (lf 10403094669) (lf 10403094669)) (node (lf 499765) (lf 1035927976699150390) (lf 499765) (lf 499765)) (node (lf 139652943790286) (lf 1022418281220735008) (lf 139652943790286) (lf 139652943790286)) (node (lf 3326211) (lf 7305766438277950718008) (lf 3326211) (lf 3326211))) (node (node (lf 6641602578041397330052) (lf 1135026961791287386) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 9371981929517390020684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 936852083230507068) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522869)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 1035953265466703879) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 113257751511118) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 1022439174357893188) (lf 811083) (lf 811083))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 927836087681400876) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 1144039658134208608) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856721) (lf 7969786154746709934100) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 810731505810817156) (lf 918833288956182580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 98964100268084) (lf 105015777091751) (lf 105015777091751)) (node (lf 103972048137830297584074776) (lf 1022435872199081998) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 1153043561135718432) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819112079) (lf 981897977524863054) (lf 12819112079) (lf 12819112079)) (node (lf 1564855) (lf 1026920778652483638) (lf 1564855) (lf 1564855)) (node (lf 1859747) (lf 1022435873675477028) (lf 1859747) (lf 1859747)) (node (lf 3260687) (lf 8191246184813662093372) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3244369) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 126452763656294) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1080983764853276758) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 1044959922616074328) (lf 1941613) (lf 1941613))) (node (node (lf 11611021453) (lf 3473785) (lf 11611021453) (lf 11611021453)) (node (lf 434227) (lf 8855419034664868462636) (lf 434227) (lf 434227)) (node (lf 101553901350691461164236816) (lf 9372026978707803340900) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974947) (lf 1153040261795479572) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 1135006071204577332) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 8486529193584326639668) (lf 1515577) (lf 1515577)) (node (lf 794715) (lf 1022439171136667668) (lf 794715) (lf 794715)) (node (lf 1153060609606975676) (lf 1153030367398641702) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 999903581619568782) (lf 119855827861590) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1441185969645944864) (lf 981896874993303628) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003056068993060733092) (lf 846773493613166640) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244315) (lf 1153040264614051902) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 1144052852273938437) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167947789) (lf 1144040757645852758) (lf 5167947789) (lf 5167947789)) (node (lf 15906676941) (lf 1153030365653811212) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 93089501971846011145191444) (lf 9298239971626505338924) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14698569923) (lf 1022398488668962828) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 7969885235038023893014) (lf 1859795) (lf 1859795))) (node (node (lf 6107127819) (lf 100064618807350) (lf 6107127819) (lf 6107127819)) (node (lf 4228358171) (lf 8855355989767643299894) (lf 4228358171) (lf 4228358171)) (node (lf 69825498701911) (lf 1044959918186889238) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 7969930285327948841008) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 139647037456470) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 1080976068271931468) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 1022431476971077688) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326247) (lf 1153043563685855302) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253509) (lf 3408231) (lf 1253509) (lf 1253509)) (node (lf 12819243175) (lf 819749696624312364) (lf 12819243175) (lf 12819243175)) (node (lf 61029271347279) (lf 9298185953719744233562) (lf 61029271347279) (lf 61029271347279)) (node (lf 17114718439) (lf 1153024868229808142) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 981879285827190828) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 8043699249423435006004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 1044959917515800588) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 7674638256163890004000) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684894357) (lf 1035940071326973957) (lf 12684894357) (lf 12684894357)) (node (lf 8389107765) (lf 1144014369366655030) (lf 8389107765) (lf 8389107765)) (node (lf 53332690018385) (lf 1022424878290599968) (lf 53332690018385) (lf 53332690018385)) (node (lf 3383707) (lf 7969876246530466807864) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113757855876) (lf 1144034161180262490) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035937878814244998) (lf 1135019264605880396) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404841) (lf 999902478013808700) (lf 132506789404841) (lf 132506789404841)) (lf 3178809)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 125353252028516) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1026933972792016974) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 972886377807675462) (lf 1958125) (lf 1958125))) (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672337) (lf 9298086849239174463532) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 1144040757645852768) (lf 1712209) (lf 1712209)) (node (lf 141303419314353) (lf 1153022669609173012) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84023517546404981246148614) (lf 981883683873701940) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 8412697181293080428596) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564262040) (lf 140754333843470) (lf 14564262040) (lf 14564262040)) (node (lf 113643491687329514818043960) (lf 1153022670682914852) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12819062935) (lf 1035941172919189582) (lf 12819062935) (lf 12819062935)) (node (lf 4228358201) (lf 1035927977907241014) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076773038304280644) (lf 1022418281623388198) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195157) (lf 8191327249606954909756) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155205) (lf 3424597) (lf 1155205) (lf 1155205)) (node (lf 1417387) (lf 1135033558995271782) (lf 1417387) (lf 1417387)) (node (lf 13893197963) (lf 125351037239382) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 140753059471464) (lf 7584194605) (lf 7584194605))) (node (node (lf 1215980696489771014) (lf 3219847) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 417811) (lf 1026915279752134700) (lf 417811) (lf 417811)) (node (lf 132505178579145) (lf 1080990362460094566) (lf 132505178579145) (lf 132505178579145)) (node (lf 679987) (lf 7674593214670058078230) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 927841587722567734) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 9371981916323250487348) (lf 3825639449) (lf 3825639449)) (node (lf 1024091) (lf 1022405086409916438) (lf 1024091) (lf 1024091)) (node (lf 1720444884563640414) (lf 1153040263003439142) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6509830169) (lf 125353251864662) (lf 6509830169) (lf 6509830169)) (node (lf 13356277955) (lf 112158239801420) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1022425978875985968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 1153030369411907652) (lf 3244321) (lf 3244321)))) (node (node (node (lf 204817) (lf 3318163) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 7527082324569524437036) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 138546787582038) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 1153006176531857422) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 125353386082309) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 9372080991117006307372) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973368901) (lf 1022407284762116108) (lf 5973368901) (lf 5973368901)) (node (lf 2007157) (lf 8560262110191096102934) (lf 2007157) (lf 2007157))) (node (node (lf 1794203) (lf 1144014369836744758) (lf 1794203) (lf 1794203)) (node (lf 4228210715) (lf 927841584568451126) (lf 4228210715) (lf 4228210715)) (node (lf 69825364451407) (lf 846761398985261082) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304291885296) (lf 1153043562209460272) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 55528894341157) (lf 119855827910746) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 8486529206778466173004) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642343) (lf 140749837197368) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457325) (lf 8560289163674697580624) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384593) (lf 3211625) (lf 1384593) (lf 1384593)) (node (lf 16040583345) (lf 9297978762848117375020) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465358) (lf 9298194960918998990938) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2089199) (lf 1153030365788028942) (lf 2089199) (lf 2089199))) (node (node (lf 12013707411) (lf 1035922481221517356) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8855355988668131672116) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1022401787338113038) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 1153022670414479392) (lf 8121147495) (lf 8121147495))) (node (node (lf 87971266199692) (lf 1080976069815566412) (lf 87971266199692) (lf 87971266199692)) (node (lf 8389107757) (lf 8855419040162426601526) (lf 8389107757) (lf 8389107757)) (node (lf 6510288929) (lf 1022439171941974048) (lf 6510288929) (lf 6510288929)) (node (lf 3260681) (lf 1153035866164822072) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120682653817520134) (lf 8926462048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 113256140816462) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461608) (lf 140752723607612) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391803))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 15503646887) (lf 138547525812320) (lf 15503646887) (lf 15503646887)) (node (lf 5973286981) (lf 981897974907617358) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 1022435875420307518) (lf 909421) (lf 909421))) (node (node (lf 7379454317793767374980) (lf 3359083) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040583311) (lf 8412634126500250615852) (lf 16040583311) (lf 16040583311)) (node (lf 114912858267791) (lf 1135026961187274842) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 8560289127390813863950) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 94567060668460) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 8043708256622689763380) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288983) (lf 1022418280012775438) (lf 6510288983) (lf 6510288983)) (node (lf 8523800631) (lf 7674701306558673305632) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797015) (lf 1135019264605519879) (lf 10805797015) (lf 10805797015)) (node (lf 16980091053) (lf 1035927976699232310) (lf 16980091053) (lf 16980091053)) (node (lf 827491) (lf 1022418281489170468) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 7969849227131725791292) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 1144039658134208517) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1080977168320561230) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 140754334302278) (lf 1958115) (lf 1958115))) (node (node (lf 9887652990688889487364) (lf 3506547) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686377) (lf 1080958476085805100) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192783) (lf 1144052852273938528) (lf 62128917192783) (lf 62128917192783)) (node (lf 8892402629997261095088) (lf 1153025968144105492) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253401) (lf 1035926879402246196) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 9371927873127721943092) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287405265141786) (lf 1022408384810631188) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2056411) (lf 1153035864822644772) (lf 2056411) (lf 2056411))) (node (node (lf 12819030159) (lf 113258758340686) (lf 12819030159) (lf 12819030159)) (node (lf 4228259873) (lf 1135007169977974838) (lf 4228259873) (lf 4228259873)) (node (lf 134705812644037) (lf 1022425978204897318) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211543) (lf 1153029269497610302) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3178841) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 1135039056553410672) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 139646433230934) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389500973) (lf 1153011673955860492) (lf 8389500973) (lf 8389500973))) (node (node (lf 1695887) (lf 3473789) (lf 1695887) (lf 1695887)) (node (lf 12282388627) (lf 1144008871808598060) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360118928) (lf 9372081023002843512934) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007251) (lf 7969822184643240591382) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 981884783385329718) (lf 12416393365) (lf 12416393365)) (node (lf 833265998702641304) (lf 1144013269855305780) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1024077) (lf 846759199962005526) (lf 1024077) (lf 1024077)) (node (lf 141304358953183) (lf 7969840213335401267248) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1335331) (lf 131950455947350) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 8486484170782192386124) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 140749300326448) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 8191291226307494019142) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598057) (lf 3375461) (lf 598057) (lf 598057)) (node (lf 8707709976289488486564) (lf 8855247897879028072492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062962225558880396) (lf 1080983764853325914) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 8191102044336818536462) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 819749699241558060) (lf 11879456909) (lf 11879456909)) (node (lf 134702859493557) (lf 8486322028001467220020) (lf 134702859493557) (lf 134702859493557)) (node (lf 729157) (lf 1022420478901846028) (lf 729157) (lf 729157)) (node (lf 8389566565) (lf 7010609509406131847194) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797013) (lf 112159112216652) (lf 10805797013) (lf 10805797013)) (node (lf 1414163271698956314) (lf 981884780365398070) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 14967070927) (lf 1022407286104293408) (lf 14967070927) (lf 14967070927)) (node (lf 3195139) (lf 7969840217733447778360) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436579) (lf 119855693889626) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 8855473095452583051340) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 1022424880169648188) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391797) (lf 1153049062452035672) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 139647037456480) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 9298140911126400680014) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 1022425980218163268) (lf 909411) (lf 909411))) (node (node (lf 5033271307) (lf 3506539) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176731369614) (lf 9371864818334892130348) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122609439662223) (lf 1080989262411497568) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192074449) (lf 1153009475469443092) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182836929063844724740) (lf 1144008872412823596) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407757334) (lf 981883680853770292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 1022424877082640398) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 1153030366995988512) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805764239) (lf 113258623844430) (lf 10805764239) (lf 10805764239)) (node (lf 1040447) (lf 1144014369366736950) (lf 1040447) (lf 1040447)) (node (lf 1876195) (lf 1022424878559035428) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 8191237177614407335996) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3490127) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 1080990361923141637) (lf 12416589993) (lf 12416589993)) (node (lf 5302214667) (lf 9372081009808703979598) (lf 5302214667) (lf 5302214667)) (node (lf 1859755) (lf 140752723771472) (lf 1859755) (lf 1859755))) (node (node (lf 9887797121270329483268) (lf 3408249) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080961228892078224) (lf 981879283209945132) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553310987325458780586000) (lf 9371981942711529554020) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 1153030366190682132) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 98964099989511) (lf 5972893719) (lf 5972893719)) (node (lf 9076626847213796245654) (lf 98964100350004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331803290) (lf 1022425976996937748) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224653501) (lf 1153024869840420902) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771900466610318) (lf 1144027563976278094) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 3825606689) (lf 927853679867445324) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229124) (lf 140752723427366) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 1153035866567475262) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1171591) (lf 3359067) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 138547525812344) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928820162629) (lf 1135032458745249878) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177933) (lf 1153025967607234572) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 8855473077860397006892) (lf 33538930286613) (lf 33538930286613)) (node (lf 712787) (lf 1144052852273938552) (lf 712787) (lf 712787)) (node (lf 2023603) (lf 7674701301061115166742) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 1035927978913873974) (lf 14564139161) (lf 14564139161)) (node (lf 101717040758936) (lf 918834385984782390) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332690034767) (lf 1022431474689376278) (lf 53332690034767) (lf 53332690034767)) (node (lf 9445881521099734106302) (lf 8191237171017337569328) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013838499) (lf 138547391594582) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 9371927886321861476428) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394278) (lf 1022420481854636088) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211559) (lf 8560262136579375169606) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3506533) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488437388) (lf 7527091331768779194412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139599) (lf 8486529214475047567450) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114734831) (lf 7010591488410552565774) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027202705) (lf 94566926172204) (lf 14027202705) (lf 14027202705)) (node (lf 134702322458773) (lf 9371765743541136310324) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308436063285182484) (lf 1022431474018287628) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7852564533) (lf 8560262112390119358490) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684845205) (lf 112159246516300) (lf 12684845205) (lf 12684845205)) (node (lf 499757) (lf 1080963973643943990) (lf 499757) (lf 499757)) (node (lf 6510338137) (lf 846764697520144416) (lf 6510338137) (lf 6510338137)) (node (lf 3416479) (lf 7674701319752812838968) (lf 3416479) (lf 3416479))) (node (node (lf 8412490009117514285188) (lf 1135026961187028999) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486173379) (lf 1080976068808933452) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404901) (lf 1022431477239513148) (lf 132506789404901) (lf 132506789404901)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 1035953267681312868) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1135020364117311566) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 1044959921273897028) (lf 811051) (lf 811051))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 3288703017) (lf 8412643133699505373228) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 1080990361923141728) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347153) (lf 1153018271562596372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237015) (lf 927840488210939956) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1135006070466068532) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777864) (lf 1022439170734014478) (lf 1777864) (lf 1777864)) (node (lf 13872496543863466164312) (lf 1153012775078117412) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966595727) (lf 113258623926350) (lf 14966595727) (lf 14966595727)) (node (lf 17114325175) (lf 9298185933928534933558) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1044959919126413348) (lf 1876069) (lf 1876069)) (node (lf 3293455) (lf 1153030368875036732) (lf 3293455) (lf 3293455)))) (node (node (node (lf 172037) (lf 3260753) (lf 172037) (lf 172037)) (node (lf 368683) (lf 126452897874022) (lf 368683) (lf 368683)) (node (lf 13758980235) (lf 119854821228630) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 140751984681048) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758734477) (lf 3506553) (lf 13758734477) (lf 13758734477)) (node (lf 450611) (lf 981879284820557868) (lf 450611) (lf 450611)) (node (lf 114912858317001) (lf 1135032458745413732) (lf 114912858317001) (lf 114912858317001)) (node (lf 974931) (lf 6789122477532624715798) (lf 974931) (lf 974931))) (node (node (lf 3825475609) (lf 1144013270325116980) (lf 3825475609) (lf 3825475609)) (node (lf 3825655861) (lf 1026919679140855860) (lf 3825655861) (lf 3825655861)) (node (lf 6510305357) (lf 1044959918052671508) (lf 6510305357) (lf 6510305357)) (node (lf 1153060609606910140) (lf 8191291208715307974694) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 999903581619536014) (lf 8926265430) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1441185969377509408) (lf 112156629188684) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003074083391570215076) (lf 1022420481317765168) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277083) (lf 1153043563148984382) (lf 3277083) (lf 3277083)))) (node (node (node (lf 139271) (lf 3342685) (lf 139271) (lf 139271)) (node (lf 90673421238057828838834188) (lf 1144052852743716988) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 131949449314390) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 1153035863212032012) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 9372026947921477763116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569875) (lf 1022399588180606988) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1153030366324899862) (lf 1859763) (lf 1859763))) (node (node (lf 1270064574753816586) (lf 1135007170581987382) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4094058523) (lf 918834387595395126) (lf 4094058523) (lf 4094058523)) (node (lf 69825498701903) (lf 140752723296278) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304359002353) (lf 1153035865627951152) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 29140078338083) (lf 119853210615813) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412634141899923931268) (lf 112158239883340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 972878681226281016) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 8191327260602071187536) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384581) (lf 3424615) (lf 1384581) (lf 1384581)) (node (lf 11879637135) (lf 8412535047308448284716) (lf 11879637135) (lf 11879637135)) (node (lf 52232238784527) (lf 9371972930014716657754) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911055) (lf 1153025967741452302) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 94567060471852) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 918833286473154612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427317923927) (lf 140754333827084) (lf 65427317923927) (lf 65427317923927)) (node (lf 16443547829) (lf 7969786161343779700768) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684894349) (lf 1035940073407561804) (lf 12684894349) (lf 12684894349)) (node (lf 8389107757) (lf 981884780768084022) (lf 8389107757) (lf 8389107757)) (node (lf 53332690018337) (lf 1022425977802244128) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178761) (lf 1153029269094957112) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 125353386082400) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 1144026463994839116) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132506789388489) (lf 1044938474623098940) (lf 132506789388489) (lf 132506789388489)) (lf 3277113)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 125352379449351) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 9298185947122674466894) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 1022435875957178438) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 3539313) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 9371873825534146887724) (lf 7583703057) (lf 7583703057)) (node (lf 44535523156041) (lf 131949449314400) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789224625) (lf 7010609506107596963860) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256777044238889312262) (lf 98964972765236) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 100617327796375) (lf 8486484157588052852788) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564262040) (lf 1022399588717477908) (lf 14564262040) (lf 14564262040)) (node (lf 13872496543862660726840) (lf 1153024869706203172) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14966546583) (lf 1035941173053407310) (lf 14966546583) (lf 14966546583)) (node (lf 4228358193) (lf 9298194941127789690934) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280612) (lf 846767996055027750) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227925) (lf 1153040264479834172) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1220741) (lf 3359063) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 1144040757645852677) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 126450683084886) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 140754334580840) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961593089371192508422) (lf 3375485) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12282405043) (lf 1035922479141093420) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579089) (lf 9298240003512342544486) (lf 132505178579089) (lf 132505178579089)) (node (lf 13651122103079349665842) (lf 1153012774138593302) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805780631) (lf 927841587856785462) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 1080962874669400116) (lf 8120639541) (lf 8120639541)) (node (lf 8389353549) (lf 1022407285433204758) (lf 8389353549) (lf 8389353549)) (node (lf 1720444884563640382) (lf 7674674293757002055728) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6509830161) (lf 125353386082390) (lf 6509830161) (lf 6509830161)) (node (lf 13624713411) (lf 1135019264605601868) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1022431476434206768) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 8560226106682844512324) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335889) (lf 3342687) (lf 335889) (lf 335889)) (node (lf 130304007577765) (lf 7600869300864496861228) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697860) (lf 139646433427542) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 6493974567954688507918) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 126452897726469) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 7527091336166825705524) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973368853) (lf 1022408384273760268) (lf 5973368853) (lf 5973368853)) (node (lf 8389599349) (lf 1153040261929697302) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698111123) (lf 1144014369366392839) (lf 14698111123) (lf 14698111123)) (node (lf 3422904347) (lf 8043708257722201391158) (lf 3422904347) (lf 3422904347)) (node (lf 69825364418639) (lf 1022420479841370138) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249059056) (lf 1153049059767681072) (lf 17249059056) (lf 17249059056))) (node (node (lf 88253503491431971867082756) (lf 1035947767908483077) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 8855464088253328293964) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 140752723574840) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506477) (lf 1153043564356943952) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1646737) (lf 3228009) (lf 1646737) (lf 1646737)) (node (lf 11476983951) (lf 9371765739143089799212) (lf 11476983951) (lf 11476983951)) (node (lf 114912858300615) (lf 9371981937213971415130) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958095) (lf 8560226076996030562318) (lf 1958095) (lf 1958095))) (node (node (lf 14161191059) (lf 1035922481355735084) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 918833288083767348) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151174) (lf 1022405085873045518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 7674692299359418548256) (lf 8121147479) (lf 8121147479))) (node (node (lf 103364831690900) (lf 112159112495180) (lf 103364831690900) (lf 103364831690900)) (node (lf 68723570810925) (lf 981884782378696758) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 1044959918857977888) (lf 6510223393) (lf 6510223393)) (node (lf 3293449) (lf 8191327247407931654200) (lf 3293449) (lf 3293449))) (node (node (lf 10847144912192706764806) (lf 8053850119) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436416071) (lf 1026933971449725006) (lf 5436416071) (lf 5436416071)) (node (lf 8855486620552901755048) (lf 1022424880303865918) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440955))))) (node (node (node (node (node (lf 155659) (lf 3375425) (lf 155659) (lf 155659)) (node (lf 8486322021408760414342) (lf 139646433230853) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 8412697195586731589710) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 1044959920871243838) (lf 893027) (lf 893027))) (node (node (lf 1138699) (lf 3391851) (lf 1138699) (lf 1138699)) (node (lf 855780697633505422) (lf 8855355984270085161004) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122609573945487) (lf 1144034160576233562) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510795824) (lf 1153043559927758862) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 1135001673023848492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 927840485727911988) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 846754801915494414) (lf 8120901719) (lf 8120901719)) (node (lf 7986798679) (lf 7969849211738563002400) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797007) (lf 1135019265344110668) (lf 10805797007) (lf 10805797007)) (node (lf 138551150149804) (lf 1080963973644025910) (lf 138551150149804) (lf 138551150149804)) (node (lf 843875) (lf 846766896543399972) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 1153025970828460092) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 1144039658604183652) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 9298239990318203011150) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 1022435876628267088) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 3539315) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686353) (lf 94566053756972) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412305) (lf 8855473108646722584676) (lf 53331750412305) (lf 53331750412305)) (node (lf 9445818464107209818288) (lf 1153029266679037972) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677910037) (lf 1080962875541815348) (lf 1677910037) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 1026919677798645812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 1022413882368851988) (lf 122610245066955) (lf 122610245066955)) (node (lf 2072701) (lf 1153049058962374692) (lf 2072701) (lf 2072701))) (node (node (lf 14966513807) (lf 1135020364721520718) (lf 14966513807) (lf 14966513807)) (node (lf 4094107697) (lf 1144014369366933558) (lf 4094107697) (lf 4094107697)) (node (lf 134705812644005) (lf 1022431475763118118) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227927) (lf 7969885257028256448574) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3227993) (lf 188423) (lf 188423)) (node (lf 33538124898341) (lf 1144046255673950320) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921869) (lf 1035953265466703958) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 1153018271025725452) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1026915281094344748) (lf 1482805) (lf 1482805)) (node (lf 1080978823360086160) (lf 1135039055815180400) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007219) (lf 1153022669743390742) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 100064618610742) (lf 14563877013) (lf 14563877013)) (node (lf 101717040857256) (lf 9372080995515052818484) (lf 101717040857256) (lf 101717040857256)) (node (lf 1567320846489043020) (lf 1022420479572934678) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 141304358887647) (lf 1153024870511509552) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2617548835) (lf 8053768197) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8855419052257054507084) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 140752723509296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260709) (lf 8560226107782356140102) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869320014184452) (lf 3391845) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 810742498980167724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027648652) (lf 119854821277786) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927759) (lf 1153012773601722382) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 918828890909671468) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 8855256909476329340980) (lf 101716973625493) (lf 101716973625493)) (node (lf 729109) (lf 1022421578413490188) (lf 729109) (lf 729109)) (node (lf 1024117) (lf 1153024869035114522) (lf 1024117) (lf 1024117))) (node (node (lf 10805797005) (lf 981896877879017548) (lf 10805797005) (lf 10805797005)) (node (lf 1414164371210584090) (lf 100062001283126) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 17114587355) (lf 1022408385615937568) (lf 17114587355) (lf 17114587355)) (node (lf 3260675) (lf 8191201146618365050936) (lf 3260675) (lf 3260675))) (node (node (lf 125905692598437) (lf 119855828107354) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 1035940072535146572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 891816086956720188) (lf 66527500738633) (lf 66527500738633)) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3506497) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 1035953265466703877) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 9371927887421373104206) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 1022431477776384068) (lf 909387) (lf 909387))) (node (node (lf 1812062219) (lf 3285391) (lf 1812062219) (lf 1812062219)) (node (lf 1071961176731336846) (lf 927836087010312236) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297862) (lf 125352379449440) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419363537) (lf 6789140490831622602772) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925139) (lf 819754097153851444) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 98962489655348) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 1022425976594284558) (lf 8120901705) (lf 8120901705)) (node (lf 17114783927) (lf 1153035864554209312) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819112087) (lf 113258758062158) (lf 12819112087) (lf 12819112087)) (node (lf 8523341879) (lf 8486529194683838267446) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 1022425978070679588) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 8560172059089269456956) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 1080990363332509798) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 119853210615894) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 999917871176597592) (lf 1663147) (lf 1663147))) (node (node (lf 11610988683) (lf 3424633) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 8412697176895033917484) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 1080989262948466788) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958547) (lf 8560226080294565445652) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 98965107179572) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651826838) (lf 1135006070466150452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 1022431474555158548) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975724) (lf 7674701309857208188966) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 999887088542466190) (lf 1144027564110495822) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1441185969646010416) (lf 9298086866831360507980) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074085041039229092) (lf 140754334040102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 8191327250706466537534) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3391835) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 139646903238776) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 1080990361923141718) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 1153029266142167052) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957263) (lf 3408255) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 9298194935630231552044) (lf 31339638464533) (lf 31339638464533)) (node (lf 745555) (lf 138001326563388) (lf 745555) (lf 745555)) (node (lf 2056419) (lf 1153025968278323222) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 1080963975053443126) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 8412634131997808754742) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701915) (lf 1022435872735952918) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099733975230) (lf 1153029268558086192) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11476983971) (lf 138547525812310) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 1026932871938179148) (lf 125907840311491) (lf 125907840311491)) (node (lf 8781695141208057757862) (lf 1022421581366280248) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227943) (lf 1153040265150922822) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646727) (lf 3539301) (lf 1646727) (lf 1646727)) (node (lf 11879669927) (lf 819749695953223724) (lf 11879669927) (lf 11879669927)) (node (lf 52232238784583) (lf 8855464095949909688410) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194319) (lf 7969822180245194080270) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 981879282806915077) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 7600977391653600460852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721043) (lf 1022435872064864268) (lf 52232775721043) (lf 52232775721043)) (node (lf 958517) (lf 1153040262198132762) (lf 958517) (lf 958517))) (node (node (lf 12684845197) (lf 1026932874152804428) (lf 12684845197) (lf 12684845197)) (node (lf 1024061) (lf 100063611895862) (lf 1024061) (lf 1024061)) (node (lf 6510338129) (lf 1022420480244023328) (lf 6510338129) (lf 6510338129)) (node (lf 3514795) (lf 7969849224932702535736) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 1135026961925505114) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 927851487757353094) (lf 9298239989218691383372) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608659657) (lf 972880880249536572) (lf 128108608659657) (lf 128108608659657)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 1080989263820882020) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1144027563506270286) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 140752723673156) (lf 614443) (lf 614443))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 3288702993) (lf 8486430109994477797420) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 126451891093600) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057660081) (lf 7231952420594004721684) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256632912558071889926) (lf 927840488345157684) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 1144013269855027252) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564262040) (lf 1044959917650018318) (lf 14564262040) (lf 14564262040)) (node (lf 13872496543863466164280) (lf 1153018272636338212) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14966841505) (lf 113258758144078) (lf 14966841505) (lf 14966841505)) (node (lf 17114325175) (lf 9371972910223507357750) (lf 17114325175) (lf 17114325175)) (node (lf 64328477483045) (lf 140752723410980) (lf 64328477483045) (lf 64328477483045)) (node (lf 3326223) (lf 7969930291925018607676) (lf 3326223) (lf 3326223)))) (node (node (node (lf 303109) (lf 3342673) (lf 303109) (lf 303109)) (node (lf 352291) (lf 1135033558256893957) (lf 352291) (lf 352291)) (node (lf 13893198019) (lf 1135026961187029078) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 140752723837016) (lf 8389533805) (lf 8389533805))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405347) (lf 9298140892434703007788) (lf 3691405347) (lf 3691405347)) (node (lf 132505178595533) (lf 1144039658134372452) (lf 132505178595533) (lf 132505178595533)) (node (lf 974899) (lf 7969714098252183502870) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 1144013270459334708) (lf 5972959257) (lf 5972959257)) (node (lf 66524279136309) (lf 9371972909123995729972) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402715) (lf 140752723279892) (lf 8389402715) (lf 8389402715)) (node (lf 1139548161054703804) (lf 1153035864956862502) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999903581216882830) (lf 6443155463) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1441184869865881632) (lf 1026932871938097228) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1892455) (lf 1022421580829409328) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 7969885260326791331908) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204807) (lf 3244383) (lf 204807) (lf 204807)) (node (lf 97318390292645) (lf 1144052852877934716) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 1135039055815114838) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 1153002877996924942) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288604689) (lf 3539327) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 1135001672419835948) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119860928987282) (lf 1022401787203895308) (lf 119860928987282) (lf 119860928987282)) (node (lf 1728691) (lf 1153035863883120662) (lf 1728691) (lf 1728691))) (node (node (lf 1269907) (lf 1135007170716205110) (lf 1269907) (lf 1269907)) (node (lf 4228276267) (lf 9298077847537477845046) (lf 4228276267) (lf 4228276267)) (node (lf 52232909938767) (lf 1022405086678351898) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304291885296) (lf 8191327243009885143088) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 29140078370853) (lf 119855693693018) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 1135019264605683788) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 1022435875017654328) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391789) (lf 8560262142076933308496) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1646725) (lf 3457383) (lf 1646725) (lf 1646725)) (node (lf 16040468647) (lf 8486322023603420708908) (lf 16040468647) (lf 16040468647)) (node (lf 52232104501263) (lf 8855473103149164445786) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958119) (lf 1153029266276384782) (lf 1958119) (lf 1958119))) (node (node (lf 10134659219) (lf 1026915281966759980) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 8412634130898297126964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 1022398488803180558) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 1153018272367902752) (lf 2023543) (lf 2023543))) (node (node (lf 12684796045) (lf 1035940073541779532) (lf 12684796045) (lf 12684796045)) (node (lf 4094074925) (lf 8412697182392592056374) (lf 4094074925) (lf 4094074925)) (node (lf 53332689952801) (lf 1022431475360464928) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211529) (lf 1153030368606601272) (lf 3211529) (lf 3211529))) (node (node (lf 10846928731713944436742) (lf 126452897726560) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1035941177349128326) (lf 9372081008709192351820) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789388457) (lf 1044959920737026108) (lf 132506789388457) (lf 132506789388457)) (lf 3326265)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 125353386246244) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 8855473096552094679118) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 1022439174492110918) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 3359091) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914660876304) (lf 981879282807259180) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412365) (lf 1135039055815114848) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419117745) (lf 8191201126827155750932) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282175639) (lf 98965106982964) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 8855419039062914973748) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564262040) (lf 1022401787740766228) (lf 14564262040) (lf 14564262040)) (node (lf 13872496542763149099064) (lf 1153025969217847332) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12819062927) (lf 1080977169192976462) (lf 12819062927) (lf 12819062927)) (node (lf 4228358177) (lf 9371981917422762115126) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076771388835266596) (lf 1022420480646676518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 1153043563014766652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3408215) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 1144040758115811430) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 131948912312406) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 1152999579327774732) (lf 7315693645) (lf 7315693645))) (node (node (lf 1216014781417381894) (lf 3391869) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12148170915) (lf 1080958476085887020) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823360118984) (lf 9372026979807314968678) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023669) (lf 7969786155846221561878) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 100064484311094) (lf 12416393367) (lf 12416393367)) (node (lf 94300641405253634983526424) (lf 9298239976024551850036) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 794701) (lf 1022408384944848918) (lf 794701) (lf 794701)) (node (lf 1720444884563509310) (lf 7969822198936891752496) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1297089471455625232) (lf 126452763508822) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161584323) (lf 1144026463994560588) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 1022435874480783408) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326241) (lf 1153035866970128452) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598033) (lf 3440993) (lf 598033) (lf 598033)) (node (lf 103915728511117) (lf 8043591158634331406380) (lf 103915728511117) (lf 103915728511117)) (node (lf 936861435992506508) (lf 1144052852273938518) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211047) (lf 7674566188674247294990) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 810742499852582956) (lf 10805715087) (lf 10805715087)) (node (lf 99517816152213) (lf 8043600170231632674868) (lf 99517816152213) (lf 99517816152213)) (node (lf 680005) (lf 1022413881831981068) (lf 680005) (lf 680005)) (node (lf 8121131109) (lf 1153049058022850582) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111115) (lf 1144014369970962486) (lf 14698111115) (lf 14698111115)) (node (lf 1414164371881738282) (lf 8412643139197063512118) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 12913153249393756520526) (lf 1022424877887946778) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 17249042672) (lf 7010609525898806263864) (lf 17249042672) (lf 17249042672))) (node (node (lf 88255274378863047984037892) (lf 1035947769988956250) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 1026932873280389196) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 855787289937690684) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522861) (lf 1153049061915164752) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384601) (lf 3260777) (lf 1384601) (lf 1384601)) (node (lf 12819193999) (lf 918828887755554860) (lf 12819193999) (lf 12819193999)) (node (lf 122609573945547) (lf 1080983765390327898) (lf 122609573945547) (lf 122609573945547)) (node (lf 1974385) (lf 1153035863346249742) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 1080958477495304236) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 9298077846437966217268) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151126) (lf 1022407284896333838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 7969840204539308245024) (lf 8121147447) (lf 8121147447))) (node (node (lf 103364831690892) (lf 112158239719431) (lf 103364831690892) (lf 103364831690892)) (node (lf 12685058221) (lf 9298140897932261146678) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 140752723378208) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 1153040264211398712) (lf 3326217) (lf 3326217))) (node (node (lf 12282306727) (lf 9060679776) (lf 12282306727) (lf 12282306727)) (node (lf 5973286983) (lf 113257751429198) (lf 5973286983) (lf 5973286983)) (node (lf 1049465172316979368) (lf 1022425979815510078) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p33524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ea3bcc8a90ef2019a3dfc837037e20143df50cfa19e019a868c06721a2077287fc6e50c7a161417a82f303a60da42ce872921fb21a445888c2a1f704fc04250f9908a1e8e45c87a29c4b052471248a19182228435e50f789f2263a86dc1bf21b61e9a3cdc8bb0f3543d686c8776a1e714f429b896ca1e315145e050ef81e20462876d0ed0a9615342a78c02a1db43b460b8557188943b62ac855b17f543ae602855d185d303e61c8551181d40ee2a9855517f12f2e5e585330a722f5a5e5cc690a7e2f2a3c1d03b0f0543a602680510515439e071828ca1cb0e2c5d447f191621fc2871c6ed21c322c4451c8a30d791f9646087e4908f22a442350df8f6e1e3645c878ca1bb06fc42390db91521eea861d0db218630da86dc5590aba3032421c70709fa210c2dd50d991761e0a71ec14b1c4b03a40424daf9c7a36bc2dc8e24a1af0db41b5890903d224ca86ac0eb01092ff62ac855b17f9434e03381df21a31f0c3bb50cf8ef222a441950cd85560212865c04d05211f1645487c4a193289c5158084a18f038c0424fef9fde0eba862c14d0109430e2ad8c00a18308d41ba8362a17f0a8c85ec671051942ee095813909fd42e61e183eea16f1c9433c84390ea61b2c29450ab8e4a14b42958627215542d684f852f0c621354269823f216308f401750a38e461c34339874c90c70e444304237846a08dc0ee484191622102416c8631059419e1b6835ea09f03b40424b139026200a43bc89910ed299e1c8904e889311248518b209197232c3fc888b8e7a187e35b835e889342c45a2863316261c0c2248b430a8a2bf432d864d14ce2cf41ba866120ce22f446688cb0e76152430f4449a1622d1431986510c96195c32c8b35167a2bf453385850cc208d41c6836d05321cf446588d3119a22643ea888b04a6112430c50b1a14642c459050b3a01a22f2858c5670c3d42be34290ad85260a22855c6cb0ea5187e310861f02b614b2854c38b209d429e07684c9214b020c15650a3965a14dc29a8b430cae2bf2829c58720a5428638086650e75427e31586d30a5d42761f285baa13717ec84cc22d069d425e25b8492a12b10bc22e5093883602123d7c8b90f5d1dee3bd8066a123134427f508f8b8a17fa3b9c7730fa9423632686a0a117198439d48bf911618623b6c76d117d42262508686a10f1dcc45e8728a10b04143185083885e42060628494a0ff196c05a8268909b2334426507d8cd21d02430c7050e7d1dbe3b788608a33141427f45158a2a020428c507b8cde18c221dc43b086e00ba83cd05720ef1c04332873c8b7f161c2df50758eaa1d32839c3950e9941c6112821f0b5d22163b988850c3141be30c88bd119a2212429c76f10a5213e460884e820b10d4218802e813f027c1e28105005d41b614c8684a0d7415446850698b22164c01750678cae3ff45a150658e06157439d50638cae1cd2830c8bf1182224a3b1c7630f1a02f282fcfed11214176330873ca0b70a6434350598b1a1bc432885aea0af411c4655055916221d21a4c3490c31414e1f285be908721dc44c8842a0a302d4135504f856a0d7a826c4cd09f9412e24d8682a09314fc57e5047919a22f2822c677040d410e07b81128ef7223c3bd5041858a1b64081832aa07f0eec1f8503d807e087c0e481ee85f30c541a242ef85de1b1c17c503b91761ee207dc0fd01f61b6281cc2bd06553fa63888fe8a06f00f40a28084a04f171420a9026a06b07240f681eb0dea0bca819c1c903d940c602983c1085e0fba817c221043e0992244c48907820fba811c23b2045409e0289026a05b01441118084a05708ec32d9029886618c2813c207005a0fca812c4110902131a811c6770515408602984150109407e12f82aca03b05c40ba82f68f8722ec3e1401780a2005a80dc21f00a207241034017840e005c042481d9172207280cc7210ca21bc43985017883e021280ac8bd0ee61fe444f835f0c2a1af2809c6070c161af41af9011914622c43fe500f80f2145a0b1c67d093105860b08163005d403646687f8a0130ad43828367098b400439e44bf897e01f42624feb9fd614c27fdc5850dda19047fd47fb8ff6150465e47fb8ff62b363908659070a1d7439a47fb8ff62b322d6c58d0b59401e3d388a90f21307e0e9829304a11fee60f8cbd197e1fec59cc53318ed1fee390815b2012401c467876d0ff614fc5f28b391021402629684330a7e2f9260fc645183e1dcc45e837b1ffb1b9c3944cbb8e4a10cc2974c1f997e232c65d8ffd197e32f460f90090a6e31dc805c72502b610e42965009a00e14dc63b50078a92159460fcc4f183e401638190049ffb154c6274cbb8ff232fc65d8b3986d20e0c59c8235071a3ff265dccbf0e42232c442853318ee056c80387370d8a32ec2a4852aa00f20445f286470e421884328852d194e15942c28c1f046a19a4212861899771c84362852f197610e437c8c1f200b19a439d48118e42195c21987370d8a14ba3b8c7711021400e374864506fa1ca2800c8cf1fff23043fd4ffd85660d7a7fdc1db0b3d3fe630587289fef106c30048878c32233c1a4c8c1110d0d1e1a4807f068d3fd636e86430e513fce28586fd1fe31b8c19e87189fdf201c7f6c8cd11953fae26984d5005d3fa62c78677040a174a7f3c70f0ea517ee03c807f055917e62fc80830bf5) (ReplayFast.packedGroup 6 0x16441f951c9899a1dfa8e3c10d0f361e928e2c6750c61470e10b877aa38318fc8d1436185660dac1b051bf965632340ed8abea37b1be439f51bb8a0a143462a51b9840a0cc28dbc6590e6146d62108602a367076c376859ca363185c1b351af8d6e1d0a8d6c6f30e61229e387867b114d46ae11d8268a3531bd436c51a7847618c28d2c1db05a9468e1e4859ea34307a417b4b0995f6127c584519f86721c628cec43b0c6144de37a9136a3371bd42d65199812600ba8cbc50709fd46560f485ae8e13161c38490e0a32721a438c51918ef21e428c7c083231b01fc28f4519899a14628c5c2b506c146263f586bca30f17542d7518582920d328c1c0790991454e2669152a30307a48bfc6550b6945f6219916ca2f719648bcc3850e6d45de1b6823506c545d643487fca19f433c257517383c609928b8c4330a5145be1df83d2a2db196c05a8462a2d719148b4c37b0e51459e1198366a2cb440c2cd516387ba13f28b0c5d522bf0f742e55057a0ae1ca28aec1cd03d5456e1a3833d1efd45661dd83eea2af1ca485983609e1b3c3c78684711cc1455640f88170795454e28384fca2a31944378872ea29f22e438a887190e222aa8a6cf111e1a13e475c43d18ca60f442d650d78ca2435a8a5c76d115945260a6851ea28f08c42fe51458dbe176438b5143846218028a0c22d068944fe3bb913d8fa207da89dc28d051e0904103513984221de2839c5d90c7e41ca89bc1e905e144ae10e820f115144063b2878ea1eb046c877c7a30ed5435e37885ac8ea319ec3a850b58cae1cba84ec22f0bf941d6370850d0e2941ce1e4859aa0a3142c38a5035845e18023a5c6790e9520a6414884109f912463138490a03f0eec1f950098bb21c527f5c5070e29389601990f4919b1c9485a48c184520d2a421c587108522fe3928fea917700fc81a48b98e0e4272458c36f21ad22be1c890089153161c89548a78e4641ca452c04721dd227e2c39100913308b47124237806e08da17cc13f05f1225e32d9050911f1c8c83a487f81ca407a2cdc5850b35043601a810c8b77161c2dd41df806e077a0f0c03703c1077601b81dc879700e41e540a9806602a2055c0330155029601980a4814f00cc05340ad806602b208dc047023504660238118823b011c08e4117808e045a05dc045017502f602280bc8183011406041f9809207e20fdc04903f507de02481f683fb01240fe43e980960fa21f5c04b07d50f9e02583e68b7b161c2de47d791821f5a41cc8c11071219e46088668eff23343bf4871919a21c241ec8cd10791fb646687ec8ecf223c3b347c7911e1f1a3c3c88f0f0d21f6447887e8f27223c3c94835911e20d2411c88f10452086454887c903322a440c47cf91521f3a3d3c8a90f4d1e76454879c902722a441047eb90261faa3efc8130fbd223644c88be9107226444b4869916222ba3f3c8b10fcd20ee458883a90bb22c44344805900a217242ac80510a922064028882909720144254837900a20da413c805104d216e42d88808fc3216c3f047d190b61f423e4c85b0f911d9645d8764902f22ec40b47b191761ec23b0c8b90ec11f2e45c87ca8d7b229c35e4889914a1af23bfc89f0d79186644686188efb222430c40678efe019a3bbc77d00cd1dd63bb80668ed71dd403340118ed600423b3c76700211da63b480108ecb1d94008511791ae1d0a2cec5850b39167e2c2859e88fb014c23e51098e464422883c58f220d200e3268802a173014c85c50bf847642fa85bc563216d41160289044a0e316348385043807a410a81fc053207d418e3909062a0cb19a4832448980a61222819c21f2065409e1129026840f014410343f380a60fca1fbc05307ed0fc602983f087df014c1f743f580a60fd23a7c7230e9d1d36391874c8ea31c8c3a8474b8e461d2a3a9c7230ea53f9e3918fe683db00fc0f6452d8e4a14b2295c7250a5514c639285308a531c94294452f8e4a14ba399c7210e6507462c981d08ba7163c2e94123809e048a05bc03b016d044e01e81128b5f16342d745b38b1a16ca2e8c58f0ba1173e2c785ce8b9b163c2e645cb8b1e172a0f5c03f03d507ce01f81f283df00fc0f741f1807e07c21eac04107a90f4e02083d287b301041ec43d780820f5a1edc04107b516c62c685b08b6b16342da47378e421cda39ac7210e691cc639087308e5f1c843975111807e445a84fc64f22213916392909e849b09341248e448ec31d84008513587e616441e186d8a2671b6408391318c5a18ac0509068a25f3c0c7b483ad1e8d11060158023088144b61e284410046135a895c6650b7911f623e83c107e144a6138826f0651449e32081db04a1449689285550aa63002892cc150aba310a891c14d0689445e036801f03dd200e33784b70d4d1fe64018813222d1dce3b987f8a2431b9431e8728a23f0b54128911d8fd21f6e44c87daa08f3c7475082cf1ed1232e3949047119520ae44c882aa237156439d5087a10e1fe283cd0790e51446615982d4a22f235c83b511585aa21ae43588990fd1444e11a836d2151444601d803f054608ec133510f90d222c43ec510d85620cd418448a39162132c4515011a0221af2885c20b1b5543d603390f501594426336874ca20f19ac2e65105a01a201a43ac875116220a2881c89910d51d8e0228762817f011405f51018cca)) (q (ReplayFast.packedGroup 6 0x16342c9822b03dd4bbe70b84e91c6d4bb62c6859107ad472e2c791caa5d738dc716857f1afd4ba620b83d485530aa411886a2a5cf134438452e5860634ea971c5791aed4b3601e92cca5c31b2436a839306554b7e6ca8d35059e376296ec41701ce116426452db9bb20eb46e152d99b0a16646e852d781ce130296ac7cb0ed54b4e11481eea1d71ce487690ea9c6335ac6b282cf1a41371e6bf8ddd075a371a6a8ce1f1c6213e46a852d18662069c14852cf85461a8a966c0f9012a41a28cac41f0d3a441607684c6a11f0e14813c6f10e6d287633c85691fcd26de1c59113220a0eca2e4c6610df21cf22d5c6f5232900a602380291cb1169630d862305190bb60a0812280530124733804b1cf600a42e483171ce2169437a85c71d0616ac20a840f1d120bb473b45ab8dea0124733804b1cf624b473b8a1d1d120bb64db8e6309d20bb472b45a5809639ec2d285c71d0516968218e57009639ec2748e77081e410c72b8029009639ec1dd892d0b4a16ac7444a1d844a423a4dbc7130b322872496c3bb07ad17260258e7b0b923a0c4968081081e048c73b80f709d2395a496c5c91d06012c73d80491cce409c744892d024604ec2738e56925b00a401580f71cae16ac37a83d709d239da2d5c0290092399c92e8e710e2624b427482cf1cee398c2d583d68b93012c2e38e7a8053012c73d80290b8f0504080c4130a3500a62e38e61027a0124733804b1cf6346c68c89b70052172408040298092399c0258e7b259600ac014820701060fca965c13d024526de2e38e610092399c0258e7b009e346c68c831f064a0c7418b8e7520821b6473883c309ae0e840c88e6b136e44d41fb8411087209dc24a49b78092081473345c79d06171c4db52c98f721e6c08649fd8446081a4dbce83136e141c4fe45c78092399c0258e7b1a3634642bf85751cfe3a1c2088481244a12241fa802b078617142e385c90db20c740918079204a130432686a304de4afa821c13b20854b1e0e481eaa3eb13448fa52c58b6a08ac2d652c38ca60f3c2da52c18cb609aa938c6df24e14afe34b86910c614af6027804d036d4aee219852ca32713442924861871e218419c919311a14ae6382873ca4cf499c45541f3845207ca95bc02903dd4ad63c987b48d57415c39d46a98d56186c35448b98b0e22e2830d16b20c241b2959d14b0e294ac694d8682a29f198c2c385db229d446e381911aa55f178c38a52ad91a221a438a52ab9fda4282939c641067a076c93952a98bae197c83652a7a4de1c52952c715254721c42dd52a18e7a18441af529f8fce21a487082d709ba1c6294ec717253721a444a52998532094288cc33d223141b631d906ca52f18541ae88a0a52b17b433586a0a5270cf415988a1115a1c5a8c4d1ff05624622948c3db1e9d4a3e20d83daa51b0ac43bf528b8cc20e34905528987ca210a943c49b0d154a1619c838b22264a0e88283aea5031c8c387927f857a1b6293ec23506bd49ee2ea82930d0949ae93588d2a4f307a432a8264a4ef219c44951f7a3ee234293ac5e324e716749378716a4e3178c2cd526f90ce22b28b2d165116549b6160810f05e549ae4418684a4d3045481c52679fda1cea8cac6552329417e82f86828ff71fec64a5265a4ca14cc2a08ab6a4cb2ab429d8ac2a38b0fcc1f7903123890406091810302021b62931c42f0cfa49223cbc8270f2d168633b828888cf16843b5445f88ce188422f47bf81b21efc25652618b7207e292fc7bb037d497609f8223062e0d2a2d0c7a3022d115e2d0845707a9496e311862f08c549661738112a4af10842ff85b50c0219242ff47e18dea16d224bc8270f59124624884968bcb19cc3a9429f8eee1f8414f45dd8422012401b81c70bba07e43e587c10ed617940ef5255a4661f02929c08323a9494607384c6a49f045c926c00d03ed492e2868505154d492632d91a6a48f052c28e475187321d42869c8070761177601b85dd0bae434a922c08300f6131a3b1c08f0ec5490e2008778a48318dc91fc6e906f21ca291ec7110cee08142e6523b8c4218bc13252398cb248de3798736865f115422d8630864f0cbc3668326a36b08c48da52358cfa1252919c7cb03f147ee06e91faa46307340f7522f8b4e07ba916c10d000e0292915c02b07e51e263e48788a45316a41eb5227890a0fba42cc79310b1489624083eea447001c053522183c2487e0fd921d8f961f023d0c7c90f41486e18181c703f548560449214a43343643c75215817a48543c7521781ea055408c87a70f65485686c80a6a4270554908c7af0f01222e7f6900d1115483e40488071ffe3fb4445520d8daa1b24196520ba41222343ff88d31115482635986b9240f1cf4902d00106bd480e11381eea40308a40f651ff85620cd416a50938082424a8fec5a907b529a61b68a68a3f7024c05b51f98a8214ec63151f790d21c5a8fac6fd0a16152c27e51f38efe22aa8f8c0f5022d47be06680cb1de547b60a282e3069d47ae04780bc9cbb03640678e5ca3d31e9c08b4e91806a00e401b8e90a3cf051417b51e58356123a8f1ce1d1b5216e471951e19946176464951df8c8a3ff28eec6e10dde2d128edc8050f594766380907720d6227a8ebc107005d4756040834ca03f103c80f51d390d223428e8c1c703b9473e12d81eca39b010401d8460a397) (ReplayFast.packedGroup 6 0x48de1c19236a45f08ac917544f82964c929c9c22927254e2620d9388a78f08949e3537788724dda8e8c20b23a149c631a9270a89b194484753498c3a4d2292cc14524b122e633388b8a52b192494a51cf844e473a8f7c0cf23dd397606d8e5ca2571c0489548a98e0222a2452c1271149227e380889e911f19b4447487f845a21fa014c045005124b6207892c943b0e5c50e544b88324bb22f2c70d0bc9460637a9180a2b3103c8ac447d882211f281fc40f207d40ce01f9032a89319f40628290898b0e442628a66a82708d41c8835e910f161c443907685830b04a09511986721c5a858c6e32231057e3aa901882bb02d42c68433119a1194318815d02be0f3c85851ab854646aaa23c3850eaa1cd2a22c3850e69510e0e181c101095106806835e87a317d41e852c38dea07a444b92c3047e08f401782c1021e0bda8d6c381235950fe9dc85caa40f18143059206a87b1c442e950c5845a4312a1dc6770b9d009e1ea8027016d50e6113825b055950de20f869d045e180aa1ac8a10fde0c22a19c31702454fae1e993eb07ad50c620480db0ed550be32b8736a85b104424083f4a793106c9e4542b89f203d408d542989e611bc1f35427808e04b43bc519b83d6466c0f65425838e077a005c3e7001602f2a11c67d092547f620d91fca84316a40f7541f843a04e43bc541d8c5218bc24c541b8002000c0aa541988a64852a0bc04101ce1164042802107a94fde07393f6a02f08bc80b45c188864ee2241c5c109060fc281ac69d2069505622c93b8a8270afc0175411890e503e07184c0a1ab04f486a540d8cf60e643a6514b86f20cf4890914b22894a161b69284a81710441f853cba3d603d49e5428f8f1a1e8c05e8007022d0a1e1478629050d409e3289026a8131c1c283914e8d571b7435554079d023f542388fcaa80b0f942eb8842a80714bc0c58528a8030f942ec8842a7ff05543d78798a74b100c1dc846f27494ff64248512a7f743649d853f98c9216ba9fbc459016d4fd63bc879101754fce3c8935ca7e311449f7c0890192029a9f6c0830a3d44f689e87aaa7d7194c2d7456f8ade148c2af53e9838e07da9f3c03908061dea9f2c01d002a051c9f1c41d01094f862098084a7bf15fc0df5385811e4e129eec08b0066036409480470ed61dec3ba87af0f7a43640aa81bf0a6a029a97fc45124291fee97f87faa60b4c1405352278822489a9edc41708b20f4a9ecc443014d4f5e3bd87bd037d4f562dc81fca7a7104c923539f88860f4a136c41d273d098e131862304d94e7e0a580eb273d4f4608d93cf892e0faa9e6c7110bfd4f2e8038116a79316a42ff53c78b8a081a964d2c9037d48962089224a78b11745e553c388360f5a9e0c14d27794efe00e8015082e43529dec4210a354eee04480baa3530af48d453b98776103c1e953b788b2130242cc4190a2d158606784750ade148c05e88590ac14ed63d78154a767089419453b18116029a9d7c12921b604629d6c23101094eae04480c901794ea632486a2a74f05341a653a589f60f9a9d1c70f0e9d4e86118834ea487012c921539f802a007404240138026006c042539d87fa11bc256522da1b248b29cdc453014d4e6620e80eb09814e5e1de83d4a72b228443985bea7270b6c0f75391846217fa9c7c11305ba0ba436c4099812e0264318538d883a4e2e0a08516a71316a41ea538788ea02f2914c41b24514b1e10f92c6a70b11c405e538380f6020c05b802707a54e061dc85b907d14dfe20e84c8a6fb19e43a9537b8dfa13343708719115620f428053798dba1ca2445c38d046a222a91cc381247143c61df83d897974de45e5854121e14de629d8bcaa6ef1594294537589f204629b9c0e708aa026405b478981561e248e8537181e60b3c08640a9849602a22d3c5a720794dbe3e881faa6db04a407a90db022d4dae03e900ea6d3082c0e381e0a6cf08c411485aea6cb131c26093638c9a11929b0c40f091a456280bc0ed202d4d7e01c84050ef54d7604780baa6b71bcc37881eea6b313e46a9486790ce21ca9abd02f04e60cac1035355a6aa36d41d68dcca6ab0ea41d58db0a6a7026c83453498c5a4d229a8c04f00a248329a7c0c301414d361c58b8ca697032c688534984d64ca413453478d0235da9a2c279226145e632c86c322f14d0e037806b0a3d4d06166813102194cfe09380f1022d4cf650a907714554cee36486d503260634198533984f2343299bc14d264b107428f4be78bae2f9a990d3211c2a100c715510ba64a442c6ca533585a24742999c69b0bf14cc618b8206a65f00fc01d826aa65b0344995c08b01494ca62c6859324054c9e0ca8290a3cf0d1c8f3834ca64b085c1088d80a64700e401b8d8ca643102c2038e0ea1a3071c868531fa3a641da98ec0d101b233b2916c79b24594c6e01a80391a554c6617392d2a62f4a6c34253158d020a7a6cccd991b8608346d54d99843608446cc53138826472a988c7a902314c3e34e91469a3b34b427c8d1ca61b01ec03c834ea6170204041834ea61303243bd530781a2022c05293058f0606fa981c33915c14c062c6858f046217fc040834ea5a716342c992d2992b4bfc64585e319294bfe2ec85db19194bf680687e2a5f716646b952f98252046297bce3b25eb38dc3898ddca5c74bcc9718d78a5e715f42bd8e26a5e3))) (q (q (ReplayFast.packedGroup 6 0x90c120802eaa4710e48405011856a444c3859010aa430af4178551f872646e292dc0b522da496c22f8267086248a21e8c6f507a15476320859aaa37444c8ba9118a3170e2c8c555198ece1ea2a76c36b067a0e2ca7683ae90d7191c1b586e103b60f24858886b0b3d533e37087e710d2533aa8bc5870cce2232a8ad1f32961544e333888481670dfc37a91810b5607a48d0913726ce106c13180b3206d0f3e01683cf2911544684d9367069e450c2d0813f048609048dc82c5858a00ba7f5c6e11fd552ae31d91030fb6220c93882530d160f1c05194aa84a308d41b58251223a42c2a47d48f20d9174638885d0a9e348f463e54b18dc252c2a71c6e12a2546d637094f09f1f1b847c782d709ce13aca71871e9f1f1b84a884f6189ce13ac7c58f8f236a3d82a7fc66329fd544e3f3886905ae139c38f55118fd21fac88188b724e2139438f550f8cfa10e4318550d879249c2a85c36b216154261028328aa0f053c2965505848600baa81c5e30fbd520e91e94831fd1540632b92369fd71bf47f5543987260a42437c5b50b5a50e480b845e8fbf18ec2ce886f10ba1f7c44a82510c221a1293ac63b03b6178c93a859d0d6e4452a7fc4a10d0549de33185e30c6a0f24250927124ee1a0aa7ec23b20fd3fde15e91810b56536c89b93670e223fdaa7dc15b2575533ea6782d6a5070db4941927ca9f3088c14354f787323d7a886c70721c142b60fa90ad075d42be3fe910d215121c632f85e30c6a451443888b303ea220c85753b3857a1bd40f493b2a9e707d41998328a9e3161c37d9494a8d30afca34529787160daca7683af053a0acc37094f0a21b0e2c1b594ed075e0a74a7986ff05661b8430a92970d7a46243f788ad0fd64432a7ac10b05ad53ce1b582b30dc20e2ca76918b075e1ff414e94f18fce1fc443490b1221b0b5c085910ca9df18541b354ed8dfe0dac159833d1016202494f8fff0c2a42a294fc6e1253d443637f91190bba44327b9d2c329b53a667b98e98a8d308f4a3454eb8b1a19548c094bf29ad53a614c9284a9cf0a641d954e5807e00ec13154758dc20f24a3a94e3a4de49c2a70c67b29bf0e547f354c38b0a0ad4a6154dd90120eba223c4470d0d53563f094d50b5d536e8c085ab235253661df94d4a32f1bf48cb54d7a30216aca6ac41b07a5534e2178462a9a30db455b51a18dea4682814c64d2051533e2738718a99b039405b54cb8c8e22327b9c4e709d63dca74cce9709ca3a627a6cf5709ca3d32844c663211153262ed8684a927524c5a183351749524e19c9492a98f331c65885d9197933062f18cc0a98b1b2c29852758c6a49d2a61c6ff23e651d2a60c6350bc649c493b8684a97f0ef431854bd8c36189c22e54bb877a0f62a5cc22d069952de3b888b6a96b1f9416b41e583ca00baa59c3bd07a552c637e85070e31528ea518b45066a2e9aa57c5db2909522e81982890522089ca4552a3a5461c5aa56c5d719894aa631a85d7255249dc8d954ab8936117a2d0c2050b4152a611782aca3731c448dc54a5a94a0e841d18ef4a94f176c65650a580fa4292a52cf3f074a3be2a51c33d06722bb226bc0ed05590f161e284d6a9434b1c2e185aea1970144865549f8c0216baa4ec3d3258b4b1430085aca9375224041841b03d616ba438c6fb0cbe176c2de88710e2d526631d8252a92f04fc1a75495899e2282a49c33d15d541c683894918b5e3fdc2da53b38b5e16d420d8ff722864ecaa47d29b0e2952361a682f4a917038415654098dc25022a44c5b5258a07aa840c67d2101521e1c792b8a90b41b44428890a90708c420a8602a903193c3535173a8e608f48b941d1857a078c0e8547f840a1c4491e832928fb17541998716a8f719c4151864f0d4609942ea81d328ed51e63828fed201a1cf430890a883a3090410081d0a2af48f47f48415217212242974363a24222f48068fed0dca18f48ab83630d6e184439e54778c7a1b942ce54758bc64462a39d47102c214ac29684d5087e00baa38c4d3087a14a2a37c433016a196c23251198dfe4462a36c03f00ea00f4039834d05dd51ae8f382f0a8d3078c0e85467887a10fc0b0802f021e05f2a32d26b0df20e9c2f191f7a3ee1722935c6610c6a17242f1926aa8c70dac0ed927d25fa42c27afc33507163d7aa30c1db046a4a62a2fc677247a08142ea90aea8bb0dbc39488bd201a0e3438290a90c225152a20c8bd0c225102a2dc23b0c9e18c2a2ccfe9247a515e20a83eea407196c960920304d14a7694e8684a8ab415c39e527d85660dc493e53958b0e4e523c4c20b0f114e3e0a2938e90c31be4430514f8e0e453a939c6ed24e544d60299134898b1c1426252c386fe4b0aa0fc40d283d5066064941891170db444553af81ea4eba2b0c08f0ac11aae37c86aaa7bb03d49ee52ff819e4bfa9bdc50726f5514e09481bea4af08c492b52098c1a482245dc21f1175504e15a9412a573198495c54478c96511aa28c141286550ae096942aa8530ffca145417882e505a86ac04f21a94dc60989370a70b033c9c240a981a602a29c3c0cf270d4e062039380a35316348d45375825a4dd299ac20b26694c1e09493068553193c154521581924852930c21124c1451637d9144a11f194c847543981ca50e29e4c22b27915086115942088af107c22b4483882a120a81ac41f2069) (ReplayFast.packedGroup 6 0x3a4e530829908860da441c82fb0dc2523c5948e93072a08147f4832707ba04549bd8b0e9d274d9cabf909b069e47b4092813f1d263afc078952e90731b841a388390a1a3d8419e82b30a66403c31d829929d209440e985af0baa14545b2871f1baa4a3626686fd23e5403e19e8a71215e133454f4f639ec6467a7b0c53315be53a452f4839a6063d8441c8b7529d22ab241cc4cf251a53a441c850716cd20e6267928d046a0a6415986e1201e074c2da85af078e175438f88b3115a22dc3ed8fff10721dc4276810b076e0d949829498a51b42bc539500fa1621fac45b919f14e618ec14c82509ec32b84a748a6098231d7c32b92370dc2403c608850d251a14cc58d833d06d60acc94b871f29c622b440588950fca0b5416b81d31ec20e14557863b05321a2c2be83b69ec34a5c3708f611fee24b45578fe9291e31b294bc5d50bb6560a946c75f201e304428685e30a6656442f1870f0cae48dc3708395251a0da41c28a5f053208d4a5588b31fd62c32946c657246e1cdc36382a114be523c58e94832a110a8611d8ff720fe40f41508329292e0cc28ffc36d14bd30463af8657246e304463091ff16313046807875f0cae48dc267928d252e522c1c28abb0c760a6450e8c3b18223fac3319316a9172c9c159836b0dc2145461d85070dfa3fac9bfcdef23e54a5e2ea85db247a322a946c75f0bc656442f18657246e1b8494b937f06d20e149468a60a52f22cc94b537f8c6a178c881859d03a63fdc530836d251b0a6411a94aaa4eb0cf4a5f500f8ebe195c91b8f8f0a1a14cc8078b7715be47fe2f19590a01f195c91b86e129d2467c45687e5201e2c6c557836b29da47fc1c280b50526074c131500f8dc2467c45991032986137c9384f8fa60649d415a900f099e318458c85e306d63e3a93ad30315c22e0c1b582b30bc63e3a807c6e129d2530c8578b269fef08ec44b4f6391562d2e37f928c877b3fdc1de8bd30a662f1a438c2b50dfe47cc8cf43bd8ebe1c8c37087df0a1a14cc43886f10ca22d2c7b18af306d60acc19e867b201e1c7c45687e505aa074c2da85af2772106c7f4949d178a0ef4a478bd11501403e2ea85db247a2f127b1c6e10fbe14345a5870f12ce25a439182bd1ee62a04a478bc5072a08147f491b906520f745d98bab822a0ccc9bd4b4b969653a45408385201e0d1cac08af290e31d7c3ef85330a1a1b845e1937f1696522c579836b067a49d4540867b072a0e1411d88711ec62f14252820528922eaaa45c50d0dc21bcc1c1867b072a1cdc37982bd0c461964a458a8105e2523ca418bc4a6ff1b84a6184cd1765469e1c582b50dfe467c70191f297a319648bc91a68fbf1b845e084cf2b1a1f7c3788651289a2a0ca908bd126fe523aa90c2350c760db491e8fe90baa4ee42da81d325321f644348feb17691f7e267958d26fe2f3c2f186e12b262a0c1b682990fbe523c0e981db17a22bd4a4186f307065482ac9c5e324722bd4ac8c36b05660cf47c7558d8dc22d34a748339298642bc5418bcf201e2bd27fbcff70a7e5632ac7c49b09215466a8c8118ab1b14e4632550d8a0e30fa7fbc53f1fee1b8429c950d18c256342838c2eab1b1d7c32886f1155a53a45ba829906da18e4a478c631fd24ee42da81d304a2287458c84bf180a14541c184a11f2d523e32f85db0df6523aac5c6f10ca216d2ac4cb6729d22a82a57c5870cbe52baac3c3992b0b15a42f24ff78a7e3fdaac1d23d18d93fde3af83850cb21c8c29c95832a1a31843788ff716320dac50e84bf180a145461784a10a0e3e5aa86d50d0bc6440c4598feb185d560e1c28b7528ea31848078347163256061b594f6a52f3fac58750af86d64a5c85754d5808200fc2da54bf86ee49d29bfc507176907960f294d482f306e40bc4f639ec64c34985957f09923e5a807c723297d3d8e7b28f6326fe10748075303867a4c0aa94c67b2a51467e37f919eaaff4c2c8a4557d877a4b12abdc38b2a81465e2669196aabf0af4aaf5579852602caabbc145022555d68b58ff51519496e338864d0546496c35255738e2a13942cd55718bda48f2ab7c6490d4a307e60f85aeaadb17645f5556b8fd62322ab4c5ed0b55559e09f90988a23143c2885565a77216b2288c51127ad40562a2853b1799404e1b7838b056a1c2c80990150e51558e31586d8aac30e4ca2f45cb8cea172aaafc37f226d557616086d8a21b13348865157a8b2455ca38555b8c2a1ae41af5559887214b2aabd11324fa2bb2aaad18b06c22bb2aa9c7610f0155461498266aa9f04540fa833089eb13d4870554d8b320f2aaa5c40b0ef15526362852eaa8f17541e385acaa8b033c25687638ec620baaa1d0b322d555061b786e72a8254e43059378aa830dbc37383390dfe0ad485495390ffa4de4434901309b21c62a9fc71509b649c2a9ec05100a6174aa64c65f299154ee19c86ff056a0e2c8c594b107620ebc185829d275d54e645e900d118621a43f883390dfe0ad48c590a929621c6418582390a22485aa9bc33d06722b9aa9acb1f18660cf4a58430d8cbe176c37d85bc856f0c2c18682b700924b540fc5533a1be06faa98c7b7037d4c1604580d1260954be8e38116aa5b03cc08652c981e604bc964552b906620641e554bf8b1a535c8c086550cf608eca5f552987321d4a886c5872219549e3e88768aa4b)) (q (ReplayFast.packedGroup 6 0x1c52a90c3852071534e90494d2a0571c94338902aaa231cd48a883851926518c562550d854219fc3ae838d2412540432b91510e6a2c9c1c2926b05322982904c38d0df20cf4159836b24124a7ca71c7fd29c5541690486bd21c22c4ca71c8d1254146d683b91b5119d534e8bb8a60a413185490454c387120e348dc8c9aa97f0dbc1b58b2ea96f19141bd9454a8b719c4a2d54b5816a05faa57c0cb26d952ae2c3842b2a2552761b7836d1585525e78881691ddd4c5e98183470dc2133428386fd29623754456887111420acc570528d915a52c2934c56729bd42bea70856328b13e3e2838f9c854346fc15048898ac61d2a1e8d29f11850a861e8926911123e3c85783bd054142be9818b2f18d2327c5c584cf29d242ba7c7c3d1077a229a150d1511f1e0a82444d26907a21c9c1b7928d118621a498b8888a51b4de429d863718c949a6a8083d1077a1b8428a8889099a141c9348e3510e2229c5c552698a0e13341de86e106de404c7ce837f114e2e1c539940d291e1c345c24889a4d2310a416c36f0dc220b44444e0382ea39221e8d1bf07a24a343268e03292e1cbc35f940c98772c3c61d94631541525e28a8b2f18860cf4283925b068e2e2c1c583991edd380e1e8928d0a2a1934370923718d2310c26785071c05441e2ea91069c07193491b88a7073247345c58ac30716380c808548b96322ab4a318c60a51b46fc9465475872e4dfe387874ca51b0f44370853b185e13348098b7524b71c3c1cb91089113275c4ed916b22422ab49618c6087a346fc1e84609aab622821e8c6090eaa0f44597864d11122b0c05a836b067a1d54151823b04ce074c85887eb116e52c4621488987a21d543048b2f05660dac63484cf067a1b8412283870a2a310c28386fd26fe52c2304d1bf0c1120b6370953916e91826370860924d21334809853b16e918261b7928d07a21d5437094e1072a15247d3947526f2181430386090a76499492d8b19180a30bc85f849b0566133437e80b908f620b44445475918621a49349317a9620cf494bc53b16314a368df83d10eaa1b848b588bd201a230c434824522260e1c946930329622d9a946c6e122d6230c434884106f61c3ca7083950a92145493484cd0a0e1bf4a588def09fe0ccc8708115055e0caa934c53b185d0f468df83d09ee726e45508f73187547361bf9038a37f159ca7d518b886632ec722908389a61354a928630a01f01dc020803b00e24d948e643d18eaa403c84183d118d1420e80787550cda1b8429d926522d6230c45e884110d240348898b750e1e0e5c7f38c2f0a92133428386fd210652c28c3c64d096e534a841c33324d213fa7d3c66d0ad212dc84143d1899e1d5439186e10a7649948c38b8b0e1e0af4a7083950a9208d450e8c15188610ac28386fd231613f41e8883f107a213c455852528fe0d648da8c9887a33054621918b0a0e145415e8e03237e32441e891a921723e9a8c5c3dd07ca462a8dfc6fd0a0e10ac26786e10c8246fc4558feb28fe47162ec8c98a37f20f444284fd0cce0f748c5cfe91931461e26787550dc21bfc19c838b056a444ca8d87fd0baa1fc43848309193207d43869106a01f0dfc81c900ea2eb1d9c3da514f896e10bc2305039854653f2749c1151d25403e3aa8bca9ec30dbc5c54f538de2461a75fc57d1ea53a4e1999038991b0ce41c5919f186722dc3b883b0982303c4093952e957b0e642b4937c9527462c8ba919e907352dc1db45ef950629cca3a8aba877b1d7c37083bd0cae48dc2f782a10de2423c1e7902706d220e43878c110a1a2a4c19e853305660e5455e85151baa30cc946953498231c3c6328b2b099e0cf41598395157a1454a8686e11baa30fc37e951490731b8441c850d0a662dec559919f22ea444a41cd53716562e1c55f86ff0562444c270d4cf0ff90a8632b923710720a84549853306d631bc55981db21621fac45b953485430a84270483989c2195c91b86e118ca2cac64684cf0b0a0a8455f91bf06ee0acc85887e30efe1bf461f42a18cae48dc38783850e6e1b1c1ca82a089c3195c91b83472a6e20e4549836b056613841c2853318de2dec559838b28c5138628686e11b9614cc5bd919f1ec622b427094b4952714cc58f48398dc231945958c8d170e133c2c2950d1ec517be3af8657246e110c3708c110de2423c1e7902706d220e4549850d1d2618ec14c82350bde0cf4159825103a616bc2ea871f116622b445b87db1ffe1f943b8949906ca0b5c1db80a3029e0424437c1b902f517be370850d079e3a4ca47870f29aa1634391886f06660e54820853312362c7491e82050bde3fa2437c2990e1e53541e78395157a145479f85330bf6246c58e886f1fd228748ac4e938a1a1b842998a1d15222a7ca2c914f15612af69b38ebf00d60d3a549c4430ebe195c91b8c110de2423c813836910720f3c7498a930a0e2a8431d8235185e28745fd9459085652bc61e4a93867a0acc3708a930c760a6411a825103a616bc2ea871f116622b445b87db1ffe1f943b8949906ca0b5c1db810b26092a4e50e8a93154251648a78abc9d7f53549b3930b2a220d3c2d7813f258e07ac16183309d27110c1b488390dc23a4c1998ebf14c2247c38794d5079e1634391948f16520e5491e82051fd241042f7c5ef06520b0ca8291c49d273a4c75fc507161d) (q (ReplayFast.packedGroup 6 0xe3450385150e723e1428391072a692afe33484252415281e2f7949d05421b845038abf15062b0c539864328b92afe39c875905421b8455f86470a2a3e742838c4328ba2d9a55fcbd7169a1914a2e4a078bde52741c687390eb20e4c7c345ef940e461485885ef164e0e2435e86e1071629cc2b3875116ce17943aa8507170a523c5c345ef85420db41b58a610de6409c39b85ef0c962afa593c2a10cf62c9c5e98abf204e17ba5e9c67b164e1b841508bd30d7a145461d84cd0a0e3e747c28def0e924044813947117060f641e48f8a9877562461f4b278dc20a845e9815f164e0b1c28a931718752f4e5418b4d29d2546c9428bd30baa0a4c32587550d454616503888721632b148588b31220f1bcc38450b185422f64435902719252c9e3368755164d3e3e19e928298cb1bcc9404a0b8a8a2e2a503ca0b140e52746324f63a01a49f2632c6e10a2a15145618c43171613342838def20212dd6336875e9417527444387590a2a3e3c6224a0785421b845ec8bd7150645ac45e900d22262d34443c6bd105b159ca7047df8cca221a38dc66b16e91c2638487328d7b1af437c86e1071a48244168a070fbe0da438d8b191416133c2138ae12a0a0abc631838514c1318e11a8647241619941c98b2923721c44102923d023e4e84194471b8e361f7e35e882d140e14e43ef4bfb847e18c2593d0190c9637e43988f910de60f245934b758bda50fc2d64b4b818a0a1a3efd209071a2c6437987df20321cc4630864b0cb231945a58aac8fbf48243ef8b18940f48241508af507060a849048af50de60e3450390190e622f3c325865917a62a0c5a5c29924d5281e150920915ea1f7e37987390e131d7432587368d7b1af463582a10a722f6235ec6bd105a247438488a7140e14e43ef4a07870a281a38dc38310591c2632583830e12454439786bf111e0e2429c82a115ea2f3ca31838515051c263258383114e4c0c1b486e116ea2c6437f838b056a0e14a458aad0de2444c3fe87e710d242c416b81d30b5e17542f6871b18c6137438446bd905a1af43798b4b17f537e694783db082e1a825fdd303068e24747b4949506d62c3a5a5c91d114d1f7e15087df17a51af6416891d0e62192c32c88a7054240645038b4b0d7a0db42f78abe8d7b0ad41c586ff099e1b846fc86090d7a1fbc40488ad162654ec8898abe96970a8429c8b4c940f2dd455694e918c924763aa83bc905b0a845e5450f845a4612150c2a1140e0e3c37c8b4b06d220b437082b52a0a1334a9a42a196960da4883882d123a0a845988b8d07165444150891d171a0e2c37f882d16620ac428793030eba533c3fe95552226053c5628e4520552d2e883850f0866195c41686e10e6e1b1429485491696281c43085072a692d2e883850f1022053c48e882d05421b845c68f6316961364549450f854220b42878f6324120a8441691070a1e3d8c503838f06d2195c58c950d056a46d45958b290e6e409c35f8b270b0a2fea7b1c36b16612d2e150891d171a20b459882b126060d1c3708dcb16963d8c3f184e705ad143e41686e10a1e1be4503838f2412282e58c82b5099e5412503c82d123a4824570450fa20e2474416930305421b845058a0716622e3463582b30dfe0e2c26786090fde2024456951106161d74a7683b1233e4464a67867f01ae086c094850f0ffa444c14f5107923a20b41a3930305421d64a4a86e12a6e441aa4ac507252f14547bf5107a20e1484150891d171a55ec6525107854220b494b45118a22467a5fdc4cf06721be43709495286a22b40fa9107223120b65fd82a10dc254043ac9581099a141c28a94971059560e2a494faa92f38d41c68871292e3eca416d5810a2a0a84a8087590a0e38d4266891d0dc220b4438853b17155606a808bfb123a1b84a9bc6f9071a2d9c62182b506de5456903945c905b2fec1c69501123a20b4634528d899a4a325fdc2a1123a2e341c59501194a14ecaa0491d923a0e345fd505b8c76416a5fdcbfb0a2a0a846228b3122c6195c7d7c2b306d60cf437e8507099a1b84a5888ad0fca228485885850b0e38d46f781d31926326c3ae872b0bda16ba48ed5151f5e54dc5fd86f90cae0a840ad8cbb25761b142a4872f0e7e1d744678fff12393ebea9b8bfb2a6a141c26686f92a2a145415092092a1a3ebc595553797f60a843708c451662133437e833d06d60acc946d28d0c133ffc304551597f6145417d82a10eb2458ca9a85071f664a5ca4bc43302b652bc2965297a2c6482494b8b2ea2c71d6428a86e1188a2cc426685070dfa0cf41598e352a292feea808bfa9f5f0e4c7d785492a6e43aa7d7c6710e7e3ebc468856b108210bc06284b722c6124a5fdd497071a0a843ac8bfb0a0e1454a6954af834606a40cb81ab1dde3b7478894af1d052feea808bfaa1073914841852e97f71b84a4b838d0df2310c1b7853b17f630ba7b9c39328fd2fee4da872502b632ec95d86cb0a92159439f8bfb119e19a43b694b722423dcaa9bc42f096e42028f0d1e11935530e2a4856509fe13f460b811507ca530aa4bc2a1188a1bf428384cd0a2a1b84a808759194a0dbc7ce8e3506fe2b148b588c310d24384a5894d306b20e8ca4b54d387263eca48ec4332412247c48e86570e4219c48c58bd1029e534aa88c6572a2154d69048b0eaa5f178c938952589ca) (ReplayFast.packedGroup 6 0x2c2c8b98a9b06da54142668c00a2e7269c4d582a322e5228ea8388a2aa8f0dac16a54b786de52daaa0c3bb07a946c67ff884f236154fe05988d110d254e2993c197264d4b3e3278671259d54ee1a38b2306d63da2a9cc50d0dc2467aa9bc66f092554d62528686aa5f14fc545519d8cde467293dc5ab24f649e28d8d1b10a49546e3138464aa331bcc39950f1825a5462457c2350c762232451c391056a0d9c45790f10ffa183445152af8dbe4abaa8ac86929c5544e2548aee940702cc28686e10dfe0ad42a984cd0a2a280c43151b58cd646d28d6c6592359532e33e94caaa23401c9ae550d881a1de2a76c3390615536e11d867105460a22a69cb1311ae200442984d10ab21d0c307c60f0a49533e317828aa96f1bfc36e94b6a4ab071c92a81e0a997031414554c5829e14aaa61c50d016513661b486e107221bfc15a950529c621a437084d9233d52ee334855d0e8552de15a83912a2952be11d828a84bb188431386a284af095c12e8630a94319ac2e7549f87ba563c343549d8276048a0f2c6f503c9526e9039454a92f1b84a9753a1803a4e82a45c563087253144444c178cd6305aa3dc11300fe07baa3cc1f50611280e4688e3521c10576501815ca01f1934807543f8cd6221a807c0410076453c80753a180d6044a9a6c22d206d4c5e027804d03594a9e35f94a0a36b19242f691b4a53f10cca1786c50a5143c61c882b50a5214bc2a4814f21e21cfa648cc910b91476e35f888ea38b08d426251b5aaca173a8b0c4250d06458423c471b8c961bc438d518b82b6144260bc649182d461620f84c0a16708d41ba877d21660d7a8b1c5e3254e49c2887c425299541ce3709072a1e340041b3508b8df2422a860c58f0bf238ea858d10f224d172e38885caa15715242964fe58cd63ebe38888869ec3141c26686e1107621a427695471fd537e62a4873e9923178c2c286f90dc2234c468910310d254fc8704c65818a19f48408c638c5e0a32622d00d10c9310e37983830e61305e2f686a2975b19c4392864d23152d3631482688b5b19242d64b3185665412594c64f04cd2c3e1008328960f3fb480692a0950717644544a078b0e544a501c62920fd16fe33285be9403178c64548878dfa141c266884110d213f48b08fea8efb0dd48ef46bd83d6526ca4f42c58d86163481982f0852b280c57a40b38a2a02cc50382950efa4c5c6224295940e145414a82c50cb21af49048faf18891af614a91790cb202cc35e8b31161e1be426685070e4a08eca878b070aba4194468884109fa0f741f28fe916510b1650385150166458c3ac9535071a141ca6942ab819a4d72150c2c3058902ce0599239052902ce05986e105563d8415087590a2a0dbc5008c4285430aac28a836f18861334283836f01663d8414a86bd05421b8443891a70b0a38d43a4947129ae3242155c0b3052a0dfc44382aa941752ec8788530910f145415086e11416151462184cd0a0e37bc43842ab85422d341c582aa879b032c0df42ab8d7a14841508b4d2a822f5a059c2952472221c3ac82950d7a1c9415086e118c62eb428a80b31506305c1e48c43194a0e3428394651f86327c947864f1bf23f9433591c481670dfc15e94db226e46042d5865529ae1bd4a6a871106820d0c1e686010042021415580b298c70a541bf88870eb20a8428a8f9d0a0e310c2a28bb4987708eca3d4c17854215145d6c36f17ad2cae8bc8c6495070dbc6484a618c5e10f421f932f005d280e59584a1160d280626685071c6a21c2435c5670ea1157e8ed855e8bdf222c3ea4511887221aa270c64b0eaa1cba14ac5ef052a0e0c28884e10efb145498b953489c317bc14a83830a224c0c5038369158a2e34598934d2aae0ad437f84e08a231af40ad8511071a14443be85ef052a0e0c1b49535099a1be435e82a10dc2482411a950515ea0abc3238c63157e108c583886b8aca14b23bec5ef052a0e0c9048a608a2317bc14a83830d7a281c1b4872505422b145068bd914122cc411a8647067a0acc4358c930ca245443ae86712ae2326c2c386fb253e1ff41b2814f2106108c21c877d0cce305a14ac6bd02b62eb42f78c3b140e0da43708a831402280c5c58ca5071a0ce4a3c9285100e22ac14b82950a220ec2541cbad0bde30ec50383690dc245ac855838d0bde0da45038bad18761b848b590ab0df222f47f686bd054246f42a48a82a1571af429086e1171a4d34a9c4bad8bde0e1c35e815b1759305685990c0975b17bc50383690d7a0a845d690ab17ae2b0c6528647071a08d455f9559182942ae5d686bd05421b8485586f9150715142968439150542ae2f78515140e1d641b482a10dc255d462288c3099a141c37e8eef1c6a43841ac94d2975b17bc50383690d7a0a842b28bad17ae2b0c6528c150c8e0e348554bad8d7a159415086e121621be42a28a8395062eb41c68669296d42c615e85ef0a2a0bec503875906d21af415086e12aea311446184cd0a0e1bf442094af29863eca855c235157d3e2ea528f6e987f1d548a84c3b85422a0c2a28ac2940f281c35e8b758732056c8554a0b94162d320f2d4d503c92c9e7ff955b06911d3e3a78b750ea5281e2b386bc8bdf17bc39c8a07241230ec59385150e121bcc98b8b0e98770db48838a60964f0e4c5934bd39e8a0eb47b24b85807e00f417b4b278bde))))) (q (q (q (ReplayFast.packedGroup 6 0x5554aba8c66aaf71504aab55758ace54a2ab4c6bf1579555e3799556a38f03c409391c6a35f19a4212888d0ffe234c8d7835e9417056c50555579942555c29f8bf2aaaf555c36294b6aacb141462d555b86de4482aabd5550de632142a08c66aaab14ec3798533194155363308740aa77175c7de474d8a76321a3a5c5690e951bd637a953b0e9a15046475543918621a446288770df61b6c36386bf0b7a53cc38b553f8ce240a2a9dc74d2a47150405955098d8e1afca844c15982a1df2a8cd1b90b8e3fa2a3fc3a70d0932d628a8fb2989b159c29d8b768e9b1bd43798c4d197232d435f95190cf651fc3a655198dea1bcc6268cb90ebe19b465a947f0dea1bcc6268cb90d7e1d4c65a80b30ace14cc639547f872e5462626c6f50de632d4a8c86f50de60e4c62686f50de632d437c80b30a1a1b6c36384cd0aa63a4c46890a1195651fc8dc88ab022a20f428c4e938db61afc420886909fe3a4c38c551984722e52a60c6350bc61a14a60889509ca21a4957550f8bb6175c65a54978df2525a2b1c4390ac614a2a83c0e9055953be2388ed6a75b107c9d654e5867a1b8c38b54d7887222d2a62c50b1fe152ee14c8a5ca96f056c65d54b58d964dda9d1c39727451cee37c873aa92b0ac437788a0a8e7074c82c5471a03e1172868c20b21a1493e3d387cf249d51467ac8e9509d23d3a8b2d1450bb24592a22c3a51ee14e4e3ac86a29023056c40852bb8a6602ca958c42f096e1172846c4b70cde423294fc1d30baa4162946c1930515307e3248c170bda307a7fcc36f1ff149e6aa19112a4ef08ec151837f24f149c62689012a4df416496385cca4ab1b748cf88ad1ff33ffc3b68ff9215147fe1059254a183163486042c58daa0b128d1c6eb23454726203954c879f194c1e751c18e4a543a814c725205146ce38194baa34f1bac8e045bf8e0216fa8a7c64d229d2f463908bd0a2e71594a9151158c8246ca844c10328a107360e6939288cf01242334ea780f6132271ac07b0c05386e32091b303b64452646c64d0d452fee20e84c0962f1964a2242ef84560bba58ac49b08c52c46325923696070e0ca8c45018096011c2804733899e1cca551c65129a90576a72872502b92a4e2728ea6951f1dcc1af4a6580f21302501c5d920e649bc83a48b5818a058a44bc53f17ed22262f192af25361a0a30ac65f0bb61852341c663094a1a0a3f6c08f242d1dbea80908f03d51da642d87688c2b4ac483a44df8eba454211cc8b5056a1bfc37084df111202cc2999539115a08e41b5836f06da225c28a8339071622ac3f6830903ea0c2c286876f0cda1c8c50185670c29280e3708889016608e41b7836d0a2a14343b78aa9099a0e648d346158c9e185245ac515016608e41b7836b0a1a222419c86e105f60d1c58a8dd5099a21c230acfff28d222d426688a10b0a18542c18e2f06ce154427d814f1c364aec02993b923023074510843917f622fa45ac9cf139a51ca44bcc3716462adc26688a10b0a161c639956918f5222644482390165222626f876f0c961d541b487348edf1b8426c86ff056a02cc2869539047222ac1b7876f0eb2145462f8e3523911dbe26f864b056a1bfc0599539115608e41b583690dc213648139237166e16143bf84cd162d1cce2668c3889bf0ce417d888909be1ccc059875f0a1a54e42998239116622d4441876f10d60db41b783690ebe54ec6068c8113de27ac55b8663094a1d442a4858107562f2c34392c30c6a31ca399c4df1112136439980b30a1a54e411c88b506d20dbc1b6876f199630b456d84a51406152444b4a5d8c724222501c581037214fc5fb88a382b652d244bc36906d62d1c52b8a5528e251cc11e81e3112e2fdca6b927719711cce26f84d9016614cc11c836f1911137e44480b304720da41b5836d09be418c80c87350e6619643798a5d14ca296c93b8a6289bf02cc11c8369204e136419c953915260dac1b68a03115a143437086ff056a0bec26f84cd0a2a22848d385851baa1d241a3853f253e48e454244df816608e41b4902709b20ce41c588892a7222cc549836b06da280c881850d0dc20bec54787490a2a3dbc8d3853f09be0d1c45192712a022eda547d0270a1a4a7c25f8515151e48e41a38b11160612947bc4a8f951e2a94551927714fd2a4e1b4836b06da0ef4501c75d0e121cd432c86f314d5222637086ff056a2224059875f0a1a54e42998239115a0dbc50185151c6a22842668c370ac61d42501c33907160ad437f80b32a7222ac3f6830903ea08e41b6836f06d614cc44484d919122d1c56d946914ae29542b2947291130e2c19c84d90dfe0ad417d80b32a7222b47ff91130a6608e41b48888847314cc15a86ff07160ce4a9c88ab0fda0c2c4568fff0a1a1b848b98c8d15260d7c0948239242d22268ff87350e66280c32c86bf0de622241a39495155547fe7ff86e10eba0ef421c85630a5214b4265814f29de22828b9c6e12519280e39a87330cb21bcc1a38f6906d647fa451cbb92a022c4226cca03114654fc43184d90e7202cc299855324121c243798b0c94071b84a9f88630a920e4437f873d0c1a184415a80b32a72143445688711ffe132ca628366914752dc45187390eb202cc5018b0b8a6630da451d4b724121b84a9f88630a920e4437f873d0cd218442e484d9056a228c3108439184e) (ReplayFast.packedGroup 6 0x27c11a8b171581027e04e8ca3013e20041c6835f06d60db459691ad1581027640081d1165a0dac1cc809d17120d1c8898f5f070a2b0204ec1d1165a0e6404e8bd50cae19ec1b5815f193a226c3ee870f29c22874609866306a22b0411a863b2532518483681d31ea6323a1a8c23b070a3fdc847917b207a1b1c968409d83a219ec0af8c9d11360d445c48395143a49a46098c412976297456082930cb208ec1c285a10512099404e903c86a320040e88b2d22262b0417d834706d60e14a7b41d1813e057c64e889b100248e4560823506da0d7cac98c1329761c6a04fc80105662cb404f835106aa0744650917724722b021abc53917a907461b7809f813e0d5c0af81d1056a2e2435c8c9d06ba328c3879593182655d43318f8d18cd0d761c6809e83a3327431d86370c6a18e456081d11941027e358815f193a231c35b8ca310da328404f86190c7618d431c8ac103a3323c8478bd4813f0ad45c482b3165a27fc4fd823506ba2b0433d839516560e045e881d1013e3b9230cc6b71946231c0af8c9d0d6221b465082b517121ae433d880f15822f4421186190cc62874609480f918e057c64e86b110da32841598b2d05ca0abc40787dd05324a641d781d306660e0c178486d8c6e1ca238dd50117a91ade35b815f193a235482e415f9f263284764815f06d648e4596415f9f26328476483850c9e2354400886d04760a8ca90826517aa074c8d38c8f02be49dc6518b2d071a1c6c15992a09f273b2440088c713fe27ec1b78f932242323c93b8b2d056648fc1b28643029e2f545d6954e9f270dbc76488c71f264ece59692772242323a7c9c60b118e48fa764cac11d922b0440091131712231c4538ca3071a49f4a008b2d0d6245ac650864b1885047e08f8c669d9320048898b8911aa231c7648ca30eaa1df46504f8d88561862764c38d2882213483b873d192e19a491e8c130d3231042ac917318cd3a7e1c6884c88830e1491c944d165a0dac62085151f36139c2728e9f1f1a410c4968ec909f23e4a1e0c5d30b9a0f04a2b409d8e1e1c8c64b858d13fe27ec33d8395114e538411d863108820a44a6d809d27661d7c37881a706620c9c150930b2af9110633d858d0e4608ec3188c6709a207d410094eb143a319c22095958a76423c65054eb8e0e27fc4fd8105087653ac6098b2d0cce0f9415986ef2729564e1c59591943a2e22ac7c22b03d9446ea808b2ca0af415c426d4410e7d183e7f6884d09a21564307911aa937092c66c50538cce414a38dc6f70e021c6c64b52e78e1a31049738c96a91b025401754418e063102a00c23520cd421e33f875c8d5f1aec35786110c0a421c1af46b58d761ad4357836f071a481ca4d94410e51454e2468286981f530c651850518b9047e38886752a7a08141c980c522e6547c143811f202d3006172803f007a0bd23a7d0ed181d1bd61728075007e00f4039948c83cb10fc21981e48de7199ca0042e598020b921b1c54b0aa22d72172c2e50166563c17283630de61bd450e853304722dfa37ad58f05ca1d3c28386f50de61b6c8a9853318f64a9460651538a660b943a786f32b1e564437e9593115620f48a983dd2b1e1bcc17282391fd22dfaac9c2e50e9e1bccac785070db63fac8cf85d5247a2dfaac8c54b0aa23032ac7c3632b1b1afcaba474f98021d3c17286f32b1308e45b8557b84722e82ab9c04921a11d3e17280b30a8255cc29983630de61afc61b85670e9d55ce1ca8362a4ab0dbc92a52a58dfa0f9433392a4a0a31bf48285557882a0fc28d5c64f23550d8e17280b30a820d8c37982e50166555c2998c88aaaf0b9405983630de61b14a5b8896aaab08e45c055198c5e1172a60cf4f0b323c5a98fc6fd22a52a0e11c8ba890cf41cc433889e86c70b941b194c115063006a9182e495072a0c3629377263e1bcc600531f85ca4c7c1b154c18aaa02caa3fc54516a1227e2ec889ea097412c840537b86de0e34a2a531f8aa602ca541c2e52a462a0c1b182e50a9e02ca952c5d925492a0e37982e509b22dfc363838d07262a0c63d95091fd246e419983dd022a4dec61b515f871e4c7c88c4f738c7a1be433085e31d264484a60839d28c93a4e33086f9118a230c45e888310d23fb4342871707421722541ca8320ed3146441947e86c70b9437a874d05ca136417286f90dea1bcc35f8c511d263dcc30f8ba12a3223441b14f738a0e2dc2749cc5105ca1bd437985d9214223444348feb16e1314617286f9071a46f446888691ee6457c3798c5105ca0e348de88d10df20e4c749515f8726457a7b9c6db0d8e3dcaa8ccb9d287e2dc2a79c20529b51d3637c874ca5ab18f437c85d92142234c468910310d255ca8afd0a115072344434905505ca1bd436386bf150653cc8a24e9385ca141c2668e928e9b0dbc3a64e9d8cd6457a3a6d121117a3fb41b1461f8df2422c8e992ae83fb4b540fe4363871a1cfa174c38d05d10b96abd95552aae0d8c172874c85d31d0439f86110c3d0b96aab86f50c7a1b6ca2e82e50a762df2172d5570dea0dbc89088c522060e3431e86db20f20e4c37a95570c7a14ec63c86f50db61b1c91e85d50b365424a8c82e505d23e142748e9c891718bc2458290ab030a4c146554f8a76319a1b1d55706de555437a86c519460e341b1814f0a8a32ec5ea4503aa9e140aaaad57b0d7e)) (q (ReplayFast.packedGroup 6 0x286c50886e1291d2e262be857b1fb12cf6a61871896630b8c1a24b2d9cfe11dc7e44b2b9fba3f4c2388e8695833f1479a85b90c023f6a55fc679085e1262505c66f00a60134217909693ff1bec804473b8cd21cea45ac6730e1a54f223fc66f0c4211fc35045b5a10216d445a48cb8dba18dc33086f9119627fc1cd839d253927fe46586dd0c6e198437c85c923ee314446948cb8c6e1b747499378918f55ac16c48af9342267c01748a9a20202f244dc45108ea4852442c12d242d21361d583a51f0d20b618181fa901f014c9f047dd8cb21cda26fc09d09be150466344df98aa13343ee8cc90e06137c65785850dd620b459e82b321c22344407482d8fba0742407c80f0fba332462a871b18fe41942b28c24901f1f74664809d18aa154c28a85050eba3f8a3eec80f0fba053c38d8c7f0866159c296480f8e3631fc2b38bed18aa02743ee814f0e3631fc28a8505105a20062348551093e12fc7ea47dd8fba1c6c63f880f100220b6aac8c2490030274400855118a9203e38d856718fd200604e8c550a2a141477547dd8e36056c63f47d5871a49f238dc53301391ae615886ef066a50d235bc70329a518460ad852c86cf156426894d323620d9c46786110e851ad621792348c3341dc83588a88c0f1f9ca7145b588220fca298c5d511711316383905286af0b94392862b087e557208fc7252ac614c204ecc4104a6328437384cd06ae094c650811f013a319c3af90130cda49a45c44253813a319c1298b2d247254041c1923715822f5481386210c9608d46478c9d0b0a056c288852d1882304c2b38663221e328c469906484a716d42628bd5058e0274633825315820e14a26946f22fa02d420b83d7005a08ec90142538c0e13145ea835724fa0dc43ff8b130fb6220c46b861919461d5464e825328c2323a129c235013a319c219865705324a6412981d30146416423185d5250d186604e8c672b062132303c4c517aa027463383570c0e2b0493e863b1626327446b87551946560c74f4607898a2f5404e8c67070a2042262c5b5098a191c31f8ac1289a323a2dac09d18ce0e2c1c68b89105a328a262c2b3098a2b041b5809d18ce513464783c922f61b6c362838508860d5c2da8c130c0e328ca238c9d097e12847c18f890e92282a303c525188116d604e8c670ac631046518525899a1c0ca8244c5888602746338357046a49f41b887ff22061f6c4418525191e1bc432884c519461d5464e94bb2532304c0e9856320b253642da44c5813a319c55f84c48a4b076c8d144418e021d0a0f2c4d309aa18840f2435786ae2cb42208b031941110608f809d10d6319a1abc09d18ce0d5c4358ca286af0274633815b0e720e3408f8ca1162e14446208ac1182649f480091b2813b310404e8ca30a763284268870306ae2b041c683850a722f5435c9501285e2cb436d8b3086af0274651838d0ab214ec6508e9f119e3ffc93e8b2d2a020d5a04ec09d0a76328432b8356813b14ec650809d10a6181c5608619182610ac33d823b0d6a0d5c91c8c4109a2155c292814f070a3fdc05a8441207a4c9c0bf46b586ae181caca8ac08c3319e429d8ca10d6e1d5464e8607158245e430c8721143a15a435a8b89056a498c55e80c504760e64a248bd50dee1c34973828d188207d431c8c97112a0a4c268949f27291ae61b5911a8d6f181c560853b162e3282357c5690ea1181e30c86070c2610ac6098c41099e4044ac84607848a186429d8ca10e421ae430387550e3632743ff911317121c3c50e86af0b0a161c6478c970de251647f4802d07860eec8d494888d5f18ec11a86af290a323c2ea85d7247a325a303c2350c0e327431d86b7111a1ffc88988a717111ade29d8ca10b0a4544647460786da08d429d8ca10d6e496c2c285870c0e2e246478c9722261bc43b98c1e8e37220c3ed836d046a1d5464e863b115e4a64836858503a6175482c8c8e8d6f14ec35b8ca08d73183430c853b19421ad464e86b78eaa496c6208b8909a2404230cc61906ad1abe11a836d0d5d1ad6331865f1826561c64b46af910a52143ea85d528e64a6230cc53b19421bbc88d45a18b0a18f48379120898b462c609435d8b1e16342ff41d185ca0e0c384411f93fe27ec08f86430c7a19145ea8c8f158207449618b2c83a3047c305860519460dbc2628b89071a1ad431e8c8f03a2327415986e92a0a1c04ab88c96823f0dbc651838d06ba1684560811f17120ad4859411f99460d743348c130cca325c35781d1193a27ecab8923d191e3104372870320ae54142ac82af023d16866518665192e19a460981d1193a1c9c151823b29961d641028c171712323c372945c86bb074464e8ca306a20d7445e8ca31fda510439e435d846a2b0491f93b283a3328c31b866103a22b041aac23506ea0e341a8c8cb06a21ac490243518e7a1ab446541d199460d445969241118a22f44418fed047607445c486610c6e0e3483b9561192d0d4665181d11712198431b89ff057a0d44462888306aa19542d585d52af21a121aac6371946198464786e528824dea1a8c3512ab6323a0e8c36f03a10d464ff89fb258615145ea41d18cc21c141c8873d119e1db49208b2d1ffe057c560863706fe234c4418a67224208cc93d8c8e82bf0dd4a09409d813a3284463815f193a027e31b836f1ff9027604e815f0eba) (ReplayFast.packedGroup 6 0x449c8d8862d0b1a164c361873707062cec0f8946303b60cf41c48d8320ae0a241d2930b03fe510c64e4c9b813a176464d4f5f8c3a0d043618e930e6e163c8bc85e10b1a164c0ba8383167607c40ed8d831aca0eb42bd8d852afe364a749c58d192636d62c68a2b144e3e0c2998c7499cb14d48294c678d4e16642258d908d4f33a42288e0e868735a41248d6e86831d641a083431c750d061a08c67201216342c7859304624c042ff8c4108421a9c8e793330daa1b0c80e92148d4f08c462086250c3a1d6435343418b2616346338e93068233940f682e123564022672cc671d260d041a1862b0b1a18742c78f5f246a47b491f85ff1882106c2308db515b62fdc1b68ce51bca113c6f64db58c561874230858d0b1e0dbc6c48ce51bca37b42278a8d049636d49998dfaa47f33cc6ca8df7049e0dbc56d523598ce0d0c91a87590b1e1b0c91f92571c7548fe2c6858f08324e4471d5235a46a328c97652358eb234da90ad2eb18253d7e749862d0c3a0dfc1354d37a5de34da749cc67068618b430e92d326024c2c749826b04ce08b484c91ed029a34d471984e91ebd3a4e1c38e9322970dbc6fb5061a02a329264eccd91ad2092c6b24c6798ce418464e8c9726a20d0c80486d50d86360417a921500763e0c91a914b168e29ac59280b50a7a2c028a5c343193a319c8308c970daa1b0c80493511b020bd490a92350076164c2c8914b218e02bc090802ea29716342c78acb15a22b6c56c86fb229548d61228386a42b327436a86c320120d0c9a88c6720c2360417a8c970c5a187413383869b03325c316861d007a05dc7c18267242a360456d52159b8e18ac30e9057242a370c66f869908c636f4228901517ed48561d6949b1ac9431e369862d0daa18742c9859104ce05dc057816f23ad418663383432012431c8308d7d0d3635fa830d0610752376488ec69b1bb9431e80482a3193a4d4436a86c3070e300417a816d021e05dc88e4c67993a402463382a3218e481636a86c3070e43360b982f4a18f402463382a3193a0d0c36a86c305e23a4c1b790619bee1a6c6fd4e938b1a2b6c7498b46a0af36c46c2824b19c13a4e82b9060993b402464e932925e228a264ed0090b1a164c8638c9c9c4733f468283a91a11327636a86c31c460bcc1a1862d0b1a18742c98e93193a563a749cdd91b860e9c6fb4e23a01218942c6861d0b26323c1bf958f272536065628537157132e62c68593007e089c86681ec98bb36042cc8da2868717548048a29068631742c68cb70baa32e43ac92f69973163462e90090baa0d0c19581411972388c15390c89c47189430e841d1c4532e6152900898bb40248d382a50b1e317466190090baa0d0c8d891a719724d4419592050c4a18743ac86a11d264bd4076813b27c54816647836f0eb237ea711c7590d4131768d38cb90eb240242ea861d0c4a1a842ec858f0b1a164462e836f1bf6323c6cb85991c2e105c1ea901f096e388c1f28c2aa34f469c80451b1947e176452751a9aada2fd28d3c5d51453187431293928bc32b642ec8ad08687175430e90090c4a4e4c65c87590bc2163c89390090baa187431286a101da08b451483431bf528a66478d970b32385c512c41725d90d0e80485d50c3a189435086d50b1a163c361836906f22cec1a18b85010a10746078e368bc340242ea861d0c4a1d64350822d052632e417d858d0b1e28945148cad196e177c2f086dd2346388c2dc8dad062e09d46aa92cf1a322b2c8b588c90ee20dec1998dfb23da34dc0788127022e1ea43bd80cb076d468e36486d50d9e163c36184112269449e52085d914a132e62c6858f197233142ec8ccc86571b2436a832b04e6483288eccc92261446e97d8d64a18f089c15181eca18305c40b29130a12f14d4644506fa95a32e2830c3711b11415e65c81db15b5414e63a8f838b2616447c150098eba3f727fec61d0d8605d439b4fdd8b1a163c2fc8bf19dca2fc27e9c6c90da61b5436786c3031e06248994f938b1a163c03e807b0bf93e3632f90609f13163c2c895569d93163c7644f8382c239127afd2ed1c293d4e96d8d7c9dcb163c71d8ec99d3e178c2eb8cc29d3f16342c794a7196d3a4e36a86c305ea16342c78e3b1b2e377469b82cf1675332636486d504f209d41944cc781ee44c264ec26902e2325e9aa8d6f1ad60e9c6b44c8f8b1a164c12c8c83844e07b2633c6250c5a0e4c970818d051931466be93471ad12b560ed8ad497e316342c78bf10bf2319a5f8cc5117e21d6c163858d1966164c8bc8ad503e2076c6c2833d09bd2a3e11a82b3075a0e8c547912698a32d0464e8c5118ce0e0c3ad4c678b1a32cc2c78c67197d2fc6647858d1966163c65f8c9719062fc2657c2b30dda08d40ed9127223a0b52651c62b0b1a18742c884171943118c1ec4c838b1a32cc2c78cbf09be176465091790706426a5f8c58d1966163c65f8c9d0bf2137c2ec858d196618ac369862d0c3a328c9698b411b2a076c56a917904ce332c05a816f0a5e2fc429e8c8299470e0c650c75721813276647858d1966163c65f8c9789be17642fc8df6991f0db41b78ad522f2332a63fc0ff26a5319e26f8c558bb238ea628c58d0b1e17e2620c41f06b92cee5a28b370bb22cea612c6230c521a8a60fc41d218d16fe850906b0b7d304e059809c97db19149bc4bd591ee))) (q (q (ReplayFast.packedGroup 6 0x1b0c39b8ba90b2e2e322f0c3410b1e02bc5cf858d172e1784513c5d9174d165e1a0895b12be165a2f0c341015e256c2c68b970bc22ea48bc8a7d144e28a46ca81db15ab0e0c5764a29a2f216342c98c8f145207c2513cb3b1bb21b543618df720de0e9c71882f08bc30d04057858d172e18f4372914b06d24484462910328ee166c0e985e1068216345cb8b3b0daa1b0c96f90ff15d917861e383410c5618740bb8cf308ca114c5ac45978a6e3e0c5c040af815e165c2f08ad51fba0a8c6478b3b0daa1b0c1c382f502da05dc0878c010b1a38245139344968b163c2c98221040d2cde80e8d6a95ab165c3ac4a279456295c48686e524f117862cb80af16760d04312862d0daa43a42f08ad5166e289c5a2828b03261d646e34b4586822cec2c7901b058a3d4c902818f218d2cde2cb91a695ab300449a4a298c5a189487486d30daa163c2c9859120360bac1458289018606940cf91d68bc317842cb8ac514521d5a562c6250c3a1a8c5f845e18baa178204dc03d0b26164404d80f9005d289e312862d05120b1470345e1858e165c0578387066a18b431290e916760d0430e8dcf1bb24bc41628267051600ec0d290c68b2f02bc1c19179015e0da459d858d0b2e2cdc5138acb0dda2b542f085d519261a6456c8ac51ba644642be8c3295ab45e42c68acb0b1e2b4459d859303e2361456a85d70bf237622f0d179167617846ec4a278b1a45e459d859303e2165c59b8dcf015e3a7c5a28a27167637646da8be2944f16345158a270b2645e40f88b3b06821894369862d0daa16441628b4720ae0a2c049817702de00bc0d28106968f2cec88e4b458b1a45e459d859303e2361456a82991b6229ac59d8ec91bb12cde11c8b4494d73e4ca5445978682528a162c58f0b26089410340af967602bc6e68de10b2e1b0c8bc8b3b0682189431686d529460bc41628c83251a325a2cbd1270b2e351c59d8dcd1d2616340cd818f034a357464b8d6f1c46023c13980cb1b3e02ec3c887c514d62cdc5a393290dca362493c91d094d71b542c685930d86300417882f3239e331a2cbd127167637341a0862d0daa163430e858f0b261b0c1818d9f040e406c112902f05e236246fb8a6b166e2d1c2cb9278a24f2cec19a8dcc9d27013c0288e92815f02bc837d05322f20dac1b68a6aa0a70dbc1b58b46a013197c3424ee59a7e354c2dc8d4a815f0d042c786c316761b54178901b0c4a18b42c68593015e01bc036804d03da0a2c8bc82a3213a29243ab8ee4815f0dbc80486c30c3a0db439b8b3b0daa3004361926d20d218ac3168adb015e4d3a80ed2e51acd402659d86d518021b0c17980f91ebf05648344e9f866a076c6c24e939a8e0c0c6cf4e319906370a6c7c58d0b2254041ec4d379a6e38626c1cd311ae92cee59d834124a64bb269bce2b0b72369a698cd670b7235f265fc44307b132ce03792ec96772cec1a08cbf1965348e27284eb1a61330e2738e10996f36349b48da2996732cc65b8758997f0b8c1a349fd8b1e164c4fe4cb78682187491b8346996732cc69b4b419c1a16646c74b3b96822cec1a086250c3a32dc6618cbe99cb364c2748d2299871d6430e86c30e6d32fe35194b9028a34da65bc14d06824fb41a64cb3829a2d0459d83410c4a1874a5c86a2995b15ec6094b418b2616345a0822903da45e459d8cad0eae38ea656c5930b1a2d0411481ed22f24b4c1708cad0eb632cc1b78dfa996716342c7906e995b16342c78cbf1966176426f4b41995a187436187370eae2d02656cb410eae0d041c18346993708b426b4c45a23635f25a0cb3b0b1a38ec70b8d970b323a7c6594ad599662b545a04beb8b1a163c20f930e9677163c1a082310b1a47542ff4583a22a311493e434186821874361872f17d62cec6568c9b16762fac65690090d320d048bc858d0b224f0c6098b3b0c5618743618737246e11749798cb702d239142c18e0f09ca389a2c1d1dd0af2160c7084cb7998635da656c6250c3a40243528c13195a38cca618a51149e3e0c2998c86995b107428f814d02963d4a5f5cb3b068245e4804862b0c3a320c5f5869b0d3e304c65b8ad90a7e14346568a8c996f36542c68d8319ca32dc0ed8b4499cb304c2c68ce5166e143419e8e332afe3762672c1db19c9360e30e923699cb18ac30e853f0a1a2c04656ce33289611725f5cc930681160e2c7858307922fd45468beb16021bec93945838b0616342c78cad196e31d459b86fb099e0acc8f99074998715e46bc8c9b884246341ae4c67846231022f0c58d0b1e17845654be38b1a163c8f04b3b868245e464d8c832012163430e858f0d86319c7fe8c930d3e1cdc91b816f02ee2cec5f18e31182614549794be380761b4c36a85930b224264985813f00d60534083802f18264bb405892f317c635dc2258d7299271874361872e98cf0d0464d90090c3a1b0c633869f0e5d319e2c6859118ce324c1ec4be38b1a163c5f14c938c5618742314c678c56163430e858f08c2319c5f1d1a917c5319e1a091791936320c2c68c67144e28ac6728c92990716342c98c829937175480486250c3a163c3528e9319363d7c6c1858f19860d048bc85e10c82449c8d890090c56163430e92371f062cec64386ed03b608d429a91a9096e119461583c7295621942cf4d839d26163c1a0861d0c4a326c7af91790bc2) (ReplayFast.packedGroup 6 0x5d46b9812f27e92e7e2c9858d239e36343f9822d05c2368c28787c30f360424312862d0daa1b0c6f282f705a24cd41228b9f012a357c079810d024e352417c8290973f18ac30e845d29992d66315861d04be2d623f9c2e11b46143c3e18959173e0e743f98d73025e363410582791bfa2fc417d83051a922f8e09f94b8973f0134116850f21b216342c9803f25a607b48e782c7048a33a4916932b024e357c63f8d488fe7143c3e182e11b4636343f98ce916772cec6f2824f26692cee674850f0f860b846d1895921b205a46af86a727611fce0ba8b9f0fe637924acce0f0b1a164c06d80cf01aa03646dc8d0d19d235cc0ba91cf173e37946c687f3848a4cd2170c39d1c1e0b8406d80cf1b7209d4686439d87f2325a170c2e113fa0c5c6a4812712b20bec01a877b0f524cfa170c58d0b261fcc3d4879305c236e413a8d0d277602fc674846908e2473c7068d8d1f12085c70a42e193fa0c4c6fe858d0426363481e82e1073a3792287c7a50a1e1fce5f189fc8a1f00d46d18049167630cc6a481270fe6319c3ba8cc30a1e383a661cc331a9203c466387a5083a10446618e108a1f036c06c8db90a1e35ca663cc331a921e9407886c90daa1b3c2c786c32292384489a8cc3a6ea3832633c58f0b220fe464b8c671c2a100465bc3f31c19325e2c6858f196d30ce64b8c331b7132e606493ba992f325c6fe86250c5a0a4c0d2828a996f4e449904c97871218943168c33051131562c6858f0cfe1a042fc8e14986704fca5c8b3b9b4630cc59d4c4181b206fa619c2fb0f9a16342c78c3300c204bc0998d731c224f4c70693d51c2a10849c84c33862a37f417d87cd006a16342c987f3186638545d38a2903ee071c6c6803f25a60b846f28c411a1a03340648c969883013c63f83531abd30ce62a813f009e0bec02487cd186608c42c68593007e021462083f91c1e1dd406a80db192f33a48e78db88fe708341088db90fe6385262ac13f009e16342c7807d18aa082c10682111b1a36e470a8cb9228d3156063807d009216342c78775174e4e4470a4c33a7d2363259dc2fb0f4a2cea5f1c31705f62cee99f8d4894530124108877492b301240238da3062e35221cdca29073604d40958d731a92013c07b818d12b10e6e1cd8be31676083c024858d0b262fc464191cf048a33a401987750ed643643e581f7001202925f8c0491b1a4c8c0e3913e97c72cec514803d041e0124315862d0b1a164c18182ff1a9237f402780f720d231540d2819b014235cc6868d5f239e04d45f1935d2646464259dcb3b1c2d2f8e065933894530ccc5a38d2b1b1a0b3c0e381312636083c024839b1c2e2cec3b590d10f9609140fc8a291c2a16e470691cb0826330a59dc58d0b1e0fe45d38b3b1c292e9e1fc84011747472c7064b478daa1b0c64782f326511fce2c6858f2666385a1cdc20f174e36340e38bf11b7230cc1cd8d730f9631540fb439b8f822d1c3f98c331ae62e8c68680c919d20e6c5f14c5586060bfc6a4818f1bf90e6e6198d73174e363402d820f05960e6c19f8dfd0606063c6a44ba3986635cc3e08b470fe62e9c6c6805b041e09e46fe82ff07360cfc6f282cf02e634aa5a3cba71b1a07d419e8339196e2e8c8e88d49052e36e45a38d7318670e8c06593391bf92d1e19986c90daa063468680cf1c1e2d1c0c78328974f2e9c6dc8bf181ae034c1d38d7319d22f8e0ba8de4974f16342c98c8f239e379467483a9073603246b98dfd032634325d1c33303ea04549068339067a363465b91d1048a0a5c6dc8b471c1e03546748b9f019e34325cfc62b0c3a2d6622e91fa968f16342c794371c2a17642f18e170d3e2e6259dc22f0d3617f2576cc83048a029256ac9fd168a3744562c3ad1b7129ae12791d0944f083c18181f692bb032c06b8d0292b300f486045e18bb2175c26f459b9a8203dc69345978c4a18b48654341860a350a162cdd905fe36aa057c0af07160b142cb8758858b0d042cb8ba9015e0b1459d8fdd054629f4641837b1bba37ec1d192051afd165e16291790b2e28a464945978b2e0b148bc8c83068229f4057858d172e2cec6ec8d950736076c56a8df68b2f0d042c78b9f0b1a289c5cb42c58682163c5cf858d172e02bc59d82c5144e37641d08dc2858b02bc1c483410c4a18b41628288815f187436185970e5e2cec1a080af0b2e17842cd8dfb1b8e16345cb86d50d862ea456285d51bba4484462910328ee074c86694a28bc3165c1a080af0c3a1b0c1b4873106de2ea22cdc5971bf6165c05783410c3a1b0c2cd872f1751166e2cb8341015e163c5cf858d172e166c62a8ba68b37165c7ee869d0baa0d042c680af172e1b9431e8c8f168a0a4c4ac895d167637746cb8dad224238b410a81c7118a232488187710b360ecc201813501b244fa2cbc3410b1e02bc5cf858d172e17842ea859706d229ac5d4863d224223144418aed05261a6c8048ba295db18b430e83410b1a02bc5cb8a6b175217842ea859706d24484462910328ee074c57682670c561b4c05a816f0a5e4052576c3410b1a02bc5cb8a6b175217842ea859706d24484462910328ee074c372858f173e257c59d86d50d8629f45148f8d222a2e8c57682f502e63602535c5e122f202bc1a08a7d0b2e17542c78b9f0b1a2e5c5d386fb24e62b52514c69b14d5165e1a080af0c3a)) (q (ReplayFast.packedGroup 6 0x2e8e2c68591197e0ff406784ad105e1e349c24b3b8b1a24b2598c30312812bb681d90ea958b38a42388e1e94b7354452d84f309ee352a52dce1d09f6353a4acc47508ee3862353d21901491a0606893ae86bb01b4037835c855718ac30e86c30555165e8fc8c990a6631ea170c6810139001617080051a5600f4315862d0b2e013c07b8191033a06a40d390691ae637f40508177073e37922cbc0051a56163c2c985911a92165c6af86a7010201fc0a28143028e0fcc6e892e11ae63844706820709f2368c181857b16cd165e17080051a5600f407c81590346165c83446a78d4e0014695862b0c3a1b0c4ac82ab82e205cc23282aa92b31a9c17080051a5618ac30e86c31ae6296c0bb8de50e6e2b144ac93c495ab01348cc495985c20014695858f285a383456a93af09f2256256ac0051a5615ec4ac4ac5819634340d583531bf9296e6b9812901ea053c674817f0116034452d8ac5022e4db43d290d90f62029c29a8154958b0bec5628dd106062b546d14ac5800a34ac5768db9045a2cc252dcce9000a34ac983857d0af6383c4acc1dd1c211a9e0ad8e448d0316342c78c94873b03dc834439b8d3217e2170ce1305c2357c291862b0da614a40028d2b0b1a18742c986c3073645e491b873703e205cc6c68d730ae20e721cdc62b0c3a0e6c23286d30a522f2a1cecc611632076c556439b9c260b846af85230c561b4c29480051a561874361817102ee35cc6f287370ae20dbc63442e1800a34ac170816b19d10b860028d2b0c561b4c294861d0d86028c232816d05571cdc5e5409b809a026a0eec14726490586a618512800b00141708dd10212086410a8db9168e3632002c1611c1e0b846e88131000a352407881dd19d20e6c086879f05561f1c06d89591b72368c1958b4487370b846e8858d0b260b1c16782cd1b1a379413081f083bb00146a480f1008e058470782e11ba204c408480350b1a164c06a82ab021a0b1c1678d8d168e4bc40f88db91c2a4c840ee42ab808e383c1708dd1026200d42c785910f3e1dec1fc83fd196d00160b08e0f05c237440988035009e0aac1ce879f0736001468680450eea43643408d8d059e4dc40868d5f01de1a9c514c5930b2200eca46468182c2383c1cd803505560b846e88131000a3434022877521b20e743cf804f0b26164401f8681058e043407780f3005e357c04a86a799d21a9c9f7468185c204245a38db9008a374409880350b1a164c97881f11c2a07761229314800b0584707839b073a1e7c155804f05c2374409880350b1a164c3408db9000a363401f8c7f1abe03cc08682c7059a40f497881f11bca368c70a824504c228a467490d914b500161ce879f0d0236e40b08e0f07360aac02782e11ba204c401a82cf26e204346af8005001a31fc3ba803b0f8633a412581dc8d030b846e88109168e36349b881991abd0e6e1708dd101b6033c6dc8d0d07361a021cec1611c1e1f1c1ce80db019e25646dc8d0d0d0309d46d1439d82c2383c15582e11ba204c401a86250c3a1dec0258049008a38346d18d0d073a104c20a8e111c2a09d43898db90d4a1a0426f439d806a058470782ab05c23744098877b00962e8a155c3f907fa2e8a0b0c2e11ba204c408486d50d8605846af80f3073a0b1c17a810d168e1e646dc878d158a0aac6864ac585c2042436a86c3073a0bd45a38db91ba20eb41d08d73032637f21cec2e11ba22cec6b98ac5167635cc1708dd1174e0e746864ba7874609e46fe439d967635cc0b08d5f01e60b846e88131073a04343cc878d173f032c9ae4b3b82c2357c07982e11ba204c41ce810d0f321ebc312862b0b1e164459d839b1b462d141958cc91a1a0644a6f808f02aa384c2da90ec96772e7c6c681611abe03cc1708dd102620e74086879f0f0e36e459d8ce90496296a59dcdb905c237440ba8b3a973f05846af80f305c23744098839d021a1e7c3c381090b1a164c5a381f11b72091452d8ce904c22cee1d38de494b7022c06980a4873b05846af82e11ba22cec0988109006a16342c982cf059a36346f28b4725e207c481e82611b7238541228da319d2034c024932b0f0a2e9c3bc416185c237445cf8d7302c20b340b48de482c30b84084862b0daa18742c985910d862fc46748c331b1a0bd41ce8de52692093c47088df02c2119452f853914b530ce5cf8d7317e20b84084862d0b1a18742c98b47186607c40b4826898670b8436a81090d860bcc1cecb9f07392fc65cf81671ae52e7e1708dd107460eb46fe8db904e60e6c6d14b3b8b1a163c104821d043238546dc869d083e17f23f9c8ad0e290b8617084e7266e3842287c21b24850e760b48d7285c3143c3e1803505c2368c02489590fe636e41068b3b1ae604bc7078c55073a1de43c8829f075609145768de519d218ac30e845d02de47ec6af935d1a192cee3f98db90a1e1f0c1708da312b24364315861d167633a40b38ffd08ba39145e54b3b81462bb435380ac95db16342c98245049648046c647f38a1e1f0c1708da312b243643f98d0d173e33a40448aed1ae602941228c8316763632576c7f31a1a2e7c67480890a1e1f0c1708da312b201241ce8e0f21b200d40978aed1b1a4fbc10587790f761e4405e849f037d2e7e3f98d0d0a1e1f0c1708da312b201241ce80350b1a164c8e78d8d04162e7c0b78d5f011e) (q (ReplayFast.packedGroup 6 0x345c2bd82e092bb11a40658d0f000a081c2cd8d170b3206e42c6858f19f22574037841d1a2613e462385b91a0209cc54a81ac92bb032c67c8005040e166c68b8599018e16342c7895d1a2613e462389bd0b7234045a2822109d20cac042814519ed25760658cf9000a1664103805d018e16342c7892d1a024e042dc8825142a1f44862921b1a0924b60288b45218a0caa144c05b00be0a22083c4851745024e083804d0076024c0ab9068858b00141e38b410b723172083c04d0076024c834820704ea166c2c9858d239e01543648107018a09e41628ba3125a069c4ae95291b162fae1c680ae925b03bc002862b0da634e469e8d3f1a963b940e383b924c214bc49687cc9747163c2c8940a92bb0014162859901260314103803b04ea1b2436986d50b1a163c361839d034e047ca9491a3015e30f46998d251a5a2ff42dc8c6c858b081c0498279020e013401d906901de09d42cd85930b1a473c02d805d1aa636ac6ca8e07073a34d471d869f12ba04343cc879f0f961f1c9f491d1058a091464d495d9a6a164c2c691cf1b2a0b4496f887f1bed24b600280390b1a163c0e385990eca054c636459b883e2e8a144c28902310f9e1dc83e6820f081c049804d007641a436986d5022a041c13c859b01de081c13a804d00b6031c08b91a3125a0c141818dff1b9e4dd41168145183e3812496c0ef1b42369418093751b3636a411693e48b37081c13c8177009a09d42c9858d239e01743d587d10b3624b46d0839f1b3d24b62c9858d239e00ec02e80c7060a0c0c6c58dcf038e08b45f5814503f2021470384110b7237fa2cdc7d10b360e7c6c593e91b41166e6cf93e91b11157e89e811685131ea441183e6840f035c4ae892d01b236f42cd804d0076024c83480ef00b600142758d27259a35641038469090e12146e08dbb0ae2148c27d855f0231081e06b80d91b7a00142728dbf083a13ac6938147125a257402692cd0b3600ec312862d0b1e16441f88c2f1b8206ac6db8289040e0e8c6d84c2f9b761b4c315852f1ab215c429184fb185d166e026803b012641a42cd8c3d89d600121cdc58d0b1e0e6a619c699098d30861fe877a86c710043bd4005800a512c1b14ba78b1a164c6cc91cf22152b16803933e944b4fec3ba43138462424a103c6250c5a163c2c98223040e40b418980ed21cd256666d931919c10e76027839c86c700145128362925b035c0688cde8ec7069c19846cfaa664d721ecc0d926950d8e1b192f318250e4671993591c410d066cd83411b9d0d8e00283d906c64bb41c881711945119e34f875e87230104976895919450d8e1ec8763000a119c562858d125a32cc02086c90c4a18ac36986d50d9e1b0c54a8cfb174e05d47e991332262342c0c881211a2a1d4c24c8523015e43ac54b839106c62fe25d3ccfb174e010436986d51a1206040589069020e063c1a98d0a958b18ac369940288cf289464a43d98ec600142c6859119fa4f0c5128d7d158a359410b8037009a01042c785931aee102c619944b1af20f646b48c511842036c23387c5284e34ec07b90690126327461e8223266130f66b391d109670b1c821446781b620cca258d790b1a16442bc8cbf09650f66a258d791aee35f42bc83d91ad61c4c04e43d9986601342c88593008235dc1ec80d519b2024c01780f71a76512c6bc857904ea03842c7822d206e103c6ba8d8309f230f21eccac51aca09d46b38c33289635e404d8d7d1aee102c10b8037009a01042c9859107b23364049802f01de03dc69d812d08cd0f666b380491aae35f46bb840b1aca085c01b858d0b22022c64b877521b24f641ec4c979aae022c6b3944b1af204e40968d6b1a762e9c2219043058e0b8c3c4824f1add119e2338c69860a315613c8d709867512c69084e71af130866b58d7d0e263082562cd7d158a35ac10e8a251aee102c2c685930b22512c6bc81390e2630848e78c8319b209141ec892d01aa110c6ba804b1c493086312861d18a21a9426f4ac5944a16342c9822903da18ac8b68ba6945308c481b49598b2616440268093005e1b4c36a818d030e041a3b1c0050ec628a400292ed082e163c234903f12b22b142c8858d00de0f6405c8005192a010436486d30daa1b3c3618a95032244cc08380b120d1307671584711c412cee1c880ae952f11a42aa90ea9453163c234903f1aea11c462a4763800a16345148763125a35d23b1c005144a1d8a54ac1571ebd1d8e002858d0b224f0c63480b90c4a18ac2c6858f1676124c7108c33174e110c0b380b502ea3ff46b08de9152a1d8c6108375152d2a5660e837515291d8e20580cf0bae1d8c2574c698b1a24b470c4a29800a28a462a8a2518d232560b88c3298d32894697944b09ce389a3cac7d10f29319e29184fb242d2e8e2c6858f174531565128d7697471a7484e49fd862e27f2514c3dd09360ff40028ba3145230cc0b381711a3e4bb420c84e71ac530ce315858d0c3a16446504a299aae28a4067849b0c56163430e859108c633641ea808908a2029c20c878b1af220dc2bc84ac945318ac31280b90936124c30e86c302de1cdc61989ab02ae28a2619c16f17e30dbc6b74ba3974615045d185790da618ac0a7852f07ba189405c849b092616342c98bf1180e30348bc8d8f15222c140f881db2896364a5f8c53317452e9e2c6859107b1) (ReplayFast.packedGroup 6 0x35a406680db19fa35dc02a8107021e35d40439319207a07c4978832d166e41fc698947f1739021e30e86c30e6e18b41328d650686499202ec00d0022001402e816709d6348202ec05d002230f4690405d80be00340a58ffd264a017202fcd2300090176369862b0a5e00141e3861d2789015601d85930b222b52006c05501a6026c00680871b7d003605780550192004408f800d05f62d141038d3b19fa31a46b3400d823e02bc04d91a300aa0324008805b00be00141e3862b0c5a1874361800d04ea33f467c8d131a1e13e408e87ad109605842748cf7263205cc67f826b1a12119439b836f049e54ba006c11f015e166c04d91a300aa0324008805b00be01740028179040e35e46b38d831aea0ee427c83eb27a22094006936e840f052410394b926763462103c6c90c4a18b434f8c9b22f24c9ca94875a82f302bc2cd809b2346015406480110d921b542c78d3b19f23b940c98331032a296c5b5411f815e166c04d91a300aa0324008858f06562d140bc8207023e353c6a98d431dca09b2103c2891ad5047e1958b450b361b0c8d1861d040e047c16292f708ce05cc39b42c58b1a163c5c98b9b16de0b141c842898b1e35e46be8d8304db1c4c5cd4207990645e41958b450b36468c2c7846725ee2e6c5b791e309f2296c0ca8d0e82f30cac5a2859b23462cdc1448179190645e42338d55060636b20bcc58d0b1e081c6a78d531dca05e440d420784da081a144c32b168a34140c9834084db00141e3858d060636946d58c5d09f21c4c62542079bae0c0c6d4411f800a16342c78ce5040e478c08f8e32840f001427494c31a3a2dba057c055019203540088d771a221b2431281931c0206543a98bea81374c4c05780550192035404d8d11002235dc312862b032a123a057c09b00aa03540698dbd0192344413a80111aee031c36486d5015e020c21084131a6e081c0c98331274d081e02a80d501a636f40648d1104ea369c6a68005078e18ac30e84610b1a163c6e9832b06062e3c1e48b50815f09d46d3804d02963534002858d0b1e16441f880af218a02146e9832b044e08bc1818d911c5634dc08fc599171d02be70c8d4d0d921894369862d0daa1b0c9939529030e38a4057811f09f62a5c4c6409ba89e026a0bcc005078e166462e92d9060634f204dc41d00aa034c0648011018e33f46b4809b090e131c34f8d7e8137041c008859b04ea360c6be8d75009a34ec20e80c7000a0f1c2c6858f1af613ec62389bf223643141138b47028e307a049c62b0c3a1192043c4e50009015602a8ceb00223364043819519a2033c8d18cec810f0154675862b0b1e16448d1908107ed015602a8c3d19a5015666a801119b2050c02a84fb09f233c4677808719a2033c9928cec80ab00141dc8cd500aa33b40678cd10136335c07a809319e211bc1444093819e3344043c011032a336202ac01119b200f400283b919aa016c02f805519a2033466f859b19e6059466b80f502321e943d487ad102e208c42583eb0b7233740288b45044244c4195826d066633bc4ac81610a7e472202ac01119b200141dc8cd50136335c07a828908d200141e3862b0c3a11949cc84e519dd004602f800501a2032c1038093263a33442cd827519e633740838ceb077216e40088cd502f2335c07a8055010e0fac24b92f8810f041c67584f903ba33ba02ac09301a2004466a805f263a032c668820704ea33742cd8cf3020e33ac2dc8055000a0ee402680c70daa163c3618cd3010e13e4677841d218a2d1c67082f50656336c167830315c905e6002810719d60ee404d81a119a633c427d8087a79e2292008c0d10126081c98e859b19e6032c668827519ba041c67585b900aa013463f801080ab00142c6858f007e28442cc8cda8023004401e839d0126034406580c319a10046068809319ae081c0658cd104ea337498e859b19e6041c67585b9009a001436486250b1a163c0bc8c8f19b616640088a1104f241a467381a702421d4c59d8b8e8023024c06882070196334413a8cdd19b6071c002931d0b3633cc66980f3020e33ac2dc83b900aa017c01c808700221d9c41387b5034e4e041f581550aae33c2049c0d90126081c00283d9078e2d646f68279073e3802170c4f70231024e2c982070b1a473c06580050b36024c68b8cff0b32468c68782e10972344c43f805104e624b44fe8d05103e1c4c60d83e5189524b668981b9000a13a467b92cd035921fe06580930972468c6878005040e166c68b85930b1a473c67f85991a0216e440f822d0b2616348e786250c5a1b543618d190d3e21fc64d91e722f20a441ca8756903f344c68b858d0b1e341440dc713195112e606580932346343c00282070b36345c2c9858d239e33fc2cc803b018e163c20e84b919f224b468085b9142a43141958d0506062e3a25cc41d05c2001406580932346343c1dc82070b36345c2c9858d239e33fc2cc803b018e013c0a090c5010a34141108d010b7212e440d91c908864b5a25cc1c700be01743e887c910b607ec9b483370bd50b8606580932346081c2c9858d239e33fc01d895d271a00ec0498593040e16348e780cb19fe468c4ae804f08d2343c002859b1a2e031c68982e1097234041108085027613a467b44b9800a16649c0881f0f864da416384e9208633da170c4b90196024c68982070b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ec2308399018a56142b48123036a0fcc55f826c891312243a8856713ca14cc4fd448980e601dc28d8239114e123c00c807707321d44851856901660fcc4a584c3127509ae1358489013a02cc244c8a700e6006403b851f0912122c25c83ef047224ec261894b0e1a5032261c50d07ca3f3a25cc8a7091d122e24488a70916123e11c893e89171224a4588a70472250c2a5850d0ad23f8a244c53310d62792135c26b065625444fd846113f60e7433d875f1392081c50d86eb0b0a133429f901112fa240c2178bd088c3268c1ce807300e201dc28f84c7073a137c252838b073200f40208fa31f5613a4751432b873a137c0398071007a010403a80770656292c10386031436147c4fd923d1466175c50e84c7134612947de8fd709d23aba195c32b073b01cc038807500ee427c3aa8903149627ec1b791df0dce230c93c884112a2026c1ce8a33143a268c4e4870707b314141acc3e5209909ae135875501660d642a083f086b3530c059807300ee147c3aa909f0dc200f401f804100ea0e541ce84610c9a15044838a390b0e1bec1ec82bd0fc2300451085ff0666176432091650e320d6475843d9920e0db4039807507b11186a6180b300e601dc28f803f008201d4a9189071472260c1b686fb1406288432487e107b30d3c1c38931067a3d921cec39529c248f47f48205073a1a6c8a9439d80325162135c07300e200ec020807500ee0e7411c894f29c20e5428f80b329860f641038a430a8625e413586531fd24094244846087b308e44a786e1007a010403a80770c06285c91e8585145e1bec2ec90751d623f041acceed1f6222b4271835911410e76059801900ea01dc2a0839d0c02180c2ca8207091642bc29989ea873b0e742a0889500e601dc28f850d007a01041ec85e31d6213ac7e043f1847225521ecc72300e200ec01f804100ee122c91e83d90c6618e431d85b112de23dc510917924c6131c22f43d98a1a00ec01f83d9040e28445ea85db0cbe08ec32c95510d090f6603a80771472288437d861504d612a44c1439d90d20f641ce83f10bc60cac245c2391292081c4aa43f18dc241d482886ff127d0f6637d85db20e90e763708541073a17542f1923d1422081c51c439da0a226fc03a8077247a180c10389cc86e70af460043439156138c3bf43318a82304a195c7270ebd0b164ad8239149d0a2604480c90d4e4eea136c0c50cfa132484086210c5e05a4146932f055909ae01f80410ca60a2204dc09b010a00ec020854929c209ac162833106560d0c8a7826d007601048a785530aba26521a1c9890aa625aa195c09b010a09ac162833100321524a70832b131215642ae896712c2535c1ce83f28657026c042826b058a0cc400c854929c20d0ca2c83ef065617f41b983d907e215744cd85d7133d0fc652385d7147d0f6601e804107b226b451f83e51d5613ac7dc43d98a921574a7d899086e743242ae899886870e4c04d808500321524062842f0b6a08141a143318a9253844b2833106e60e76301923c872344541b890b086e700642a48373085e16d21b9c549065653ec4d8433193a200ec020914f131a15544da42c584d60e4c04d8085007e01042a494e1040e0b144e88965139a194ca6a85b10fc2175448c89c9066226fc3008665213e550c80188ec8663194ca6a803f00821f841c9834f2a110b1604d808504d60b142a98c12858b00ec01f80410a9253844c4865329aa16c43628a4f058a18048a7832b22e227c2162c6c707263fa4a8491b907ba2eaa135c3930136021400c854904d60b1419880c5087216d491e82050bda0d0ea248287068308ec1564331840e0cc42a289cc8663081c2a494e10662151452a4331840e15742a289a686570cac2ac855713590cae19589d0858b0cc4103854929c20b1452a853b13e10b1610385590a8a27aa144c6010b6109ae04d80850a9253841358289058a0cc42a9855913ad0cc629c89b08657156c4c642c58a92026c042826b00320fcca6b82c5131a26ec4df8425079218fc195909f11da08d4503886520e62722195c9bf137626342218041098617f44e184a12a750b162a494e10136021413582890aba26641e4899b00820b14279851b134617fc2ec8fc0858b219c4d1428980320fcc2a489d10a7227c4a6b826d935a1544504426b872600642a4923d0cee3fa4102945909160314a249081050e08ec34e82ac840f1bc455141f18706047a0bcc7f924f9043e1c2810e823f0b9415e8b84821f08ec32c932e81371524a70804d00a6026c08789af02c60e4c057410f8a92538404d89d30aa22832083c051009e1b5c3658330815f0144026862f0c4e0a4204dc54901360e4c95e80af131e15640ad8992815f15542ae89b88137014c028804d0a9219f4a0e9438810f020c04083cb0b2a4adc089405d881e550202ac033008a4c22008c7a126e10036006801100ba05c40b581771aae35bc04380551aee033c67e835318a90156008800d00ba05c42c9858d010e473c0b581770c3a1b0c39b8005078e166c62280552346026c2c6858f195606b41398d828137003402e8171002205dc5f840558b2616348e78005078e05c42cd8c4502ee35bc30e86c30e6e163c13a8055020e360c0878b3306e632aa043c00d00ba05ac00881710daa18b40bb86d30c5614bc30e86c30e6e1b242c6858f0b26) (ReplayFast.packedGroup 6 0x18d437e850b11110ade37e850b255d0ac63318883105612848b04297872a53ca135c6ed06e208d41c88e1b0742160a134c2691e120e8477d4269875a5112133c0372385094e096811883df098c13481cb03dd081e09984f702c243e445241f1802a013c87d411fa4560bb2087c301267d01de7a38e47049e3c5a03ac6ed234901ce325866d0d4501c61b691c480830dd41a8403f85620b1201ecfef0e8100ee330868480331984836401580320054087811f0dba01cc038803b008201d403b803d013600fc96a88bd1fda422c39d81f10baa48f4517899b229e15144ba41f1802a043c08f86f9007e230c43488c52206006436e81f12a4a547201ec019021e07c400a811f007a1df446288c3117a440c4348fed0a8a24e41039497129d081e01d8041229e0caa01ec1f1021e0dec08f8339023e006408780152242230c43486f903e2161410386dd0e3252c401e90e1055e094c600891884a701cc03a834c807b01cc01e804100ea137426d834d1d2d081e801837d066e0ac41e8403f821e07c4322811f0dba45a200cc1f1002a043c08f86dd00e601c403a807722d622f47f68019013600c61c691bc80330054087811f03e21b748b588c90ee2230c43487f106f6191437c8031040e006419c838f2232467c1ce90790762103409b821b052e17a415b8881008e019a00cc03f008225244a786490b621f842ea80190e2d081e00a810f023e07c436e916b117a198444541f1821e047c36e8015007e01040f882531ee6232c47b85d50b62194c103425383e20054087811f0dba1be40398071007e010403a807711fe094c13388f70b621f842ea85ed11be23ec19e915f0e2e238c455809b2555099e00a810f023e01cc038807500ee099c04d874c84cf07c408f823911c5094e0f888ff021e1934103c54511cd07c6087909f040e07c432d854512f107c684f8207002a1ce408787270eae08ec08f86dd0df201cc038803b007e01d403b8267265e0a4c1b4825303e2180c89088bd11923fb43b8839d129e026c91e90a1145d094e039803d007e010403a85b1230217541a78927067a3a6c38b8ddb1eea3c6c1648342840f08ec00a810f023e1b7437c807300e200ec01f804100ea01dc3308637040e099c997829306d221b4a2a86ab118a026c44186850baa178c2d8838f1291081e00a810f023e1b7432d86551ee6043c2a2896e83e307c447b411f821e1b9c00a807300e201d403b811f12060dec8b588bd1fda4034103809b05d1081e00a810f0dce047c481864528ba254208fc10f0dce00ec01f823b213e137c31b811f0a8a1ca44be83692581047e087909f09be18dc00a8661047601cc038807500ee231445e88831fda521c4a8809b21425534519838928bd043e129826b021e09ac2308253023e12e41038015007600fc49088df122608ec84f865b04ce249c14983f0823f09ac1038253002a047c1b4838111ee136427188e306660dca135c25308c2005401d803f0082292c4c189070476427c32d826714860a4c1358931230228841f8c38d24d509ae135801484a700541298a4b00e601c401e803b00ea01dc1f8920906da0e3404d8931237a0af446788d718023ffc3b8833322ee0ec40a7886e84d7292c39c8073007a010403a82c7067a0d3c3ac826a84a71184261825300ea01cc24582c7069e076c01e803f00820cf4244425392fa123c4f2853304a5122e245897d2a0224aa247c65700760104247448b8916047c00a86f900e601c401e803b00ea01dc26c838d121e026c39f88cf1ffe45dc0a7818089171b7c00a86f900e601c403a80770b22244c26c838d1272026c15e873f1802234419988690e2e4514245459186d219042c282350b22005426c86570df201cc038803b008201d403b890f071a026c39f846511a6108c217888d0cd224522c8c0150b361bd460083330b21166e26c803b00820abc15e838d19220d7c4a78b13229e235c195c93b065602ca271c0150dbe1be42c886f5055e0e3427194e28b2300541c6807500e601c403b809b0dbe005437c873f11a2138e4348b3c8987081c230896f0986540449044c3840e286c25cd2090029123e21984648917175491e8974821f043c48144899d1e13ac78c44618a7e304a1f7c04721e90e761c78339075d0cae2aa873a802f005c23242c58b0a438a0f8d09f142d047e08f946c80330ce419e890e802f10bc2634015802a00640f882c507062954038803d008201d42a2853b131227c41bf8433201e242c00b8a47055a0a64a2842c5803201d40398015149e24d41a7833d007a0104135ce9b09d63dd20f8c019002a0b1408f893506d624d4527807300ea0d3c19e8f6880330054162807300ee147c3ac8a4f00e600f4020807503e224d41a7833d1d31005e03980770a350056195801504d619ec039801900ee146c00b94e1143a49a4a2c81a1033a0fbc059839d0a6626421cec39d0a66277a1ced4c300ea01cc038807701360e7429989b0873b199c01e803b007e010426683e51ca23c847548fb71da6210c73c8127267e101c10b80550f51005e03b80730a360cac00a80b3091e141c00b85670a66250a00bc07500e60d341cc8071003201dca9485e50d9a005c1f986f504da243c49d833d0aa23df2195c239002909b6062941d28910056135848900e601c400a801900ea01dc1958951073a)) (q (ReplayFast.packedGroup 6 0x2124b9c0cb1cfd25be8f78e5d1cd1253e2ed8a008d1715ec75f42f5844e08b417a4689882e253a302c68b0c0a1a224b5c57d1ea9259e7a18ef707463d2a4a7c0e7129d005e00b84c892c30a4c4b049658cee54f24b0d12f07560e9c77d495d819a397a300c601116a02124adc4592711256609f943292ab03c408d49518af63aca4a7c01327ed0d8e0258362929703fc09149498e1e0af419449438c9a4ac249fcd1b051233d2191c32305d91e5e23893850f2e0f9a49dc2e505be1b6249cc25b299924d610e954a92633fa4a2c9159005a522226dc3fd08de136a496c92d08a2112c727492d9f7e114c72a492b9cd611c47a84927965611d42378e7a924738fc2388e528ea7395c2388eac849b085410c8f1680ef01dc12687528ee708d41b691130ee618b2490c6672511246620b84c8922b0b942c7871124fd244e0a480eb0721010611a8040802b013400a41cb839607aa289c0f50812530c289490f843a00d409892428c4b18ac3128492817b011c14780bd00021daa485c0e7082e4eda483c41f186507362d481cd0b4e1b62201c4032a5612b2082c1c904ee014420d85a92066095c082939689ff03c497c43b1a1760ec4094813709fd23de33e88f69207161c3838505099a20fe1f288a1107e413247fc24b051123ee0278051064d23e60288225010923de062913a91db093c2cc88e291cf188c30d90ca8e9f43b43a744418cd21d0c8d984410e0a2daa3a7caed0e9e31aa471c8e31592150455d48e391c62b2c4738a85158e54049048a6291cf14fc55d48e39576238c2b38533155d1ae626786b891c7538453a8239158d10f6159836b06bd0d5e21e835684d70acc135485d8dc22cf22cec6df10ba21a42ce871703a60ccc17848df8c7212a434544478cc208d414c838d06da222c2f7920b1122111a46ec6ef05661492466c0812305232e0d992cb036d23262a9854f186d04861028120918f0efc1eb40fd8a5e03f40894263845a08a413148bf8c9619b43aa86a0917300cc069877a9133011ca1583ff21dd223609683ff09f20582289c12d0a2643e4129455f81ea0552004c2bd05e1001e106924f0f2202ec00380090abd0fb6180811c85c303d417040bf88ea02fa150c0c92a6632e2090c675287a0fb406283930522090c12082a1005e0484a8f486d88221214a0744418cca11022f7c2350cc20a642f794988fd3047480393aa8133026405b4719883e1322376c5c320351ba637681db0e321b5435383a51ec61f8a355cf271e4616e478a459f8ce21a8216cc8b920d64192169d4cf284509563748a37006e095451e82d3124648dc91c864b11f228b411a836d0c5a19842f742d384aa28f49048a3084ab095449182d905a509563748a3704aa409c507803705ca48e427088f9145a28c41b682990d550b4e3748a3704aa409c5078037007200d4159836b05a61fa48818ffb0b3e23e431a9447145909563748a37006e00e401a836907060e1449188f9056608d412a8a3d05b20b4c3f491030fb63fec3168a0f187e28b216cc33d1461095611a82b3006600dc01a87d5071a1ffc3fe87db0fce095416c86ad240d167e01b80390dda167a374c6e911f20dec37488f90c8a00cc01b91df118a1f6c11a82548dd300dc01a836f111a248c37482b3118e21b2446c36f1132223450748998c7a448487e88be911b237440f889890db0de43748039000a1ca44368643145a25cc815888c917f00dc01c86e50b3d22662a28972911b14ec4ee4889a66a0b443e3879f021920a638383e50cce155c21584d1105211e200ac015183d21fe00a8f8286af00541ab4875802a510a407c015101d21be00a919c85430054150486b802a420a433c0151759219600a94669087005486a481f802a4b0a160c0150581206e00a90c4902f005480b4801802a38f23fcc01511311f8600a88cc8877005421d4105802a04123d0c015117d1d8e00a902c8eaf0054810402f802a00ba042c01501091d4e725824b1e391cc69ad87308e9b005420e904e87b704ac08b41e7810611649c181e707b51cee221880089c7012c27142078812081a054c21301511c661b68a8e86cf1c0c1b346f5806e55ca375c6df25491b9e37f94ec8dab0dc465743c18c4e0f02086c12702190f4633d83d08da703cc9a043e787f60f9a367c37b17d9047e209811e8d9b082c9f440738eaa01ca364c2e525010bc617282f085ef0b9417b42f385ca0bca360c2e5245d194e36086c30d8a1afc9c7415d8ca60572355c6df2a051a9e15995468cab1b7c8b1463f8c42298231bc6e324e918b631d92988c2b1b7ca3246038df247da2fec36d136d16d69c385772a650436078810c8b4f0efc9e1459b8b0616462e291348b070b942d344e381b2308204bc0e7299a4dcc1568097257d137622782c889b7049c07884fb00164c42103c573040d130e78183a31ed10f461618397048208041e88290897310e4a11448f8a6615044f7448b885e508a244c61b0c42124a230c651246d0bd617282f487e343740b043d1a9c21c3c3b1439d802a41048424391802a4eb20efc4fb275d02a612580a90012077a1c0c03314490df606586ce80171e4c411800a85bb088c0a282dd06890dce01980d50eed0d460a3885886871bf433183e50bb60cde2dd887508f10cae00a90170d3a17ea174c24f0f110b2606893b0858b) (ReplayFast.packedGroup 6 0x18242bc857b1e091bae172927e8db7150444b46b382563ada351c645149518267d5857d1e0d0a2e101828a8a4f2fcc26c8b56897b1be4933871686af1b7c38b431995fa176457c40979826025c361861d0e6e12f41ab8249063200141e385410a4e23243d089430d3e15ac7a683ab1af5149e04b86c30c3a1cdc1ab8bca897b1d6c124435790fe025a18ccdf10af635ba124ce370af635fa04bcc13012e09241ab853306320dac1b68b2524722ae218cc3190ad6149c29f8bcd0cae12dc0dd4357a04e0d5c32b873703761afc36d82e50a6612f41c687030aa61cfc46888cf10d213342928b2116364144a1f85d916390d5e883853306ad1496159836b0c110d5e29f8356897b2c349048c3486af2f249048af28493204425e85250e421a8c18c82490c96303c39a8eff06ae149c0d1886502fd1a8e1b6853f151914963ee865903761cd436292391146303c276836b06324ddc77f83570a4e068c34f8a650a5e1a8c4d8923a89db14fc58044bd89da20441c690270e121afc36286db05ca4ddc25e852506d60c642a4920917762a9c3598bfe8ccb056c29744ed914648e42768525241214fc5dd45258a7e2bc2276d02724721f7435f86c50db612f62768553071a1c0c39f88d10a4a0acc25e44ed8aa60e34381873f11a20dac25ec4cd0a0a20ec9bb815b02fa14bc084862709da14fc55d8aef15ee1bac4438af884930c642b284bf0a4d06ee3ae8734812f304c04b875b15922cec50781bb0e4a12f42b2815b097e26b40bf817d197610cc4b0845b09aa49643328249165912f604b875b1676283c25e81ba8ccb2d041d58271165912f62b288a3097d0d56332864506a9025e609809715a90c665958aec83e712f425d8084812f1d6459d831903761c942b2815b02fe05f49b9852f0d8a219c59d890b15924b5c041841f012e16b44b08b2d03e60eac124cef11e2209249254a6581022992565d2b50abd21963478b348d4715ec5e94527961615ec2be8f9686330c6456543578af615f47c28f97074a1a7c7a24319966e2b543ac81bb02b605f459d856502fe4b5c0408357083e020c485831886af193c31486270d2203f44b082e704c90c6632787e10d46149c5a29099069a21941ab831928d12d165a28f1109ca3c2a5a2c57b07523dfa5a0c57b167b0e7c7d94b3b97123c442bc8f0e966f228c0dd4ad58eb2283e56a8a0e966b1a54599c0e701312cb677b857b1eb1283e789857b1fc523264648a0f18bd2cae2b685711dfd2c2e77f85791df92bb6780857b1f35283e2a58a0e8377304c1988b0b0eb206ec56ac56d0ae23c420ddc7590a663224642838d0472142c7f18f111f6615ac0dd81bd034606a40d584691dde3b749e58e8295971d64564cf9d0af63c0a563c0cb2a6647aa560c64f20f52aee59a83c915f92abe2998aa38a7e2f2254bc005078e02d40494a9587260c9a547c6f9071a0acca8a8ff0950b49f480091bc95073b5476f85b91d7927c620c89f094fb001420383fb1c4129d637d8ff094c72a0c6664a6183fe0c9a52dc9f5079225b2153c04d00a61242152c2a5054e021252acbc5079231b2527c6711919292e31e88e28d6719a4323823524fa46bc58986b3222d291e2998ab284f74fbc90c8cb884e309c413d86309487023c2da4a3f8aee06fa51ec81d07d5002e452800b0f5128e63db87b90f4643649118118946f43641644a3381ea4be2517cc93145d28c60459216945f21fc5e545b581b216d205fc0cf017d0b8609b82e087db04a41f644478c72111a516c20b243525560938954944b082ca124a218b6e2b021cec8fb07390cde3338336870303441c0448f891e281429d89da943703ac2634a179e963b041808f4292cf066c134c26912cd005e0b780168abf023c2af4a118afa3102507c8c91911282633e8c63284521ae631886a940308e453e471d8e3a2802194d2c722ba0ca2503c6350c76238a501c17712c128065f38bde93fb4e8c4e44927924e2cb459540db819e036c73549fb81a603547aa49e593ca3cca4f8c41d08bd07ce17381f285bf0b7c115923093d7032c0688e3e93cb0c0c76a49bfa146229c4df4463a1be4e12218c45f0cae4544231843107ad277e7ae8f290b723d424b7c61b2a3525764b7895c93bb1ec40aa49d792fa261c29a89ee92fb25b4502853d13b525864b0897c93a315f49eb49cd9d2a13ac7a74435a9823d72003c12b000d025604a80b6814310d405047a18c3a18ac22e423d847a1e824e4c0f72939001e1818006938705044a547f38c362d3238fc6e311421fca38ec5e30bb62f6a1fac41307e91ab632d846289271c74356871e887710ec24949bf8cf644ea4decaff15e614dc57a49bb971612945b049b78a6e150c5e4425f82f6097c0be49b5aa1e330465549b184520d3a14ac67f052a1294a8949ada48a135a4d3c42f0925268e4d18f6d1d9a0c0c79749a393463b0c17f8eba93470c041828f2a9273533449c917e8c47188ca8c44958cf210de24a8491086e0fca4b7c0d712dd17962f2867b29c244ea4aec96f01b625724cfc44b179d266e32f940493331f0c0f0499580a208840424991a75647ac720498d895212944b149898c46090411d919a929f253c04e497381b225ca26ecee31c8e13747a74013802602da4c1c051010925f677b8f4707523d0a4bccf5b09ee3b024bac04d01ba))) (q (q (ReplayFast.packedGroup 6 0x539c2be868692e32bc45dd8971177e16ee33d87ef28ea16ea4b8cbb517762a3416e47ef8b7619ec3f7875524d20ef23f7cbbd0cf60e6437f8b4924d22ecc29b8bb48dff0e2c1b786dd06721bfc93c82b51ff229fc3f78809047642b4184494382b625c44a18567177e15242309237176e192c5dc8a8d0c3e2eea4b8c52d0c4248dc4a1c54117791ca637c91bd23a641d22c7c66b0bda49ba15fc6fb0b1d078e15f81e28c8b191439443f3ab0a0fca21bc66f086d24ee5bf8239190924c6172946a8c8708e45ad42f18c8a190c54041e383c60bc2464c121126122661c6802386d62372001c003004521fe00188c8847b000c11e486b800624ea3d0c0032a7d1cde0018b328dd7000c3754271800609c2082c0030209073600181cc8133000c04c439d80060e7212bc00304ad1b9e00192628db3000c8e046c9800640a2361c00328b518c6001938e8c57000c364432f80060cba07dc00301f5187600190408bdf000c31845a580061b622cdc87d27f9164eabd84de8b1f161c2ed86e68b1b0dac5b1447f88fe12421f8d18713610e6e4a186a886bb028c576430f81da2aea16ec36b151d0aae1b685ee848319dc1204249861e0b72049c5a510d5021e09b83f080bf04b444c4041882a166a006c3f9010d0016322804080070034037806b0a3e000c30e86c3000a1cdc0b9805e800b00340018005078e2f4c247809302ce3912006c003000a0f1c315861d0d86092400687371ffa05cc232839b09d634d2006c003001a052c992887f000a0f1c3d08bca8493000c006814b2779003602f887f000600141e382aa800700141e3858d0b1e164c124806d00a2014c1ae80031b0635f44fb8a15223607b48bc8a3b0a862a5c4bb400384920d74035806d00de00141e3858d0c3a163c2c9800313ea15ec0068a972336147c1ae805300a200142c6858f1b26478c312c59914290036124858f0b1a000c4fa853f12e1000e124835d00a629f4027800d00d601a4028804300de001401c83c70c56354c3128129000611a49b28ba727ae147c5e7400386ba013c6a9804d1a2e04a40288dab00a629f4006806b008601b4002941919e62e9c00182fb06060d346ec4597947a1daa124c515000a0f1c30e86c30492304c51780930a8214cc02f92cd1c8a165c0bb87368b2f16342c78c850b2e17646394a2f84920e6e609853f000a16342c78533073621fc52a439b90fe2aba124cbdf000a0f1c51787a1073609246094a2f97860e6c5174bc3a5c6304a4b8c58d0b1e26044bb85d912e1189602680530c4a00141e387a106ba38ac68b844b183a258a52aca550bb22f0a5efc00509ca38ca5edc0831d4d206e076841d1035275e11891ec92fb08b48f6496992fa275c879854312d12f56122828897a700142c68a5b92c2296a5e7c57b1c652f3617193a094d30dbc1b58a6885a719f41694bc580de01a42644b598a2a025a4fac09d13ea17644fb4b2b894a08fa56cca0115b121be2388b58847f14145954025a3b61382011c0250036008c11f886e8af33e742bc8f98919b552439747fb89be46ec0594709919a3eca359c52717ed02f605e87090d663be238ec71d09521fea594cc2516512eb69b386bc975708441b14ba3835209a23cbcf551ea239ac7a787971dc52e262bc857d1df12d765ae8b20817b04dc05e4b8584464112584c57f0a250a5614a8b089437105c50d41ef8cb607ba5b7c33d1ef913d63af875089df13bc27a4b6587263e125b1c6f9067a0acc1c68b0721a5132e036806b069e23ea1acc70706b1131636b84cb07ca1c1c420905509892d7611c8ade96b30ff48674b4d8dba4aca59bcb3715be0ce45904b37867a2cda5a3c5e311c52d165b2823918692d06aaa8c86966f2c8419a8b7c962b302c11c8b5c8a4b1c0c1c68525236526d632886f11261149629288ce92cb4a2c34380a308462c52145d58918b50906120828a92970e3487241b5936a531a0d9c1b5129606ca2ddc239169113c61c584f0861b1b7438a41218e220482136c65f0bb60c342dd81f507ba09b2090c965024113c636e84f08e3f30ac11c8b6289e30ad427892548dcf0acc38f44f1a0263fe427887ef0dcd140e3719292898b140c2624b359f3a3b2c27b8f9e856318e41584525899a149219bc3e5066d2cb689087290c8a238a302c49b0c0914963778524929f19c415194808d4310cc9b140079c9a3d2c06980068c4f188431386a0800f3d2c7678e751ee2001c798447f88fe54da3fdc09d129e1fea595c50d17fd2c2e06493ca95e73c44577cfb307463dfa576c9eb0192398256ac50d2ac92b2611481ea958314fc546c505151901e60408079098d2aee34f8918951b14345dd45f785ce0d3a2fac5f70bea0212525c41722dd283e045808f1c7d028612180a093634564818936292c3150429f8986919319f44644943896e19bc9d492e8919b15e47d648c980fe03b415692491199228e20d88f885e70af417948979f16529478383ad1e9106ee0dd875a8e3303b434e871890cb03cc9ff952c909b21347a3839f1e9520ee34f875a9023032439ac55f256a47aa11ec725087208f4560430186020f6a38bd0df23d50a3e2758eb2817b04b438b4003851e02f43b58791000647a238bc1391d691c2609a81291d89072e96381cb28911a2e3458ef30af23bd203ec07d1c690c9e10283268c13) (ReplayFast.packedGroup 6 0x1dc77b80950992116c2d8843504c63c5c01b807f0ec63ca40248209204a12147ad8e6b0ae2032c9eb94fb025e318474a8523055305ac771409588d208a41188f4f04c63c5c01b807b010601fc3b18f2900923d7410488030cde0aa404a8a5523f63b8c73591eb0f22204c3bc9381025204dc7a883819d82171c7ac402792164b74337802684c73d74205840708023d547a78f5112164b741dd839a81133d0c03b8ef704523c5c01b807b010601fc3b18f29009208c47ae8e47011218441318f5b0352068c0d58ec11dc639ac1c0840b080e10047aa83ed1e9d0e06068820900f6020c3b593dd07021e347aa844327561e1e23484c084c73d0c03b8ef71c8e03441148f17006e01ec041807f0ec63ca402482311eba08241318621a31e3d62308cef7025204bc7608e95062a2722131c137081a15d49eb41f789ee3b8c0d08f5a81133d2c03b8ef71c8e03441148f17006e01ec041807f0ec63ca40e3804904623d7410480891d8204a418281f70f961f443b587ab081a101c99f8f591e9e047e1a88e948113082403d808300fe1d8c11882291e2e3ca40e3803700ee3bdc7238f4b011239ac0cc8ee3023e04dc0978f591d2a0d4407b8f4f04c61e143e781f705f60bb2131ce47011603449cd411f841201ec041807f0ec608c41148f171e52071c01b80771dee3d2c0448e6b03323b8c0d38f5b01a23d7408f87bb0f0a06fc16485750aee110c7ac8f55018a2fea08fc0490f9e1de492181f703f210347a882fb0b6e047c7ac408981a23ca40248f5d011202ec3c887cf03ee07e417d83050b6e277c760811f1eb204dca8640778452098c0c3816702d239ac72380770511098e54389911d8201ec041807f0ec63ca4771826302e605d474a8e47024e022c3088f5b0f0e148c735815503261ecc7a587a70c4118464c88ec1032a065c7358f4b01921842131cee313223b041148f1700f6020c03f87631e523d1c1318e9505a2304408683050f323d2c3d7819703263d6c73585230abd098e7a38ee3150e08a478b807b010601fc3b18f2904623d740b88e4704c601dc04588ed14d20b1c8e892650f8214849da48ed9e8e454483188ed25212a266338f5a950f264476080f501e228bc7714a81883a105ca284a7f9dc63d6c29181549323063c0c68e6b14fe3a547a5818503223b8c7ad8a7d0f0f3b8c04780f3038605d472380c91136148c7aa81550f6a1e4c3c384e713224fbc7ac846908862fea53fc18f1e960594771817314fb0d4c7a348f9883e23e252ac0d10196391c8fd8e6a948704bc5214a3d82ea3d1a51cd3b91e9d28be0b28e9493f7059c723497982ca3b8a142c177109909fe7a793b91ea106c60d881af04fe0a14197488d93f6022c423c4512426029a1f6cf5102af12048ac405d9eb201740b586c280bb3d642bd81371c8e03440df87b70f721e3486c897902ae3d6c4238e6b01124eac9f7939b08d211dc2218f4f097e3d4402e8c17207d055e7238f59026e15ec06881bf0f7243643db87a30f1a06740d081a31d8239ac7a5815701124eac7a1939b08d20fb47a784f922b23d420abce471eb204dc2bd80d1037e1ee43cd90d902ae0b1c446819d03423b04735810d01123a54052816d05ce01da446c9791eb204dc2bd80d1037e3d6c42382a11cd5211e3dd884703323b0444684f71ea228e4221886c92f33d6409b857b01a206fc3dc90d91eaa10249f880871cd606840cc897882af3d640dc815702da1b0e2738e9482af055cabb8182850303640658f55002a39aa04cc2811e51009e22c8417296637240738459082e1b0c04c8649004d27d62b883cc93630b34608497f804615045f94971931614e44f947f988a24c123abd0b90a5518ce27d84f31db5188607a8305022d18461828ac501750bbe210808504620bba2efce67060639622cec505193d14661f085df23b10c9e5a686ce8633111c4b841498cee08142e6943d064e08c420a87f902921d5c06f8286855f2a2c54484f114d9008e0118383071a16ec38183190a32167491c923708c21884319864b055e184439f42af950e08d41b68bdd11a2233c7ff82ae8b3b008c588851900460e0c1c685bb0e062f1c2ac873f11a2233c7ff923708c248e43198bdd150e0db411a82af86be0abc2ce84de8a33008c1c685bb0a3248e45888703178e2a1c2ac873f11a2233c7ff911316a648dc23084df0c362f742ec8faf17c91466011838d247248dc230861b0c42192c28c86118a92184228cca870b761c0c5ee873f11a2233c7ff9177029e14bc36584df0bc2221c5f243198632008c1c685bb099a48e42308519168e2a2228cc70320ba235c3b888cf1ffe234442088d311061f6c1b6829912e20ebc4bf87130a010c662dd8703071a4174468886911a6220c011801924723fac5444023871a16ec011831915f6146457e49718cc218ec1b6823505560a648bb862d075e1a1c1d98215081604d41c045198e064174468886909b22b747f585d50bb648f457c431980462bd401185bb071a154c57e91bd11a2210426c8add0c961c0c39485191fca0c6457b86f1128730447b04023871a008c2dd47ef8e7207420e5c1cb258e089c5a545bb8b762ed44b887ef03a22ef23f7c53712862eca2ddc5bb17751bfe33d83990fde2d2437f8bba8fdf229c3f78bba92ef198414c863b071a08d4445920f1122)) (q (ReplayFast.packedGroup 6 0x47a03bc9911d82015403b8f590296059c77181871cd6013406f8015101e02147aa8f51083213ec7a793a51026215c04a418780ee3d644c88ec100aa061c27d8f5100a6104c43a41878172059c03b8f59030e062620e841908261e5a0c3c05510ea059c4c88ec11dc603d403b8f5900a63d4423b81870f52118c8a48f42830f1e4c41193ab270a0f9c7238f55004e3d3a0b3ca2f030e39ac0b38f5501b601dc7ac814b13223b0402a84db1ea24dac40741678312061c03b8f5902960154075841d00bd01de0b38ee302ca070403b416793223b0427b854901ea094c3d287b100f6059c723408389ee15cc28940778312061c4c88ec100aa3a541038f5501d62a0402fc983050d015602a899100bd015631080831d2a01dc8c78f590272015477181890336068c0cf8ef71d823d6c73584f70aea032c0b4d0db09fd020e8c780551dc6020c08cc05d1ded020e02a897880bf3b0402a8ee300ee0ccc0c4816502d2285c74a89b11e8d01568c78055088601dc1998f590272017c76089910232264477b93050aea1d8a02fc0771eb20154221833300be3bdc04190d90592046672384e714063a52041c07700aa110c02f8ef701ea011c09c82090f4a0b8418083db1eb63d2c18181ab1e5239ac112821f01963d7478b840d006e1dd202fc0f50272020c3d28119060213dc02f4083a1b21ec403d8e4727de39ac0ca816680f705c4361405f880e3d2a02ac05f00ee01ec04180551dee04d40c98e4704c63d6c1c0886d1eaa15dc982844f14710e0677b808b1cd616d47aa84c108d215c456342638326391c03b80551dee04d402f807b0106098c2608f5512d61fe20c9c19300ee015477b813500be0ccc104808304c64b5c7aa80d914221ef42b7802927ce28e2131cef708d212042468f551cd6257438b8a10832701dc02a8ef7026a053c02f80831eb615c4291819304c611a456380c51cd5098e4ea89d91782082404192d7180a3d54251849d27ad064e288875680ab01dc4c88a871d820154735819503263d2c18087a50f361ec40b38e4702ea05c47a386d31d29059e543814f04c5015603b89911d8204ac5438333041201ec041808f02ce391c1c08f5b032e3d2c50b830116161e943d4846921b2015426093ef093a3d521c0c9911d8201ec041889b0a463d543c3881082cf2644760812b066605d40b88f471d2a0b346088865142e148c203405f82ce3b8c1c08ef700be391c1f6819709090fb67a881671dc60e0477b899100be391c1f68193090b3d2c0ba8a7c80bf01dc7a883811dee059c77189911d8204ac02f8f5b0363022c633405f806601dc7a883811dee059c77189911d8203d423187a90f2606c41998209032a065c7358a17019247ac9c2805f08d23d549cc8f5888c72644760812b060204647a584fb080f065c7ad4381880e391c068803302ce01dc09a8ee303623d44104807f00f601b404183811cd6118c7aa84c1099211a48f594190f223d3c9218f5d0bea4a3a1c0c4071c8e059c771808b00ee04d47a883811d82319c1d18f5b03563d2a1c0c07703720ccc1c04407837201dc19984071d8216c42038ec100ee04d40b38ee31ea2032c2318f55004e12147a7446388c62842242c077026a06e419982090f321842203c077026a059c77181b11ea212142038bca890b01dc09a81671dc606c47a8804b0412020c290851125ae3d544b583fd01b228449eb87b70f5e506a203c115162e47ec2428e6a82cf01dc1998f510b663b0409584071d82059c0c381890316391c7358a171eb611dc27d87e88c4301dc19982688b6701dc199899112cd06c67a88077066606c44c885b312ce3b8a2d9c9911dee01dc09a8443066608242d986210f3315c43b1cba31eb518864c88ef7260a06fc72387b70f7a1e3441a86111e9e009c7aa9385273a39ac0d38f5a8c23012c01c83fb27ad16ce4c88ef7019616c67358381834a09a20d8c4431ea201dc6e48ec102560e0477b84071dc616c47ad8571260a077c72380d903623d522d8c07706663b040958ef7080e3b8c2428e6b0adf06ac13444859d82032c24287ed0a664eba242cec109f21882203cef7231e01721c0c0771d8204ac7a88333070239ac2038ee30312062c50b8f5b09f611dc08e87a90f264eac4fd4407870239ac76084431ea201dc07a83ed032e3d2c18087a521b24fbc1a98a3d1c8d0fb6735808f00ee3b040958a88870301dc760812b1ea20ccc0ca8193030e3d6c50b8ee309f603d408e87a50f5a1ec440280951eaa098c72380271e9e13ac0b88e9484c73b8c0458a7e812b15bc044cf51125611bc0ca8f5a80ef082403f807b01063d0c3b18229046201dc77b808904c602541c083ed13be3d5406c8f17006e3ca4024896b27ae04a409b812f1d823d6474a80f706a2194c21a94bd0b66173c64543ed9eaa0364118826304523c5c01b807b010601fc3b18f29009208244b593d7025204dc0978ec11eb23a5407b83510ca63d3c21a85b3133d0e067a182310112098c1148f17006e01ec041807f0ec63ca402480771dee02547aa80d904120e049eb857f22923d621c0c129026e0e0204acf4304620224041809525ae293c92840959e8608a41188089004e10d47a7826300ee3bdc7ae807b010601fc3b18f2908d20254264844307da3d441dc915527010fb67a182310112009c114808300f6) (q (ReplayFast.packedGroup 6 0x13dc0434027811239ac01380151eb2003476084f71eb613e47a89361023d009e03b87ad109600547ac800b1dee00347608129012a3b8c5848f55004e3d3c202857b02c1025600a809480ef0034760800b01323bda02ac00d1d82002c77b87a500aa01dc04cc8a514660aa474a40778f4a02647a5800d1d8201dc1828f2900aa1ee400a8f5900163bdc09480891cd6372427c8f5104fa0a0c06d8f5501b24f7a06dc32f10d901de00a8f5900163bdc0068ec102520224735807703ee047204cc0151eb2003476080891cd6002c77b819f03563b8c1708f5a80ab002c77b8e4701a21e943dc80151eb200347608129011239ac0df85751eb606840d58ee31e960e2c03b401580163bdc04c896b0132002c0448e6b00aa00540a68269011239ac0058ef7035615c47ad4099801a3b040448e6b00aa036c7aa8015028e053474a8f4301ba043c99f8f4b0606026206ec00b1dee1e8c3db80dd01a2391c01389cc81bb0034760800b28a63bda06dc00b1dee0034760812901b2036c74a8169001a3b040058ef7011239ac06f819f1e960e8c7a1814d01ba3d6c27d81011ea1037e06e8f5b001a3b0406d8e9500163bdc06c8ee325924db40ef8f510826452419a8f4281bb003476080db1d2a002c77b80d9011239ac02a81a103563b8c7a592c907464db41638f4305f6448a06dc00b1dee03640068ec10252022473580db1eb606840d58351037e1ee486c828509b9036e0448e6b00163bdc06d8ee3033e037a06dc14700163bdc0068ec10252036c7239305089e0d447a740db801a3b040448e6b00163bdc02a80dd12ea203c20c8f511e9e13ec9d2800f892e28ca006c0891cd6002c77b8055034e3d6c06d8e950276059c14080151eaa15dc00780dd12ea203c1fc841908423d447a7846f0772112c20184ad0f7e10d4419813510323d0c173800c801f022473581a71eb60664771800b034a036c74a81671dee04ec02a80151eaa15dc29182811e96391c3fc8451111a018c164800f0f0a1e2c1a88819106e21547a784ad0a8e0e7c1e5835b08e611ac2d04167811239ac0d38f5b03323b8c0058ef71eb204dc2ba8167030e3d5420481891c8e4c140438443089e13cc13f4189811239ac0d3800b01b63a5402689fd02ee025a0c3c167011239ac0d38f5b00163bdc2ba80db1d2a04ec026805501c602141fc84111ea213cc0434167811239ac0058ef701b63a5409d804d00aa031c06c80851eaa105c08fc4e51e9d036e06d84e71eb1036e0448e6b00163bdc0d38f5b00aa050400a8f550aee304a044c0891dc6002c77b80db03463d6c08cc5711825036e0448ee300163bdc06d80df82da213206dce9501b61edc3c680891dc6002c77b884d02de32e472340db80163bdc09780891dc6037c760819d01b5037e06f80891dc6002c77b812904d221340a6816f264a391c7aa93f10f06284206fc0891dc60256005811880f704a406582fb072e01dc9e587a508d201ea044c14f00163bdc05c8dc5173e1e443c7879d0f4e1ec404481f501be3b040d68129146601dc1c4870b012a3a54a9686b90abd025604a8f4300163bdc5cf878f21b202241d48f470296093478b80df1d821e443d3807705fa28cc385814f017206b41c481af0a9204a43d880cb008a0df42af833509a2047a0a5c2eb258e0914130932d1c8d047e3e28037046e1de41af85090ffa3d64420835109fa0fec7a7409580163bdc5cf87910f4e037c760807705f6022402a8249012a0b9c171893081bf02240058ef7173e1e343db8dc901be047c0d48f5b02ce3d0c12481871eb204dc0a5418781ee194c84483230b49059e3c687b700163bdc09a89f4829715d41e6411f81be0224005826901ee256206fc08900163bdc5cf87910f3a3a54097952d058e037c92e826881bf002c77b8e95025e0df40d48f5b148615d47aa938d1eb102260058ef7173e1e3c3d887910f3a023c05c80551e520a1c1cc839301be3a5409780f32a5a0df40aa82c701123b040d482f91eb63d0c2a794a28113002c77b8e95025e1e443ce952d0f1e1ec4079836b0dde055426787a71b8a4cfc18380892311037e05c82870726015406f8f43028a0d3206fcf2901720a1c0058ef7173e1e343db87910f4e04d408f80df1d81047e181807681bf06a406dc9f51eb502560a28055068902263c787b10f221e740058ef71b8a3a5409780f32a5a4dc40aa84cf06d652541c594dc80ef04a48f8400b80ee3d6c0ca8197050e002c4c88ec100ee3d6c0c58ee301ea065c0ca8e6b008e015404a802d038a090410081c911ee3c5c1fb80371ea213e47ac8089248d0256028805510ea002c4c88ec100ee3d6c0c58ee301ea06547358197008e01541fc80951eb204b427c8f51082210542078f551eba3d3c06d803926ba1e443d3941f284e045c7a1821705f62e1478b89890519025603b8f5b032e065402a89bf03163b8c735808f13223b0407a841d08263d547a88a09270a15ac3c7852113b90226047841d08323d547a793850772440203dc7b10ad614842af405f80a20a1a005c9911d8201dc7ad818b1dc603d40058f5904a61ea43c981951cd632e403d8e46801701dc7ad818b032e065402a814b0312002c075805e801701dc7ad818b032a062402a800b00a621d2005c0771eb606547aa80db13223b040c58e6b1ea21e5c04483fd0016) (ReplayFast.packedGroup 6 0x21a483a90bf14de2dac2ea85d9030e2da20c4c36f0dba031485f82e502d2230c434905126ee14dc2ea90bf02d223143ed8a7116f20bc411a85d916ee061e9fc85ad2ade406c187828682e715a4393814d143a0d1c55e8399018a3e9c35f86cb0dee42fc1c3836f039605cc0c1c09d26ee14dc5be41738dba05a4461886902e6060c9818b6715c23fc46e58f67056613ba0c1c8c310d21f9c0c193770a6e2b7a0c1d50b29ca076c7f985d527f22da20b9ca5914e6531453741698dba19147fa8a6c82cf0b9416085a482bb013402982a7157e2f120a6c56909e9052e1369055112a03140a594c9046656020a5c5870cbe176c136887320aa0d2444a84232095048e9bb8b7e823f4ddc642400382b6036c3369269182614541a3949315aa3df46ea8f650aa20e1c26680030dc2043c4388aea800729340018c28821f3fcc37186fd115a038e15988a081bb1bbc88640dba97e0dac1b7836914d2036c49980e302b6047c28884be81b70dbc1b5893314d20da406d815b01ba043a001c64f0e4a000c11e40db86d6036a08fc36f14d245f4087c36b0a7e2bfa06ec4330cb602d48be80ad01ba1f82071c0ad01bf1594a7d40dd8d221fca06dc0db06de24ca06dca690e4a193c001815b0aca08f2069c5830b49026604e80990a662c8204cc09d01622d0c04c844902b6233421990488163150404e40ada2fa51bc20b80b5248a44140ae81ee8133026438d8b20814355a4a17409981320274824892f02b6219a04cc09d0eba14fc8df8afc812b198431d8299046a222c1b682ab11222592044c219043a1a12043c661071a0c6483640838162028203bc5a90b4e21aa02ec0f70245015602a8e7300ba39c403b8bcd1cad01de0278e5900ba39c4035806d00ee0bec60882c7069d01de02e8e7100d601b41a6405586de0db402a8e6100ee05c472b804f1cb2020c58180511cce008403788891212398c0f480b514460f544c383c91ced020e02a8e6100ee05c472b80511cce013c72c801f00da020c4448e6303d6444458b88b081070154730807702e2395c1b4805d1ce201ac034801f00da01bc1228ac90026398c83182d106f624ca03bc077274238fc02a8e6100ee020c73b845302ca396c507805d1ce2014473382c705ce0ba4731408380aa398403b81651cb6283c71f805d1ce20144733802100de020c16382e71cc60f4c12784430f11020e9d080779c7e0da402e8e7100a639ec0288e67009e3964035801f1cae01dc731808901064444a1090191d1216e446085d1124a0de451d4083804201bc1eb8e57009e3964163810d0f3e21f40288e6700ee398c02e8e7105b6049c02a8e6106d2014c73d806d005216548d085a91d1208442dc8401117217a4005867f2a0d01de127888880ab0da40dc807700aa4e840c1405580ee0154731806d003e07ac12d83ab0015015603b804f1cb204a40298e7b00a2399c035806d006e082c0418e77010e4e8472b888900aa09143cf868909c639fa043c0511cce01dc0278e591c7e093c4448086810713ac72b93a100ef0144733804f1cb201ac03680771cae020c4f580d712e6002c04c8e631112091404a409980d601b412d80958d120222041c2c7009e396403b8e57021a1e7c01a812900a639ec0288e6700422eac74480831cc648a4044c4eb1ced020e163804f1cb201dc72b810d0f3e1f1c01a812900a639ec0288e6700d601b4014820b038e29ac0f084e30ef638fc2ca8e7f07f6505c73b4077858e013c72c812900ba39c40298e7b00a2399c010806f05ce398c03b80831c7e093c53586f50f8a0fec3c28e77273e02b2041c07700a2399c02e8e7105ce398c1058037058e013c72c812900a639ec0108029010639fc9ed8e7707f60db437a408387fa274203bc2e50372006c0108d1b13d6035c4b9816b00164f6c5818e7700ee24e452d407788aa116c138931680bb01440278e590bbe022404a805d00ee395a02ec0991c7e00cc04480531cf600840698e6106ba017420083fb1d1239dc91493c31cc61654041405d811201440278e671cb204ac02e80f50752396c0b68e7281a738fc0278e590256014c73d817302ca39cc72d81b11d0e0d4c0cb8e74813305c40bb80991cc1025600f806d058e025473181eb01a6098412d8e73074e002a069c06d058e007c04a8e6303d60224028804f0bbe399c1078e590256014c73d80291c7e00cc06d8e5712aa0b343d48e7304b2002c06988b906c60fec74494211ced036e16393a081330ea473940958112013c72c812b059e0b2c72b8e7302e605dc0b68e611c7e27ac72d8a0f275e28cc90b87a50a6a28da044c04f1cb2014c73d84f926863a0a043d3a11cad020e0288e67038e013c72c85df0106395c9d082c726d21f043e58a2681070b3c03bd1c712a90176107830307dd0156168810c804f012489c4015a1460fd2006c9f10a3d002e0058ef7002a003402e8ee2801b022473580771eaa038c0058ef7004e391c068803300aa436400a8f59001a3b04094804701ea0b24221886d1ea20ffc27c93750d021ea42ba877b1eb606ac2439411109a461420b8f5d1e9e13a413382111d2a3c5c0a58f2880ef009c02a90d9002a3d640068ec1011239ac0058ef700ee3b8c26e8b09010613e47ad93611ea101de00a8f590812002c77b857f004e391c068800d1d82022473581a11eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x557c49241b18c9219a425e85d50b3d046e08d81ad871241f4467876d0026253c3be8904823719241c4907d11a221a4469887700261b7408d8669097a17540cc411b802644ac1c485190e02192494a8595009a015402781990baa0b648ec830d0c3211c41f181391dae5394181819f1e4a4f247df811b102a15141e5411b8f461f2c926811a833f4da490e86cc8333014c02886a91b5e189c13841839ef611c47bb4107871226944d591bd119e1db4367894f11d5004e0098727020e1d6208fc5410a8a25b2083c11f0ace041a091c09d137213c44a341078026041c04e853713cd041e08f801303061d243918745020e23ec0918189928e14dc4a241238dba014402783391346048c4c99271131d048e1c58122820f01ac036834d069e041c37541838ad2047a01fc37511f9004e08f803f00261d642b3848e8027047c0c4864b0026060c91b84ca832702bca9b41838eaa01bc609864b00a6014400f8021009a01b414390bf015e05a434d95370ad6056c29792370d8a07ac0c193eb0c4605f629f802282d3014402686710521004e0c4864b246e062408f8013003a01ac0898197034605f2009c3890eaa192c2a4806b00d2014400e801f0042013c036806f07061cac1c2811303d60d3c0cb81a302f6004c505856b086652dc22e86d70d964fac19685d502d2304a0c4c11f0eba159c1de41698e52060a01fc03f0312047c3ae8053009a1d1c04e84df02d2129425489a5134e26020b4c4df013a22d451a85490ace15a44f389cb134a14d4383842b13020cdc32b85d702d2287a0c4c03f023e2914502875b116a1d1c51d856713de06240a689ab139e1414414418980a6013425284a91356269c4c3403f949a047c2a4805300a21d5404e8a51031228d405094a10bda254c50f870510c6272c468853f099a008c01f810e83131d54528809d023e152438090a111a221040c489a507b2272a0c4c053009a282ca9b8981087214e44f34169a46e007c03686f102d1061e29d89e2830708e44af41738046261a0b4d44d0d79048e029804d1ed611c473640199116224400c411f809a014c248811f132e048c4d5816900d6013c037898f02e614dc4c991bf02b6145c4b185051faa3a047758ed909561cd20b9c54b132646fc4b0411f82d2060c0c3811f0aa205cc4d9411f809a014c0b48183030e4d0c08f418793b605ce0ad81728307048c290848e82e70e6495e41698246060c29d816914ae156c0b9418382460cc44f78a0529f625820b9c9cf00d6014c026806f149a146c283940682d301340298491132e013402984910a8226aa0a5c553131d048e02680510246052c3aa8a0d14a205a434d828704720e4c4af4169809a014c24889af02d2192c028801f00da528452081730bb228ac37885af03063f1424f876f1315060e028804d0b7239942388f3482e7014c0268fd11d0a11c47ed414b809a014c248806b00d2013c036806f029626bc4cb89a1116a18044ce89a50bb605cc9a1898f0a1618cc7e64173809a014c24889a5134222d44ce85db00d601a4036806f0c020144510898d2a02245c1a7833d1f0105a62a889d282971d74609814b00d601bc029804d0a3e047a0a5c06b00d201b403786010aa205a44e289cb094a176c0a54169916a27020a5c053009a3f1c23b8e7c82471ce402680530922048c3ae899700d6014c028806f0a3e269437c850d0dc2263c2a98f391f96218449e80a1133a42842dc92ac8247304c029806b00de147c0268555023f501ca6185051395028602980510cd650f2040c6632a6901fe03f8fa7029a020403f86570ad210bc50e8abd0732031435a81630e1a12d480f83f302461192040c14d014201fe03f8569157a1d44386875502d2429c0a5407f800615a40a6811f143a19e455e83990ea2031437b870d00fe06e42fe819301020ce40c38ad681030e2c15a83b5101620243f88fff06160c2408a81f5036e0a440a7916680ff03140d9808100fe10dc34f913a823f05cc0018199030606641cc8173052615a49be86f70d96000c15a911307161ff43f8811f0672062208fcbf3013a14d408f41998732000c0cc92790dba027485b89b6833305cc50e854503270abc2dd4189818a51e414341878a8602720c1c23915ad05ce0b987550d5d05ce14981698ad20e6406285e517b631920a5c0c5073215a463290a50929048e015816f1195043ea80809881c70e2c9414003800619fc0a68abd0d7e45ec2b480030cfe05348058c130a2a2af438686f70d7e03141cc8a1d0cf21c8c0718b7d0a6a2d5435a8657157e540425a901f258a05ca071d00b01c629bc5388a770a1614d42688a6d057e540452c40e3a01619fc062863b02962dac5bc82990a1614d42a58b511eae1ad4217950110fe52e45b78ae4800715a43a88169143a000c5c58755170d000e2b48751143a000c0718755021e2dec29a950116a5043ea5a8abc81c72af43658169143a05347d38b570a6a048a001cabd0e1a05a42b48a1d01c605345d28b9d16e22bac2c38003021e13445bf40e3957a1c3437b85690ea228743aa84df16da2e645738ff30b0e1b8c80588ad16f61344071417397362ba453c92a9172505a650e8abd0d96060c0598727029a0e6406290bf0ad21d4455e870d0dee1b2c7d3817305ca287433c818906de1bfc53781690c8e08d446288c30fb6) (ReplayFast.packedGroup 6 0x249a01dc04d00a6006c2458443002601540378431030d006e05b8013007a00fc00e801b0236047c01d809b012205ca01dc2a7008615241c4954d11a6220c0b986390526198402980510d0e00ec2ea943b12d2454438e411f816e1c9c4b4409b8136258a08dc01b047602dc0098051009a52bc30d8969003e01b41c2873104c902de009803d007e014c026801d016e046c493806900a201b408f917d055a002c14393430532065c59d88f4823f004c05b801b162e047c4c3411b80a6013408d84b912c5046e8be80ae816f004c01e803f003a014c02684430036024425c809b8c721984035806900a60144036806f132e12a479b8fc9016e0a4c34388911fda521c49e809b1fd242844ce40b78cc201440269023050e26741c490770b72417a048c013007a00fc00e804d00a6249c2a480b70122297205bc8911fda0e34aa64091802600f401f8053009a249c2a4801d0942046c0c484430036091431c805500a20a4c14e82870712065caa68f0d11a60a2409483ab110602447cc94ff04c21774792401b802600f401f801d009a0154034805300a2006c03682ad016e002c14c82d311d60a2404841879356060e13d8090821b03c458b8a5681e301a403682ad121a0a6400540af80d2014c026806d055a002c14c848b11d50246029804d1246395200ec01d148a01a40298051003e0134036805516062c5c8a88929055a24040f58a1903b63c8c792847105a6268200eca49003a006c00f802113f20244457853713c6271483288cf0eda14fc4bd917d0efa2402048c2a70aca061a021c053009a02bca11403f807a004c048803f0ea2010c28a8053009e065c2b48ecf1f5243dc7d940438a2a2cec0214091802600f401f8053009a01541cc81b28087265c2b482a6807f0e24391806900a201340368287015e239c33d83410bdd00f60098053009a00f401f80910086064c884870f015e54dc4c789a509e224f2021c03f007a19fc00980530042013403780551f5a3ea41fe80431d4a03c4221844b07a63e92021c043058e00f40098fad00a63ea41fe804d00aa033c0278ecf012200fc33f810d0f3e20d42588543095d010e01e80131f5a014c7d483fd009a015406780511e62013c7678091007e19fc021801f00da4e847528035024e1514257886f1062083410590d900163c7c9f781eb04b63932078c0cf095e20bc418878d21b247ac9f78ee902d63932048c03f007a19fc009806b00a60144021801d00420134027806f00aa060c3258c4303624544089911107ae3a440cc8ecf1f5a3cc47d48ea51e3e3e9406783fd01e2049c0e3820b0772019c3ba886f0eca209c22283c9089a02441f487df145506660c181b10327014c02680af2a6e0e344d74183809a014c0c989aa807f00f4009804d00aa014c0d9818308d200fc0cc838d03590626026805500a6013c0c44183807a004c0c14189a9de3b520c1c053009a01540d9811b124e01ac03681c50ace496c1a6818305fe06220e2c04d00aa014c0d9838d036f150450641b39f5a11c47d441b1a2a201b403788b50bfe22fa01ec013007a014c0268549124e12444d2806b00a6013c037851f29863b747e784fb131d052e0a589968333293492d819912ad06b652b803f135d046e026805500a6014479984711e6d00f60298013009a00f408d8399135e249c0cb801300d601bc506851d16750666026805500d6014c03682fb069a0ce40c1411b807a004c029804d054e54dc21c811b0ad2282c4c5853d13e5046e02680532a6e10e423f82a7141601b4037811b22a225c445a85fe823715a452b403d802600f41c48a0b009a014c23f85d52a6e10e408d89e70a72260208dd1bd0df21b84468886929861c5201ec013007a192c621803f020f26949048916807f004c3258c4322a201bc01083d7003a01ac089804d00aa014c01f84710ea613ac7dd403f820e008403783d722223efc01f8f24820f013402a806b00a601b403780a10696146c0c181c51fb100fe0298fc9009a0154028806d00de17fc7ef81b30c4900f6009804d00aa0e24028804f00da01bc083907d11a62344467887710d2046c01e8199007e288c0d684711dae3cdc1818957014217fc0d88a3a835b014c028804f13ca227c4ab80a1147500fe37c876d2206004c02680550712014c028804f00da01bc0d6803f0baa17fc18680a1038a11c42048f3313ca083c46c81b6838b014c028804f1f923b5c79b84f9166100fe3b6805300a2528450a912106d230ec01f41b7809a015402980510086013c06784711daa3ccc4f2812b03f906b636e88770026013402a805300a2010c027806d00de16dc28c912b0bfe2a0c09581b111b606b40d98fc9019e11b449a87770f221f240e281b716590716009804d00aa014c0288f330d52007c1228a250d56473c65c8e52836f014c028801f00da1a8c0f688e32a2e091c35541b388e216e479b41ad835a47620d8c5d9113e06b62388fde833306b4526403d871241f446888690cd2013402a806b00a601b40c1803d149a066451a80a10699066650f86e50c7a1c049bd403d87121be40cc86dd097a1754354829306de00f20ccc05300a2288c1ab91450baa528451d411b871241f446988770236004c94a8a3b0c92066429889ce8237004c94a838920fa233c3b6811b146a1b740d8833306721b3c19e894d11fa)) (q (ReplayFast.packedGroup 6 0x18c20b4c1691a8a049c694805b00b2015c2c5858902ca05c46ad8ce301ea022c0c4c7610f024e6c1a88de2830f022c0c1c17119c505f6047817382ca356a0b7c1e11b0d05a617d805b00c2162c2c38185031a356c683808f02d236740fd8795017505a60c68d07032237cc18b8dcb026234a40b88ce3248e226c20e8dea82cf162c2c381f882c7245491e8fe902420f0ca2b415f8cbe4a720aec08b01aa211a091c4d50039047e371838d067a180a08ec77f1156217208dc0ad1569043626685870e0e20fa056c659246e048c609811f162e02b408d867f077a2aba056c3850fba1b1435f944d162e048c6098149023e19fc39080ad1fee1b9c33d903d17a20434a94811d168a0f0458a854918e21414266899b18f1048e091811e829314cc60941238cfe2b3208fcc13023e05240ae8123288e14cc5a041238246511c1c28515181e1d3c2b58f9b02be5404299836b1649057e91c836b09d9057608f83850a7e40e4011414b8a0a30d20a4c11f288e0e148bd815b0d8a024c2958195032e42fa091c23b05460e4c06290bc823f0e1456684df2986145408e91ad236e418c7ce86bf0e9612fc7ec836b052904761de811bab1a45ea089c84106b102b62b180ac821b0e14a8080b5211e08ec1e8920281f703ec08940198cc20062083c6df0df20e341b582b3067a163416e9463160e041c09b8807115607641d794e501ae179c14f410785660e341b586070d4d03c609490db023901a60a08068816f1d5445340138026059a056c013015902be00982ee8143004c0a4409b8026206a04bc01312250256009843a8127004c5ac409180264d32042c013012d01ee00981f280df004c152406d8026024a035c013062501a6009874c80bf004c195405580260e42029c0131451014600981e4809f004c31f404d8026219a01fc013103d00f60098816805f004c84940218026200200fc013206d0076009802e8037004c04240178c9a1b241e285ee802700840098017003e244400d920912a5005e00d8013002e00f439c84d9007e0074482403f8036014c026911306da471401f8b130cba19a414988d721d2218c317854902c6052a021c65701290086009801f00da01ac1a78051009e2a52009c0130726008201dc07b1db9004e01e801b009a1ce43ac8055002e004c0358053009e3ba47d48ecf011e4c947d9803b09f2304c29b8884807b0e3400d4021804200f4009806900a201340378389052205a4021403d807a19c4009806900de010e33e84c6807b008400b801b0e72004c034805300a201b48748293107600f4156869d2942010c02f8956808700fc47a89090a6e150c47987a111d100fe382804d009e444c2fe8b130372235c6fc81ae807b013402a801300d201bc12282a30512132426380b519ea1b9a010c23b0036010c00d8021007e00f402fc8e506aa253201fc8f506aa27da01ec62f0466005c00d803d119e3ffc1b78a66807b0e3c38290770e7e14dc85589e0804318a400d805300a2174c2e786cb0dee17540918021007a1364482403d80360e3c3178053009a00f4467873f0a92154c2aa854f283a14a45fc403d80363ffc0af402191ca25044a9850b064d007e04d8012802f053c00d801300d2014c028804d00de0e3401e8017003e017c1b08b1311ae41dc010803f0992131c21786750ba6126437b8df880bf247c499853702b6246a01fc23b054619c48744021947627dc29b8090803f005c00d8739003b004c00f806d22f62c5c1c2865926b606ec34f868f24762f4200bc01b0e72017c050801d0eba195c0098069004201bc8a8906307ae005a00ec05f0142195c0a7803d00360e3400e8b1311ae1ce4035805300a20084027806d00de282c1a7803f22a21cbc83183d70d7e1b1c0b786a112de041c2e9832d0e9e1102050c01b00be05f4609403f80360e3483b801f00da07ac39c8013007e1a644928a3511fa4164a31933c807b004c01e805f01372c0ca8092370d2a2f1202fc01b071a053c02f809b182a23d204dc01b029e150402f409182b6278202fc38d140a24241b6917712ee2c4c52288d720ee28ec0508043949a13644ab403da472056c247401d86c245dc470401b803a006c009803d14821d7401fc05300a21a64a50403d803a2944506801b0026014402687590eba1a7c3478699295e007c010806d00de243401e8a2b20b2435c0f5950107a500f637d85d90a7e49cc4c59501126d007600d803d002601a403784c702ba19e43a4801c807b004c34f8399009a017a00ec051009a01b414382910476135a00dc01d003500ee5028505139d00763578331002601a403784c7003a26ac45a8a3b00a60144027925b12ae273c1f28f331daa0c141cc8fa8803b004c034806f098e0e64012401b803627cc2998a0c80372834009801b003a12dc29f898a803b06dc0868a488037004c034806f098e13043268433141a056c466854114ad004e009803d007e007400d8a0d007626bc25280531f920624035806f13a613e428e8fd8807700fc009803d003a006c078823b141a0134029848909161b644c5853513e5006e029804d016e006c245803b0086264c29b89968087006c009803d007e007405b803b008602d4026844303060152021c06900da0ab4005829911ea14dc479403b809a014c00d848b016e004c01e803f003a00ec05a80af0ad6) (ReplayFast.packedGroup 6 0xe607980451ada00d40008deb00ae162c2c4805b1a0e069c6f980590f6e1d84025803880b700046f580111b66290c0344045800237ac017858b0b1206140c8818d1ab637cc6838045011e02fc176878f01de03dc3b280351a5100060008def082e4e2a010c9c91a51000620b805b00420002032c5890b0e0ffc2cb4021806a00cc6948ce30276039c00d4001800237d420680111b66086c0108d6d01ae01ac6f383bb244a37cc2ba8057244e341c02293d6800300846b680111b6600bc6678065000236740318de700ce01ac10c82131b96361c0e486c10dda0732033cccf0b0e00d401b825500ce34a46c385c3005a01dca10406b8096035c02b85890b0e1dac40e83eb09e601a66f981a90081019e01b80331b0e256c67140638776120c22b8062800308340004065802236cc0108d6d01ae00bc02b8ccf00ca0ffc6f383bb244a120c22b8df30aea018c6ce81670f9654c2031d3c70b8a073c23e85ee80b700446d980211ada018c6fa823100b5018e104840d00023674111805b875a372a000c0d700ae0004024cd07034a01061d28dde800301242c5858703f21f2c3e7876b0f22000405d4021882e210c07581851ab6082409e80111b66162c2c3818d1a0e03349ae87910f9e20840fc8d9d0446228c6e580511be90046010805b1b9600bc4e48d29008237bc03489c30412089c6ad80111b0d010601789c90081016e11680d2809f1c4c206859b00a100860108d6d1bd6018c6f7857f01b200bc02b858b0b122724694803500b6341c022804f01de03fc6ad808f00cd013e02d8d07008a00bc4e48d29006a00846b68deb00c637bc2bf840901b2013c6e5805724be015c667941f0ef237d410a820f1b0e04146ce405b804235b40278dcb04f2016a033c7612a61018e0a088588023004404a4021809e372c01785870b0a019c6f784190042018c1138d9d1b0e272469482cf23fd019e074813d009e372c6f5858b0b0e019c4ca801b1b3a08241178df500a248cc43c40678b12106c2078df51bce014443c881d285206446f9404f805e2f8a01cc5c71bcd00be02b85151bde00e46ce8067027e01846f1804f041208441068df51b6600bc01e80e901c203946f58d6d1a0e338c2bf82a0809f0294694803500c2378c03380391b3a012428a8def05f6015c2c5858703f61f440358229016636cc0698deb0812013c3bb40d3882e03b40f840b380ce01ac11482fb0b16161c01c8d9d03f61f2c0528d29006a01846f183151bbe012428a8def00ae50c46f5841710860e946b6406b85f6162c2c380391b3a07ec3e687c300c2378c033813f0a2a37bc2c28d87144a09140358409081a37ac6fa803d046236cc344824b19c502a63e190d90b0a50549dc8ce3088602a2035c2fb0b16161c01c8d9d03f61f343e185851b0e28940338311014a0bdc3e988810fa234a401a80611bc604fc02480570eee031c0358df50bd20a6cab38db2814b019c01c8d9d05f6162c2c3858501ee410c92c82c71b0e082c91040678a2a37bc0338d29014a13a46f140a59b9600e46ce820f05f6162c2c381fb0f9a1f0c0338d29012a361c17985151bde1f4c44080511bea106c2d49421005a0f5a04ac58b0b0a0b3c0f040678a2a37bc6e582fb0b16161c01c8d9d041e07ec3e9888100a237d466780611bc6410c004c41b001201dc11585a92799018628a84e51bdd01462c385850e26087420685ea80730c7c6ef83171b960c7428a8def05f6015c2c38585007237d4389821d081a17ac440885b0fee0cfc1d183a1058e35b46d99043027a03a41108d2900360b3c6c388bb04b6338c2748de3081e105c6f38deb00960dca01cc31f1bbe0c5c6e580a5064a14546f78ccf00721bac821804189ce34a201cc325063a333c3628103008200e46f384150b2101060208deb009f03640678d6d031a341a020c225083e210c6b680cb04ea341a01cc5151bde0ffc0258041062e372c02b8ccf0b16161401c8de3020a00246c39043006e34a43ba82cf133100e628a8def07fe012c17d80570b12161c01c935f00ce1fd441383eb0a0e13a419f84b31a51010611283171b960c9418f831d199e018410a82190d8a040c6c38db3039209dc020804f11760ca40f6813b0b4600f413a9129012a0e742f780512259013e12b804f078902be42c8de2814b0e846d9406384420082030cccf041e087410a8d9d1bea361c18e832501a5016e1d18dde80b3036451f40578b16161c03080571ada04bc09a81291a52372c6a2805905f60c5c8218d9d243e05a202cc0571ada04a46a2812f1a52049402e405780ae06146a2812702ca34a202bc13900ae372c098812b1a5227246a240579ab6029469481271a8a04cc6f780f300b6016402b806300c204942c585890b0e16140968191031a070c6f98d07015e023c6fa87650ece1e3c43d87b523d617ac0aa854d016504b609c8346814b04e402d805900ae04942c5858902e2338c04580a502de351409680f5031237ba0b7c17119c606346839141118236cc47f8d86814b05c4671808b0272016c030812505ce05a46c387c50f0a029412594b91b6505a62c5858502dd04e602d80610b16161c17d81691bde04cc09681391a5235146e5816501ee0c5c18d8d5b1b3a07ec3e690d9032505be16382e702dd064e667817119c6022c053939b088611446f18deb1496))) (q (q (ReplayFast.packedGroup 6 0x1960b6808480c30204287868280872da40218b950a822e0a021cb931706010c5c88065172e1d54285864b188614540304065970601942998b7680cb1ce48c581d116be149457140619726456c57140438086019c5ca404396d22e0c5c98043172e0194386867300c215244438895015a238c50382990102000c5af406780c2010c6268b9680cb01842a48043172e2e3c001856716be2e0c5bb8b69094a10ac1a18b9280c32e0c0218b971726000ca948b5f0e1a2da428a850b0aa22e4c33f8b8f0bf2176c7f0404380c202b4471844700862d3a030cb9500c222f404f40638eba0042030cfed071a198439e870316d1017e3af90a280bb53845c7405b867a20e47f94057869e4264a7c405387124dfa028c67f00f1013e1618b0e8093418480a909717ed011e2738a92808b1c4474e84fc80830e1c5348010807b174ca2b85cc80730db44bb402f8dbe27fa016c711014100ae33f814c80431b2c262401f8e4a01b200ac17b05c605fa008c5151f3a00ac00f803900223b2c07a8021002a00b47c84015802a3e640088ecb06a23e741299375166a055c7ca402d803e00547cc84e5289e3e72010c7a50f62008473980111d9603d400f81711c96022c0aa8523032a3e7a010c01f2a2203240104015808239cc067803d1dce004476580151f3e148c23a8734802b010473980cf007a3b9c047802d00223b2c1a88f91002a00bc725939b2422157a00ac01f008239cc290801525fe008200ac01f005a0104739846908e215ac7ca81970029010600f819500223b2c01e8ee701ea007c7cf852302e20574725402d805e3e742048e4b01aa114424d8579007a3b9c9d8878b106e12b423480111d961e143d380f526ea3e548ac802c807b059400f403982ca3b9a017c171003d00b62728f90803f14547ce8cad1e05004600f8f03002204647cf402182e2392a00fc01f1f3a0084015c4e71d4100860c7818d1ce604f40088f9f139205c40e18e4b11363e6413d844308a63e4420b89190036130403781ff1695007e0c28ee700223e7c0c6818f1ce63e1c1c68561289e3e62008c1911e06004428a857b1f3900460088f950b8e007a008c02b1ed2007c0ce8ee700423a84781812f0282004496481bf208e1edc3dd878d121e4e347d08f99084208ac9c2801b075a39cc0708f468057007c0ce8ee700423a84781812f006a00440df87b70f7a1e349c693c11f323e849c284e31756086c7398f2d04ea3d1a010c0f7035227247c382fb0986256482183511e5a0b1c1738f9127823c747d08599033d007e78180111f3a04dc0ce8ee7037e1edc3c681a7173e39ca008c0cb034e39ca007c05f0e321b9c8ca4009808e162c2c4855f011e45d2000c0011a5214542738dee800300040a38038800337bc000800919c50006020802f00c2378c0008d45282a05c40b58de71ada356c1ff800f0041002601780611bc6028c01e8d87001208a40224009814600f46c3804900c2378c0008d45199e162c2c38dcb005600446fa92290b5200b41df83bb05be51ec3608de70b4a00241ff80210dda20946ce87d110590046020801f00ae013c028857b10f200446b6402b803e01846f180011a8a011c2c58589005603bc07c92291ab637d4045876900a1012601780611bc6333c10480451b96087410c820f1bea36cc6ce922900560412022c14524b203e49df817e807b01846f1802f082e00f410982151b66372c0768090807b00f42bd8d6d02ca01146ad403d8082015c01e8df5081a013c6e5804910920582024c01f00c2378c01784170002351402380570ef622e406380911b6500f600f802f00c2378c0008d45008e162c2c48587007a372c0248d6d01d6050c0b288a31ab6367407a808b2a4e28b2024c041003e00bc0308de3000235140238057199e034403280f11bce0bec18180631b3900f6020801f00c2378c0178417000235140238057028a025c029803d1ada031c6d98065037e379c05487b8808b010400f80011a8a011c2c5858901ea022c8784041805e01846f180011a8a13dc27c8df302ae379a00fc0611bc600bc01a8d29006e361c0198ce3008237bc0738459082e00046a2941503ce47f46f3801f1bea13e46e58713138d01060738417028e079c00d402f805e14546f7403980c202ba017c02f1ada139c69480011a8a00e407a8172807300bc6b684e71a5201046838039008a05940c38d5a807300046a284f7007237ca022c0011a8a011c2c5858904a61e940248764808337ac0178d6d09ce34a40228041009300cc0c14041819e01846f180011a8a011c020846908e245646f3404589ce05f469440418b161624454403980c2378c0008d4509f24d846f3402f9bd615fc06c840900c2378c0008d4500ae06fc3db881d0042379c9dc84430f7e11a48ac40218b12161c27c83ea802300046a280470b1616240b8816519c6356c04580f50ec1000601789c91a5200042758de2800300446d98001030a066c0104001802236cc0008df3032206a4010c0411ad900066ad80011bd600e46f784090ae601146f38021031a341c23a85c12a8900866ad80011bd600440178d6d009206946838a43004101260208db2808b00046f580391bde15cc20480570b1250a4279881d108a058201cc02f028201146ad803900ba34a2022c02f138500e60228d6d002236cc01c808f0091) (ReplayFast.packedGroup 6 0xacc1b582c70de219440568023005a1d5455a8bc909be08d402c804516fa232406e8c78805b008c643401d8de2008c85a8c87058e02b437883cf0ca2008c3908755156a137c14c802d073219ec5be870f07a223245d6801c80bb00c4087803100462aba02cc36d046a0a6485487730ffe074c44190590baa237a018d15100462474018404585321f6444a862d253e237a018c0030046118459240198e06304c2a9838d0e7e233c7ff8019008a016200cc0190de219446098553000600c4468884110d2465ca9c8942808b118400cc7ef00ba304c2a980ad0132142c022861f0031011602e8099182605242a9850b015a1c0c031886100462c7c52f8b1b15be0e3411a836d0e7e2344467884110d23ffc828802f06be175458e86bb0089018e35886df11c60e3411a873f2002419a030c4a508f611e403093f280bb304c299805b858e012e011804e8087008ca61814a803300644714023982614fc02580230085012e02580430e721d7432b843302b62332025c043182614fc025802280b30e3404c836b11ba1f540568aa680af141408988d08097056c02640439826056c021804d02b6010c32b8433119a01cc3ae404380e6010c29f8bf500062c02004c6f10ca20022021c07303a100de4bf8bf4806b08d41b68663094a0a6482d863b112622747ff87d7164e1dc48bb835f29321094214842d07660aec15c9553059100ce1c68c0e804f1544481401980321ce433f836d00c500663308369003247140214019871a08d41b482990c76198415580191116111c907928b0066175444883af0766023491e905b0112036409a80a708161e1486c89352486009c3dc8a1300b216fa016c33501c500262c792a72369000e004800318260cf401a870d058e091401b940d00fe0dc41cc95752a52145401687fb00963d947b7872b0e5a0e2c02b853316f5015e102923d152a232403e890703222e247bc404b868e26d4a41402da986000c14c80090a2a00d4386952907320b1c122833d182600dc339807f06e2012c0e08195005a015c0ba8f648097012c985930d2136131c345404b9e7e2e244d68f78805b0a642a4833d058e06e40e08195032201ac02d80571cde00b4406806d1c920ac413d40378e1a1d54a06403580ba145419e800318260024122807f06e20acc37182c7006a0a4c02582d500ea074c125806f0df600dc3fd8ff1115a3ffc93e91130712019c32886f129224d9c7b28e03294901be0378037a98600da037cca70ca21bc482c958b20e208e41cc867b050e524420d91431732537c0d38a6080970174609800300121f8c3f5900d116e49f47f9838900961bdc37d888f189d012e19e885c806b0174609833d0012000c122807f05661b8c7c792850daa0e2403386f1006a074c025406780861c3c4478c490ff6306465385510219012e02e8c130012542c3f588b71fe613843fd8a75189d00d600490592b16175420d80350ace46fc0ad94b30a5900d66098003250a017419e8009048a01fc1b882b30dc60b1c03385870df6140ca7288b3115a22dc43b87e50ee20b5c16a83b7006a075c0ea812f037a012c11f8037099e3022025c6fb0cce4a8c2de804b07c244fa033d4c3006e2ce202ec515067a000c6098009048a01fc1b8823505661b8c14c863b0c6e53a488f806703a601742b380770de201ba03bc2c70a66013a037c67f0a2a194482c9491046208bc9228f3f16563cf202ec67f00ba19443789059292208c41178f3f0ada3d02001cc13001208e4056806f0a66000c039c56716e9000e0048003058e2a7c5488a71009e502432886f111922ac2037c2c700120cf4a618037015a08e40018a9929860cf415986e3154a145437e84cd0aa204747178567148d00de3aa866d28ea0d1c94b4009a4120cf401b8c132986217424986fb0baa00242998076806f0acc6098533058e08e445680370de2194405680090dc62e044648c7d0b0e1bec39988a0806f002416392bb009d002660980ad231601cc60780090a9253ec01b8079155500de2a8853f00dd00261598c13015a462c0398c0f02b61b8c0048a0115562a74086915715a100261598c13015a462c0398c0f02b60cf437180790dfa002438f84cd22ae04742c38c228013304c0568073181e01e47f988ad0fca542c0eb8037067a0acc371836b05ae08d47ff8365047214840798ff3115620f4459882b0dfa0cf437184cd232e41340858501023a045c00483df0c2618343d4847b094e1dea03cc2350472056c8c586e316e6300c8ab8c530b0e1beca4786671fe23164459804d221e16ea039c58d05ba0e342ba8a85249501be0118bb080d70ddc14c83b680cf1bec035404f809e01bc13585d500e6020c91e807918f2019c643408386e20acc59b8b7d00ea4bf488940798baa02dc91e85e118f101ce027806f04d6175437481db0c82518c31b82510bb216341c5829300ee01cc5bd923d18ed01dea78955480df013c6308c7100de49f43fe88691fe630c2037cc61048a0e341c58c750086000c05b8c07186231bc25286631fe6281c14c929b0d0d013e027811b00de02b455c88f111de041c2f1811e80df01bc0568aad156601fc54f82c5152101be056875524b608e4538406d8c862ffa023c047051e3f0a035c5db02bd01a60ac80c30105019e1c68178809f02b4471401d809e18741ce82430039)) (q (ReplayFast.packedGroup 6 0x154c39c80d9057a0e348de88d1108221a4017805d06fe004408c80af0a2a52c48cb8141011a3ecc79d8333074e0454190823b03c64d5c005402f814616ec2a980c9071a46f446b8771119e3ffc46888691082234c44187db0a161c9437c873901b20b940669401010e1aec35884fd0e2a175428a8141011a3ecc79d8063064200bc1f286eb008201b413984d3027204ba008c37f01ae01c4008408d90d2210498f8feb028216e40314071871a0dbc1b480c901ee1be437085c90c2a0af4468804110d216aca3e9136800705240014057847202a2001c33100ae02ec082807f2812000c05b40578162015a001c3970005015e38d80be8037042c083801a809f05ec12f94cc8053304c2a080f2804b15ec741400587320e2400290870726015c005809704f200a4012849b009e020c06780ad014e00d425485fd011e02340dc848b02022cea027c49b0052013c038917301960392075c44704f60aaa038c66100e203aa065c6610d6a15243a088d3119e235c3ed88831ffe1dc4043404f8936013c252805322e6027e299805a804b03c401286610c761a1c445889080b32b2c5cf4057800a0e4c14c80248097020c027805300b2012c02b954c804b009411c80ca800b0e64002809f07262b6204fc399000a0e241c990b30a820ad45c640058cc20e2400281292572233c3b6809e82530e4c01240fb81f605ea073c33101cd01ae33f806a808b04a402240038cfe000a00bc017008905067f28044827f2ca4022413d87e2011209cc39b008904de85e804480f701ec022413584ba0112099c297008904c66128044825f16b4022412d8cfe1cea095d43f0089049e8468044809b01340224123aae2011208bd1cd0089044e85f804481af19fc06b410b8be60112083c5f1008903fe34b804481d31a4c02240d58d220112061c68d008903063378044816719b402240af8c9e011204cc64d0089025e33f85fa812b12dc022409189760112044c6a500890066377801880f303a40574077828a049a00bc6d1002d0116198804480d7196c3568a1b08c90116060804502b601e2022c04500ee02642ac806a808b01dc022806b82160222022c0c1029e0e3404c80d500f21adc8bb804506ce0acc059807709be46f430788d1119e22ac420884f2326109c035803f012a030a03bc0910182053c04c80d500f2155c215919310a2214c43488d5200a0224061807701663fcc26f40778226025c1cb80990c560084001807681ab056c060c113012e03040918088818302640618553071a1ce406a812b0226025c06080790aca0e4c7da40c18226025c39c80c301321c0c2a9838d0e7e235c3b888d110820354095846909a214d40358393018a3ba47058e7502a2054c37380c1008a1e441b687a70762041c08b9090812b025408980970132137c8fa86df20a20f742ea85cb01fd04ae1c680990e060244334855d0e862344420812b01324c7c26f412b8226025c04c83dd07ca3fa403b411385f6044a094d1e52a6d02be033806f0a6a02ba04ecaaf0139049e11485f6824b03cc609406582ca0192091c0d7114d03a6074853d0a862c6208fc54f0aa602ea08ec53300fd046e198807c82330364008405f81de2f642a280ac802b056c00a40138e4a048c00940038006017a089c0030b25043e00190528217000c0a6402b800600aa06dc00301b5041e001859c820b000c49d410380061aca07fc003036903e6001828a81ef000c29340f380062b52078c00314c503be00186da81db000c233404980060122075c003137503a600189bc81cf000ca4940e580062f2a071c00324c9038600190c281bb000c4d440d980061d6206bc0030ebd0356001875a81a7000c4f640d1800627a2067c00314a5033600189848197000c56b40c980062fca063c0031851030e0018c9e817f000c64240bb800630da05bc00318f502ce0018b3e815f000c59740ad80063292054c00316c1029e0018ba8814b000c66640a380062f5a050c003198902660018c56812f000c5d04095800632c2048c003184d023e0018c2c811b000c5fb40898006332a041c00315b501fe0018c0c80fb000c64440798006320203bc003197901d6001838680df000c591406d80062eba035c00317dd019e0018afe80c7000c5f4405d80062a2a02dc003156d01660018aa880a7000c54d404f80062b0a025c003159d01160018ad28087000c639404180062f82018c003224a317a016c00329a1009653980030a8229ea011c0031295007600180408013000c5e594fd24c9000e00480ad00062a840118533153d006619d94f48007304c299800900325404001401998260064004802300060e0c28a8043186a2d141b68011123a30e41c68b648007008c5868023000630d200cc5390b76002660980190a6602b40118009003a195ca80802d1636297c592810f00622c7c012839516b900c614c86fd0a160adc16285e30caa22cc58283c71106181484a402daa02012a00ec009004600b400e803100462a8c3ae8023123900c6011875503a22c9200ec01d0062008c4538b0301320d1c59b850b252d00c6004805a805b0b1c027401d8012008c581804f164900260118031190e00c402e801d005a008c37784cd05660b1c0568ab5008a19b40048c790b0e037480887fd16fa014c93e404580462f240568ab509be229c02c8b7c805b) (q (ReplayFast.packedGroup 6 0x60008005000e000c00f8005001a004421780950182002c60985530e06000439f88d1108221a400984d109fa0f740228cb48027000c09385d500de539405f400d803e304c005853500022264037400780060e2406280168003007c002800700020314090800d0006026404a8018800f007c609800b023e001c0098515024a3ecc7888fe3034606ac0d48eef00763a0a009cc13003e0052003c0050006007c003812701c9001e0018c13000a03040e181c100364ef401081950322065c00e8e0b0e12004c04a80e900aa40d447c8737000d00860e093bd003e304c005811f00523f8a00fd18b000900761c6800b982600bc00580df0009002e6098533001500662179471091500562a080208027000c00981170021004e009844301c9004e0ad837f0026304c0c080b5005d004e002851500261442000c0010045004e0008064801f000406c400b800201f2002cc130a82145400080050016036460980f31fc50036000838d0091002e0008c1300161504018400b800200143a794fb1826154c02f4005800215ac000800500320364609815b02f6145459d890b008d00160008019000a05dc0494005982614cc000800301b200640058115001a003c0098e43022215ac002815b002a02f45188ee08027304c0028f11229a004c560400f80020364609800f1c8600940b6801f1dc23bec07a808b01ce0bec1ed87a521b21ec40aa8535003a0914055402580020364001817f0346068400bc1130039003e00081770232036c00080d9003a043c05a809d0b1a01e2006c001001a05dc00c8092801b000406c800d003205fc00f800f1826005c01281ab0af62bca00fc00305c6275c03b897d027e007200bc00101b20012007c001001a002c06c8c130ad6148400280590af63bba002c1dd06a20012006c00101b2056c0d181a102da05ac08c839f002e39340078001182615ec06c8111001a2cf2007cbd50039002e000801901b2002c007819d1d72007c745400f8002002c06c800f1d16006475c801f982615f42bd8ed703ba3b72007c0010032036460981a90a2a003c00f817b027615ac00a857b15dd00560bf817b000600544eb897d026a03f200fc00101b200640d485151e22009c784400f8002036400c8515003e3a340bb800e803f000406c80190a2a304c007817712a1003e00080848017000400c80d91826002c00781a71cc21454012400f80020364005800f02120064015400f833a068472c400b8002006406c800f0346067475c8ecf074a002c00080d900323ae4609857d0af63b5c76e809b07463b1a007c0010212006401680330a2a15ac0008c1301b22cec001800f009a2992007c0010e4a304c06c8b3b0172000c01a800f0186007a01ac0010e4a304c06c8b3b0172000c01a86650dae00dc0988136806f000c12f80d501fe1cdc00e82f500f500d621f8433009e04d2019c109003205ea016c0010212006406c81a900573ae40bd8c130afa3b5c48584eb1da1006600080190ad5003600680e48033062c00c4027800200ca00cc0031826013401740178002036473a40018662304c03980010a6602fa000c019143a0cc46098073023a000c0598019002e0e5c7f385490662304c0798073000213342998027026602da013c6e11242043437985d50566010c2d5806e804314cc082401798260cc400b400186620004609801780e6002629980ba80030cc403984cd1826052405f80090dc21bf400b82c705663fcc03a88ad0002228200bc027000601cc1988019029202fc50e807f0166537c2a48c1301e60e5c387872300de0394172862b0132008442f802b0b0220f424d88ab29623fac19985d512921874044826f002d0086387800300e604ac01080b6804f052400180730662009c03781b9003202fc0599475182603cc28a8397005620f445594b106660e8c44b80ed0c1100ae0018073143a01fc05994df0a921c8c1ac8163016d009e0018073066200640a480bf0dc2287403f805b18260acc37480270086048c05b401982920cc40398104800b117c0024013a2b204f4048845e80130dbc0164005925a0042001cc130662000c84380050012007404180f10a2a0294a6186e1291e38e40b180a080130cc4002803700060104299811a800b0cc41c68013000a0384aa688cf1ffe00ac29980090c1618e431a843d0022010c01f806e80130e340098331000a0384aa688cf11a600ac08e8533048a3ffc46887e7110620ac330808105260024040829d01a20da41bf805700de0acc00c806106c100ae1c680e12a9a235c3b888cf1ffe234c44187db013e021c01580dc800b004c1c68003210e00d400280c51cea03ac071403580a200ba009c15b0a220cc4009853f00720044020805280270e343308003210e0cc4252855520fa234c441905b0a7e004402094b7003a012c36584d300d2004c33b8203007900be29f8010805714cc06880d3006a016a001c331005e46fc015800280af185c215843d00dd014612280c50056421c05a893f0dcd01068be946f082e02d4219872502b652dc06f86c50d96231c0358051007e03ea01bc02f01de02b4017c02f29c2159c072402f9826039428a80110056159c07c8125025a015c0634011805e00445ec802f002203ba017c07301c9004619887390206028c39c803700224824033401181ca032405185bb0a16) (ReplayFast.packedGroup 0 0x78331024a000400f80091825)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33524 : (runProg 6 (evenMask 217) (s33524,get4 s33524 0) p33524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h32 h42 h46 h64 h78 h79 h87 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u93 := (R u29 Z1447 29)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s33524 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z954 87),(R Z4665 u112 112),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1828 4),(R Z5723 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2717 u124 124),Z6578,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3799,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1172 87),Z5130,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2008,Z5833,Z2008,Z2008⟩,⟨Z2878,Z7028,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),Z4176,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z5362,Z1347,Z1347⟩,⟨Z2213,Z6050,Z2213,Z2213⟩,⟨(R u57 Z3010 57),Z7450,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4504 u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1544,Z5487,Z1544,Z1544⟩,⟨(R Z2479 u64 64),Z6350,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3372,Z7730,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),Z4686,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z5745,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),Z6646,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z3835,Z225,Z225⟩,⟨(R u87 Z1209 87),(R (R Z5158 u107 107) u112 112),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2033,(R (R Z5850 u112 112) u124 124),Z2033,Z2033⟩,⟨Z2906,(R Z7136 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z531 79),Z4290,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1385,(R Z5394 u124 124),Z1385,Z1385⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7547,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4540,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 Z1611 32),Z5504,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2598,Z6414,Z2598,Z2598⟩,⟨Z3418,(R Z7768 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4708,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1919,(R (R (R Z5799 u107 107) u112 112) u124 124),Z1919,Z1919⟩,⟨(R u53 Z2760 53),Z6767,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3875,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u121 Z1271 121),(R (R Z5175 u112 112) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2078 u112 112),(R Z5866 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2931 121),(R Z7237 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4336 u107 107),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1422,Z5414,Z1422,Z1422⟩,⟨(R u46 (R u42 Z2360 42) 46),Z6186,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7640,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4604 u107 107),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u65 Z1698 65),(R Z5680 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6482,Z2645,Z2645⟩,⟨Z3488,Z7810,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3762,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1119,(R Z5081 u112 112),Z1119,Z1119⟩,⟨Z1973,(R Z5817 u112 112),Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R Z6945 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4128,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,(R Z5320 u112 112),Z1325,Z1325⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5986,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7306 u64 64),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4470,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5462,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R Z2425 u15 15),Z6266,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3317,Z7689,Z3317,Z3317⟩⟩,⟨⟨Z888,Z4632,Z888,Z888⟩,⟨Z1771,Z5696,Z1771,Z1771⟩,⟨Z2675,Z6534,Z2675,Z2675⟩,⟨Z3550,Z7846,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R Z4670 u112 112),Z970,Z970⟩,⟨(R u4 Z1836 4),Z5728,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),(R Z6598 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3805,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1177 87),(R Z5135 u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2014,Z5837,Z2014,Z2014⟩,⟨(R Z2884 u64 64),(R Z7036 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z440,Z4184,Z440,Z440⟩,⟨Z1363,Z5369,Z1363,Z1363⟩,⟨Z2247,Z6062,Z2247,Z2247⟩,⟨(R u57 Z3014 57),(R Z7460 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4510,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1553,(R (R Z5491 u112 112) u124 124),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6362,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3378,Z7742,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z4691,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1883 53),(R Z5750 u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2745 117),Z6662,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z251,Z3854,Z251,Z251⟩,⟨Z1221,(R Z5163 u107 107),Z1221,Z1221⟩,⟨Z2044,(R Z5854 u124 124),Z2044,Z2044⟩,⟨Z2910,Z7153,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z551 4),Z4300,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1389,(R Z5398 u112 112),Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z6129,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7577 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z750 79),Z4547,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1618 32),Z5508,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2602,Z6430,Z2602,Z2602⟩,⟨Z3427,(R Z7781 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3729,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z4720,Z1087,Z1087⟩,⟨(R u46 Z1933 46),(R Z5803 u107 107),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2780 117),Z6834,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3879,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1296,Z5181,Z1296,Z1296⟩,⟨(R Z2082 u112 112),(R Z5870 u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2936 121),Z7254,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4346,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5445 u107 107),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2401,Z6202,Z2401,Z2401⟩,⟨Z3247,Z7655,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4610 u107 107) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1729 42),(R Z5684 u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2659,(R Z6492 u64 64),Z2659,Z2659⟩,⟨Z3495,(R Z7822 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1126,Z5086,Z1126,Z1126⟩,⟨Z1977,(R Z5821 u112 112),Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z6976,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4144,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1330,(R Z5324 u124 124),Z1330,Z1330⟩,⟨(R u42 Z2151 42),Z5998,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2953 57),(R Z7369 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4484,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1500,(R Z5475 u107 107),Z1500,Z1500⟩,⟨(R u79 Z2447 79),Z6302,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3325,(R Z7696 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z908,Z4641,Z908,Z908⟩,⟨Z1788,Z5700,Z1788,Z1788⟩,⟨Z2689,Z6542,Z2689,Z2689⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4674,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R Z5732 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),Z6610,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3826,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u87 Z1181 87),Z5140,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2025,(R Z5841 u112 112),Z2025,Z2025⟩,⟨Z2895,Z7087,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z478 78),Z4256,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1370,(R Z5386 u107 107),Z1370,Z1370⟩,⟨(R u42 Z2258 42),Z6078,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z3040 121),(R Z7482 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4522,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u29 Z1566 29),Z5495,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6378,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3385,(R Z7747 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨(R u68 Z1016 68),(R Z4697 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R Z5790 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6678,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3861,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),Z5167,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2055,Z5858,Z2055,Z2055⟩,⟨(R u57 Z2918 57),Z7165,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4306,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1393,(R Z5402 u112 112),Z1393,Z1393⟩,⟨Z2347,Z6150,Z2347,Z2347⟩,⟨Z3206,(R Z7604 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z754 79),(R Z4590 u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5662,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2609,Z6450,Z2609,Z2609⟩,⟨Z3443,Z7789,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3737,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R Z4728 u124 124),Z1098,Z1098⟩,⟨(R u46 Z1939 46),(R Z5809 u107 107),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2784 117),Z6864,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3883,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,Z5186,Z1305,Z1305⟩,⟨(R u57 Z2095 57),Z5954,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R Z7271 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u29 Z618 29),(R Z4358 u124 124),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u29 Z1448 29),Z5449,(R u29 Z1448 29),(R u29 Z1448 29)⟩,⟨Z2406,Z6222,Z2406,Z2406⟩,⟨Z3261,(R Z7672 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z859,(R Z4618 u107 107),Z859,Z859⟩,⟨Z1750,(R Z5688 u112 112),Z1750,Z1750⟩,⟨Z2663,Z6502,Z2663,Z2663⟩,⟨Z3505,Z7830,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3784,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1157 87),Z5094,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1984,(R Z5825 u124 124),Z1984,Z1984⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6991 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4159,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R Z5354 u107 107),Z1336,Z1336⟩,⟨Z2193,Z6018,Z2193,Z2193⟩,⟨(R u121 Z2977 121),(R Z7410 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4492,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u29 Z1505 29),(R Z5479 u107 107),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u46 Z2458 46),Z6314,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3339,(R Z7704 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z915,Z4646,Z915,Z915⟩,⟨Z1814,Z5704,Z1814,Z1814⟩,⟨Z2698,Z6550,Z2698,Z2698⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),Z4680,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z5739,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6630,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z208 65),Z3830,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1197 32),Z5144,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2029,(R Z5845 u112 112),Z2029,Z2029⟩,⟨Z2902,Z7123,Z2902,Z2902⟩⟩,⟨⟨(R Z515 u15 15),(R Z4278 u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1376,(R Z5390 u112 112),Z1376,Z1376⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R Z6098 u64 64),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R Z3075 u64 64),Z7514,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4530,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5499,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2576,Z6402,Z2576,Z2576⟩,⟨Z3412,(R Z7758 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3708,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u29 Z1043 29) 53),Z4702,(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u117 Z1911 117),(R Z5795 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2756 53),(R Z6688 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5171,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2062,Z5862,Z2062,Z2062⟩,⟨(R u57 Z2927 57),(R Z7201 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4322,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1401 32),Z5408,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u46 (R u42 Z2353 42) 46),Z6170,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨Z3211,Z7624,Z3211,Z3211⟩⟩,⟨⟨Z758,(R (R Z4596 u107 107) u112 112),Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5676 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6462,Z2623,Z2623⟩,⟨Z3470,Z7801,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3754,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1113,Z5073,Z1113,Z1113⟩,⟨Z1963,(R Z5813 u107 107),Z1963,Z1963⟩,⟨(R u117 Z2788 117),(R Z6916 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3914,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1313,(R Z5191 u124 124),Z1313,Z1313⟩,⟨(R u46 (R u42 Z2137 42) 46),Z5970,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u121 Z2945 121),Z7284,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4365,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u29 Z1459 29),Z5453,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2413,Z6246,Z2413,Z2413⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7681 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z879,(R Z4623 u112 112),Z879,Z879⟩,⟨(R Z1763 u106 106),(R Z5692 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2668,Z6526,Z2668,Z2668⟩,⟨Z3530,(R Z7836 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3793,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1163 87),(R Z5099 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1998,(R Z5829 u124 124),Z1998,Z1998⟩,⟨(R u117 Z2846 117),Z7017,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4169,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,Z5358,Z1340,Z1340⟩,⟨Z2198,Z6034,Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z7439,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4498,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1513 32),Z5483,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2465 46),Z6330,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3353,Z7718,Z3353,Z3353⟩⟩,⟨⟨(R Z940 u23 23),(R Z4660 u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1818,(R Z5717 u107 107),Z1818,Z1818⟩,⟨(R Z2713 u124 124),(R Z6565 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z956 87),(R Z4667 u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1831 4),(R Z5724 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2718 u124 124),Z6581,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3800,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1174 87),(R Z5131 u112 112),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2009,Z5834,Z2009,Z2009⟩,⟨(R Z2880 u64 64),(R Z7030 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4178 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,(R Z5364 u107 107),Z1349,Z1349⟩,⟨Z2215,Z6054,Z2215,Z2215⟩,⟨(R u57 Z3011 57),(R Z7452 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4506,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u78 Z1545 78),(R Z5488 u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2507,Z6354,Z2507,Z2507⟩,⟨Z3373,Z7735,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z4688,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5746,Z1871,Z1871⟩,⟨(R u117 Z2741 117),(R Z6650 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,Z3837,Z228,Z228⟩,⟨(R u87 Z1212 87),(R Z5159 u107 107),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2034,(R (R Z5851 u112 112) u124 124),Z2034,Z2034⟩,⟨Z2907,Z7139,Z2907,Z2907⟩⟩,⟨⟨(R Z543 u107 107),Z4293,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1386,Z5395,Z1386,Z1386⟩,⟨(R u46 Z2299 46),Z6114,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7551 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4542 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1612 32),Z5505,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2599,Z6418,Z2599,Z2599⟩,⟨Z3422,Z7770,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4714,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1924,(R (R Z5800 u107 107) u112 112),Z1924,Z1924⟩,⟨(R u53 Z2761 53),(R Z6792 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3876,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1276 121),(R Z5176 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2079,(R Z5867 u124 124),Z2079,Z2079⟩,⟨(R u121 Z2932 121),Z7242,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4338,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1423,(R Z5415 u124 124),Z1423,Z1423⟩,⟨(R u46 Z2362 46),Z6190,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3237 u61 61),(R Z7642 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4606 u107 107),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u65 Z1700 65),Z5681,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,Z6486,Z2648,Z2648⟩,⟨Z3489,(R Z7811 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3763,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1123,Z5082,Z1123,Z1123⟩,⟨(R Z1974 u110 110),(R Z5818 u112 112),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2809 53),(R Z6958 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4130,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1326,Z5321,Z1326,Z1326⟩,⟨(R u42 Z2145 42),Z5989,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2950 57),(R Z7342 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4472,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R u29 Z1471 29) u61 61),Z5463,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨Z2441,Z6274,Z2441,Z2441⟩,⟨Z3318,Z7691,Z3318,Z3318⟩⟩,⟨⟨Z895,Z4636,Z895,Z895⟩,⟨Z1777,Z5697,Z1777,Z1777⟩,⟨Z2677,Z6537,Z2677,Z2677⟩,⟨Z3563,(R Z7847 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z4671 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R Z5729 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),(R Z6600 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3806,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1178 87),Z5136,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2016,(R Z5838 u112 112),Z2016,Z2016⟩,⟨(R Z2885 u64 64),(R Z7052 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u42 Z456 42),Z4186,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1364,Z5371,Z1364,Z1364⟩,⟨Z2248,Z6066,Z2248,Z2248⟩,⟨(R u57 Z3015 57),(R Z7467 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4512,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 (R u29 Z1554 29) 32),(R Z5492 u112 112),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6366,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3380,Z7743,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z4692,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R Z5751 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),Z6666,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3858,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1224,(R Z5164 u107 107),Z1224,Z1224⟩,⟨Z2045,Z5855,Z2045,Z2045⟩,⟨Z2911,Z7156,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z554 4),(R Z4302 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1390,(R Z5399 u112 112),Z1390,Z1390⟩,⟨(R Z2344 u110 110),Z6138,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3197,Z7582,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z751 79),Z4548,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1620 32),Z5655,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2606,Z6442,Z2606,Z2606⟩,⟨Z3428,Z7782,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3732,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z4722 u124 124),Z1088,Z1088⟩,⟨(R u46 Z1935 46),(R (R Z5804 u107 107) u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2781 117),(R Z6847 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,Z5182,Z1299,Z1299⟩,⟨Z2083,Z5871,Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z7256 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4350,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1444 u124 124),Z5446,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2402,Z6206,Z2402,Z2402⟩,⟨Z3258,(R Z7659 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4612 u107 107) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z5685,Z1735,Z1735⟩,⟨Z2660,Z6493,Z2660,Z2660⟩,⟨Z3498,Z7824,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,Z5087,Z1127,Z1127⟩,⟨Z1979,(R Z5822 u112 112),Z1979,Z1979⟩,⟨(R u117 Z2833 117),(R Z6981 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4148,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1331,Z5325,Z1331,Z1331⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6002,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7389,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4486 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z5476 u107 107),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6306,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3327,Z7698,Z3327,Z3327⟩⟩,⟨⟨Z911,Z4642,Z911,Z911⟩,⟨Z1789,Z5701,Z1789,Z1789⟩,⟨Z2690,Z6545,Z2690,Z2690⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4675,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R (R Z5735 u112 112) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z6618,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3827,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R Z5141 u112 112),Z1182,Z1182⟩,⟨Z2026,(R Z5842 u112 112),Z2026,Z2026⟩,⟨Z2897,Z7113,Z2897,Z2897⟩⟩,⟨⟨(R Z490 u106 106),Z4266,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1372,(R (R Z5387 u107 107) u124 124),Z1372,Z1372⟩,⟨Z2267,Z6082,Z2267,Z2267⟩,⟨Z3072,(R Z7487 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z739 79),Z4524,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z5496 u124 124),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6382,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3386,Z7751,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3691,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4698 u124 124),Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R Z5792 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,Z6682,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z268 78),Z3862,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5168,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2056,Z5859,Z2056,Z2056⟩,⟨(R u57 Z2920 57),(R Z7166 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4308,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,Z5403,Z1394,Z1394⟩,⟨(R u46 (R u42 Z2349 42) 46),Z6158,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R Z3207 u110 110),(R Z7617 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4592 u107 107),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5672 u107 107),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2610,Z6453,Z2610,Z2610⟩,⟨Z3445,(R Z7790 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,Z4729,Z1100,Z1100⟩,⟨(R u46 Z1942 46),(R Z5810 u107 107),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2785 117),(R Z6868 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3884,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1309,Z5188,Z1309,Z1309⟩,⟨(R u121 Z2126 121),Z5958,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),Z7273,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u29 Z619 29),(R Z4360 u124 124),(R u29 Z619 29),(R u29 Z619 29)⟩,⟨(R u29 Z1450 29),Z5450,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2407,Z6226,Z2407,Z2407⟩,⟨Z3263,Z7673,Z3263,Z3263⟩⟩,⟨⟨Z864,(R Z4620 u107 107),Z864,Z864⟩,⟨(R Z1760 u106 106),(R Z5689 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2665,Z6510,Z2665,Z2665⟩,⟨Z3506,(R Z7831 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3786,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1160 87),(R Z5095 u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1985,Z5826,Z1985,Z1985⟩,⟨(R u117 Z2843 117),(R Z7000 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4160,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,Z5355,Z1337,Z1337⟩,⟨Z2194,Z6022,Z2194,Z2194⟩,⟨(R u121 Z2979 121),Z7428,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4493,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u29 Z1507 29),(R Z5480 u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2459,Z6318,Z2459,Z2459⟩,⟨Z3341,Z7707,Z3341,Z3341⟩⟩,⟨⟨Z916,Z4648,Z916,Z916⟩,⟨(R Z1815 u107 107),(R Z5705 u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2699,Z6557,Z2699,Z2699⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R Z4682 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z5740 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z6633,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3831,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1198,Z5146,Z1198,Z1198⟩,⟨Z2030,(R Z5846 u112 112),Z2030,Z2030⟩,⟨Z2903,(R Z7127 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z517,Z4284,Z517,Z517⟩,⟨Z1377,Z5391,Z1377,Z1377⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z6100 u64 64),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z3076,(R Z7521 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R u79 Z743 79),Z4534,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1607 32),(R Z5500 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2581,Z6406,Z2581,Z2581⟩,⟨Z3413,Z7760,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3710,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4704,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1913 117),(R (R Z5796 u107 107) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),(R Z6710 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3868,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5172 u112 112),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2068,(R Z5863 u124 124),Z2068,Z2068⟩,⟨(R u57 Z2928 57),Z7221,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4326,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1406 32),Z5411,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u46 (R u42 Z2354 42) 46),Z6174,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7626 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4598 u107 107),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1689 65),(R (R Z5677 u107 107) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6466,Z2634,Z2634⟩,⟨Z3471,(R Z7802 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,Z5076,Z1114,Z1114⟩,⟨Z1966,(R (R Z5814 u107 107) u124 124),Z1966,Z1966⟩,⟨(R u117 Z2789 117),(R Z6931 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3950,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,Z5192,Z1316,Z1316⟩,⟨(R u42 Z2138 42),Z5974,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2946,Z7285,Z2946,Z2946⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4366,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u29 Z1461 29),(R Z5455 u107 107),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2415,Z6253,Z2415,Z2415⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7686 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z882,(R Z4624 u112 112),Z882,Z882⟩,⟨(R Z1764 u106 106),Z5693,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2671,(R Z6529 u64 64),Z2671,Z2671⟩,⟨Z3531,Z7840,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3794,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1164 87),Z5100,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2001,Z5830,Z2001,Z2001⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7021 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4170,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5359,Z1341,Z1341⟩,⟨Z2207,Z6038,Z2207,Z2207⟩,⟨(R u57 Z3001 57),(R Z7443 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4500,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1515 32),Z5484,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2467 46),Z6338,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3355,(R Z7722 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z941,(R (R Z4662 u112 112) u124 124),Z941,Z941⟩,⟨(R u4 Z1822 4),(R (R Z5718 u107 107) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2714 u124 124),(R Z6566 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z961 87),(R Z4668 u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1833 4),(R Z5725 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),Z6582,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3801,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1175 87),Z5132,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2010,(R Z5835 u124 124),Z2010,Z2010⟩,⟨(R Z2881 u64 64),Z7034,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4180 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5365,Z1358,Z1358⟩,⟨(R u42 Z2243 42),Z6058,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3012 57),Z7455,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4507,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u78 Z1546 78),(R Z5489 u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6358,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,Z7736,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z4689,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z5747 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),(R Z6652 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3840,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1215 87),(R Z5161 u107 107),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2038,(R Z5852 u112 112),Z2038,Z2038⟩,⟨Z2908,(R Z7144 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z546,Z4296,Z546,Z546⟩,⟨Z1387,Z5396,Z1387,Z1387⟩,⟨(R Z2321 u61 61),Z6118,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7556 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4544 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1614 32),(R Z5506 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2600,Z6422,Z2600,Z2600⟩,⟨Z3424,(R Z7775 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3725,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z4716,Z1076,Z1076⟩,⟨Z1925,(R (R Z5801 u107 107) u112 112),Z1925,Z1925⟩,⟨(R u53 Z2762 53),(R Z6805 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3877,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u121 Z1277 121),(R Z5177 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u112 112),Z5868,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2933 121),Z7243,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4340,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1441 u96 96),(R Z5416 u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 (R u42 Z2365 42) 46),Z6193,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨Z3243,Z7647,Z3243,Z3243⟩⟩,⟨⟨Z811,(R Z4608 u107 107),Z811,Z811⟩,⟨(R u65 Z1703 65),Z5682,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R Z6489 u64 64),Z2649,Z2649⟩,⟨Z3491,Z7820,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3775,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1124,Z5084,Z1124,Z1124⟩,⟨(R Z1975 u110 110),(R Z5819 u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2817 53),Z6968,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4132,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1327,Z5322,Z1327,Z1327⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5990,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u57 Z2951 57),Z7353,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4478 u107 107),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5473 u107 107),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R u79 Z2442 79),Z6294,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3319,Z7692,Z3319,Z3319⟩⟩,⟨⟨Z899,(R Z4638 u124 124),Z899,Z899⟩,⟨Z1782,Z5698,Z1782,Z1782⟩,⟨Z2678,Z6538,Z2678,Z2678⟩,⟨Z3564,(R Z7848 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z4672 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z5730,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),Z6602,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3808,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1179 87),Z5137,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2021,(R Z5839 u112 112),Z2021,Z2021⟩,⟨Z2891,(R Z7081 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R Z461 u14 14),Z4188,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1366,(R Z5382 u107 107),Z1366,Z1366⟩,⟨(R u42 Z2254 42),Z6070,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z3036 121),(R Z7473 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4518 u107 107),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z5493 u112 112),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6370,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,Z7745,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z4693,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1887 53),Z5752,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2748 117),(R Z6670 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3859,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1234 u96 96),(R Z5165 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2052,Z5856,Z2052,Z2052⟩,⟨(R u57 Z2914 57),(R Z7157 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4303 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1391,(R (R Z5400 u112 112) u124 124),Z1391,Z1391⟩,⟨(R Z2345 u110 110),Z6142,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3199,(R Z7596 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z752 79),Z4550,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1623 32),(R Z5656 u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2607,(R Z6446 u64 64),Z2607,Z2607⟩,⟨Z3430,(R Z7786 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3733,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R Z4724 u124 124),Z1090,Z1090⟩,⟨Z1936,(R Z5805 u107 107),Z1936,Z1936⟩,⟨(R u117 Z2782 117),(R Z6855 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,Z5183,Z1300,Z1300⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5872 u124 124),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2938 121),Z7259,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4352,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5447 u112 112),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2403,Z6210,Z2403,Z2403⟩,⟨Z3259,Z7664,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z845 65),(R Z4614 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,Z5686,Z1741,Z1741⟩,⟨Z2661,Z6494,Z2661,Z2661⟩,⟨Z3500,Z7825,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3782,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1128,Z5090,Z1128,Z1128⟩,⟨Z1981,Z5823,Z1981,Z1981⟩,⟨(R u117 Z2834 117),Z6983,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4154 u107 107),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1334,Z5326,Z1334,Z1334⟩,⟨(R u42 Z2160 42),Z6006,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2955 57),Z7390,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4488 u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R Z5477 u107 107),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u46 Z2455 46),Z6309,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3331,Z7699,Z3331,Z3331⟩⟩,⟨⟨Z913,Z4643,Z913,Z913⟩,⟨Z1803,(R Z5702 u124 124),Z1803,Z1803⟩,⟨Z2693,Z6546,Z2693,Z2693⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z4676,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R Z5736 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z6622,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3828,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1193 32),Z5142,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2027,(R Z5843 u112 112),Z2027,Z2027⟩,⟨Z2899,(R Z7117 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z493,Z4270,Z493,Z493⟩,⟨Z1373,(R Z5388 u107 107),Z1373,Z1373⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),Z6090,(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R Z3073 u64 64),(R Z7500 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4526 u112 112),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u87 Z1597 87),Z5497,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2560,Z6394,Z2560,Z2560⟩,⟨Z3388,(R Z7753 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3692,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z4700 u124 124),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u117 Z1907 117),(R (R Z5793 u107 107) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R Z6685 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3863,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5169 u124 124),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2057,(R Z5860 u124 124),Z2057,Z2057⟩,⟨(R u57 Z2921 57),Z7191,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4310,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1395 32),(R Z5405 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u46 Z2350 46),Z6162,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3208 u110 110),Z7620,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4594 u107 107) u112 112),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5673 u107 107) u112 112),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2611,Z6454,Z2611,Z2611⟩,⟨Z3446,(R Z7795 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3749,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1101,Z4730,Z1101,Z1101⟩,⟨Z1954,(R (R Z5811 u107 107) u124 124),Z1954,Z1954⟩,⟨(R u117 Z2786 117),(R Z6873 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3885,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1310,Z5189,Z1310,Z1310⟩,⟨(R u121 Z2128 121),Z5962,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),(R Z7277 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4362,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u29 Z1453 29),(R Z5451 u124 124),(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨Z2409,(R Z6230 u64 64),Z2409,Z2409⟩,⟨Z3292,(R Z7677 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z869,(R Z4621 u112 112),Z869,Z869⟩,⟨Z1761,(R (R Z5690 u112 112) u124 124),Z1761,Z1761⟩,⟨Z2666,Z6513,Z2666,Z2666⟩,⟨Z3527,Z7834,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3787,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1161 87),Z5096,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1986,Z5827,Z1986,Z1986⟩,⟨(R u117 Z2844 117),(R Z7008 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4164 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,(R Z5356 u112 112),Z1338,Z1338⟩,⟨Z2195,(R Z6028 u64 64),Z2195,Z2195⟩,⟨(R u121 Z2981 121),Z7429,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4494,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u29 Z1509 29),(R Z5481 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2461,Z6322,Z2461,Z2461⟩,⟨Z3351,(R Z7711 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z917,(R Z4652 u112 112),Z917,Z917⟩,⟨(R Z1816 u107 107),(R Z5706 u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2704,Z6561,Z2704,Z2704⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R Z4683 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z5741,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),Z6634,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3832,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1202 32),Z5147,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2031,(R (R Z5847 u112 112) u124 124),Z2031,Z2031⟩,⟨Z2904,Z7128,Z2904,Z2904⟩⟩,⟨⟨(R Z518 u15 15),(R Z4286 u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1381,Z5392,Z1381,Z1381⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6102,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨(R Z3077 u64 64),(R Z7530 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4536,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1608 32),Z5501,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2582,Z6409,Z2582,Z2582⟩,⟨Z3415,(R Z7762 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3716,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z4705,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R (R Z5797 u107 107) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),(R Z6712 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3873,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1265 121),(R Z5173 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2072,Z5864,Z2072,Z2072⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7226 u64 64),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z577 68),Z4328,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1407 32),(R Z5412 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u46 Z2356 46),Z6178,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7637,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4600 u107 107),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1692 65),(R Z5678 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6470,Z2635,Z2635⟩,⟨Z3472,Z7806,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3757,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1115,Z5077,Z1115,Z1115⟩,⟨(R Z1971 u110 110),(R (R Z5815 u107 107) u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2806,Z6934,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),Z3954,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,Z5315,Z1317,Z1317⟩,⟨(R u42 Z2140 42),Z5978,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2947 57),(R Z7286 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4367,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u29 Z1464 29),Z5456,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2418,Z6254,Z2418,Z2418⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7687 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z885,Z4629,Z885,Z885⟩,⟨Z1765,Z5694,Z1765,Z1765⟩,⟨Z2672,(R Z6530 u64 64),Z2672,Z2672⟩,⟨Z3533,(R Z7841 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3795,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1167 87),Z5101,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2004,Z5831,Z2004,Z2004⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7025,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4172,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1344,(R Z5360 u124 124),Z1344,Z1344⟩,⟨Z2210,Z6042,Z2210,Z2210⟩,⟨(R u57 Z3002 57),Z7447,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4502 u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1518,(R Z5485 u124 124),Z1518,Z1518⟩,⟨(R u46 Z2469 46),Z6342,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3357,Z7724,Z3357,Z3357⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z4663 u112 112) u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1825 4),(R Z5719 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2715,Z6570,Z2715,Z2715⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,(R Z4669 u112 112),Z967,Z967⟩,⟨(R u4 Z1834 4),Z5726,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),Z6594,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z175,Z3803,Z175,Z175⟩,⟨(R u87 Z1176 87),Z5134,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2012,(R Z5836 u124 124),Z2012,Z2012⟩,⟨(R Z2883 u64 64),(R Z7035 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z436,Z4182,Z436,Z436⟩,⟨Z1361,(R Z5366 u112 112),Z1361,Z1361⟩,⟨(R u42 Z2245 42),Z6061,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3013 57),Z7456,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4508,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1548 u93 93) u96 96),(R Z5490 u112 112),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6361,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R Z7740 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z4690,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),Z5748,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),Z6654,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3841,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1218 87),(R (R Z5162 u107 107) u124 124),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2039,Z5853,Z2039,Z2039⟩,⟨Z2909,(R Z7151 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z548 4),Z4298,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1388,(R Z5397 u112 112),Z1388,Z1388⟩,⟨Z2332,Z6122,Z2332,Z2332⟩,⟨Z3158,(R Z7566 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z749 79),Z4546,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1617 32),(R Z5507 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2601,Z6426,Z2601,Z2601⟩,⟨Z3425,Z7777,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3727,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1081,Z4718,Z1081,Z1081⟩,⟨Z1928,(R Z5802 u107 107),Z1928,Z1928⟩,⟨(R u53 Z2763 53),(R Z6828 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,⟨Z1288,(R Z5180 u124 124),Z1288,Z1288⟩,⟨(R Z2081 u112 112),(R Z5869 u124 124),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2934 121),(R Z7247 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4344 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5417,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6194,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨Z3245,(R Z7651 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4609 u107 107) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5683,Z1712,Z1712⟩,⟨Z2658,(R Z6490 u64 64),Z2658,Z2658⟩,⟨Z3493,Z7821,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3776,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R Z5085 u124 124),Z1125,Z1125⟩,⟨(R Z1976 u110 110),(R (R Z5820 u112 112) u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2818 53),(R Z6970 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4142,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,Z5323,Z1328,Z1328⟩,⟨(R u46 (R u42 Z2149 42) 46),Z5994,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7361 u64 64),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4482,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u29 Z1473 29) u61 61),(R (R Z5474 u107 107) u112 112),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u79 Z2443 79),Z6298,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3323,Z7694,Z3323,Z3323⟩⟩,⟨⟨Z903,(R Z4640 u124 124),Z903,Z903⟩,⟨Z1787,(R Z5699 u124 124),Z1787,Z1787⟩,⟨Z2680,Z6541,Z2680,Z2680⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z4673,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z5731,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z6606,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3823,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1180 87),(R Z5139 u107 107),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2024,(R (R Z5840 u112 112) u124 124),Z2024,Z2024⟩,⟨Z2893,Z7084,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z472 78),Z4254,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1369,(R (R Z5383 u107 107) u112 112),Z1369,Z1369⟩,⟨(R u42 Z2256 42),Z6074,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z3038 121),(R Z7478 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4520 u107 107),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1560 32),Z5494,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6374,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3384,Z7746,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z4694,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R (R Z5789 u107 107) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z6677,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3860,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨Z2053,(R Z5857 u124 124),Z2053,Z2053⟩,⟨(R u57 Z2917 57),Z7161,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4304 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1392,(R Z5401 u112 112),Z1392,Z1392⟩,⟨(R Z2346 u110 110),Z6146,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3205 u110 110),Z7599,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u79 Z753 79),Z4552,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5661,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2608,(R Z6448 u64 64),Z2608,Z2608⟩,⟨Z3441,Z7788,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3735,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R Z4726 u124 124),Z1093,Z1093⟩,⟨Z1937,(R Z5807 u107 107),Z1937,Z1937⟩,⟨(R u117 Z2783 117),(R Z6862 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3882,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,Z5185,Z1302,Z1302⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5914,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2939 121),(R Z7264 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z599,Z4354,Z599,Z599⟩,⟨(R (R Z1446 u96 96) u124 124),Z5448,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2404,Z6214,Z2404,Z2404⟩,⟨Z3260,(R Z7666 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z849 65),(R Z4616 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z5687 u112 112),Z1744,Z1744⟩,⟨Z2662,Z6498,Z2662,Z2662⟩,⟨Z3501,(R Z7826 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3783,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1156 87),(R Z5093 u107 107),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1982,Z5824,Z1982,Z1982⟩,⟨(R u117 Z2835 117),Z6987,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z387,Z4157,Z387,Z387⟩,⟨Z1335,Z5352,Z1335,Z1335⟩,⟨Z2190,Z6010,Z2190,Z2190⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7391 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4490,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R (R Z5478 u107 107) u124 124),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u46 Z2456 46),Z6310,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3337,Z7700,Z3337,Z3337⟩⟩,⟨⟨Z914,Z4644,Z914,Z914⟩,⟨(R Z1813 u107 107),Z5703,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2695,Z6549,Z2695,Z2695⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z4678,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R Z5737 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R Z6626 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3829,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1196 32),Z5143,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2028,(R (R Z5844 u112 112) u124 124),Z2028,Z2028⟩,⟨Z2901,Z7120,Z2901,Z2901⟩⟩,⟨⟨(R Z514 u15 15),Z4272,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,(R Z5389 u107 107),Z1375,Z1375⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),Z6094,(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨(R Z3074 u64 64),(R Z7511 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4528 u112 112),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u79 Z1598 79),Z5498,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2575,(R Z6398 u64 64),Z2575,Z2575⟩,⟨Z3390,Z7754,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3696,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),Z4701,(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u117 Z1909 117),(R Z5794 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),(R Z6686 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z277,Z3864,Z277,Z277⟩,⟨(R u57 Z1250 57),Z5170,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2059,(R Z5861 u124 124),Z2059,Z2059⟩,⟨(R u57 Z2922 57),Z7197,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4312,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1398,Z5407,Z1398,Z1398⟩,⟨(R u46 Z2351 46),(R Z6166 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3209 u110 110),(R Z7622 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4595 u107 107) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5674 u107 107),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2613,Z6458,Z2613,Z2613⟩,⟨Z3469,Z7798,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3753,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1103,Z4732,Z1103,Z1103⟩,⟨Z1962,(R Z5812 u107 107),Z1962,Z1962⟩,⟨(R u117 Z2787 117),(R Z6900 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3886,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1311,(R Z5190 u124 124),Z1311,Z1311⟩,⟨(R (R Z2131 u106 106) u107 107),Z5966,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2944 121),(R Z7282 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4364,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u29 Z1458 29),Z5452,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2412,Z6234,Z2412,Z2412⟩,⟨(R (R Z3312 u96 96) u124 124),Z7679,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z875,(R Z4622 u112 112),Z875,Z875⟩,⟨(R Z1762 u106 106),(R Z5691 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,Z6514,Z2667,Z2667⟩,⟨Z3528,Z7835,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1162 87),Z5097,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1995,Z5828,Z1995,Z1995⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7015 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4166,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,Z5357,Z1339,Z1339⟩,⟨Z2196,Z6030,Z2196,Z2196⟩,⟨Z2999,(R Z7433 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z695 78),Z4496,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1511 32),Z5482,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2463,Z6326,Z2463,Z2463⟩,⟨Z3352,(R Z7717 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z938 u23 23),(R Z4656 u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1817 u107 107),Z5707,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2705,Z6562,Z2705,Z2705⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4684 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),Z5743,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),Z6642,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1205 u23 23),(R Z5157 u107 107),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2032,(R Z5848 u112 112),Z2032,Z2032⟩,⟨Z2905,Z7134,Z2905,Z2905⟩⟩,⟨⟨(R u79 Z525 79),(R Z4288 u112 112),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1384,Z5393,Z1384,Z1384⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6106,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R Z3078 u64 64),(R Z7538 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),Z4538,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1609 32),Z5502,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2585,Z6410,Z2585,Z2585⟩,⟨Z3417,(R Z7767 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),Z4706,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R (R Z5798 u107 107) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),(R Z6730 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3874,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u121 Z1270 121),(R Z5174 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2077 u112 112),Z5865,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2930 121),Z7233,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4334 u107 107),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1418,Z5413,Z1418,Z1418⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6182,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7638,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4602 u107 107),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),(R Z5679 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z6474,Z2639,Z2639⟩,⟨Z3475,(R Z7807 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3760,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1116,Z5080,Z1116,Z1116⟩,⟨(R Z1972 u110 110),(R Z5816 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2807 53),Z6940,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4126,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1322,Z5319,Z1322,Z1322⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5982,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u57 Z2948 57),(R Z7292 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4368,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5458,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R Z2423 u15 15),Z6262,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7688,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z887,Z4630,Z887,Z887⟩,⟨Z1770,(R Z5695 u124 124),Z1770,Z1770⟩,⟨Z2674,Z6533,Z2674,Z2674⟩,⟨Z3534,(R Z7842 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3797,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1169 87),(R Z5129 u107 107),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2005,(R Z5832 u124 124),Z2005,Z2005⟩,⟨Z2859,(R Z7026 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),Z4174,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,Z5361,Z1346,Z1346⟩,⟨Z2212,Z6046,Z2212,Z2212⟩,⟨(R u57 Z3003 57),Z7448,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4503 u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u78 Z1543 78),Z5486,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2472,(R Z6346 u64 64),Z2472,Z2472⟩,⟨Z3359,(R Z7726 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u87 Z948 87),(R (R Z4664 u112 112) u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1827 4),(R (R Z5722 u107 107) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2716 u124 124),Z6574,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33524 ok33524)
