import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s23086 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963864884297777196) (lf 90117) (lf 90117)) (node (lf 3959873587) (lf 9372063005305799114848) (lf 3959873587) (lf 3959873587)) (node (lf 123709890961617) (lf 855785094336938006) (lf 123709890961617) (lf 123709890961617)) (lf 3178765)) (node (node (lf 3154255887) (lf 9371954891426951331886) (lf 3154255887) (lf 3154255887)) (node (lf 14161600707) (lf 1022425977399590938) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803241) (lf 8117504229121800667168) (lf 136905372803241) (lf 136905372803241)) (lf 3211609)) (node (node (lf 1297089471455625232) (lf 1116994970222805046) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 51132458639373) (lf 124807723647036) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958063) (lf 1153049062452035672) (lf 1958063) (lf 1958063)) (lf 1008900880973791239)) (node (node (lf 11745468587) (lf 8486466156383682871372) (lf 11745468587) (lf 11745468587)) (node (lf 2007261) (lf 5682272792713718054926) (lf 2007261) (lf 2007261)) (lf 7986798647) (lf 126452897726554))) (node (node (node (lf 122887) (lf 9371954890327439704108) (lf 122887) (lf 122887)) (node (lf 66524279136309) (lf 124803965485068) (lf 66524279136309) (lf 66524279136309)) (node (lf 843875) (lf 1153040261929697302) (lf 843875) (lf 843875)) (lf 3227941)) (node (node (lf 11879456911) (lf 963872580610506804) (lf 11879456911) (lf 11879456911)) (node (lf 1630279) (lf 1022424878290599968) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 8560081975002093977638) (lf 1958125) (lf 1958125)) (lf 3457383)) (node (node (lf 88253503491431971867082756) (lf 136347495645238) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854107422429315212) (lf 1044959921273897028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445818464107210014928) (lf 9060139060)) (node (node (lf 90673421238059478307651596) (lf 9150611993433217990732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 66526963769431) (lf 8559982882616152113166) (lf 66526963769431) (lf 66526963769431)) (lf 141303956185273) (lf 1035953267681312868))) (node (node (node (lf 1384583) (lf 1080959575597154350) (lf 1384583) (lf 1384583)) (node (lf 105015911276699) (lf 1022424877082640398) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074083391570215076) (lf 140747823611930) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359031)) (node (node (lf 3825410071) (lf 1008923970718318644) (lf 3825410071) (lf 3825410071)) (node (lf 5436416069) (lf 1022425978070679588) (lf 5436416069) (lf 5436416069)) (node (lf 7584194661) (lf 104465953161272) (lf 7584194661) (lf 7584194661)) (lf 3506547)) (node (node (lf 783718705347707014) (lf 8265060181606887161914) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 62127843418129) (lf 1044959922884509788) (lf 62127843418129) (lf 62127843418129)) (lf 2007251) (lf 126450682740741)) (node (node (lf 105015240155303) (lf 9371954913417183887446) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586587) (lf 140750240202766) (lf 6107586587) (lf 6107586587)) (lf 1711431637323710524) (lf 837764092583641132))) (node (node (node (lf 13624270987) (lf 8265060175009817395246) (lf 13624270987) (lf 13624270987)) (node (lf 12819308705) (lf 1022424877619511318) (lf 12819308705) (lf 12819308705)) (node (lf 62129454243913) (lf 1153018272367902752) (lf 62129454243913) (lf 62129454243913)) (lf 3309885)) (node (node (lf 14832377997) (lf 1035953265466703924) (lf 14832377997) (lf 14832377997)) (node (lf 8560262142083443769540) (lf 1022418282294476848) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 1044956066809086012) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 11342766245) (lf 1116994970223067194) (lf 11342766245) (lf 11342766245)) (node (lf 132506252353681) (lf 7674566187574735667212) (lf 132506252353681) (lf 132506252353681)) (lf 8121131061) (lf 1008918473160097799)) (node (node (lf 11216124826914660876304) (lf 1144039658134208602) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1040481) (lf 8559982887014198624278) (lf 1040481) (lf 1040481)) (lf 141303956250849) (lf 1116987273641377836)))) (node (node (node (node (lf 548875) (lf 8855401020266358947884) (lf 548875) (lf 548875)) (node (lf 33538930286629) (lf 9372063007504822370404) (lf 33538930286629) (lf 33538930286629)) (node (lf 141302345474209) (lf 104463671459862) (lf 141302345474209) (lf 141302345474209)) (lf 3293453)) (node (node (lf 1140973581) (lf 9371972905825460846638) (lf 1140973581) (lf 1140973581)) (node (lf 11953832472922519257092) (lf 1044959918455324698) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9150634525732254580904) (lf 1153042461624074272) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391835)) (node (node (lf 15100813457) (lf 1008918473160097846) (lf 15100813457) (lf 15100813457)) (node (lf 100344827939109294114947084) (lf 124809334456380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13577312605488510992432) (lf 1144008871808172039)) (node (node (lf 11745452195) (lf 1008918473160212556) (lf 11745452195) (lf 11745452195)) (node (lf 5973401671) (lf 675618013457858574) (lf 5973401671) (lf 5973401671)) (lf 16712130775) (lf 139647037456474))) (node (node (node (lf 1171591) (lf 9371972904725949218860) (lf 1171591) (lf 1171591)) (node (lf 11511025036863824265240) (lf 1022435872064864268) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859747) (lf 6493974574551758274586) (lf 1859747) (lf 1859747)) (lf 3440941)) (node (node (lf 11879587985) (lf 1080966172666970164) (lf 11879587985) (lf 11879587985)) (node (lf 13490512067) (lf 1022435873407041568) (lf 13490512067) (lf 13490512067)) (node (lf 1941675) (lf 104464745201702) (lf 1941675) (lf 1941675)) (lf 3359083)) (node (node (lf 125905692565667) (lf 1117015860944044086) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040730823) (lf 1044959921408114758) (lf 16040730823) (lf 16040730823)) (lf 9445818464106941382832) (lf 6040223751)) (node (node (lf 792728653582860428) (lf 9371981929517390020684) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101272279) (lf 720654009731645454) (lf 15101272279) (lf 15101272279)) (lf 9445854497302812360888) (lf 1144040758250029158))) (node (node (node (lf 1646761) (lf 95663551856686) (lf 1646761) (lf 1646761)) (node (lf 1126002723126591642) (lf 1022438071222370318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 108203214782563847118798886) (lf 1153042461221421082) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522871)) (node (node (lf 5973155865) (lf 1144031961552699444) (lf 5973155865) (lf 5973155865)) (node (lf 7047094345) (lf 1044959919126413348) (lf 7047094345) (lf 7047094345)) (node (lf 893029) (lf 140750240546872) (lf 893029) (lf 893029)) (lf 3424633)) (node (node (lf 1035923583015338118) (lf 9371864826031473524794) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027432137) (lf 5903597691702104670220) (lf 14027432137) (lf 14027432137)) (lf 2023635) (lf 102260621656069)) (node (node (lf 7010555477762724118670) (lf 9150621006130030886998) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6241869901) (lf 1153035863346249742) (lf 6241869901) (lf 6241869901)) (lf 141304358887615) (lf 1026915279751774252))) (node (node (node (lf 1155085) (lf 8486466139891008454702) (lf 1155085) (lf 1155085)) (node (lf 17248542881) (lf 1022438071759241238) (lf 17248542881) (lf 17248542881)) (node (lf 66528037642313) (lf 104464342548512) (lf 66528037642313) (lf 66528037642313)) (lf 3195205)) (node (node (lf 2214813711) (lf 1080990361923141684) (lf 2214813711) (lf 2214813711)) (node (lf 13758980235) (lf 1022431476434206768) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 990910678028746840) (lf 8523735143) (lf 8523735143)) (lf 3473791)) (node (node (lf 11879653541) (lf 8855446063959214129210) (lf 11879653541) (lf 11879653541)) (node (lf 6107586627) (lf 7674584201973245181964) (lf 6107586627) (lf 6107586627)) (lf 16712114405) (lf 1144026464598868044)) (node (node (lf 11879702673) (lf 1117024657037197402) (lf 11879702673) (lf 11879702673)) (node (lf 1040471) (lf 720658407778156566) (lf 1040471) (lf 1040471)) (lf 1157564758855909600) (lf 837764094731173932)))) (node (node (node (node (lf 1335435) (lf 1026915279752085548) (lf 1335435) (lf 1335435)) (node (lf 11363716799950764785700) (lf 1022395190134030348) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 141302345375905) (lf 1044939577221775382) (lf 141302345375905) (lf 141302345375905)) (lf 3244303)) (node (node (lf 2214731789) (lf 9372026949020989390894) (lf 2214731789) (lf 2214731789)) (node (lf 125907571876035) (lf 792721501991600160) (lf 125907571876035) (lf 125907571876035)) (node (lf 893027) (lf 792723698397610020) (lf 893027) (lf 893027)) (lf 3375461)) (node (node (lf 11476967587) (lf 1008923970718318646) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301381) (lf 138002669486160) (lf 121510062301381) (lf 121510062301381)) (lf 141303419347177) (lf 837765197262700590)) (node (node (lf 1417261) (lf 1117004865827717196) (lf 1417261) (lf 1417261)) (node (lf 119311441649815) (lf 8559964868217642598414) (lf 119311441649815) (lf 119311441649815)) (lf 2039929) (lf 1035951066443415557))) (node (node (node (lf 335877) (lf 9372026947921477763116) (lf 335877) (lf 335877)) (node (lf 16644513960) (lf 1022399588314824718) (lf 16644513960) (lf 16644513960)) (node (lf 107598678076773038304280644) (lf 8117288053041151606810) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440943)) (node (node (lf 3422740499) (lf 112156226453556) (lf 3422740499) (lf 3422740499)) (node (lf 127008023044291) (lf 1044959918857977888) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 1153049059096592422) (lf 1958059) (lf 1958059)) (lf 3375473)) (node (node (lf 125355601207458) (lf 1117018059967332406) (lf 125355601207458) (lf 125355601207458)) (node (lf 114362766901390) (lf 1022438075651555408) (lf 114362766901390) (lf 114362766901390)) (lf 958515) (lf 126450682724357)) (node (node (lf 1062944631225090188) (lf 1026938369496268886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043081) (lf 8560009904213916385294) (lf 136903762043081) (lf 136903762043081)) (lf 9445854496202495295672) (lf 783720896652492844))) (node (node (node (lf 1812045835) (lf 7896044228741662457902) (lf 1812045835) (lf 1812045835)) (node (lf 4094074925) (lf 1022405086409916438) (lf 4094074925) (lf 4094074925)) (node (lf 8781695141208057757862) (lf 1153012774809681952) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359035)) (node (node (lf 12483518602) (lf 131948912263220) (lf 12483518602) (lf 12483518602)) (node (lf 14564270279) (lf 124805710315558) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 8560226100085774745656) (lf 7315497005) (lf 7315497005)) (lf 3187075)) (node (node (lf 3825541159) (lf 8486466146488078221370) (lf 3825541159) (lf 3825541159)) (node (lf 16174948553) (lf 855766401967898636) (lf 16174948553) (lf 16174948553)) (lf 2056371) (lf 1008908580172857402)) (node (node (lf 8781505959783715618958) (lf 9372062999808240975958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1843421) (lf 5903651740395191353366) (lf 1843421) (lf 1843421)) (lf 1153061709118554302) (lf 1144008871808237612))) (node (node (node (lf 9887797121270329483268) (lf 1026916379263713326) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 17248428193) (lf 1022405086678351898) (lf 17248428193) (lf 17248428193)) (node (lf 132506789404901) (lf 972881983854805024) (lf 132506789404901) (lf 132506789404901)) (lf 3211591)) (node (node (lf 270351) (lf 1144046255204073524) (lf 270351) (lf 270351)) (node (lf 51132727140427) (lf 140752723509296) (lf 51132727140427) (lf 51132727140427)) (node (lf 17114734831) (lf 1153035866970128452) (lf 17114734831) (lf 17114734831)) (lf 94561490010119)) (node (node (lf 15637815465) (lf 9150611983537613340730) (lf 15637815465) (lf 15637815465)) (node (lf 14430134467) (lf 7231952416195958210572) (lf 14430134467) (lf 14430134467)) (lf 8523817079) (lf 1035945571099918422)) (node (node (lf 16174686381) (lf 8855464099248444571744) (lf 16174686381) (lf 16174686381)) (node (lf 6510321697) (lf 8560009908611962896406) (lf 6510321697) (lf 6510321697)) (lf 3514795) (lf 9150422824656682041388)))) (node (node (node (node (lf 106501) (lf 1144008871808548908) (lf 106501) (lf 106501)) (node (lf 11437512780695877238806) (lf 1022407284762116108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1153045214430625952) (lf 1153030366324899862) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3211553)) (node (node (lf 5436088337) (lf 6040240180) (lf 5436088337) (lf 5436088337)) (node (lf 13758963909) (lf 124805307662368) (lf 13758963909) (lf 13758963909)) (node (lf 909355) (lf 936838887815741476) (lf 909355) (lf 909355)) (lf 3539301)) (node (node (lf 12013887651) (lf 1144031961552699446) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 17181728958) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141303419314385) (lf 1144009971319816197)) (node (node (lf 33538393350157) (lf 9150593979034708475980) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076770979996205891734) (lf 693632411967373326) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496543863466164280) (lf 1080987064931844192))) (node (node (node (lf 598041) (lf 95663551840302) (lf 598041) (lf 598041)) (node (lf 1414163272303001626) (lf 1022408384407977998) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 130307497435301) (lf 1153012774407028762) (lf 130307497435301) (lf 130307497435301)) (lf 3309873)) (node (node (lf 84023517546404981246148614) (lf 1080976068271767604) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4899528773) (lf 1022413883442593828) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 104465416290352) (lf 2056363) (lf 2056363)) (lf 3482023)) (node (node (lf 30239724216359) (lf 1144046255204073526) (lf 30239724216359) (lf 30239724216359)) (node (lf 130855441318030) (lf 140754334384208) (lf 130855441318030) (lf 130855441318030)) (lf 679987) (lf 139647037456436)) (node (node (lf 11142328842871013457958) (lf 1144031961552732246) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 136904298930377) (lf 855785093800067086) (lf 136904298930377) (lf 136904298930377)) (lf 208914994790492) (lf 8412499018511429255212))) (node (node (node (lf 11476770955) (lf 9150422825756193669166) (lf 11476770955) (lf 11476770955)) (node (lf 17114325167) (lf 1022413882503069718) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243941) (lf 7231916398394055458848) (lf 62129454243941) (lf 62129454243941)) (lf 3506491)) (node (node (lf 1810587) (lf 1035951066443415604) (lf 1810587) (lf 1810587)) (node (lf 15638012101) (lf 1022438072832983078) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 936856480001851452) (lf 15906676941) (lf 15906676941)) (lf 3416479)) (node (node (lf 7046766629) (lf 1008908577555562554) (lf 7046766629) (lf 7046766629)) (node (lf 123709085556937) (lf 1153003977374351372) (lf 123709085556937) (lf 123709085556937)) (lf 9224480056518695862450) (lf 1144016568994218042)) (node (node (lf 62125695672361) (lf 1117015860944044122) (lf 62125695672361) (lf 62125695672361)) (node (lf 8523620443) (lf 855768601662275606) (lf 8523620443) (lf 8523620443)) (lf 17249067257) (lf 94564040228908))) (node (node (node (lf 13758505101) (lf 1144009971320176686) (lf 13758505101) (lf 13758505101)) (node (lf 140750240481440) (lf 84669039607834) (lf 140750240481440) (lf 140750240481440)) (node (lf 132506789388457) (lf 7674728328156437577760) (lf 132506789388457) (lf 132506789388457)) (lf 3457357)) (node (node (lf 188431) (lf 102260621656118) (lf 188431) (lf 188431)) (node (lf 51132458688525) (lf 1022438074040942648) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958119) (lf 1153049061244076102) (lf 1958119) (lf 1958119)) (lf 94564040146949)) (node (node (lf 3959791659) (lf 9372062984415078187066) (lf 3959791659) (lf 3959791659)) (node (lf 1810649) (lf 140746884087820) (lf 1810649) (lf 1810649)) (lf 8523800679) (lf 123154362794074)) (node (node (lf 8855234388183685070992) (lf 9150621011627589025888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332555800657) (lf 1153012774138593302) (lf 53332555800657) (lf 53332555800657)) (lf 3227913) (lf 8265060173910305767468))))) (node (node (node (node (node (lf 90119) (lf 8265105209906579554348) (lf 90119) (lf 90119)) (node (lf 12550824099) (lf 9150621013826612281444) (lf 12550824099) (lf 12550824099)) (node (lf 141302345474265) (lf 7969822184643240591382) (lf 141302345474265) (lf 141302345474265)) (lf 3195149)) (node (node (lf 9961448974183116652550) (lf 8486529190285791756334) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8338874188302428700867) (lf 1022431474957811738) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150666052579048063176) (lf 1153035864554209312) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227993)) (node (node (lf 1319057) (lf 1144016568389681206) (lf 1319057) (lf 1319057)) (node (lf 100344827939109294114947140) (lf 124807857881148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 1153049062720471132) (lf 1974385) (lf 1974385)) (lf 1008900883591462956)) (node (node (lf 11611234467) (lf 8855401037858544992332) (lf 11611234467) (lf 11611234467)) (node (lf 1098999269854691524) (lf 5903633721598635327502) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 7986667575) (lf 131950455947354))) (node (node (node (lf 188423) (lf 8486529189186280128556) (lf 188423) (lf 188423)) (node (lf 66524279136297) (lf 1022424876948422668) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876195) (lf 8560280124589605617686) (lf 1876195) (lf 1876195)) (lf 3260709)) (node (node (lf 14026940559) (lf 102260621656116) (lf 14026940559) (lf 14026940559)) (node (lf 12027664485213765386246) (lf 1022425977802244128) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941731) (lf 855785095410679846) (lf 1941731) (lf 1941731)) (lf 3539303)) (node (node (lf 88255274378863047984037892) (lf 139646433181750) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898083468) (lf 140752723673156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9445818464107210014896) (lf 112155286732805)) (node (node (lf 90673421238057828838834188) (lf 9371972922318135263308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12691792317210438467608) (lf 1153006176531857422) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141303956054201) (lf 1144039658738401380))) (node (node (node (lf 1646727) (lf 1144009971319865390) (lf 1646727) (lf 1646727)) (node (lf 1126004372998078634) (lf 1022425976594284558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 140750240301082) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 5972893719) (lf 1035945568885194804) (lf 5972893719) (lf 5972893719)) (node (lf 5973286981) (lf 1022431475628900388) (lf 5973286981) (lf 5973286981)) (node (lf 925805) (lf 990893079265771576) (lf 925805) (lf 925805)) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 8412634134196832010298) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12396644407632368042000) (lf 140752723869788) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007219) (lf 139647037456438)) (node (node (lf 97318524477583) (lf 8486529212276024311894) (lf 97318524477583) (lf 97318524477583)) (node (lf 12765561280206010400794) (lf 1153029266276384782) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 2089087) (lf 918828887084269612))) (node (node (node (lf 11476885643) (lf 9371864819434403758126) (lf 11476885643) (lf 11476885643)) (node (lf 17248542905) (lf 1022425977131155478) (lf 17248542905) (lf 17248542905)) (node (lf 66528037642341) (lf 828750296393383968) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 1810573) (lf 1080989262411497524) (lf 1810573) (lf 1810573)) (node (lf 1663051) (lf 124806381404208) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 972891881472720976) (lf 7584211047) (lf 7584211047)) (lf 3383707)) (node (node (lf 11879653543) (lf 1144016568389943354) (lf 11879653543) (lf 11879653543)) (node (lf 8855446076609772716176) (lf 8117288045344570212364) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 958565) (lf 1008918475777507404)) (node (node (lf 11879702701) (lf 1080990361923141722) (lf 11879702701) (lf 11879702701)) (node (lf 8523571287) (lf 1153006177068728342) (lf 8523571287) (lf 8523571287)) (lf 17249018097) (lf 1144008871808253996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150548925446248644652) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93091568025198314593337380) (lf 9372026979807314968678) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 141302345441489) (lf 140747555176470) (lf 141302345441489) (lf 141302345441489)) (lf 3326221)) (node (node (lf 2214731791) (lf 8855473078959908634670) (lf 2214731791) (lf 2214731791)) (node (lf 97926681079912863791333380) (lf 140754333941786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579047833768) (lf 1153049058693939232) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490139)) (node (node (lf 1335331) (lf 1117004865827602486) (lf 1335331) (lf 1335331)) (node (lf 100344827939107644646129676) (lf 127558583386172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13577312605488510795824) (lf 1144008872412823596)) (node (node (lf 12550791339) (lf 1026932871938129996) (lf 12550791339) (lf 12550791339)) (node (lf 5973401623) (lf 855766402102116366) (lf 5973401623) (lf 5973401623)) (lf 17114783975) (lf 1026943867054456837))) (node (node (node (lf 1237127) (lf 8855473077860397006892) (lf 1237127) (lf 1237127)) (node (lf 11511308765289750265880) (lf 1022438071088152588) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876069) (lf 6789122479731647971354) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 14027071633) (lf 1116994970222805044) (lf 14027071633) (lf 14027071633)) (node (lf 14430052551) (lf 1130522264463933472) (lf 14430052551) (lf 14430052551)) (node (lf 1958115) (lf 140750240399398) (lf 1958115) (lf 1958115)) (lf 3457387)) (node (node (lf 125905692598437) (lf 1144037459110920246) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027382927) (lf 140752723689542) (lf 14027382927) (lf 14027382927)) (lf 9445818463007429755056) (lf 9060433972)) (node (node (lf 1062946280693907620) (lf 9372026965513663807564) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564384969) (lf 855771899660337166) (lf 14564384969) (lf 14564384969)) (lf 9445854497302812229816) (lf 1144046255204073479))) (node (node (node (lf 109962438246534) (lf 1008901980485500974) (lf 109962438246534) (lf 109962438246534)) (node (lf 33539064504365) (lf 1044959917650018318) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563297027211302) (lf 1153049058291286042) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227961)) (node (node (lf 1269787) (lf 123151745499188) (lf 1269787) (lf 1269787)) (node (lf 7047159881) (lf 140752723410980) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 7674728341350577111096) (lf 7315693613) (lf 7315693613)) (lf 3449251)) (node (node (lf 1384489) (lf 963872580879171642) (lf 1384489) (lf 1384489)) (node (lf 15101206733) (lf 6493893502061884063756) (lf 15101206733) (lf 15101206733)) (lf 2023603) (lf 102260621656071)) (node (node (lf 8781505959783715651750) (lf 9371981935014948159574) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510321741) (lf 1153040261392826382) (lf 6510321741) (lf 6510321741)) (lf 1153061709118619886) (lf 1035922479140732972))) (node (node (node (lf 9887652990688889487364) (lf 9150548926545760272430) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416589985) (lf 1044959918186889238) (lf 12416589985) (lf 12416589985)) (node (lf 66528037642281) (lf 936836688792485920) (lf 66528037642281) (lf 66528037642281)) (lf 3227973)) (node (node (lf 270363) (lf 1117019159478976564) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1022435874480783408) (lf 1663171) (lf 1663171)) (node (lf 7449927727) (lf 140751985426520) (lf 7449927727) (lf 7449927727)) (lf 126452897726469)) (node (node (lf 12416524453) (lf 9150593969139103825978) (lf 12416524453) (lf 12416524453)) (node (lf 6107586579) (lf 1153011673955860492) (lf 6107586579) (lf 6107586579)) (lf 2040053) (lf 117656804606038)) (node (node (lf 16174686383) (lf 1144046255204073562) (lf 16174686383) (lf 16174686383)) (node (lf 1843297) (lf 855771900197208086) (lf 1843297) (lf 1843297)) (lf 3162371) (lf 8264979109117012951084)))) (node (node (node (node (lf 1597579) (lf 1035922479141044268) (lf 1597579) (lf 1597579)) (node (lf 31339772698647) (lf 1022399588180606988) (lf 31339772698647) (lf 31339772698647)) (node (lf 1153045214430691536) (lf 140750240268310) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3293455)) (node (node (lf 3288473613) (lf 9372062977818008420398) (lf 3288473613) (lf 3288473613)) (node (lf 13758931139) (lf 1022413883174158368) (lf 13758931139) (lf 13758931139)) (node (lf 893003) (lf 1153018272636338212) (lf 893003) (lf 893003)) (lf 3391845)) (node (node (lf 12013838499) (lf 1026938369496236086) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323589) (lf 124809066823768) (lf 130306155323589) (lf 130306155323589)) (lf 132507057856689) (lf 95663551791109)) (node (node (lf 33538124898341) (lf 1144026463994593356) (lf 33538124898341) (lf 33538124898341)) (node (lf 1108004270019068102) (lf 1153003977508569102) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 66528440295481) (lf 1035951066443415559))) (node (node (node (lf 204817) (lf 9372062976718496792620) (lf 204817) (lf 204817)) (node (lf 1531963) (lf 1022401787338113038) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 8560009910810986151962) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457327)) (node (node (lf 1237015) (lf 1008918473160097844) (lf 1237015) (lf 1237015)) (node (lf 15503909063) (lf 140752723378208) (lf 15503909063) (lf 15503909063)) (node (lf 1859787) (lf 828759092486406192) (lf 1859787) (lf 1859787)) (lf 3408241)) (node (node (lf 125355869642914) (lf 1144039658134208566) (lf 125355869642914) (lf 125355869642914)) (node (lf 1071971074081079438) (lf 1130524466708447312) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 974947) (lf 126452897726516)) (node (node (lf 1062946280693858444) (lf 1035945568885227606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272265) (lf 1153009475066789902) (lf 15101272265) (lf 15101272265)) (lf 2089211) (lf 783720896786710572))) (node (node (node (lf 1812062219) (lf 837765194242801710) (lf 1812062219) (lf 1812062219)) (node (lf 1423171021246464044) (lf 1130491477466808342) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9076843046387410583718) (lf 6789194540624220913696) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391803)) (node (node (lf 1319067) (lf 136347495645236) (lf 1319067) (lf 1319067)) (node (lf 15638012103) (lf 124807321796646) (lf 15638012103) (lf 15638012103)) (node (lf 16175177957) (lf 1153042463234687032) (lf 16175177957) (lf 16175177957)) (lf 3219847)) (node (node (lf 7046766631) (lf 8855401027962940342330) (lf 7046766631) (lf 7046766631)) (node (lf 16175079633) (lf 7231799293808627335180) (lf 16175079633) (lf 16175079633)) (lf 1859795) (lf 1080966174210916410)) (node (node (lf 1450033) (lf 1026943867054456922) (lf 1450033) (lf 1450033)) (node (lf 15101305037) (lf 6493947550754970746902) (lf 15101305037) (lf 15101305037)) (lf 1148555360443678910) (lf 837764092583657516))) (node (node (node (lf 11610988683) (lf 1035923578652672046) (lf 11610988683) (lf 11610988683)) (node (lf 104465954111648) (lf 1130491477735243802) (lf 104465954111648) (lf 104465954111648)) (node (lf 136904835916005) (lf 990896382364319776) (lf 136904835916005) (lf 136904835916005)) (lf 3260743)) (node (node (lf 1812127759) (lf 1144050653250650164) (lf 1812127759) (lf 1812127759)) (node (lf 44535388921869) (lf 124806918275128) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974511) (lf 1153042464039993412) (lf 1974511) (lf 1974511)) (lf 94567060111404)) (node (node (lf 15637881001) (lf 9371972912422530613306) (lf 15637881001) (lf 15637881001)) (node (lf 1777875) (lf 7674674273965792755724) (lf 1777875) (lf 1777875)) (lf 8121147495) (lf 1144031962157006934)) (node (node (lf 132503030833297) (lf 9150612004428334268512) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288977) (lf 1153009475603660822) (lf 6510288977) (lf 6510288977)) (lf 3383707) (lf 9371783753541599313964)))) (node (node (node (node (lf 303109) (lf 8412724198492798189612) (lf 303109) (lf 303109)) (node (lf 1515577) (lf 1022408384273760268) (lf 1515577) (lf 1515577)) (node (lf 1153045214162190496) (lf 8117504223624242528278) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3244321)) (node (node (lf 5436219409) (lf 123151745204276) (lf 5436219409) (lf 5436219409)) (node (lf 15369576645) (lf 137999447195680) (lf 15369576645) (lf 15369576645)) (node (lf 811051) (lf 1044925280483246116) (lf 811051) (lf 811051)) (lf 3359079)) (node (node (lf 1351717) (lf 123151745499190) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 1022425980218163268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 141303419314353) (lf 1144009971319816199)) (node (node (lf 33538124849165) (lf 9371954907919625748556) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108004270018969750) (lf 855768601125404686) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 13872496543863466033208) (lf 1117015861950873696))) (node (node (node (lf 598057) (lf 1008901980485484590) (lf 598057) (lf 598057)) (node (lf 1414163272302936090) (lf 1022413881966198798) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 9003074085041039229124) (lf 1153018271965249562) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375413)) (node (node (lf 1237126) (lf 1117004865827602484) (lf 1237126) (lf 1237126)) (node (lf 5436416071) (lf 1022418281489170468) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 936845484885508144) (lf 1663147) (lf 1663147)) (lf 3359091)) (node (node (lf 56628540153895) (lf 1144050653250650166) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 1022438076188426328) (lf 1712209) (lf 1712209)) (lf 13651122103079349665842) (lf 102258474139653)) (node (node (lf 11142328842871013457934) (lf 8412724221582542372950) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1117015867454570696) (lf 1153022669206519822) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 208914994790460) (lf 9150368781461153497132))) (node (node (node (lf 13624254603) (lf 9371783754641110941742) (lf 13624254603) (lf 13624254603)) (node (lf 140200551866543) (lf 1022418280549646358) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755045) (lf 7969786161343779700768) (lf 66527500755045) (lf 66527500755045)) (lf 3522875)) (node (node (lf 14832328845) (lf 1080987063388209204) (lf 14832328845) (lf 14832328845)) (node (lf 14564335817) (lf 1044959919260631078) (lf 14564335817) (lf 14564335817)) (node (lf 15906676909) (lf 990906273405468732) (lf 15906676909) (lf 15906676909)) (lf 3441021)) (node (node (lf 3825606697) (lf 1026922976333479994) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353741) (lf 1153006176397639692) (lf 132506252353741) (lf 132506252353741)) (lf 2007157) (lf 963882479503720524)) (node (node (lf 62125695672337) (lf 1144037459110920282) (lf 62125695672337) (lf 62125695672337)) (node (lf 794715) (lf 7231817313704694988822) (lf 794715) (lf 794715)) (lf 141304358904033) (lf 1008900880973873196))) (node (node (node (lf 13758734477) (lf 8412724199592309817390) (lf 13758734477) (lf 13758734477)) (node (lf 140749837828256) (lf 124804905009178) (lf 140749837828256) (lf 140749837828256)) (node (lf 136904835899593) (lf 8117450185926272122912) (lf 136904835899593) (lf 136904835899593)) (lf 3211601)) (node (node (lf 1318945) (lf 1008908577555300406) (lf 1318945) (lf 1318945)) (node (lf 51132727140421) (lf 1044959920468590648) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911023) (lf 1153040265822011472) (lf 16040911023) (lf 16040911023)) (lf 94564040146951)) (node (node (lf 3959808043) (lf 963882476483821644) (lf 3959808043) (lf 3959808043)) (node (lf 1777861) (lf 1153029266142167052) (lf 1777861) (lf 1777861)) (lf 8523800663) (lf 125351037190149)) (node (node (lf 1466419) (lf 9371981940512506298464) (lf 1466419) (lf 1466419)) (node (lf 53332555800609) (lf 792716001816215574) (lf 53332555800609) (lf 53332555800609)) (lf 3260681) (lf 8412634126500250615852))))) (node (node (node (node (node (lf 548871) (lf 8412679162496524402732) (lf 548871) (lf 548871)) (node (lf 12483715234) (lf 9371981942711529554020) (lf 12483715234) (lf 12483715234)) (node (lf 141302345474257) (lf 8117396137233185439766) (lf 141302345474257) (lf 141302345474257)) (lf 3244301)) (node (node (lf 783705509597364358) (lf 8855464071760653877294) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1613893) (lf 1022435873004388378) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 1153040262600785952) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277145)) (node (node (lf 15100813457) (lf 963882476215304246) (lf 15100813457) (lf 15100813457)) (node (lf 100344237589254090412032012) (lf 124808529051708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129454063665) (lf 1035922479140667397)) (node (node (lf 12550774955) (lf 9150548943038434689100) (lf 12550774955) (lf 12550774955)) (node (lf 1761367) (lf 6124994650483552600078) (lf 1761367) (lf 1761367)) (lf 17114800375) (lf 136347495645189))) (node (node (node (lf 319495) (lf 8855464070661142249516) (lf 319495) (lf 319495)) (node (lf 66524279136281) (lf 1022425976460066828) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892579) (lf 1153042460952985622) (lf 1892579) (lf 1892579)) (lf 3309861)) (node (node (lf 11879456909) (lf 1008908577555300404) (lf 11879456909) (lf 11879456909)) (node (lf 12027736542807803314182) (lf 1022431475360464928) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056429) (lf 8560118003799113007142) (lf 2056429) (lf 2056429)) (lf 3211625)) (node (node (lf 88255274414891845003001860) (lf 1026943867054456886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027415751) (lf 1022435875957178438) (lf 14027415751) (lf 14027415751)) (lf 8892402629997261095088) (lf 112155286732807)) (node (node (lf 97318390243469) (lf 8855473095452583051340) (lf 97318390243469) (lf 97318390243469)) (node (lf 103972048137830297584074776) (lf 6493974567954688507918) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 136904835801273) (lf 1080990361923141637))) (node (node (node (lf 1384593) (lf 837765192095285294) (lf 1384593) (lf 1384593)) (node (lf 1126004372998078618) (lf 1022431474152505358) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731273252903) (lf 8560226083593100328986) (lf 57731273252903) (lf 57731273252903)) (lf 3424567)) (node (node (lf 3825475609) (lf 1080981565829988404) (lf 3825475609) (lf 3825475609)) (node (lf 7047028805) (lf 1022435873675477028) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 140749836877880) (lf 7584194637) (lf 7584194637)) (lf 3375481)) (node (node (lf 1035920284480454790) (lf 8855355991966666555450) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12396716465226405969936) (lf 140754334482524) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2056439) (lf 918836587625283642)) (node (node (lf 105015240155279) (lf 9371972927815693402198) (lf 105015240155279) (lf 105015240155279)) (node (lf 1810525) (lf 1153030365788028942) (lf 1810525) (lf 1810525)) (lf 210015244697710) (lf 94564040212524))) (node (node (node (lf 13624369291) (lf 963865983809404974) (lf 13624369291) (lf 13624369291)) (node (lf 12819243169) (lf 1022431474689376278) (lf 12819243169) (lf 12819243169)) (node (lf 62129454227529) (lf 7969822190140798730272) (lf 62129454227529) (lf 62129454227529)) (lf 3547567)) (node (node (lf 120957017735308) (lf 1117018059967332404) (lf 120957017735308) (lf 120957017735308)) (node (lf 6107537483) (lf 124807321878576) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 990906279982235728) (lf 8523751535) (lf 8523751535)) (lf 3408255)) (node (node (lf 12416524455) (lf 8412724206189379584058) (lf 12416524455) (lf 12416524455)) (node (lf 1728595) (lf 1153009474932572172) (lf 1728595) (lf 1728595)) (lf 958517) (lf 1035940071326973957)) (node (node (lf 132503030849709) (lf 1117019159478976602) (lf 132503030849709) (lf 132503030849709)) (node (lf 745559) (lf 6493974572352735019030) (lf 745559) (lf 745559)) (lf 17249018081) (lf 7527109346167288709164)))) (node (node (node (node (lf 1138823) (lf 9371909854331165917228) (lf 1138823) (lf 1138823)) (node (lf 11363716799950966136882) (lf 9372063008604333998182) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123709622460577) (lf 882809990636142614) (lf 123709622460577) (lf 123709622460577)) (lf 3162383)) (node (node (lf 3288473615) (lf 9150620984139798331438) (lf 3288473615) (lf 3288473615)) (node (lf 11953940559313576148996) (lf 1022407286104293408) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052578913616040) (lf 1153012775078117412) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3277149)) (node (node (lf 2617548835) (lf 1144026463994478646) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114897932) (lf 17181728828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13577312605488242360368) (lf 95661001654277)) (node (node (lf 12550758563) (lf 1035940071327088716) (lf 12550758563) (lf 12550758563)) (node (lf 48934106488855) (lf 7969669057857863204878) (lf 48934106488855) (lf 48934106488855)) (lf 17114783959) (lf 1026943867054456839))) (node (node (node (lf 1368199) (lf 9150620983040286703660) (lf 1368199) (lf 1368199)) (node (lf 11511308765289616048152) (lf 1044959917515800588) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731139018789) (lf 720660606801412122) (lf 57731139018789) (lf 57731139018789)) (lf 3522861)) (node (node (lf 14027202705) (lf 1144016568389681204) (lf 14027202705) (lf 14027202705)) (node (lf 14430036163) (lf 1022438072430329888) (lf 14430036163) (lf 14430036163)) (node (lf 2056431) (lf 1153040263003439142) (lf 2056431) (lf 2056431)) (lf 3539307)) (node (node (lf 94569275629730) (lf 1035953265466703926) (lf 94569275629730) (lf 94569275629730)) (node (lf 16040730767) (lf 1022435876628267088) (lf 16040730767) (lf 16040730767)) (lf 974965) (lf 123151745187845)) (node (node (lf 8707655931444491223180) (lf 9372062994310682837068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711885015) (lf 7969714093854136991758) (lf 16711885015) (lf 16711885015)) (lf 9187586568371679461560) (lf 1144046255808168048))) (node (node (node (lf 1138699) (lf 1116988373153005614) (lf 1138699) (lf 1138699)) (node (lf 4094124085) (lf 140752723230734) (lf 4094124085) (lf 4094124085)) (node (lf 9076870068535266394310) (lf 7674584212968361459744) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277113)) (node (node (lf 6107389979) (lf 125351037190196) (lf 6107389979) (lf 6107389979)) (node (lf 13490512069) (lf 1022413883576811558) (lf 13490512069) (lf 13490512069)) (node (lf 893005) (lf 8117450199120411656248) (lf 893005) (lf 893005)) (lf 3473785)) (node (node (lf 2751782949) (lf 8265105217603160948794) (lf 2751782949) (lf 2751782949)) (node (lf 16174948557) (lf 1152999579327774732) (lf 16174948557) (lf 16174948557)) (lf 2056419) (lf 102263641817146)) (node (node (lf 8781442908838841073806) (lf 9150666042126304673878) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1567305453124927564) (lf 1153042460416114702) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 9445881521099734106302) (lf 1080958476085526572))) (node (node (node (lf 9887797105876965343236) (lf 9371909855430677545006) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 17248493745) (lf 140752723296278) (lf 17248493745) (lf 17248493745)) (node (lf 108807751456828358694338600) (lf 140748226265120) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342661)) (node (node (lf 2214780943) (lf 1144040757645852724) (lf 2214780943) (lf 2214780943)) (node (lf 1663115) (lf 1022438073504071728) (lf 1663115) (lf 1663115)) (node (lf 8523735087) (lf 140752253861980) (lf 8523735087) (lf 8523735087)) (lf 139647037456389)) (node (node (lf 15637749925) (lf 9371954898024021098554) (lf 15637749925) (lf 15637749925)) (node (lf 1761491) (lf 1153012773467504652) (lf 1761491) (lf 1761491)) (lf 2007269) (lf 1008923973335646294)) (node (node (lf 11879686313) (lf 1144050653250650202) (lf 11879686313) (lf 11879686313)) (node (lf 6510321753) (lf 7969714098252183502870) (lf 6510321753) (lf 6510321753)) (lf 3195139) (lf 8412553061706957799468)))) (node (node (node (node (lf 1597603) (lf 1080958476085837868) (lf 1597603) (lf 1597603)) (node (lf 11437512781245968695334) (lf 1022401787203895308) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1013430876934635680) (lf 7674728322658879438870) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162391)) (node (node (lf 5435957261) (lf 102258474139700) (lf 5435957261) (lf 5435957261)) (node (lf 125907840311491) (lf 1022418281220735008) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 855785095276462116) (lf 892971) (lf 892971)) (lf 3424613)) (node (node (lf 11476983971) (lf 1080981565829988406) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 138003474792540) (lf 114912724033677) (lf 114912724033677)) (lf 141303419347121) (lf 95663551791111)) (node (node (lf 33538393350181) (lf 8412724216084984234060) (lf 33538393350181) (lf 33538393350181)) (node (lf 972895731106496662) (lf 5903651735997144842254) (lf 972895731106496662) (lf 972895731106496662)) (lf 66527500640313) (lf 1035951068658057312))) (node (node (node (lf 335889) (lf 95661135921198) (lf 335889) (lf 335889)) (node (lf 33539064422427) (lf 1022405085873045518) (lf 33539064422427) (lf 33539064422427)) (node (lf 107598678076771388835266596) (lf 1153009475872096282) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211569)) (node (node (lf 3691192343) (lf 1026932871938015284) (lf 3691192343) (lf 3691192343)) (node (lf 8486466154191170060422) (lf 140754333990944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 855785096081768496) (lf 1859755) (lf 1859755)) (lf 3441009)) (node (node (lf 125355869667493) (lf 1117019159478976566) (lf 125355869667493) (lf 125355869667493)) (node (lf 130855844003982) (lf 1044959922079203408) (lf 130855844003982) (lf 130855844003982)) (lf 974899) (lf 139646432870405)) (node (node (lf 1433647) (lf 1080981565830021206) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 1153011674090078222) (lf 16711950553) (lf 16711950553)) (lf 2056379) (lf 7895990184446622285868))) (node (node (node (lf 9597722763) (lf 8264979110216524578862) (lf 9597722763) (lf 9597722763)) (node (lf 12819325103) (lf 1022407285433204758) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 792721499374354464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440955)) (node (node (lf 10805797005) (lf 139646433181748) (lf 10805797005) (lf 10805797005)) (node (lf 14027399365) (lf 1022431475763118118) (lf 14027399365) (lf 14027399365)) (node (lf 16175177933) (lf 120959030493244) (lf 16175177933) (lf 16175177933)) (lf 3375485)) (node (node (lf 3288670245) (lf 9150548933142830039098) (lf 3288670245) (lf 3288670245)) (node (lf 15101206673) (lf 7674521151578461880332) (lf 15101206673) (lf 15101206673)) (lf 1859763) (lf 1116994971229945914)) (node (node (lf 62125695688749) (lf 1035951066443415642) (lf 62125695688749) (lf 62125695688749)) (node (lf 1810637) (lf 6789095455934860443670) (lf 1810637) (lf 1810637)) (lf 141304358969585) (lf 918828887084285996))) (node (node (node (lf 13758472331) (lf 1080959575597465646) (lf 13758472331) (lf 13758472331)) (node (lf 140750240546992) (lf 1022407285701640218) (lf 140750240546992) (lf 140750240546992)) (node (lf 136905372803301) (lf 1044939577892864032) (lf 136905372803301) (lf 136905372803301)) (lf 3293511)) (node (node (lf 221207) (lf 918836583665713206) (lf 221207) (lf 221207)) (node (lf 51132458688581) (lf 124807321944120) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194287) (lf 1153040265150922822) (lf 16175194287) (lf 16175194287)) (lf 837764092583575559)) (node (node (lf 1400875) (lf 9371981919621785370682) (lf 1400875) (lf 1400875)) (node (lf 1810643) (lf 8117396131735627300876) (lf 1810643) (lf 1810643)) (lf 8121147479) (lf 123151745499141)) (node (node (lf 16174686377) (lf 9371972933313251541088) (lf 16174686377) (lf 16174686377)) (node (lf 6510288929) (lf 1153011674626949142) (lf 6510288929) (lf 6510288929)) (lf 3178761) (lf 7896125292435443646508)))) (node (node (node (node (lf 565253) (lf 8855446056262632734764) (lf 565253) (lf 565253)) (node (lf 31339772813353) (lf 1022413881831981068) (lf 31339772813353) (lf 31339772813353)) (node (lf 9445746396616225063072) (lf 8560226081394077073430) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3277089)) (node (node (lf 9731956877) (lf 139646432886836) (lf 9731956877) (lf 9731956877)) (node (lf 15369609413) (lf 124807321747488) (lf 15369609413) (lf 15369609413)) (node (lf 614443) (lf 140748494700580) (lf 614443) (lf 614443)) (lf 3408231)) (node (node (lf 29140078370853) (lf 125351037190198) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707800064226900869260) (lf 1022431477776384068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132506789224625) (lf 1144009971924451374)) (node (node (lf 90673421238059478307651620) (lf 8486529206778466173004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1108003719927611542) (lf 7231817309306648477710) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303956299961) (lf 1144037459715145824))) (node (node (node (lf 79791760605869320014184452) (lf 1026916379263402030) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11584825526706189451290) (lf 1022418280012775438) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9003074085041039229092) (lf 1153022670011826202) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424565)) (node (node (lf 14362534022) (lf 1144026463994478644) (lf 14362534022) (lf 14362534022)) (node (lf 5973286983) (lf 124805576097828) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023323630321834) (lf 140749300006960) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391859)) (node (node (lf 56628540203047) (lf 7896125300132025040954) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843418185) (lf 1044959922616074328) (lf 62127843418185) (lf 62127843418185)) (lf 2023669) (lf 102258474139655)) (node (node (lf 11142328842871013425166) (lf 8486511197877514797142) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 6241869907) (lf 104463134588942) (lf 6241869907) (lf 6241869907)) (lf 208914994659388) (lf 9371729710346070769708))) (node (node (node (lf 10403045515) (lf 7896125293534955274286) (lf 10403045515) (lf 10403045515)) (node (lf 139650796044462) (lf 82470016352278) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273498697) (lf 8117360113933724549152) (lf 57731273498697) (lf 57731273498697)) (lf 3244349)) (node (node (lf 1319053) (lf 1117015860944044084) (lf 1319053) (lf 1319053)) (node (lf 15638077641) (lf 140752723427366) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 1044949469739221052) (lf 15906480301) (lf 15906480301)) (lf 3473789)) (node (node (lf 7046832169) (lf 1035930175722438714) (lf 7046832169) (lf 7046832169)) (node (lf 132505178579089) (lf 6493974566855176880140) (lf 132505178579089) (lf 132505178579089)) (lf 991349) (lf 112159246467148)) (node (node (lf 11215841098488869093392) (lf 1080989262411497562) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8523620439) (lf 7674539171474529533974) (lf 8523620439) (lf 8523620439)) (lf 17249067249) (lf 1026915279751790636))) (node (node (node (lf 918828891648401546) (lf 8855446057362144362542) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4765294659) (lf 124807321698330) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899561) (lf 1153029267484344352) (lf 136904835899561) (lf 136904835899561)) (lf 3244369)) (node (node (lf 6509830169) (lf 1026922976333217846) (lf 6509830169) (lf 6509830169)) (node (lf 44535388872717) (lf 140752723574840) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089199) (lf 1153042464845299792) (lf 2089199) (lf 2089199)) (lf 94567060422700)) (node (node (lf 3959775267) (lf 8265105227498765598796) (lf 3959775267) (lf 3959775267)) (node (lf 2007257) (lf 1153035863212032012) (lf 2007257) (lf 2007257)) (lf 8523800631) (lf 125351037190151)) (node (node (lf 3691421747) (lf 9150666047623862812768) (lf 3691421747) (lf 3691421747)) (node (lf 53332555735073) (lf 8117360108436166410262) (lf 53332555735073) (lf 53332555735073)) (lf 3293449) (lf 9150503889449974857772))))) (node (node (node (node (node (lf 286731) (lf 8486466138791496826924) (lf 286731) (lf 286731)) (node (lf 33538930286643) (lf 9372026978707803340900) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709890896033) (lf 1153022669743390742) (lf 123709890896033) (lf 123709890896033)) (lf 3260685)) (node (node (lf 1187857) (lf 9150611976940543574062) (lf 1187857) (lf 1187857)) (node (lf 55530505183301) (lf 1022438072027676698) (lf 55530505183301) (lf 55530505183301)) (node (lf 8855486620552901755048) (lf 8560280130087163756576) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359067)) (node (node (lf 1843361) (lf 112156226453558) (lf 1843361) (lf 1843361)) (node (lf 100344827885064449117683724) (lf 124809065988156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13577312605488510992464) (lf 1144008871808172037)) (node (node (lf 11611234443) (lf 9371909871923351961676) (lf 11611234443) (lf 11611234443)) (node (lf 48934106587207) (lf 6789077437138304417806) (lf 48934106587207) (lf 48934106587207)) (lf 16712130791) (lf 136348502523994))) (node (node (node (lf 581639) (lf 9150611975841031946284) (lf 581639) (lf 581639)) (node (lf 66524279119897) (lf 1022431474018287628) (lf 66524279119897) (lf 66524279119897)) (node (lf 1859779) (lf 1153049058022850582) (lf 1859779) (lf 1859779)) (lf 3309863)) (node (node (lf 14026940557) (lf 1026922976333217844) (lf 14026940557) (lf 14026940557)) (node (lf 98531217821732469624815622) (lf 1130517866417356832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 1153022670817132582) (lf 1941707) (lf 1941707)) (lf 3309929)) (node (node (lf 88255274414894044227608580) (lf 1080987063388209206) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027415695) (lf 1022438074980466758) (lf 14027415695) (lf 14027415695)) (lf 9445818464107209818288) (lf 6040223749)) (node (node (lf 130304007577765) (lf 9150621000632472748108) (lf 130304007577765) (lf 130304007577765)) (node (lf 12691900407449987383320) (lf 6789122473134578204686) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 9445854497302812360920) (lf 1144040757645852677))) (node (node (node (lf 1646737) (lf 963865983540707374) (lf 1646737) (lf 1646737)) (node (lf 1126004372998013082) (lf 1022435872199081998) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108203214782563847118798918) (lf 1153035864151556122) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473719)) (node (node (lf 5972959257) (lf 1117010363385823284) (lf 5972959257) (lf 5972959257)) (node (lf 5973352521) (lf 1022438072698765348) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 1044939579503476792) (lf 7584194605) (lf 7584194605)) (lf 3408249)) (node (node (lf 1035923583082487942) (lf 9150503897146556252218) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 101553901350691461164236816) (lf 140753059471464) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023651) (lf 963872583899070522)) (node (node (lf 105015105872015) (lf 8855473100950141190230) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510321755) (lf 8117504219226196017166) (lf 6510321755) (lf 6510321755)) (lf 141304358953151) (lf 1008900880973856812))) (node (node (node (lf 7453250302387237781643) (lf 8265105211006091182126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 17248542897) (lf 1022435872735952918) (lf 17248542897) (lf 17248542897)) (node (lf 66527500738633) (lf 1153022670414479392) (lf 66527500738633) (lf 66527500738633)) (lf 3178821)) (node (node (lf 2214813719) (lf 1144039658134208564) (lf 2214813719) (lf 2214813719)) (node (lf 1679563) (lf 1022425978875985968) (lf 1679563) (lf 1679563)) (node (lf 7584210991) (lf 1044949475510779984) (lf 7584210991) (lf 7584210991)) (lf 3441023)) (node (node (lf 15637749927) (lf 8486511182484352008250) (lf 15637749927) (lf 15637749927)) (node (lf 6107619411) (lf 7231862344203410636812) (lf 6107619411) (lf 6107619411)) (lf 7852564533) (lf 1035940073541779532)) (node (node (lf 11879702697) (lf 1144040757645852762) (lf 11879702697) (lf 11879702697)) (node (lf 1040475) (lf 6789122477532624715798) (lf 1040475) (lf 1040475)) (lf 17248952545) (lf 7896044227642150830124)))) (node (node (node (node (lf 1335431) (lf 1008900880974168108) (lf 1335431) (lf 1335431)) (node (lf 11363716797751741530148) (lf 9372063014101892137072) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 141302345441441) (lf 936853186164686870) (lf 141302345441441) (lf 141302345441441)) (lf 3211535)) (node (node (lf 5435957263) (lf 9371981913024715604014) (lf 5435957263) (lf 5435957263)) (node (lf 11953940561512800755716) (lf 1022408385615937568) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909421) (lf 6789194542823244169252) (lf 909421) (lf 909421)) (lf 3318163)) (node (node (lf 11208532131) (lf 117653784674358) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 124808529952848) (lf 114912724082829) (lf 114912724082829)) (lf 13577312604388730732592) (lf 95666571739182)) (node (node (lf 12550758539) (lf 1080976068271882316) (lf 12550758539) (lf 12550758539)) (node (lf 5839052823) (lf 8117243010447808053262) (lf 5839052823) (lf 5839052823)) (lf 16577781975) (lf 1026943869403299936))) (node (node (node (lf 1630343) (lf 9371981911925203976236) (lf 1630343) (lf 1630343)) (node (lf 16711622825) (lf 140752723214348) (lf 16711622825) (lf 16711622825)) (node (lf 59930162274341) (lf 855771900465643546) (lf 59930162274341) (lf 59930162274341)) (lf 3359023)) (node (node (lf 1812127763) (lf 963882476215304244) (lf 1812127763) (lf 1812127763)) (node (lf 15503777987) (lf 1130524463487221792) (lf 15503777987) (lf 15503777987)) (node (lf 1958091) (lf 1153042462026727462) (lf 1958091) (lf 1958091)) (lf 3285391)) (node (node (lf 1026915284316102818) (lf 1080989262411497526) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 130855844004038) (lf 1130522267685158992) (lf 130855844004038) (lf 130855844004038)) (lf 958547) (lf 123151745187847)) (node (node (lf 1062946280693907596) (lf 1008923970718351446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136904298930391) (lf 8117288046444081840142) (lf 136904298930391) (lf 136904298930391)) (lf 9445854497302006923448) (lf 1144050653854679160))) (node (node (node (lf 1006739467) (lf 1144009971319881774) (lf 1006739467) (lf 1006739467)) (node (lf 4094124077) (lf 1022401787874983958) (lf 4094124077) (lf 4094124077)) (node (lf 9076870068535266394278) (lf 1153011675298037792) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309881)) (node (node (lf 12550627467) (lf 126450683035700) (lf 12550627467) (lf 12550627467)) (node (lf 14027399367) (lf 1022418281623388198) (lf 14027399367) (lf 14027399367)) (node (lf 892973) (lf 8117504242315940200504) (lf 892973) (lf 892973)) (lf 3539321)) (node (node (lf 3288670247) (lf 8412679170193105797178) (lf 3288670247) (lf 3288670247)) (node (lf 15101206729) (lf 5903633720499123699724) (lf 15101206729) (lf 15101206729)) (lf 2056403) (lf 1008908577555300357)) (node (node (lf 8781505959783715651726) (lf 9372026971011221946454) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101305037) (lf 1153049057485979662) (lf 15101305037) (lf 15101305037)) (lf 1153061709118619838) (lf 1116987273641361452))) (node (node (node (lf 9887797121270128132100) (lf 1008901980485795886) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 17248493729) (lf 140754333909014) (lf 17248493729) (lf 17248493729)) (node (lf 108807751488355205353373736) (lf 936853186835775520) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162439)) (node (node (lf 270359) (lf 1117024657037197364) (lf 270359) (lf 270359)) (node (lf 1679437) (lf 1044959919931719728) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 140753059168360) (lf 16175194343) (lf 16175194343)) (lf 94561490010117)) (node (node (lf 12416589993) (lf 8855464078357723643962) (lf 12416589993) (lf 12416589993)) (node (lf 1728707) (lf 1153018271025725452) (lf 1728707) (lf 1728707)) (lf 2023543) (lf 1035945568885194757)) (node (node (lf 11879686289) (lf 8486529217773582450784) (lf 11879686289) (lf 11879686289)) (node (lf 6510321745) (lf 8117288050842128351254) (lf 6510321745) (lf 6510321745)) (lf 3416479) (lf 8855274919476792344620)))) (node (node (node (node (lf 106663500660870) (lf 1116987273641672748) (lf 106663500660870) (lf 106663500660870)) (node (lf 11437512781245968695318) (lf 1022405085738827788) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1153045214430691488) (lf 8117450180428713984022) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3211543)) (node (node (lf 3288604689) (lf 117653515976756) (lf 3288604689) (lf 3288604689)) (node (lf 15369543875) (lf 87967574491168) (lf 15369543875) (lf 15369543875)) (node (lf 909411) (lf 104464610983972) (lf 909411) (lf 909411)) (lf 3457381)) (node (node (lf 12013854883) (lf 1117010363385823286) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 127558584090728) (lf 130306155323533) (lf 130306155323533)) (lf 132507057660081) (lf 1035923578652311557)) (node (node (lf 26941055082509) (lf 8855446073854818779212) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108004270019068054) (lf 6493947546356924235790) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 13872496543863466164312) (lf 1080987063388209159))) (node (node (node (lf 598033) (lf 963865983540690990) (lf 598033) (lf 598033)) (node (lf 1414163272303001642) (lf 1022407284896333838) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 128108474179749) (lf 1153011674895384602) (lf 128108474179749) (lf 128108474179749)) (lf 3260721)) (node (node (lf 5838921751) (lf 1035940071326974004) (lf 5838921751) (lf 5838921751)) (node (lf 1646665) (lf 1022408385884373028) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 8560118009296671146032) (lf 2056395) (lf 2056395)) (lf 3457393)) (node (node (lf 1368103) (lf 1144040757645852726) (lf 1368103) (lf 1368103)) (node (lf 130855843971214) (lf 140752723771472) (lf 130855843971214) (lf 130855843971214)) (lf 811091) (lf 139646432870407)) (node (node (lf 26941189316623) (lf 1117010363385856086) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711885001) (lf 1153012773601722382) (lf 16711885001) (lf 16711885001)) (lf 7852499005) (lf 783720899202629676))) (node (node (node (lf 10403029131) (lf 8855274920576303972398) (lf 10403029131) (lf 10403029131)) (node (lf 17114325179) (lf 1022408384944848918) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 855780696961450016) (lf 1908841) (lf 1908841)) (lf 3473723)) (node (node (lf 1269901) (lf 1026943867054456884) (lf 1269901) (lf 1269901)) (node (lf 14564270277) (lf 1022435873809694758) (lf 14564270277) (lf 14564270277)) (node (lf 16175177901) (lf 17181425724) (lf 16175177901) (lf 16175177901)) (lf 3391869)) (node (node (lf 3825541157) (lf 9371909862027747311674) (lf 3825541157) (lf 3825541157)) (node (lf 16174948497) (lf 8117243009348296425484) (lf 16174948497) (lf 16174948497)) (lf 1728691) (lf 1144016568389681157)) (node (node (lf 62125695688721) (lf 1080987063388209242) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510305367) (lf 693636810013884438) (lf 6510305367) (lf 6510305367)) (lf 141304358969569) (lf 963864884029079596))) (node (node (node (lf 11611021453) (lf 1116988373153300526) (lf 11611021453) (lf 11611021453)) (node (lf 140750240546976) (lf 1022413882771505178) (lf 140750240546976) (lf 140750240546976)) (node (lf 132506789388489) (lf 140750240350240) (lf 132506789388489) (lf 132506789388489)) (lf 3375437)) (node (node (lf 221199) (lf 963872580610506806) (lf 221199) (lf 221199)) (node (lf 42336231399437) (lf 1022435875017654328) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 1153042464174211142) (lf 17114718439) (lf 17114718439)) (lf 963864887317676076)) (node (node (lf 3154485291) (lf 9372026955618059157562) (lf 3154485291) (lf 3154485291)) (node (lf 14832836805) (lf 936825693676208140) (lf 14832836805) (lf 14832836805)) (lf 8121147447) (lf 123151745499143)) (node (node (lf 16174686353) (lf 8855473106447699329120) (lf 16174686353) (lf 16174686353)) (node (lf 6510223393) (lf 855775198732140566) (lf 6510223393) (lf 6510223393)) (lf 3211529) (lf 918828888023990316)))) (node (node (node (node (lf 1105927) (lf 9150593961442522431532) (lf 1105927) (lf 1105927)) (node (lf 31339772813337) (lf 1022418279878557708) (lf 31339772813337) (lf 31339772813337)) (node (lf 827491) (lf 1153035863883120662) (lf 827491) (lf 827491)) (lf 3195173)) (node (node (lf 10805715087) (lf 918836583665713204) (lf 10805715087) (lf 10805715087)) (node (lf 1026932878649893058) (lf 138001461280800) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13355938164704931299370) (lf 6789194543922755797030) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3424615)) (node (node (lf 55528894341157) (lf 131948912263222) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898132620) (lf 1022438074846249028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141303419117745) (lf 3624304645)) (node (node (lf 90673421184014633310388236) (lf 8855464088253328293964) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1777753) (lf 8117261024846317568014) (lf 1777753) (lf 1777753)) (lf 141303956185305) (lf 1035953265466703877))) (node (node (node (lf 1187975) (lf 1035923578652360750) (lf 1187975) (lf 1187975)) (node (lf 1414162721943142426) (lf 124804099702798) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003056068993060733092) (lf 104463939895322) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473717)) (node (node (lf 2214797335) (lf 117653784674356) (lf 2214797335) (lf 2214797335)) (node (lf 7047028807) (lf 1022424878559035428) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 936853187909517360) (lf 1941613) (lf 1941613)) (lf 3424627)) (node (node (lf 88859811120682653817520134) (lf 918836584605384762) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192781) (lf 140752723837016) (lf 62128917192781) (lf 62128917192781)) (lf 2007267) (lf 102263641554998)) (node (node (lf 11142328842320922066958) (lf 8855446079352376918102) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6241869851) (lf 140747018305550) (lf 6241869851) (lf 6241869851)) (lf 208914457788476) (lf 94561624293420))) (node (node (node (lf 11476787339) (lf 918829987535618094) (lf 11476787339) (lf 11476787339)) (node (lf 12819308721) (lf 124804636573718) (lf 12819308721) (lf 12819308721)) (node (lf 66528037642343) (lf 8560081971703559094304) (lf 66528037642343) (lf 66528037642343)) (lf 3277117)) (node (node (lf 1810593) (lf 1144037459110920244) (lf 1810593) (lf 1810593)) (node (lf 15638143177) (lf 140754334040102) (lf 15638143177) (lf 15638143177)) (node (lf 1080994217999302828) (lf 140751984590908) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3539325)) (node (node (lf 7046897705) (lf 1080966172667232314) (lf 7046897705) (lf 7046897705)) (node (lf 132506252353737) (lf 7231844329804901122060) (lf 132506252353737) (lf 132506252353737)) (lf 8121131109) (lf 1008918473160097797)) (node (node (lf 11216124826914795094032) (lf 1117018059967332442) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 794711) (lf 8117261029244364079126) (lf 794711) (lf 794711)) (lf 17249067233) (lf 1080958476085542956))) (node (node (node (lf 1171471) (lf 9150593962542034059310) (lf 1171471) (lf 1171471)) (node (lf 13356277955) (lf 1022424877887946778) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803273) (lf 1153030366995988512) (lf 136905372803273) (lf 136905372803273)) (lf 3342673)) (node (node (lf 6509830161) (lf 1080966172666970166) (lf 6509830161) (lf 6509830161)) (node (lf 51132727140365) (lf 15235268668) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718383) (lf 1153042465382170712) (lf 17114718383) (lf 17114718383)) (lf 1008900880973791237)) (node (node (lf 3959775243) (lf 8412679180088710447180) (lf 3959775243) (lf 3959775243)) (node (lf 1810629) (lf 1153042460281896972) (lf 1810629) (lf 1810629)) (lf 7986798679) (lf 126450683035653)) (node (node (lf 3959857203) (lf 9372026976508780085344) (lf 3959857203) (lf 3959857203)) (node (lf 53332287299617) (lf 1153018271696814102) (lf 53332287299617) (lf 53332287299617)) (lf 3326217) (lf 9371864818334892130348))))))
set_option maxRecDepth 524288 in
private def p23086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181a31bc6af0c6d19ae35786728ccb1b0c33546498cca1922316c6650c591a9e35c86aa8d2b1ae435b468f8d961b2231ec6cb0c7919b636586948cc7198c336467f8cc619fa334c68f0d4d198634786608c731a3c31c46278d1e189a312c68f0c49002e369800a8bff1b4c33445eb8da217aa29dc6c10a7517f635d853a893f1ab424f403d8bfe00f22fbc5fd007917d62fb803c8bdb17d401e400b8bda002a6b6c4e3084235b2219c41f086510d620f843483e7135c0f94e038b66380a6fac5b31be9384e1a68e129c1b13547064d8d89ba36320e7c181039d36262d98d889b3316cc6cc46d78b661b5a6b9c4231ae534ce0b98d32828300b40a04143805a050a0a2c02d028905260168148856b00bc15a45cf8b66173a2e6c5b30b9917462d985d08b9716cc2e545d38b66174a0a3c02d028d0a0e213828288ab109422a40bd805602f2042c029010902ee01580ba887b108c21e443f884610fa229c42508a511462128450889f1094227444d884a1132122c5b50489091e2da8246849316d41244441884611026f7c4d31bdd1aa601686a89a5b17646964e27833206545b545eb8bd6002a02fc08500be018425e4e2587423082711c371002d019e25a84b300ce35a2710c4e90891387e29f85470b4d3876014802d0399386e2b484750b4d3866265811f0339372e01783949a3710a425a8131035907ce0f98dca887715a468d843a9c2f16241cb85410b55376e2c4856b075a16aa2d8c01305da376a2d7c5af0a7a16c270ac41d0772012a709c4f31c230b9c19a4e0f8082003c0984c3198622fbc0798bae9c1b13cc1a685269b9713cc6e54e0b884213ac2c0813d0891382631881b89c0f04f46544e058ac613242dd4e038b0a37d231fc63f0c571ae43154d0f89e60d4c19b465182f6343a326c4f306a6149a29ac5bb0c9a14d22f9c5f30ca1380610285589bff05ec11b4dfd83e206ca34bc20b0d2e1ae431f462f8dc618ba6fdc11f157937e60a68ada9bc3378401e4df7807a37840384df589e217326f9c4f30a4537c627a81eb0a4537be211856908ea10ea6f6c6b90d2d37ae27484468bf31b0c2fc803c8cfb19f401e4de98d2a1b2c36d46158da2185235ec6d90d7a14ea6f3c24d049e1bca69dc3c91335180e3018d3b03c1379612687ea9bc71f4412687f29bc337542fb4ddf8c3604026eec3c9078e1d8a6edc2b5067137661b0804a8c8b1b2c3224dd78ace1afe36586bf0a751a0e36186828c1b1b443064dd58da6180a054c0a90095374e014802f0665374616d85a69b9f0d5c0254dcd8156012a6e5c3570a4d37261d385fb807a17ec342467d8cfa17e21a3c2c7018e0ffc1d383470d0619f6361867c8c431b0c3104dc78f46012a6e2c0a30095370e0fb81f5009537060bc824f0475073e0f284f5039d36fe0c38183002d0a06140827f070536f62d9858b09ee17326d9c5831b65090e12185cc9b7705bc6dcc0ad0095196e332865a9aff078c0e546e18c8e1a8635c86a087370e6c6bf88f28a6b1b8432885c50a6a08da6dbc5030bd10e6e1cd88d29b6b349436a439b87b60e6a6d9c0b7043136c61c18daf8526005a6d6c501097936ae1a683329b530b9c18c4da785b2012a6d2c5fb0079368e30d864b8d86192a6d0c16d0915193e347864e9b230ea46c84d9f8752105a6cec4d50a41090e2a582429b3713d429346ab8d56127a6ccc4f10b951b5e2c685ca8bdf17bc36b45f38be61b542dd4d978b6a062c12a82469b2b0a7418c4d93869610526c8c36d072d363e2da818b04b613fc121854b0ba5362e26e8d8a9b1b06146c5c07b035d1a1e37186869b1313c42e84d878436074c139436f86de005a5fbc0b7027a2fda6c2c58d0b6a13f412b85d28737177c46e4395873615241ca4d8389da36062be85c49aff0f9c4694d7d8b7235546bdc57909d21712225c421089535e621284f90566163c22a4d77875210526bac2e71ab935ce0b3816108791aa6212842902851a2e2f986a9093d17c62f8868a9ae3133c2dd46898db21a226b7c2ed05d6005a6b6c459089135ae34f86e69ad3109c21480169acf1b7433cc6b90cf135962848d638dae1b643594d61890a1ac26afc4c71aa2142431786e30d61357626e8d3e9ab713942e24d5980fe0cca6abc42309b634fa6aac64d0dc118c6318869f8d961a7a6a9c17b037135460bb81d50371353e19d850a9a9b01ec0d84d4b840208da6a4c17b040208fa6a3c6870c9b1b8c36a46338d7218ca115c22b007a19342fdc6af0bf535160b0810f0261350e016816303820502018c035006201440354d41859a0b3c18c4d3f8b6a061425e4d3d89f20b9c25e4007805a05940254001800e00040ab81209a771b4c31a4d39805e0b4c0254d3784c6097c6304d35884a16cc2c585589a670b742d085190915187e369861e9a630584016810f028934be0e0802d02c6051a337c6d10cdd34b62d9858509fe09642e64d2b845e012a694c2dd0095349e1da84169a4b1b8c3284d23840215f411f8d219a221712684c5b51a11343620f85670996343268fc423087534761f08a0a9a370b5c2d34d19819a08fa68bc495046d3456211829d0881344e2b284cf04a216ea688c6e50ca71b643294d0f83fe08da686c11f0869342e2da82429a1306141234d078aba13342dd4d05819a08ea242c6e30dc1120e24180490909) (q (ReplayFast.packedGroup 6 0x5ac098405780ae35a27bac4e50ae217127b9c02301762e4a2fdc5fb074519ae33586849ee308245df4f6f89b6347a7b6c16502893dae087812c9d1f080c7474f6988aa398c2264f67888205b468f4f6589ba06c279ac55f1e693d8e13b851f04e53d862ee82571b113d7e294826b0b5d1206695804b090216ba7aec1f10a4514ae6e185298a5612842944f5b89aa0d6c2904d479a8e0f0a2e6c5d90b993d662ba83c707423d5e2dc8e4d0b2d3d56223859705420e7c1c94f53856637da7a8c6730da93d3e36e86950a0d3d36159858f0725377e2fc8dde9e97136c0d74f4988c6165a7a3c6e70d1e165a68ac56d1a2918d604981dd00d6375431a4f458b8a126411b4f438b321a3c35a46d789e21b5a7a0c16d026917f60fe85fc9e7f05e411b4f3d88ae357a79dc10f02813c8e272857108c63c8c2e24f39869636a2796cf2d0dd13cde34986b29df73bec3734f339e66166279ac46308613cce34986c69dc337b47704f31890a1712797c45908613cb634a85089e5715242d64f298aca09342dd4f2786f6347a792c4451a053c8e6b085069a3b34744fb46a38d46192410c4f218902012a78fc36301460ce269ecd3d05693b3e17385011d9d0c8e2438eb709190c6e19184a706353c76101818d04913c6e0948f1989b610f278bc4a909760c7a19bc09f1b4d0cc619883369e2b13dc2e94f138cc6182a680c0ad06c51b6636c8d009c2313f47084f11894212bc18f4ecf89ba3b3a6b2c5a509150c5e2618d64861f0c3c18b84bc9e1f0b9c18f4f0d82e608c277fc09d1dfd3c2e0c8812c9e1310dc2464f078b4a08c2312c6250c1104fe109810d027d3c1602780829e071714688cd11046d3c060b481309acb35942dc4eed9ade3bb277fc05500f93bf617383d31ce53bee34785989df3123c2e24ef7858e2cd21a2c14d068919a65928ad7088a2cf2237c5f70cd211ba35cc5791af635ac35c46d3859a1b4a77ac68f0dcd3bce08681209de306940974eef99ae09846624eed89f212f2775c0f317553ba631e820c9dcf13342df4ee583fa085a771c0b7042d34160bd8d049dc3046c2194edf89f2163c159844c9dbb047c2b384329db707f435f4ed9849a194276bc5730d7d3b560bd8d189da712542e04ed1830206ba767c18109793b3608f820a9d97132426788249d9316141da85a69d8f13fc12d85d2994f04f46534ec586760cca2e8c4fd0ba136ce09e8db29d8735bc25e4ec186da16241d68dd89d7f0f442f44e7b89f239ea27dc56909f53abe2b284cf1d5d3af622b8e0a9d77015400b4e8589fe3a1275cc4cf0b713ade2c384549d6b09540f182789d670a141854e9384023a4a758cd6b1c151b862c0813d1c161b8410a4eaf84a21702756c18f048d3aae22b844e9d5315942de4ea782f2093c6a54ea580f61374751c18103c606ba750c1d31b1914de29b86a69d3f08046d94e9d85ca13ac3534e9b827a32aa74cc24d11a13a5e12688409d2b15747184e9383fa22a2748c4bb035d38b610082389bd705940a34927924e38b42ef8dea9d1f06346854e8d89fa174a493c92707b6247a745c58d0ba53a2627e83349d0f099c2e94e8584b2174a741c39f0436166a33ec1851a150d1633e83449d031b942f785b89cff13242b185b89bd737ac49c4e7d8b1e0acc1b683a9072513ee2c384fa9cf70acc1974e798b1613dc2e54e7784aa390273ac16f046139ce26e807b063d36be19081831b5d13ee23984fa9ae704a400b44fb889a114c25084fb1ae639cc0a04d559aaa16ea739c10f087939c60ff824d1cd939be16f83ba9cdb16ec735cdb5047139a627b858b05a20b7c2264e67820a1072732c36d0705398e0b381409c5b38b448f4e618cca0a3a716c3e507ce38b272fc2890cc600f272ec2d105a6169a72dc55f0861396602f83329caf165c72ac6730d89394e1ea831898ff321463f838d17e510ee23d843a8a7717c429d4e5180ba0212727c56b076e16aa726c5ef0d8d392e72485a68837392c1aa841a9c9704246954e4982e6121a723c185049139166458c850b2a319a721c5f70c72077a720c18b1a15185605c86150bd938fe2b68d1e9c7b0f3c14e836d075215b41c14d9586960b9c26c83cf1b2938ee26c8d949c730d2c173832e9c6f16142e54e3583d2079c0254e3384b213fc2e84e31879638be26685b89abf13646af4e2d92722454715c58d0da138a60b481349c4305c42434dfd83de07b40254df781760e726f5c3e7123d376605d83969abf15b414e8d1e9aa317dc31c81e09a9b13341e58d7c9a6f02ec1ca4d1b82f608fa656c17109151b8e2c286d0866312bc19846d9995a111467a46d384fe0ad2368c4fd0b951b2e00c8df680bf00a402f46c98846346a2d8c00d0b611b0e1af8dd88d8307546af443b884610ea1a3c099068d090e2d982428d77108471046b9884237aa35bc4d71bf91abe0b780a88d5b139c6a846ab89ba353234dc2611a6d10c620f8430888f108422341238036048a092c01b0249048600d8120851700741454289803a0a22146c01d051901be00c806e80d70064035406d803201b2038c01900e102e601180b881070084041413f804a04fa147c01d051d049e00d8126854b009c15242a7804e0a9a151c0270545112621084488d271b6434945fd8dc617f2339c6e30d35190637186408c471abc31146078d5e) (ReplayFast.packedGroup 6 0xbec5b850619e6a417e79b8506a0bb15fc35f4eab8c661a540dc8509026e3aaa82dc4f70b16113a82cc07301c92ec65d880f917e1415e25384bb0361415609b844e85e70bcc2854ccf86963c3a5bacccf05fa2dd276dc5771db52fbe052807c975b2fb407c8bac975f2ea407c8be8974f2ebc07c8bee887303bc21c4b87970e2f9c07c8ba6970f03bc0788b86985730ac07a8be6969f2d2407c8b4ea0a707f41064bfd81de2ff272ac13d1ca9414622f8508a09f190c10b504d8982118c79a8f370a11412e25084af0631412627385089fd7161c227403d9fd600f2823c457023610f2158c02f0562005a339c6730d61411628081ca9cb312c425a84bb1cb1410e22f8a049cab15cc271845f089239542cc504188823d9c0964ee188c6157c2608f2d1eea074c3748ee1035540fe0f8903d89ae149a323c17b040204f410a81b90c66191a81dc4990b8940e62648563086540de26e8320a06b13042318ded0d2a3cd417d8506a06716ec6da8d4aa063118c77dcefb1ee9382609e8e0920453cb627284c11eea118c7964e0b88b6382a817c4f50302079426b81cb1a8a06aa80dc6d50932406a816c18109ae12f277ec34b1df93d962b3846320413c0626e8f651e0206ba7a1cf430a111a4e26084590d26408a77ad0211dea3dd2815c25102ee07546898e19205318b436f4d559aaa1712813c4c30aca15c47ba84630dd21b9c3728ded0d1e17bc2198599041216ea812cf291b6a3b62811c4591c153cfe0ff824b1e7d408611085770b3112062f1848081630dac0584f2188fe3c82776c4251dd93a062618e80a03f130c80f4fcd85723f32312c14d0c4934862be8d20a0230b2c8084fd781223f5a360c4e70d8136062728d80834f05c40d343a785960e9a6e6c02b1b993ff60b78ffc854b0b14152433782e60cda6b2c1731ac93b262eb8ec89fd305b47f4501382da404a656c2dd19590c4e16a83129e1305b47844f0782e63c1a763c58d1d8d3bce0a68ef28d93128c3644f3589823cd27d3c4a31f4d3c160448f049de305a47784ecb89863b2a35dc5790d753ebe04e8fae9e77058479d4f7380423dca78ac58b1e2934866908d4a80cb01940684e819d02360280fcd551b01407632d86df0b7936662c28d98a037349411b4f03891e1254781501982de012a80bc56d087d3fa616c8fe89e271404042466b8cd60e8a229c58f08a5144e01180c30bf1048e0a9842d021a048a145c5690879069e28981a703f100ee01d803500e23c4c1455015894e0cd2809c437026140460af900f819217e21d3c0c90b2a0e9a002c01d0cca17e40028288a01b0284728500b896212ec19c5009894212c40d546378c6e1872694c1711a51018e03280630979401e1a68482a00b02b40b8851d03f1400e0558362995b1474656443981e22e22189c31308720a7a800c4f305ce135425e463b8c760832181c4cd05ca0f241814df58b1a37d26ccc5d51b313ffe0678d689ffb05ac0d441d1808e0eea0e4c1d1096207227fdc4e703753fe674682690da13fde36e8ded08693cbe2608f2e9feb13540b8851d1b4e0c627f9c4c31e51348e0bd8d22874b369434283a49fe3013c7f84d1589b234527f8c08900d93fbe00e82c11b493fb6168804a9f1b3e3468e4feb8cfe0d0a0d9c0511fc506a60d484a903653fa621b84889f833f041464fe78ada04c27f2c12d1ede04c27f1c09505fa01b27f0c05100d93f7e2c68e8c9fbb05cc0254fdb88ea134c2914e038baa380a7ebcdd50bfe3f5a7ecc2db081a0eea7ebc301051200240364fd5822608127e9c2bb06853f46180806c9f9f16242c382b49f9b009c13e8e5e9f9705cc2444fc9932a0f244e94fc789f2113a02cc05900b612f27b5c1611ed50a9613e844505493f161b6839c865b0c9c19684bc9f870b6c205836285470ae413e82a305123f062ff86709f5f14047d74fbf8aba16ea312c06f0c4a3bca784c2d91e11193e2fb864f045104960a6810d024914ee0b9816b087902c605780b10a760f0a694c0ad1a511a7600e82c31b491a4e21986930d393ef651383ff14512c4e58983ff161d3eee1fa8b3c9f7301746b44fb7950a0ffc5414fa7896a3e9a7dac08b14893e9e0d88fab035d3e8e2828aa4934f11644d348e58846109447088e508be238a590cfa316420b0459a4df99f4e37e45644fb38a36120a7d8c09d1f5f01540424fad812201440354fab884610a478048ef91de23aa7d4cb0507fe2c1a7d3c15902a62ada7d2c01d00362afa7d1c2c9058a2c727d0c4ab09660cba7cfcb3507fe2cf27cecf9d15de053c56d4f9d82ba054c566478d804a1e3456d4f9b9f362aa41f98aa49f370fdc1fa8b2c9f3314747244f97836e292a7cacb310a0a2bb2791c4c11e4523be22c88ee9f27238c22d88e89f23108c2148f769f1f2be42ca8b3a93ef3e344f7846313ed3e3622d845f13e118ee692863a9f1710b45504f89804e008c5314f878a8e154c1cb4afd968e2cfc2ca8afc9f0b3e141ff83fd16753e1659883fb16593e0e24e83c29f03108c2148f7f82da04c2364c045014e02b43644f7d967e2cdc1ff8ab286230c447bdc2d5053d198e1098a50851f00f4331828e8f2f108c21280430082121a3c9c423084a1e543c784590f311e3621184250f1a1e4c22c87969ef335140e54dd18a8e14fc16e8dd09cbb151c29f8e5c9eef))) (q (ReplayFast.packedGroup 6 0x42ca471c4d916e522de26a90868997132c76e433780520cda420c2df1ac920f62b58ec88fef044c7bb47c383c6437a3d8c04509191a5e2658edd023e1a5a395c45b140d1c962678f30822b04540a44723855e3da2386c45f08b6238a379c4e30a0d18c609e86311c151bbe73f8f511c151b5e12c8fde8d7f176c36b469d8bbe38aa346c2011bfd1a062c790da89370b2c2fd44919bd216e221ec27f053d0f362b68f6e87830cfc262850a87471394283436b88ae10f408d863d041d0da626e829d060f0b9c19042a98026034211fc3c707961fda10cc3d90f8905fe0348eb282fb13cc761400b87c212447ba86e50bde3fcc0be800b21c505f600588cb019a08042bb855d0782002c691883b1d4a22ca005c2a9019a0aa410084911eea1b9c3728653047e126c2bb855d0d7e0d9c1b4836b078212542f78f29074605f40bf8d2300161c347528722801708042bb8f750dce191410c86f300161a04183845708be0f3477e88b4879b357c45b8edf115d0e8e10084911eea1b94329823f02f2125415485ef0aee157479483c10f861bbc1008f750dce126c2bb86bf06ce0da41b5817902fa05fc24a864504321bcc0058681060e115c6af87c8860f3dd4373868f0dd21a5427285770a0e165c77d82c7044a0e8a10cc02500460862154c10709223dd437285ef07a215742618e811e521a341e682a90196039403d88b109b6041c1e880cb01ca01cc034856d1eea1ba434a84e50e560c1c178850708ae347c21e82971ae50c1e2b68f750dce1a3c37486950cf213942bb8307067615b483d841508ae3c9a183c50720ee0c1a154c3cd09221a342618f750dca17bc794855d0ca61b9c2bb82011a4608fc0ba849b0d7e0d9426d872b1072078c0d581af025204ac03b8073009635bc00b829b05520a0a1e6c491020e1a342618f750dca17bc794855d1d020f4437484e50d3a032c072807b07991a76248868d09863dd437285ef1e52194c1008d23047e05d434e8ea509ba3b8441e469d8aba3a047ba86e909ca0f3646683cd206a1c92346c4c31eea1b942f78f2921ce1f121e6c55d1d023dd4373868f0dd237b427285771e5a40c47918f351e9240d404d822504461a7434683cc8de73dd4373868f0dd237b42bb8201083e157c79690311e463cd47a486bf0136089411182c306ce17ea248d0dd049a124446d849121ba09342ae85770402041c1e886f30f620f0445c8ea500f6210486580e48f633a6486e46f38922437412690e70f99124686e824d0aba15dc10090cd0782124437987b1210a22ca3d8c6f3219a124410085770aba0f043d883d5207621823d8c0cd1a46420443046f3a19a43ac248c2010aee15741e090dd049a439c2f38107092207c485690d50b8608cc12e44918bce170c119849107a2041c2f385770f621bcc3e1909106b61b9c20e868f073e0ecc2cd8dc3219d433686e824d219a232a875d0dd049a438e87387c6a19b179c2e185910466124408385e70b8608cc12e90cd04f207d4118503b819a348a29dc53b046112460f590e288e307c423843c1879238bc24883c10daa1214692903aa1d3179c86850e7849e4372872c4af064140862b090209e93157c7a450e3820e0d4c1e8841d219a3c1c2944d9f87a2367a870c3a90825437e0c081aaa1bb15dc2ae90c69e9b0ea47a650db85660e72863c2011e0616ec86390c8a1b3011411850d7820e09e281dd03b047d43560c084d709ea366c6f881ab1c3a05b436150d384f6350c13b50d183e2135c32650cf843609ea866c27b04ee07ac12e50cb8196348e2768d22a0f7165c283839f20f50ba603a82e9063d3d2e0c28f4a9dcb088477250c99e063552863c6d5093234946a550c588be04f436044ef82f613ba0cfc17703aa067a861c24d107513be27782369e63093c75384ef9b6a1702238c4ef08e13be61338e2a892f177471544919df2124424b8f310b7141862319060a03f139480f505589ee162c82a50c1898616e285fc1f11b1942f61568282a1773ba436d4c95823e3252769c6530bde3b4c11b50b984a23552238c4d308e13a062728e809f073e0c11f4f538b1e3d4a318c631037d42de0b38146a16b04f48354ef98d7a1afc37286db1df142ce2128483168d366e0f58d9aa1633494348447188e2148a857c82104a2237a856c1f104f142ae26d8d44a15312c40d750a789a6347a77ccef90b71429626b81ae93df118c4f7501d849a4072851c0a31ca142862c68558a13f05e4819509d8566163c27c8f68a13713b46aa50998a96174a84bc4711dbd42561f489aea12713cc1a68524a12313b42e2508f890a3dd2846c4e509863552798cf310da90d761ae8006a03b4074328502d89ea40b2845c2d30729422626a834d1e1d421e1a682e7063942160f290838302362a840c34d05ce39ca720d0570641096e12d8e408bfb15dc2fe507f8b1a0e4a83ec4571dbd3b5e2108ed69adb074c0d7457f8afe35b283dc33b08293cae2a08f2aa0f30b242fc4ee38b063b8a83bc457050a347a83ac82908b220ba0dec025004206f2839c5430a9616b2838c02d005e1152828c4e320a141be1728308a0db04f4356506b89c6117c2b98448a0d30cec739506788be15cc2cc505d88424172832c0151c01418e26584309e2f01ec78b8d8a96e7005414a904084770f0c24e823a8a0314041974b7196e6) (q (ReplayFast.packedGroup 6 0x9842d085a5084a10a40b98145084644d47be8add15960b7409e8e490d92222289ac42312663c342d084b50946097c7c0889d03562b2c08f87e29c33108c2128a0511da386441751339e1a3e042d085a5096a15542518f7d04d6342c0d591319bc62c32364c8430e3a047c24086c90f7944be1e8841ca25b18b40d150b1899642c479f512b8e7218fc3ac512785be449a894c1731b89449e0b889f89fdb108c2148feca24b2b0c50c82fd157d448e51182ff1639448654981951531378e6f1911f84a2093c456511b884610940b9911aa23b288458082fd1609446e16c84889fff1c747ff5119942e2a4c0cb8a8ca22f06c488ac70b1ffd444e0d7812e9467293c51980ed14e1444636d8d12a21f2a3454a82091531443616f89f8a1f3128c25a81ab21f22bba885c047008a27e2884c25101ba441e55e8ae3032e2882882caed22072b1c0cb8a2aa2032b8455d8197143d43fe0ab815b157143f6212842903ea07ac0a150fb8846344c12886d5157a349408f8f3f12e543e657d8ac9161608240ca87d0a1ef151c29f85ad0a3216aa87ac51d04f507860ad809703c10c5618a829ea1cf109421383910569436e26683cb0b7d41f61288dfaa0ef3ffc1244f8b9f162a3283ac0dd01a6019a7d4cfa9153141765648209161512462118425092134ee82e83c71a7541764ed83cb132514d625984a30a690c8e16f83228923239c22c88ec8863124421843a5960a2c1c1f5841d15320f1404c80c70b820e9436d838720b941c60ff824d04152bc65658af1032e28ba837c1670d51418621184252087011c0228486a02b109480a501b8846109483a5015a02a118c22c8a0ca02b108c212904314113fb60b4812e9f2b3e545a04fa395623e8c5494f97823e20c270cc11f159518fe0ff856702f2047c70c863f04153d16563842d163d3b6622d8b729caf16ac16f8e20889315cc2af845b1cae1122756c2df090d3aa67cb8ada9bef07f410a4dc585ba27e2687c2db1b891d5625090148ea70eb42d34751899a157422f8f4f1c5d1d363f483e707ca1fcc34e87e68e8b37dc3a8802f00521d143a3c34b06611d163a287591bee1d443a683e307521d1a3a2c4f712a2343c3a987451bee1d440178029073e0cc4205874d0dc60f243aa8e6b8aba41da687c029005e37dc68787509bef37dc3a64dff89fa0b9c19c4df787ae0f643a387590b1a0db46b54dab89e600bc01482e71b5535fe22c895089ef13dc2c590709af70b4416d832e9ad700ac017839c9a2326ec4e089bf099213948304a0f805e3fb2500c09f21b209ca4f4c3db07c227b24e6c9e907b627324fec54b0aae37da4e6c9cd07ce27a24e6c47113d2283c2ef8e2b07ca2732351c25710fd112e351844a93b3093c0bc899989da14b24b5c4cf217124a61e48e2e91bb02147288eac90ff177c2e846bb9af635ac35d481f859e0ad2108c63d042111c623889d88f37133c86d453580ea0c82238c53511ba1e6c1e489991d4a11c443f479b8f3625ac46e824d03fe0334735879b12d623741268ea88be71b542df45358f3625ac066879b12d624a4100881f099e093c0bc823d0cb61b7c29a430d8be608f2182c30d09260c124fcc425084612224f9c4cd079241ba238c79b12d609342b28ed90cae1a844949025097e130c26689fd133207c479684b113e628042ee84710a463af44fc49f38f36432c4b544718992133c4f98471103d171687386d48a6b1e6c4b58f2911b914b629a852d0a623442296c5c50a5a14d266ac4c30b75325e2be8f4498d30f242e048e3830235fa3cdc79b1bfe207c4718d971e3a21fc494901b1402095c64b88dd18d2094466a4f6982da04ba634cf1d048a091c2a1854b095212c40c790411ed209fc00b48e391c627625decbbd18d203b46044e07981603b45df4cd593f2052470348e399aa26641f38a0104ae1e6c0678e8f11c6005a14ac2950641238e6ff907d11c6325a83ec56d192d33561f38a0104ae0f246ff881f01b2335412888dc992f27cc7478dff103e23740998251023e325a121c4f104ae1774121501b87ce27626bfc4ff1afd37fe4ec8dff07ce28026ffc2570cfa152c74646c1826e41f436044559e06432480d85ba889f1154859844e9b6b36d46ff50f39776301c0768c66a1e301ec720c4dd1c81433635390cca1df36d470250ed8ae63d527aec4d71eb943ae76f89b8a1cf12146c14da3818a04046d18228a1c73b7c4a850c7849e431a86fc1d70682142a86ec17703aa3fea86dc179049e40ca867c4590de5433636e8e7ea19715f486350b385a605b424650878bce40fa842c5df0da11fee26a84d70ff541de2b984c308be3d5a7a8c4c320d63d442dc503b813e021235cc2a108be1ae2311c6230cbd3dde2b585aa887715a4278858508753d2627e832e9e630cbc4aec2d1056925464a8895c9e5b07c46c5496783e242924a8c95107b6259a6ddc0df070510ee26984751fb610ec2908dbb0b513c8e03180d092eb017406843498692012a4a8c9510bbe3c8c4ba49519e4625444ba4f2785ba3f724a8ce2b12a20f944ae4f2387ce2572770c5dd0da1394e26982e7053a0d347294edd80960b4416d83309d930b747244ec386da0eb41cb4eb385ce0d3418c4e0b8db616ea6cec34d09e636726d6c18b1b5935ce24e83089acb40e46f48e7e9a470b943534b738846) (ReplayFast.packedGroup 6 0x148a349c693094637c46cd81671b891a4e2a3853f0bc6397410e85a88cc7116c22c89cc88bb117407380e91461071e2848d6319a904ee21281c7126e108c4998663027617942f1892b1272116434b8693023635941e389228d2f071c331813b0bca24ac3a1859f0d2e099c1388d290d932c4c54e413b8846071c3318425127604ec7d986979f02108c49984b509461b2209dc425038e24dc2b984231266116c2b186630e8604ec58b8afb04ce09a43498b0b15de2ac408d815b012e40e46b28ded0d9a165c1d283fb120609346d14663838e1a5c33185470a7e04ec2d485ab05be1d0c2118933096a128c212827b0e161bbc243470b8956128c29380ab1e41198e34b8423038e24cc25584b50946198c29185271b8a1bbe0b686c983561f8c83e889c8d2f071c3a1813b0a8e14fc34b85a91ba6191a34bcb0d0cc607c43f182511139198e2128937084624cc76c893a8c8f151c21184250a7e395c2d44635884a10a40b181448923198c54a422f845e2b3222eca5101e628d2224c0510c6908be1098a58843b109421481670289071e11784490c8e2bfc364821d02762bcc21184250852008c10980c115a205140a481c71a5e052c0b38a3f15c62c2c046873511ce124422e8e42843b04ec5798697084a10a410e86ef15a205240e38d2f1a6228fc5718abd0176297c0798a7b00ae28840cb804f0c691bbe09d8af304261b2605d8a5e8d2f00ac016871c8c8f108c3238e0f0e72094412686c90eb1191e11784ab096a128c2128429084e1bbc7d3869703c6191c0d54697896a1554421824d0d2e216a377c4b50aaa378c73b86979ffe0922349c13b162e099c87c46638cc62a3a224c425045e223c2248693084a20bc2118a05085204cc6fd88ec8d2710943d484ab096a128c214842703c606ac0d786479a623aec0e64449884a155473b870b12a108be2128429036a05242248add045e10940da8e19074908be224822f084a10a40da81490c8e2b72224c22f084a10a40da814908461cac275813d15a6099c1348a8f111225cc34b856302361a4c4bb85e30bce25e44b686ef07f61122444cad1159a12d42aa82491112035c50d8199222922262aa84b50492128c06b81ae8e5708bc21287a9074a254238eca5f04262b4234bc4b509462b440d58de2845f06d42118425045e08cc212842902920974569422f827a2814264902511d904ee72e822f04c62b4c117826315fe08bc1318425095609b425a8e5d039615546858697027604f4323870b849a23b209dc13b045e108c2128933126e116c22c893b0bc624e234bc13b095608bc13684b51cba098c0e58423084a3e9444788890bc6116c83b464792a204f442d413b845e098c09d8b168c7f02ec535422f82762d1c72e813b095612d421184a3084a35fc117863f0a46282c49c813d1f222adc0d586968c7f08bc6bf821b096a155421281d304be342c31f8a0b127225dc2c084eb0c8d18fe0b78f990aaa12d412f8d0b03a6128c09d821b0956108c29081f103ee0b6c6e18dc70e16447c895422f9afe08bc2aa84b504be342c0b781d30436108c118871d140e22444bb88f103c6093431f88308e3b128c7cc813b095614846f881f705b61c74695422f9afe128c09d84ab096a108c21485230e5622441178ff7026223c44bb81ab049a1a5c55e4d7f894612d421184290a0640541178131092235fc7d28ff7222e06ac87d901aa22f078c8984d7fa02a12442148423045e04c425a8555084a445c12f8d0b161a09346bf8972a22f12d425181ab2036445c1288ae2a22f075480d4fa588461094447889108b222227ccc13b0a8e14fc2d38fa51f3141de506893b027a224a7fbc5551ced3e9609d84a30956148c0fa853f0a8e169c1184f998e562d1a764cec915451cae80a8423084a27343958a0a9def3bdc16582c916593bde77b8b3c9f2f0afc15e8b3c8623108c21383109d932a3c2228ab096572cac5a34e938992158c7fb8e7e9cbb10942148f6c96572b742228b2a9c331d0c3d4813d0e39369e2168ac496072d1c591842d15951eae7c58ab08d9312d42aa84a30492035c88b413b82763c347c086c90f2e168425a84a303560e948984697940e3e5c47843a5896a155483b413b8d921e5c83081731b4e3c347c08fa50b42108c2128e491cba0b7415b86970b4a16442148145096a155412f826b1a1604ec5698555096a342c2118425004a1eac4998937113a240c260856303fe093455e8b03029a0e923d5c7ab0aaa12d4685842511da25441268afe8f5704f42aa84b51a162bfc6f181e310b60934421413b8846109450587ab140e24e44788e9312ee159c12684c915a22c0c09d83a48d933c343648e191632374e0fb8f20963312ac2598dd28d933c3434b85a10946193234bc69708462c644fa86c908ae12d4251825f04aa3e0446f896d035642c4410469789561b2425a8425085205cc0a281cb163224ac21189f508ae086c2aa81e311be342c41081fd0ace378c34b4e198846109470c4b1996321b2270cc2dd1f312c6678685a10b4a10942148173028a12ac25a84231632097c1308e1d039a3df405182dd1e42392258cc425085205cc0a284ab096a108c0e5913303d63b22364cf0d0b422c6478685a108ae086c25a84230946097c7c081ab1c321b244fa892b11be20840fe856704a21a5a364cf0d1f02)))) (q (q (ReplayFast.packedGroup 6 0x118c4744083845e0e9c19b80830c16037c0a180d301ba104483a84310c0108be1d383370c1608bc0a190750a321e5a117c60b074e172c1d383370c160b641df84230a26115c2a38553096a128c2128311062a104428c832b090e120c0b3816d0b3e0e4c0d680bd11120e241c59101084618444d889bb12260f1c881822e8c2312d42aa856320c619b436d8e051a26093c12488a08717200c4008805078e0e2a1d3c3370106182c1d38a348a27168488d43bf8846109438e43a78846109c1d382d9053e00a425984a308520dfc1df8ebb063d0efe2138423074e0dec55482d9053e0bbc21283150a320cac6998ad3142e121c5518a951526144c0a58027057a032434143a780520e9c16a80a3077e40641bd8aa9084a0cac1df81c31d921a4c5468ab10a8e108c29f8a950b5a16543088a03023e23aa1dfc315096a128c34981ad22322ac4212832b05aa0c4455680a306f622243088a71152a001c76483bf10250e9e3498029095612d4251842508520dec55483a71f4614944778d6900aa44640d6882b1eda108c25184271d920b341bf82e9053d0e9e55280290852109c1d380951d76285a1d3c69303862a3c012837b15522ac455282c9151a056400d8a1b1b4a1a141368a9506fe0e9c1fc8aac94370dec55480c904da2a52477ca951562151c29f839f0b2a16b4477469386fe3e4454a8ab10d26151c21184290a7e0dec4448aa90b5a16544778ef101c923be25584a31f4614944e646939f220c5450b869303223fb4549819915311a4e54a837b0c211a0e04986ca8c23108c21382d5053e0bbc18a8a1706222ab4554888914e2014403786050d060fb41d3433781060cdc5594513884610a40c88f6922310cde305837b0c16144c2e58611066e2932308c42708460b6414f853f0a8e10942d590068b970b6415f45138a26041c2e5460f884a23bc47245cb81be128c25585211c3e2cfc59b8b4716860fe455f42bf8966108c2518427053e0f5415f45138c16108c251842705aa0c4418a829f199e182c2a385530a2629341958393084a182c36983111c3e02f45a183890b9626dc1e384708b97151c25585cb0676108c68883ed167d144e16a84ab0946148c2898a4c8c031094014802d1486292c5248a39088a2a72289c0291b850afe06e831e8107020c15f80f915410afe30582bf0a2601fc3008a63005641d2300c0f301a62a02289c31500fe034c218c02f00cd0afe305807f0285020e3058a7f0106144a0a1c0dd01be10c2041c083028612cc15084ab1ab1050e0a182bf0c0209ac1308ae48c032b8428ec26515e90afe1bd8f970c1e108c21382d5053e0bbc7f886010c1a3c140da8dd50c0a022400c802108520afc6e686a9026237e42fa8b1b0182299a15fc07f008241d20a1c60f0846109c16a829f05de3fc4300860d1e0a06d43028dd501120064010807f084a10a40db82bf1d52050c0b2814b15f62c6c1bd8b3c857f0afc0ae85f5062a034c28e831506f6019c0168ad70186295a307c0d3062a285430780f31425183e03f851d8056019a0efc271145d020e15082d901060224046860f062a2b4c50e40838846109c16c829f05de0a840ef86050c223fc4307831515a62874309808300a61472309c1b5036e41bc50d460f80fe2c4a0efc2a100fe077c027805316260c5428ec0d31429077e03f82a115aa1474211842705b20a7c17780210106184c30786391baa01b45898315143a287c28c850303be1a4c0a78a1a943f108c16c8425090e39240a5816d143e286400d8b1b06f628a2589c4ab09660cca56ac2d9095612cc56983328a3b06d4837851d15aa06dc587cae904ca2c3a28ec1b520de0b6418a8ad30a3a006450d81b714392b4e21184251625147628e81b520de00845668ad304c22b3c0ad8b1b06f62b5a28ec021036e2c5c28e8ae5163a09845704b1d82a22c6c1bd8aea96370af48074b1788460b642a384250a7e120c7248e2115ca0dec13485aa8a27108c2128427154a0b5418a829f142e0bbc00c804f011201b430286010c1a020c0da851320de2a3c0db8a931627147471045139562144c1bd8aa88a270afc0109011152a3e4454681590a262a8605d8a5094ff0a8403f84ab09663b12530cb3b071a29a2511c24f0b8110c625984230946109c18f829f008641d218ac423084e0b5418a438b8ac61324218438994460e241c58a6294472c941c78a66926f00ac02b48918b3e120a305cb17126e2c8c305867f896612ac19a460b8c1629840148fb914fe039c5898aa08c17340458e8029162e224458f893707d635a402680551446448c04a806d0c1619fc7e98b1b1a630b448734d01962e24dc591c40b16452c5e4488a409627041c49b4b018a8e154c015802f07312bce11f87f8957f27dc2384a9d8f020f1c3ca4a418aa614fc1c14a0b8a3e3402502c2db077527de211842513ed24e628c8482926f12cc251889112720c845118b1f126e29fc1df8423085228140998abf14162c040cd823e9417274c465811f101d28167d3893991222c7c49b8a7f077e12d42aa80dd15422c0412483f112b2093446549379112290406980f11541224606c80df14fe03ac550488980523ee240fc425084e207a0e1c16303861aa23acc051012601aa395c1c51ca11c760b8851b090d1bbe0cd8ef28d2f417457d46938956128c87e869320de) (q (ReplayFast.packedGroup 6 0xe5c0918093011200d403382850aa614fc09f822f05760afc01b82a514a10afe03384251552291c5758407053e070c1c48b3b0cd20c044c042bb80ce0a1425984a30642101c2028ab2806f0fac0498089006a00cc01b8067057628d45498aa3053e070c13e838d1d9219ac15342bb80ce0a142a9853f054b101c1c1422f827e3e820efc067050a290209fc1230112025440f8a65148a03d44448a82824700d450b8123142202340ef8a1c8247284c44480f5142900d60488035011628440148fb9006a02440758a14806b00d418880ff805201546b4403580ce022c15d82bf148609f4117829f149610a42118ef1146e10b401b8087006a00ac07f82db00960a340b18667147219bc15240ff857610a411784231de2022c51b82bf006a00ac521829f149600dc04380ff024628e4092c1630095048e033827d085a3f0415240ff857610a411784231de2022c51b82bf006a24dc5218067053e292c21684b50aaa10941a7835101fe397451c8a3f04920a94222867112a2187c092824b024503fe04582bb148e08bc14f8a4b0a8e14fc2d68abf07f6038c52440358116290c033822f053e292c21685470aa6108c518803505b60d3c5238399071a03fc4dd4035811608bc14f8a4b011628c4033842d045e00d40438423084a18d451c82a5088a19d43d08627203204fc51e42bf81160aec16780e300ce0a142a9853f057e439c1c142bf81de28c215dc2bb0052015a15dc22f00aa021c07581dd14f90a7e16e8ad2845f025c31f80ef14b224dc0758a768107052c0ae815901050786211842503c1087621184251271078628c889080cf182c1bd806683bb07140424145884610a47ce8ef11bf1020e25a8423094610a48898ab880f3028439540678c160dfc041860b08461094213806705b20a7c1778f81028a0c5406b80790c1e08bc4fc84871a7200ac014801f005a16442818525062207745968ac5164a2b5c15d801b068907761a38a8301ce29920a2c067084e182c2118f8105b20a7c04184b309460c7c1df8ad30c7e05145758aed1572031c1fd821d03ba053456641dd85b22b4c5758425043a02ec5668f8714b2009436982bf15cd051605d860b00ce0b642118427053e3e0425184b3063e0d740a2808315a618fc1df82ef084a3e1c29286d3066e299c562819700e2182431c83a715ee07840ee850301da039c0da9061148e394454243a7884a34cc59f435d95a6108c212814b21fe05540a7848715760d7455b43379f120cdc0cb8ac714aa2b041fd82be866f3e243658071057a3754593861907f604020a2c08300ce182c16c84a30846109c14f84b3063e28a451583fb02890afe15e8336828b182c16c8ad3143a3e0450c81550106031c31f83bf028a28443098a21032a040431b81dc828b020c063860b05b22b4c31f832b144a009c15e8dde80cf02ec30582bf05aa108c213829f062a12d42148067028a3c0409941458106022c212860b1f0e1b4c30085251f120c541df8145145a28a45158a13144a28641fd838d02b217ea0a2c60b062a0efc041808b0846109c16a829f05de10942148ff10c0a17e40a581451bf1019e212860b057e3e1c36983150106108c214806711120e9c051cfa70265019e041860b062a10947c386d30c0210c421180a3074e383c03340a38106024400c84250c160b547c386d31f12108c213829f05de0c5421480290146005c025804d0296144a218ca1114262224218463f812e024450e45138a4a144a300cf97164a0b2c5944525818e02fc53345138bea37540368a130863039c50a43a7877e3e245258a47149228dc5088a3114860b2c06383fb02b2024419bc38d0bf50afe041860b1f0a3bdc30785d3057e0c4431f8337148e28dc3008430866f020c30582bf095612cc19b80c7017e299c0158512866f18fc04180fb0a4a1074305860f0ba60afc18883371dee0e9c342815902ba09b455c46858c16183c2e986850042020c7c28dde8d0b006c1df80d714e918fe04182bf0c23292c076863e8a4b020c15f83110c16183c2e98ef71f0a18442928a4b167a2b245778021018e006c0aa8dde8a4b12ac25186110a4a182c15f80831f0a12cc3c985138a2608ba218c0c7003610c2308c33701063e1425584a304da1842341ca61164d184670f84710a4227dc5a343378c16183c2e982bf066d183e0248041045d174e211842902610cde04183110ba63bdc7c2860b066e292c51e8a3702be006c6ef8601804e007c52182cd045d174e06385cb818a2bda19bc0830c1612ac25984230946109c1d3833701ae0c7c14f8513859a0cca218c1591bbd0efe00d801914310e9e07480828717052c3548df8866f03b405d8a4e862302647da42bf9112020c07d8029084e10a400b805501c908be21184a3084e0a7c1748d688107182c19b83a7045e020c188826f07160b3419582be87170dec06e8fa7094614fc2a384ab0966108c21485ad026609c4134838b0d2e0efc16a831f0a4a041c2118425221210c44e6882d08b2209a218cf8f047e27da1dfc269020e03742a384ab0846109c1df438b84e2041c2a3837b0a7e16b406e84ab0846109c1c582d5077f0a7c2e990890bd10e2e2a3853f0b5a12ac2518ef70a4a050c59e8b4115f62c2c5948b3515de28b4064815b004e026c0cc82ff0d950c4606f83a682871094472860f0cc6) (ReplayFast.packedGroup 6 0x1f1412788a28eff0eb41d4847085e7131434a82f30d4d05f61248f1d0aaa05f234bc24d0d2d1dbe81a86e88ecb3f7c05e428b89b60a2a29cc57d0b120eb46ed836d0436085c0598396847314e411c474f8bb238aa03ec2e512520f246a3405980b201f23a0c2dd06c51cc60ea90488e2f01ec82b8e728e0b095c70146eb8e5a09343a7467782063c820cfc4c7033d18a61e48ee68617133418545d78ad60ed42eb85b78b0a16aa2a8c3611ccd106e2b485e5075e16242d385ab08f611f42a8802f083634e22a8c3af1a6d0f4e1e984188617006400e82e507920c2a1e1c5a504f5068e00c801d0786068c3b284cd13321dfa0d1c77f03461e941a682e7078616dc38284cf0c520f1471d879f0aa219b436d89ba8c53068c3a087a48b6f068c3d2801d003616dc0d187a5078a42021e1c62912721d9426680190e6200743bf82e5061619dc34381a30f4a0f0c38b4551803600742b184348787135c375801d00ce154472380cb07860d9c1ed83e70ede1e4435f87a69273068c3d287310e83006c00e85b79ca616da398c77f07920f1c3b287911dfa18a238bc93912a116de749879e8347068c3b289f70efd068e28185b712a2068c3bf45b7803a019c2da8a010dba270c66a85b70e2e3b3c314c70504a21cc22dbca010dd20b9c00e80670b6e1c146ae84fd0f4e360c3a045b794021b744e18cd52182130c0cf877f0c5219b42db4a0193861a543158ded05ce130c00e8067003610d43cf84d911221c5c0cf87051a7e13f43d38ea109863cf41a2419f8032006c0cf49f78986006400e83c905ca0c2c33c86dd1252270e2b287308b6f006c00e85b7078e10d43c88d950f3d068e3d284c31272068c32d86df137524e6126873083471e9426180190036341438b89390e0a05e40d1862b0dba26ee70285bf0f3e0f1c1e487911b2a1d9249cc7a50986006400e89390eca26661e482e50b7e359c1854939803a019c76785b307ce1e9a3acc093029e37843ac493785fa2d5a477c1991aa123ae0cc819516d123a65bc8197193917f681085fd0d891af62d990a08aa31544101818502f9159e20f856703fa1af2472c2db1b71238e0508a008c6313ac318449183fe1242395c5e70e551c7625c871c912316d46d6482d8aca41c2415c4cf1445157e2ae8f5082e3157c0b841dd814207723fdc5df1c650dc61b890bc8f2f0964471475389a61fea395c1e521a91c762548e588da7158477a46d189c63822354c565203917f62b085fc8d33158476d45138ae23bea0b8c571206102a600e8fcc800b0b7c0b880a880070bf4002860500da000c00485128c170bf430546978bde194c0ff8d171e5117162e28e2e8d2700a401783308d0b30945e680ed191119d60748b8e8ce300bc0158589075a19ae1b683988cd3128425383328cb32d8c64082fd18f518fe06380c50b3518e65a982ff182918de1a58e3906623ebc78846359b3a38340b8834d09e60b9c709832f014234e2316c1990eb1145e28b84de851b09f415c828c8c4f0b0400e8099018a17d230ac019011217b2309c047008a122a307c2db1415182e0488fe08c131a3c32285770442408410a845720a916c602e85b0849716242b587528423092c0ff811f0ace084436d439d83fa08841ce45f18a96155c6b590bd002d124e32c865b0be21b7c1e184930b7d18060d481af022204c22e6c2630cf914b6025901902e216a2292c0ad1a5240642d4451d8056012a289c01d05fa0b0472f44ef894212c40d8449f8bbe39e211bd0ef046d12462b2824d09dd10f62b290c08863130c8124407977206dc65144018b0a17321dfc5850bae1b421d3c4c920490e762b38ecc85f3324c5b7819b19790bde1e5833f19f90bd612884cd083e047c17c8d0d05ea3abc36e862b05ee1a9a17ac2f5060244b424f42f984a2133434886990cda1a2c31686db03460be475742f785ee068a1c4c17b13310d76127852c85b307f416c43478afa431a1a2c4e50a110cde2b18e30841708840fe820a862b008c30a4311867e3d3a16cc41f1bad0b3607a8b82857f30bc7758bea857715747ac42a5898635f2117c1ff049a43220e1c2cd087904fe1b9837d0ab1048e2789086806f00d401b80dd01ae29c407f845c806f00d403382850aa614fc0918093006e04fc6dd8a92827f04fc01b8f87103e00d403382850846109414f81c30c6a09ac5288aa915623b24551838d13863e447c541c3827e0a7c01b8f87103e00d431a81c3045e151c29f85ad152a10945548ab11d92165449a422f8a8e0a7c29f85ad1f0e207c1388afd0712245a0e1c635092214741388a6d04262b7209fc1230126025401a8b0f154900de0918095006e2cdc04a8035154a024c1388ae8806f019c01b81230126022451d832b15ce29641c782a306020de45764037827e00dc0918089010e070c19582711499070e135829f05b6151c2a9853f038616a41ce83ba8387019c14284b30946147c7e183d5064104fe0918093011200d451a8a93065600d414f81c31d922ac4551802914a2019c14285470aa6108c212839d071e270c7c581691a1d00de09180930112025401a8067050a12cc2518425006e08bc09f840d103e10045288a3515262a8c556829f03860e3c1808ec90642260209fc095006a04fa117c13f0a8e154c2068a3506560e7209fcaa5081e2cda01bc5470aa6))) (q (ReplayFast.packedGroup 6 0x120c1fb89ef0c22403430ac0ef172118462d984ff1d0a363c2a38f2289df140c78a848318ea1844277905703de07b40f18a0f1ca20ce2308c37b0636140c26f861118d631e45b088a31899184678a89ef0b66140c52b84fd1d1a3f7c031854b1556096c068438b86f2016c072414381d603bc5f0411786620b4454240658d7a016c2ec850306e60de4072806509061a04737406586e60df4032842520b634d408b8a7e80cb0dec3ee85b30a06095c2e3837306fa0de413381a904b201945028fc50656185406885590022019c01b838b029229b45018b87018a286c308814308c208242fa8a191fae2b1a50dc0ef14bd280e3d591190575172603381a9143a2b8c57788a31571019612b85c901a2019402e83348d7b177c2ec86bd06f615b480b84411cde128474546bd8bbe016c2ec837b202e0b7c12b83bb0ada108c1b686bd14360de44ccc0d101c924c60b58230925b0eec309c04904611186232846908c2280a15fcfb1057d0c3e48e892d12620f1c735405b81ae177c2ec805b04c601d6118804914c9016e2ef837b0bb216cc281837d06e6016c13989990b92171c12b8aaf0c26029c7e18a0500ea35ac6b4801714520c3a309ce110b660b343098a8294470fc45984613970e290c5118a9f018a056c2828aa705be39bc309807702ce29b41fb8a748c27140c19a8681094e12cc309805880b7177c2ec826700b62b2470880291f5e3ec471a82e71af52b267ef8a0480b702942ef860f00b607b40f18a0f1f620cc2557c42720c9016e77f8bef00b63a22555c82707752a9e0788ba0950703ac5414aa398ba14146434aa19ed60f346a24a6d804629b254fcb9d01da2f6a54ec0f117012a6e08b8016950b13f419a833105d60ad204cc0990592377a541c0ef17b929d600e809914e92a060758bd494ff16cc12b85c71c01299e7ea855880e30b142168a6700e1002600e85f90c0a0c047e880091cbd29f603180168227044c09984290ab129d61608dde94e7065415d461594360342147c01b085a0b14147460d8c1a185213fc1c304fe34f2536c02500422e12092c02d024926664cc8fb094cf39843024189831206040964a659fbe0eea4f7c9ef08e1291600880d08c4f03b43138c00941700a4505460d8c1a3c1215fc2bf1489143e2878ba501122d72531cc35176603cc5f94a61979203b460f4a239486288a4f7c45f13dd143e048808b169514366b38302820b0414025448f8a1e123c28641c7898615740e345cf84c2173a183c30706c52956109864e80e3065c0384829832e20a2046c08d01262d22529cc2701da2f3a527c0a706c52666139827b04b217a2408c4d51d6512de2b48d1e87230e441fa83f714ca0de459743dd87ba26621c8ca61154e0fbc5578a55149e16cc25c84b7095a12941f083db1022298c19a839114a603d454f8a7300f2036c54d81af049e2062532c3f707e22cca530ca6514c209a41f780df1689299653083ef01be2c52531c5b30b6a0f6c4b14a61962209a459c4a59894612cc18e4a5787de2ab252ac3f31555293e25684b7065d29365268a4f02ba053c6524a4f949a327c0a98cb6949b05440af815b1941043e0878d428c4f00845a88c0d1822303c027815f1fc63754313416382be41e20a0c163028122e651288b88f93088409e87c8842f089410b80c30b35224612a88911d1e35ba523cba9185a03cc5f44a4597b230bc0768b9a857f0afc07480e71715290e07582cd948603dc1664a43972a03e45e84a419482290c5bf82fb16f5290e17e82ff19e529066788b7d060233f2001c2c100050be617c88e99c4e23a2345c17b0d15175622f90ec8877175421d4413882e104c0558f26947f060451ec42309b612f21aec17906b928ee69284850402325a51cc2111a2528de067818f048e09a407249d9899e276251ac179049e3482518ceb11b0528a608c8558822304440964333895a12dc1994a25924e08844e64a23972e30a40768bd2943f19e46b94a1b8022081250ac0b31862039c0768b9e942731e41808b60942307fc100889c941702840254a0189fa100249cc811127227de4e083e513b5270e21b8f4091d70b9c27c833282cf00b40b3804a8fdb1fb470b4113822604ca40dc8eb103526ee2c482b30556392a1eec9bb07b20f7445f49bb91960f8c460499991be23541eb88c88fdb16241ca87ed0b4e0acc724493987ce4252451c19b105310b415d4827808e01240fc48258b123b0a411cc3b188e1414625481b9932065c5bb481187c20f7c1ed89b88fdb16243f6480587ee0fd467d47eda116169a3eec01d003600645b347c98afa0852237c42d058a11ba3dcc8f503fa227a3d3c90303fa22b2295c565049a432a1dcc3a91b250aee40882bb07ce20a2084c1090f4e3c841dc840d0a551e9e08484811e420d7c7af42bb85761e9c2ef881a8f4f0f6c40842bb8fba0aec3718826857739e441187a71ec21fb415d88108f4f38cc3dc8e791046209422f90b50d421b3481087c885771e9c2ef85d90bba206c4138825078e3b2c2ae857309c6117c86082bb0dba1b6c40286a10d1e16341b68f548f4f38cc3dc87dd027a080476a86550c8a3a7c71588048d3f05742fd44478ab20e0c1428066870f15d434f868f1dae111c1c385968f4b08842bb859a8d17139c345479f87a2041c1a9841c8de7131419f86f28f23) (q (ReplayFast.packedGroup 6 0x2245d948058032056c0cc88048f4f05743d34a5980ce0a1452c44478a7e15542a9844682d705ac09643f387e62baa51fca3f03023de2402c09b15ca0cfc6a843f3900a0fca575c80519092b9e29f85470b5923be0ad88ee88f3024c0ad860288ef11e423b804a80a701440298b4c8c070664301862c95cb026c0ad86ca95bb07ac8064ad781de2f621f9c3f319052b5607a8bea95a703a40738b88959b0dbc6d84ac9830a259a560c5b504aa078c73b82730352062409a8a3f0fed0bb626d82ec8a2b09cc28a8276957f3ff41184ab9957209446f24ab9914a093c3e3430d8aca07fc1864aaf818603245f34aab818a02fc6014aa786a2373a2a4c5490705061e26e8189030e362a522ca4502612a8e0f884d70d6e06bc7fe81830261061e0c38dae823304642ac47b1808e1ec254fc7ef04a222a254dca9f15360fe41fd8c6e954303045f64a9d86ae0d442f18a9c94a7133c5294a9f9536338c1fe8c70953b34ac2d785198a3243d254dcce919ca0ffc63944a9895207323a0d0430e810fb61f68a9a88df3c842d3415982b211ba54dcc8907ea33fa02cc0a700b10fb61f683f11909289e55f8b72851f019c14780a9158125964fa896500162492102c06706020bec5134003958e2be40ab8067155a28ac102800316612a16033828500f6103a2d8c5b112812a0e60c8c27088a2fe253eca45055229f253fc3cb078e217a533c4cf02f20c32532c3c7131d298e16f82db0a51298603382c505722ca252fccf71e4a32ba346c95f10ea1a3448f4a5789aa424a529c4c90575290e59587a094670ab400b473194662e9a079cbc1182603cc621466f8016212a158c2b11f8914066b78500854f19bc15342cd8e620b340778a9c8f4f05640af8a4d1a8a323a203cc1301ea310a04ac441080d000e04a8002887310e45d747318196290a307ca110f4d04262f1810888fb131c39843718816183a145c47d05150bae17583709473139c755452585b61492117c565045d1d462718750946f31445fc80ed176d28ce07780f1171d269e41081d5110111b6164846c933b417c219406180c2269a1a2cd5b1ac20d1232cc99d0cb10bfe5b882ff0602332a509c4a10952072a4cec99d142504ae0958070840b031405f8c0482333f541028119035528a6120825c851704ac14545b187922562157c02f1f8e0abc54d411781563f0a009c05b0ba239e412b801309fa25d4068811705b616c2009c05b002602f450aca2901d62852514cc3501ea2fca4d3c9a71341286e06b8610888303c40778b9285db04a4220401380b638cc5018e790025027e1e88418802713f47ec8117013e021400982ed1e61137e26f8bb0880f2fcc07c8bb28287050c203450f82ae0544646408d811a143a50ac0ef17c5280e02d86e2933b0bfc17d8b5e926b381c6364111822212f2498ca53191523865b28c8905fe320a45dc08b01222d3240dc86f079221823eeca6119051f2e6338bf30426314222eca0506f60c6a04bc45d1465023604b808c8ec713740d7470d984e2ffc2828c1e8d8f128487246818ec60f243bc452d814a14b233ac0430775189e0668e6c8c2b0b6c1b1461194c618445d180ed17c5184607480e717250e2e1c58a150cea30c22bfc4e312a113fe1738e3a89bf03c430a44bb8632038c52c44a798aa03bc5fd4319894612cc18c440f894612cc190440797e203d461943f781de306a1c5ca1517bd0dce5518c80861f01241dd42d785ce40da0d8c4a3096a06c20e8c4a3096a06ba0c4c4a71d2104d625090a880c3118c22f899c80b7016c137806100b609a47ef4075880e32d2038c56d1e3101862ec838b00b6103c1fb8611073e0eec7ec804300920b4416b8e6904e209a406f80dd01a615fc03084ff03120c6c09a81d100e20c3c65f8373103601d43e74373997e206c2e3868104423342187c373061e137c62280f5183907460e880750fb907460e888e10976088466344bb88e2189c19f8c9b1342047c3fe41d18e1a0cfc18787d511ea137c858406180b6103c0e883bb1176021403084fd1af5062680b8f6b0312072a03ac4fd1e923a3425d856f039604dc35e855d0b2e1b3436386a10bde41ac03a8cd5049e1f2a470c5051972093412886810fe122ee02d840f03a20eec02480431db915fe51b8e8f048e12ec2bf47dd88e20cfc45d438b8bb2016c20783f706f603740e883bb04e2010c02481a915420e2c3cb8011010a3b723b2c8b1078e22ca386c92511f628e43ed407196ee337464c8cd919b632ec04980708d7b140c386846311c11a0622f824d12a1189e238833f049a251a308c05b04d21d922e3c24d0fe115fe00b836f050513be1e383cb13210fde2cf8e6e87173f9c7f2405b8176016a03ac951114e15fc45040658aca335202dc5d900ca24c402d827300b60e2c1be837b00ca140c2ec8f1500ea05a47f280111d1e03421b9c9ef113623ec1268cdc80eb0b7c6d0405b80ca016c1be83730b8e16cc03a811304ae3e9c53340758b8e16cc211855904ae3f52032c5d900ca0fdc2ef807480e30c0403843f784c601962ef83790bb20194564806504e6176435e80650716016c1fb44df88b2118c49a43f789de0fdc0f781ed03c63944198ca0f06610fde1bd831b0a063c5424184df0c4e0fdc67389ef14461844014805d201a2244068461187e22f1a1fbc5031e2a) (ReplayFast.packedGroup 6 0x14fc0ac80a9000a06dc0ac800301520edc35740a9815206c40ac815502d61764136c3ad127105ae03382850632128c00184b502d606ac06e8b43040a0be4579415582b216942d180031f2203740aa41b784e216a20d8c0df0005056629f800300ce0a142a98dba8153041c0014051896a108c25181ad220a0aea013caed15b206dc5244003804e06c402882c30b3e056401683c3005629447d5837901520bbc1b8826d01ae0814001442d80ce2af42168b0a82b316ac02882c3004e019c142815906e212ee29a8d6882b3056425d85ab01c912ee01385ab00ce0a1418c8051076e37f425d43c38786057c0a98ace87872bec0a88ada8587009c2a3853f036216a414f8b19004e151c29f81b10b52014416f8dc30c8d06c601380510a8e14fc2d185a502de3e440d880ad1cba14945078067050a108c2128b03148506c616180510b4a168c1e181b1156612ac2518521168e2cdc5a183fd0f2506c602885470b4614fc01385a5076e3e4429681b0878701442d185a51f22038c0d8c1b100ce108c5868b47145e228c56540a9806e019c2128427075a02a44ae8b291f120a3a013c051004e019c14285cb081e035c1d680ff0785172e1ea802682d7151c25584230946109429f8527169616a2013c02700a20edc1d6816b0bca178c212842700a2257425584b31e3d074625a84a30356019c142842316122bb45a08ac71e8a29ca013c4230852009c0998e0f03a201cc6b4402780a205ac2cf85a3084a109c1d6895d094616ac2f28591096a108c0d580270976172410288290b422bca0acc8890cfd009e53b8067003a2ab45a08af91f2a2c9c56380c5004e05622d5c37900a10f0e05e809682d701442a384ab094614fc1e185230b523e44161816b05b6293c0aa45a1832a066450c416b8786151c29f85a9094612d42d081af02d605522d0c3c30a8e14fc2d48f91094612d40d584bb9dfe19fa1e1c3c300a10b0e1da8050836702f404a419787aa0d8a0aac4b5094606b4033828508462bc2028c54d088e03642a68447032e2b9c50e8423084a014487b83d50e8101460cb853f0a8e16ac028815504ce1b220aac051096a155412481970a7e151c2d58a1d02aa099c55c8afe82ab038c7d34051965a12d42aa8249032e172c5738423094610a453b81b31f52038c0d78ab71ed205540288aa5152a443c546912115261bc44024051965a019c00e8fb7158a01440cd806b0c0a17e437d80cd0de906ce0cb8a77165a172c5738a1d00ce0a1425a8423094610a425d80e3035e3da40aa81b30e021d843979101224a082488e419794e2065a0efca8d0f56448415d419783be0b0c0cb85d9063b0f8409d42c3863a151c21184250a7e169c6e881731c922a9c136c02b0052025a0cbca1d01c63e4425a8555084609240d881970b4209b42e48ab91051065e7c881b1096a1554124831d143a151c29f85a7053e397455c8067003a2c1c53d8aa914422af45718ad10586065c0128758863b29c455d8f9100ce108c18e85a10c162adc7d481b115c23e7c4518ac48c173e4455d831d0b4228745708035036212d42aa8249165a39742f1826d15721e34554860a95c306c4033842316910c7603382850966128c55d831d1f2228747be81b115c22a945468a1715320bf40cd87f895c32aec7c881b1096a15541248f7d165a2874033801d006a397455c8ad115522af4012814d1bbd2b1656283ff15852aee2a680e3088d20a6033842314422af44148b0a956f3ef450b416b885205aa53bc035154a026c5494a1d8a8e14fc53b85e5143a151c21184a3084a14fc2d38dd1053e19347244a778bca16aa538c54d01b2111a50eca7101b22872538ca7707a203920d9c067003a17d46ef8dd5154a29c40d98a1694ef038c50ec5e50839182e033801d0202377c30c8ab71baa2874574860b14ed2aa654c80c7160d055657090ff02aa2aea2e5cb450b962aa2596c06705820b0c5964b4b82da3ab25a4ca8d1532285c4518ab0882710442d384130b552d1606480c715292b8687f8ae0956f05540a78ab6967b010c01f83629677298c1dd4771888a1dc259cc4710f1e116c3ca4af196062bc415d4a5b8956128c59c852293f3010c02089f894a3296c54a80c114a1296e05f80c514b52ce6894852691d703040628bf28f63120c3d8848d1a720b744754b33826a06a40c48d5702612abe269904095572f5c0768b9895432abc5558aa118c912e625c81ae95cb22ec5728b6485c30eac15582e0965f205c0ea8876837713b40dd41c38732070c1c1449b87f6126a2a0c53d0a820e5a595cc5b0b2a317a557c0c7155d0ac62c782b087630ec40254b2588e2237c44d800b11492c8e0b6812c9107117c2318882963f0b1c2fd4b1d9f262732300c4dd0c0104467a0816d09b2044258dc185215a342406a89668f4b15843d24b179abe0aea4cec4c113392c562108e9c962315ec588435b8aba430218fc35b09aa0c7a3dbc8391a261eda588c57d162123ce2ae856511e52c4e26381d502ee06824adc46312b5165e2ae8596962315c448b43d386960f4a339c67320a118262b690a6847707f43044239847208ea587c6730a0d2bde27c8fea95eb152c2d544cb88c6132a223c547088d079627a81e520791836010860c903f12ac40f833893df11c44f78f8c95df30b407a8be895d72b546174ae59176))))) (q (q (q (ReplayFast.packedGroup 6 0x3fa03ec2e50986430403e85370db9045e2ea895081ff032458f40fd913204f446740e9975a03c40778b8c81572bbc07580ef17ad01b60368ad715d5028e2a18af4812f093418640938d261402041c1fd0f9101b60758ad480cf115c3d3405784de173a028c577042d00de2a087ec806b00643ac40278b6a05f200fca7f103500262a582ae800b133c1ae4003894612cc0338285012e0024001829f003e037419082c28007001404b80030012007c14f8067050a151c25984a301ba3e9c1d28321006a3b8418e4005800a00240ac829f012e019c14284a301560b6c0db4005812e000c00f829f0012019c142842308520c6406e8fa7040a2bcc099876504a20012001c00902b2007c03380dd00060c0410281e1145d000e04b8067050a12cc251829f0006056400480dd06423e9c183816d224e007c3b28af304a2441a00fc009012e05640138b41006e140c0aa80d301ba007c5434037812e009c5a0800900ce0a1425984a302aa03741908a2b022e087417e8b30804f002404b800308461094241912705be140c5768fcb15f2034c06e8b09150e11e4515401f84e2025c5158b0915da020c04986028013025c0018067050a108c2128429053e0024020802d005e27e400f8aad1d922ac43ca87a11f1604bc1e58a850ecd007e004802b006e000c4fc802f005a007c020829f012e019c1428423084a10a40288b39004e0bbc2078a85028a04b407e828e804f0024013829f0585009e004829f00060be401383850ce90146004800313f200ac535802901da292a013c00313f200bc530802b006e00b400f809700ce00745348ad9164e2d0405f815304fa111415385ec8013025c03382850976108c214800908ae014401380a315c1009e01383f100a20a7c013800908ae0e947d3803480a30a7c01380090852109c00b845700e60e9401a823f07961d9412883f1153100e61288764806b10a42118133157210b47e44009804e05640338429084e00245588035002e01340288a2d060201b43028dd50cca186401c83f1006a040201cc067007202fc1448a6b04fa34c4594405180ae03fc54480e914950026001816b02b2009c14f800300ce12d421184a3084a10a4213805115622a9489381b105be0c1c0b382c105f629dc7e5814b02da2a3c54a8a8d004a005c026813b142e44640d680090c4a089c3fe413b853e01cc8908af280a3019c1428429084e00d40288b21166a0bec1fe8017027628b47eb867b068504ee03983c31615014604b800308461094893848303620b7c18381671f96052c0b68051040a04ec1fe8a22827712d425181ad0006019c21184710ec226543fc88b32202089c08f8a75158501462148427002e12ac2518527096a03fc03983a5039a177402883fd047e2ba456181951609014609d806708462ae47e485b110362af42178388804f056414f80970006019c1428aad004e0bbc18c840f140a015c543805101ce29a2028c385012e019c69882a3164d009e04b8159004e108c214842703be0584028801703a201cc0994161812e0dc45a14051812e28ac0ef806702b2009c5a082c5155a00d414f801d15da01447c88af9018a174c02281610c2a2b64281802511de2c22028c09700ce0a147a2805087870e9455c4027812e2ab401a800300ce0a142118425224e120c0d882df060e140c7e58167029605b457c80c50786204401343c3812e019c15c82c1164e2cc41958d310e61009e04b8ad9004a2bb4033801d1aa2390c0c891051dfe009a183c00322190a7e14f84ab005e12cc014833885f32c0400189f9005e00b40158097084a2d0456c8b270d061dc214fc307053e056417c83c30816128c255852305b6370a1e1c09700ce0a142518f39081612cc03383a907860c0451780ff103d0f0e001821d16e50c1e14f8003084a108c24184a302b2102c893864c85f3056414f840b02a90a7e0ac8425084e3e841d4895c843b000c212842300c2267c33189a483bf025c0ac8aad1f4234c40778a6882b3153404b844682ab2d0c04bc0df012d02a61ea8b3c812f02a4015802901b2025a054c54701be05541e88003095602a41bc81df053e000c10e815902de2a9a10ec00305f2289a054c0df01c63e9c05441df8a3e077a0accafd05f211c20aac0df01c60f4425a8423094610a40d783a506f2055409984b5094606bc21181590b9220a42d082bb060e2ae20aac0e3096a128c0d780a9000608740aa40a981b20e941e883791f362ae40548a98860f019c7dd83f51b4d0be655983f5167d077e74385e88363000c885416b8846109424191290a31056625a84a30356019c142842303bd055600184250846120c52d84ab0946146429340a981d629ea002ca590006019c1428423084a44742168b0b00c2267a001c1b102b200140018067050a12cc25180a9081a0554190816b05871a046ee83cb0eb905ae0aa8fa7000a056425a85550006034c12487450362379c584415581ba000a054cb19000b02a40aa81b10006001405582db081a128c033828501ba178c18341558362055400180a9000a02ac16d840d0946019c14285470a7e14942d4870b036d02a625181b1000600140558067050a05ac0548ae721ee0b740dbc0dd060d05ae0d880050006151c29f841282ab000c00280ab01520b6c69540a9800600140558f2704de387a002c0030a8e) (q (ReplayFast.packedGroup 6 0xe3c5e24425805a00ac0d98720862b0544109831481930b1c06485f687eb02ec5ff83f501ea30ea1fac3f501a63182211c1a9026a062451f4413917e0fa446a43f5817603bc5ff4349919a0f2445a41b7869206da1e9c29906350d26257834907aa39ca1a4cd8d015a0614355816906910e2e0bb81d514710e26273845f161e42d2157c3d51bfa061a0efc3e5024506ce5db82131725055613386e302a9068e05b827e83430ecc6e1415586e205540d1824d049e06cc468826504ce0dc40d081550346093471584150026234c45f88cb016e02f471241b383e21f120d1c2671c56099c1328c6d03be01e462080e7017a302a0aac3db06e203340d0820102aa099c12b85b3034613c415784710aba06cc0f88ab8855f099c132841283bf02f449a41b39cda310425f81de83470f6c1b880cd0342080412f825904ce09940d1838910fa3a5c62082af03650e2606684c3082a11c42ae90c31cd9068e1b880cd03420804133826503a605ec68d86570caa196c31986950c8a1a3c36f83890986139c7fd81bd1aa614242858081026e04e409e84570592416c0d1838b082a11c21c5c55d00a224a401e438986e2068410080cd1a36196c36f8267139a157449483891c560f944df41b39b3e06ca1c4c1a104be099c1328e791a5e0fd41e9813d134906861b8825903420e240f883db10921f64267902511310e2649383db109210c444c41a187120dc412c826704ca074c1c581f10826246c238884b0fb603342ae817b049e133c6e086570cb618ac36f81a1105601a41e283c9211224221c5c37104b2249c261838b1096409444d438b924e099c13284148713055412f82670712249c2c2838a882b38ac211437184be0964133825704ca0dc420a88fb1c560f7c47b4415882610541df8900882b23fc42284e707d61cf439d81d30b22105447e88f907a210941e488f51c7a357c009841d1cf232b2212c55d09ce0c5c6448cd3063211ac23480c51bbe0abc0408bcc882b15742618463209a0c5c28481c7050a1ad433684330236105447c44238026103a20ac3c5079223d444a825121e21f4a209c3d107870d4c20c437184ce1b8c1b8438b9c56004c7bb43898b0a0e221b8c26704ae0dc473c895086e30dc40fb825904ce09941c586bf07490e2e77c84431a5e0964133825704ca0f0c09e8c51017a28dc5fc807907150f0e42a83df10a10e9605e82a686e3097c12c826704ae09940e983c31a5e25441b883a4881f0f4420b43718b020fd409e885910ae157422f84c309c60c5c28483c50d6a105c347837087eb314407580f118720abc5db43a583a60e9471583f507be254a1fac4c309c6004c1f983ed06760f1428586b30bde16e421e855d11550e964b4847110aa130c1d243c384ce39e21d3c0bb14350e9633990b48747117c22c89708717039c61c415584b2099c12b8265005600a401684f70716254438881550e7d0e2e12c826704ca0e2c1d1824d0e410e8e27b824d0e1e00b4014802b02aa1cca1c5c02b04ca00a413389348713393c6e14371873e165a1aec79104a209343f4419d899e35c4814819c868700ac6e543418efe0c9e14e83d51cc9052608d882c8247048c4c184c3068224f44578327130e052481287fb10b9048e1a0893d115e09342b281230fea133c0bc90331209048e193898702920d4c0914341864e261c3518148865b15742b8908c864f0f9c4bd431f81760b3211dc3d1082908562be909a829324140a4831f130e34b44c28577115e08840fe8565047624f412686970c86085409b87970fea133c84f423b92fa34b44c288af044215940c5897b04860f1c4c1843d0db61a3c11d906713010c7e18f897c829325f40a483e1130d0c7e1ec897a8293241442e88af0aca25f418f89830986409449e82571d1e05242ec8985044239544c0823b0db610f41e3897a829321744828dbd1302052474d431f915e0c9c2ee890510ba25f418f89850442335c6628eef04ae24b4636893d19be0fec35443278bba0934128893d0fea095c58d431f90ba22bc3ad843b0e0a25fc1d3893c863b3c0c51d85f2863303947d880bb071505ae2c4856b06da05aa186c5651a26094485d42fd879e0d2c17e831b020e0dec20a42fd879e041c1dc82fc860f344c6f484ca85fb3ec40e8cd95079e0d2c1738637066a1d546a084ad0962074482542f985f2198c445846311190be6443888311090bbe1e782e7063e179c1e782e709aa13cc6d5864d1eb602947fa42db8aba3d5a162c7471e2638e20b2c16520890abe13b807904f50a9e0f08a148297052c1f383e913690a8e63b80ef1825079626684c9133d073e0668238836307940d88327039d0a7e12a8d971cee3a3c0678a3313f90a3e22b8edf135109fe2bb8ee4843b115c22f90e2842f0db483f4205a11e1ac20f0ce510129044685180948007000c08841198006046202cc00300b1077e0018a7c83a3000c13f41cd8006224209fc003027d06de0018d7480c7000c03141b1800640b20d6c00320010656001832c80bf000c02f417d800612f20b5c0030ab1059e22f83a282c3130c1d141598c7e377a097c12f1399055609e8a36829727ac1f289ce828b166434f859a804f135c0c28026827715942b188b4825f27ac48f800b12bd03fe2ae90c10db61a3c36e8695098639ac2af875120a2419c012814f0682) (ReplayFast.packedGroup 6 0x2ec0778a5c80ab01540ee444781a629e207bc44701ee03d45c54447973603e45ec444596b22d340768b6480870f4402144438cc62832015c4f9005511061f38412887707541a2442f87ce0f844eb442d831e033c12340b9817602e220bc5650aba03ca206c3c901fd0dc62e883710c990a261d9802e822f045c42883e510a5045e2068855082e215c26182890aba0db442983c70b721b7436d86a10d1e0f6442d81171ea615fa08bc58d1ea6045a214c0ff1cfa2542206c40d0d3a216a213c3d11aed105e20b8855020e179c6cf4417882e125c42d441787b2214a208c5e507a2349a144c8590512216c206c3e710a510262f18def053601047ed42898e9e21441df828910a9101627c872287f71af407943b182e614721c7cf5d05ba40fa1c6c3671dbe048a02cc12900b10856128821487170cec78743778ac215c44b5436f880a1024201823a86d30a5c00b41a1883e1324866400380060682029c00300a506de00181b6855f000c1574343800636fa14fc003053d009e0018026862b000c1d84303800611da161c00308dd0ac60018a9c830f000c0c341cd80060732082c003020904260018108850f000c33b4239800623920cbc0031fb902c60018f208153000c36140898006120202cc0031dd9015e0018e228097000c6fe404380063852020c0031b8500fe0018d6e8063000c1b740178006005a017c003009500b60018d2a8057131c1c5400f9e9e3efa006c0ef1755000e00183e700060fa4007800c80531304867400d801a000a007c3430ed500361f383e10ef1000e34980290056000c0078405082200b40068730805b003c1a58692801b00343b483c90f11003e006879d07b61e22006c003001a177411c400d8bbe000e0068003005200ac04a4003805200c400186930056103407c8c20801b000c1e8839f020e105a001c00d000613dc715804100861b8c1dd8489001e00b43ca8b39084d00b602184f70082122400783bb005e00b401f87810f0e0e8436c403f87ae003e044876c80071a4c01f8e2b0006003c50283771bdd003e3498003007e00bc014834d09a602a427b8057195a0fd471584fd0b66402c00781ab00b223a438186fd07ae1bda007c693195a003c02080e3214a04b2054c4d309fa148c0aa8d8880af161470d403f8152000e715803f0eda13dc3ca85b30082010c27e877900ae37746d587990006004c3c7848708b2109a02bc02f0eda00ac02b8c24807f38ac01f808987b61daa01fc03f005630940178057871e33da01fc3850d260f1c01f8a0514060b0c6d58782807f0f1c015805718420fec1d0803f17e5015e1e38057071a13dc2d9802f005a010402184fd05861e046d586d90006121a02bc02f005633d41fd83a118fe00fe3c385850ad6015c2db400d8f3a1e241e3802d007e32bc34980b10ee60224338802f001a003c014802b0082010c158848b195a13cc8058e1d1c3102c63c483d70f390226017802d08a6297c3d4403f8e721a4c01f8043032e159404487890f3a02c4349833b07aa18243b482850a1a38c2058c56501121e7422b84750f5e0f543b48e310db61a3c8108742815302a434940898f3a1e241e38693067600bc016802900821e8c2648e7f0dba1a5404487691b561eb486787a906d213e43d8845081131e743c483c70f4639fc36d868f0dba19e420f86ed005200c419d802f005a00ac020804305ca0c0c4f983d7050e02243b986711af21ebc3d484890ae6116c2cc8a83016232c40608314884f00bc016802b19f21b641c68a82884b05dc58a43a3849a03ca1cdc71d048d0da6017802d0f5213e475b434387520d0a15cc5711e8e3dd2159cc2b01de2a02146c36d1ea50a261eb885285030e8c4a8427d844232ca0d2c4eb034909ae36f8ff280070b9c0868002847300a401786931bfe2cf2001cd5f000634520e1c2b309f506962c0813d0895056e7948e4d0f4905361ea9080821b01ec1ea836881f7093c3df40f391a60f6c238839b020e103c3bf83e5118d035636a86871a4a08e2061c0f5181102fe0ad815f0a1102e61b681c2815f36d42dd406f85020e62029c3d5159900ee7608938806b14f42a44031977e00c45d9803501aa02e45dd802b04c203ca01ac031176600bc5e2802d176e00ac5c9800f00823dcc5a6801901a6037c5d18bcd00a602bc01a8bc3057209f418082890cce19942f58605021a01bc7858bb4806b00ac5c980311766034c5d18b4d01722eec0178bc5005a2edc7b981a506f62f2c061826b07ea066401a403181f62ed40a68b4d11760064707842b0082003c096819100562e4c05f802f178a00b45db8f7300622f0c21b837f06f62f3c5e68bcb02a60e3424d4031805e2f140d280191ee609f414685ff0cca17d4302803100762e8c18082bd81b22f3207dc0fb029b00ac5c980d7085103ee07d8bc3005a2edc0a6801b00562e4c05f802f178a3dcc45d837f034a0dec5e68bcb071a0fec2fd40fb805a2edc0a6801b00562e4c05f802f178a3dcc15c80fb169a22ec0cd86cb0bea0c046ea8bcd1f5a03645d140fb81ae03ec0158610834b0ae415e8bc306f62f2a05cc4250436003c0208f71176a04b405c81a501ba09ea05ccb4d084e00b401581b3172603042168bb301a62efc5d180af0172185c6ea862d07ea09945e0442d80561102214c0e71745109e0158b93005e))) (q (ReplayFast.packedGroup 6 0xf643f144418fae0f943ec4249889a17943f0855d06de11043f1844f0dca17bc49487d5069613fc12490270f7d113e22087e3089a17943f0857121221eca226c4410fc60f643ed44418bbe0f6c3ed4425957210861ed835c8827033c72340c18046030452a440189a210921fbc3df07d30f6c4db43ab8d8235e2179c1770c560bcc5894373875a02e21b1c42109d2348a102c4e5040a141a17fc2ff16ea333219cc28506763cd479b848e84170fa41f38058827f1a3c31e9021208e082a058c3b5027e1544058433586de0fd2004c00908990cbe12880f28647094414e42eb85d6005a01bc40f04ca00da189c3cf06964382144c07b01ca09940c340318ada005c018829707063d9c144423d8b7a16fc2978531092a124c11e42f98906162c227416d88c605b216ec6970c8609fa169c4e721bd003e261800e859f208423887db00161faa136c1170cde220210fc21f126609b44898249092e24ba15ac24f053909b61f2891c8493092449283db1239092610f8933048f177c0838414843f0f9c48e41cb9cca24e20e4c0b10a5100760e5872d0036007407180d7053a07246798e930dd609443c58f1d0dfe0a5c03980168397006400e8b7b06fe2dfc0e4c72d053a1bac12886ff0eea06dc1e4875e82db3ccc72d413f8bc204242d7413191a20f9471588c481d3128425440a383923ebc0e5408d8802184a023c181035e1294211403781ba005600a8067075609b400a83b500cd00560c28f4b035200543fb8047006e019c1d580bb0476209449c4015806e019c051808d01d202ec00a40a383523a3c051867c81d306a40c28f1d0492028e599816d20e50236033818504d2028c0698248806f019c0c2808d006e03a42d7907304d2342a074c1a91e96061401b87f7008f09846854037811a019c2da803720e605ac0338135011a06a47a580371a8a3fac0c29073049242943b18189008e2b048518339059e0ad42208362808f019c04680370bca16ba01bc067075606148528f4b03521fdc05d85cd008e00dc49c408d9e9606a40b682dd030a4294243806707561d8c04681052005023602280478bca103a022c28d12710056033827b0bca0eac0c290a503123d2c0d4801502da24e41ca82d31cf6121a00ac067158206a47a58d45031204d47f58f2b066a019c0c481351ca2011c022832f166600547e783970569019e0c280670a96092455f83ab035242940d78763026a3d2c73b80d304f63afc2f483eb1a8a03a452680bb01a612fc08d813f002a04c40228e5114da02345c3821f11720be426f80610b1e077a10fc24709be1cc410f83c905ef0bdc46a421f8ade356c37486e71bda1a3c1e48417062603cc49089df0f0a087c23284351bbe0c045a7431388c6165446687a51239091e512824191e20f9c468413f9d7e17a407480bb01a604fc11d842706f6091c12042f99162241c1108990848f091c17f83c900b2104c1f482f7924608844f6424786c2077c4c9424182960dcc1fb80ef17fa1414611413f88160c4c01a40e99a8a05b478490b30646036401a4067830a42947a581a9026a3514227848300ce2afc1d580bb01d2091c09f8269184e03d4625413f89460392074c0bb030a42947a581a9026a3514227848300ce2afc1d585b501a609cc13d8ac1048217a409f823b2146137a033c185214a04d47a581a900ce35142274067830a42947a5848b0756061485281a91e961d8c55f82f70bd20fac75f80671a8a16d408380bb04e62b040728241027e08ec851808d14da03a45128b8681d32a842308061170e1cc407483c90b2a1e146e442f79a8a09ec13a80d304aa3c7417c81310092037c08389ef200612ac17b80608957249c5128ca71a39128e75f827a875704d412b83aa89170fec58e4441808a005459943aba13219f2198c68500f233b211cc1f5047207dc19843a5875601021b0c3e90245042608485e1225e0d841af802c845f4034072409f8bd20a7202cc9b9127208bc0838059013e0d5424583a51296093422043a59d6a0e92245c22f137212241288440845f0a7402cc9b90916052c27289390bca26dc2b8855d088208bc4a585b5121e08841bb90270a2612244d8845708be061426d856d1e3201644d9448b8bce24e2244c48907ce0fa4400448990320f94406431d840215f418e448185aa00d223cc57109ca1dbc6ad4453849a0a7202fc4f300bd010e02181551c0511062e1844086e3177c1b843418ada0d020c3c07b030d0a6e2b6829a880b0124229420b8ac2082a1e1c015080909de2ed83c283cb130c0f2427584ea099413b418787aa061a23bc03f0be106ce0d98bba808707dc0fa8043076e00ba021c5e303ee010c05885ae808707d40fb85e304ca11e40218477127111fe06c806c88f307dc1a8802c88ef178c0fb8477005a11fc12544778bc6376a07dc0fb04a209343e944078fb6094444d427181a6365a132c0bb04e20994069840681f703ec44a429b85360c0c8534475908609443de446f97ea066c5ac445b999233ac2ca8cee88a715b414d8fe5202d030e0618c3e88a301ec0d487171c820b5402542af80f60aba190c5450a9e0e5a14ec29d01a602ec60580f518810a7663680bb01de302a053c4d90ada0a747b38d5f05ce0f541908da9014e0b74017444b9baa1a92223c58d1b2107760ee8447017603d452e41dd952e) (q (ReplayFast.packedGroup 6 0x8be7d8822e81830544060420b865e082c65c826506464034227432381762ef2105c29d04d2099c10541bb82ee139c0ea84c71a26159481586dd1aaa067431586330d2a14cc2bc811d162606ec23e850b05e63fc4225846c862f40940794115822a3f7c08a887f061f0fdc23842e79a2603ca144c87f08e23f7c43b824587ae025a08ac25702aa04541348245109a045c12dc4170f3509160ea832f041702ec253411582aa095c1fa81d5056a045a04bc0970229051e797802905f6338204bc9170512096c435814712aa080410580cb012e105c5334097848a17744e684c304b2177c238820b019616cc0a3895510163a940f180f30846048c7f9809700d20f2c19f8a1f0db90a260a383a312a9096e10580cb028e25546a4865b0dbe09142ee89cd082e3352105c3e9041509160a389550487114c079420b936e051c4aa84710bbe0f4415a80cd1016312414483c90245051e1fb84710d46045610589d080a7095c029411182222852029c87f028e014c2c5858d0a96095c73b8d0b017a04540c783e513aa2fdc437418f87ca246a0a3c3df00a716342a58053028e1a8c401817d84ae19f20a3c54b04b6095c029858b0b0a16342d981470246063c4888471137a219c09e90c5137e13c426a82e7118205f4128830e831f177c12b8585088205d673a8274828f095c2c580530b0a163443f891108e226f443389af027a0f242af8f61137d014e2c585850b1a15bc2a582570cfa051c02982491016201c404817504b61ed20bac45f098642d41c4813d0d42157c36683f90b2d014e2c2858d07ee051c12b858b0b1a152c29e855d0486271c0098e771a163a3c122886902ea063c06584e700a626ca121c55d028e16341218323108e245427381d508be0c5c1e3890e8647051c12182570b1a152c6858e8f048a05d40c780cb06460f6c4da43238aba163429e801309c643144328053878e01f402981228487152c12d41478a96096c2a582570cfa17742c5858d028e092440387b5027a090c08a8caa828f161412b85dd0b1616340a380f3122e27244358251027a090c187c1151951051e1f5830f066e051c1918896866f0c8c461430f864620da0a3c13d195637ac85b8147061e116a183c4590de6358c19b430385fe25241f3893e85ff0c1c47a830312820bfc4a38371093e1fec1a984d309ae1d544a8811712861f9403f81770c610c1e4a28303048e2502181c30302460f5c49f43038606251c17fc2ff1b322512181c303092e2512181c58d210a130c2ae893f12820f1c2dc86dd0dae1a8408b828d12a242d447a42ff8bb20bfc4a0893f1c560f5c09142ff85fe280c2c283651bb2048c1b3893e85ff23d417f89491a5a20f42eb811708ae227c3dc821b0dc202ec4a8844708e6048c4a18583016e159c82742ff876a15ac28185e505fe048c1b68ddb0b12106c4dd839285ff0f8c49f42db876a179416bc107081d09c613885e50bce177c4bc89771292258c1f285df12c60f243ab83eb0852255a138c36f0bca179c2ef82d104e225e43f98977115a0c1c6ca897284e30dbc16885e50bce09c43f789cd1152344c12886db0c7a36544b7839d11fd09c62f2827112c21794138836f020e0f8c1dc895484e309c41b782d1020e0d742ae84c30ae213942dd86dd0db61a54347907b1b2a256a138c36f05a20f8c13842d180f60abc1ac83d284e30dbc0838d95077222843f38307129d038622b8b1680e325e44bb8071120501d603a80e112c501d60838f0d00ea0bdc134821101b6334c16b8d3a80eb09c408188dd1d1e21e413282f71cc601d2108c26905390386083810311aa093414e809f04d20c0c4f084c91c0a40941088879205e206206dc29d01b60b6c40c40db81b603841688d97036e3c7446a89930aca0bfc13d80bb0c223ec47fe8b3285ff13341e285b90dba1a5443c81d303e227ac27383c107a2276a168c2ff0539036e14e80db07a20b444f582db10322b2417fc963049a235216dc25111a90b4606d829d01c20f144ed82d10dba1a541ea88d513260934128896310323ad443c84e70782074c00a40e184ca038414e42d791aa09341288963036e2062070c0e111aa09341288963002a2062168c43d11a909be1ed89fe8023040c00840f9983624dc60b4011820e03e40088a011271079653289968023037406f80f906f60eec737845d06fa24e41688fd9073e004c7348011125a09d2008c26f0bba004409188c5144a0bfa008c5dd04ca07947b7843f080a347c7b580110cd2284c04241e585ae07941f289e285af0f944eb41e583ca0b5c1eb898e85af27342ba83cb05b6198c1eb89dc81f309a4132893901f2366459d40f981be03741bd80f908ba1b1c71b40f980261854520898f07b6265a006c0f90019083e083816d8bce44ba038c8ad0aca05b41e290c100e21b6a0b6c56502da252403886db090d01c611081fd08c2159431e868f041e40847b2811b08ae01c44b9416d844207f423084c30aee159403d82d7021a0a140b644879252258a0b6c16d12e50b7e16f802e88cb14ac4a644618fe60c34456444f817601b2226cb111ab5110612b90d6882b170c105424984921f8c1f387d8849309243ed8107082a1f7c1e88276882b092412387da87b3177c20a4249849211343ef42498fb20f64220858d1c563a14124444d87b2125c22043d98fb2) (ReplayFast.packedGroup 6 0x7d411885151ec607ac0fb82390722017a027c5dd046209d2026c0bd009a0004132847e809b07d400082650082013449c85e7015101362ee84f1011a09d2011c32f011500661d7840e800302ec1338265000207bc0f182a6800300040b4826700d60064537809104ce099404a401980d6000479d8359003205441338265146e099c1ac801902a201ac0af8cb1000205a413280a103f2069c03c4019800238a4027802300d60134132826706b223ac000816900aa209c0fc8a0b010e02b407684450c221f7400c80a502020ff415e40a591d6186c30e81631fde24c421b8bc280ab01ac132826706b200040fb84d300aa084c79d807995be017c51b4055809e008c035804d04ca099c1ac88eb00aa2b9403c8da301da111400c82390c9e2f2c13682cb200a24c203cc267053a0944124405583ee099c03c80e71516017a027c06b009a0994133835911d600040b4825f156a01540278091814207e471484d300bd013e132826700020d6402781511e763142027c26504ce2d9400c8ae50122320c5d9804f004600040528c8b018a0b1c1608c8506f631f2062c0190bea37547f189c318f90296132826719062d945d98ae500320d6412f84570592058c11586051c8a3fc41bc88e08123008c000816906b2099c12f8265015a40140fc8c8b02be08e46428e45059608aa035c26504ce01340e281c103d206d41ac88eb000205a40358b9316b22fe40a8860d056e00ba035c26504ce07140e0825500020a7412f806b00aa03ea035c0ed036603ea026c26504ce013202ac10f0f95013606b80550c2100ce119820a80030d64133829d04ca000462782090066055412f81d3009a1f443df82290afa08cc105808b00861f34261834508ae16bc0aa826704be099412e81e903ce070418a80bd0f950136133829d04ca0004019815504be013407d825d038202ec3e5404d84ca00041338c4f053a066c5b280a506b20824019815504be074c12a80e319120134035889d11aa237c1e488bd05de0c4c41380bd024a1f2a035c29d189e08240c983e7113220e42768d830dd218cc0dc813701fa1f2c6bc80bc809b0f1c1f088d480030d64133829d024e082404880c50066097c13280bb00d6013403c80d701b228dc222833103361bbc3df80010c4206cc080860507963fc2035c0bb06b2099c14e820902aa09940e0814105ce0974085807901ae08cc222819b04a6188c090404d84ce099402681c502ad0136133826502ae055412e823301220d64133829d024e028402a8085009a01ac0cd8b5b01ce02ec237409184ce0244116807900aa03ac5ad422d84ca099c1d38ae482af02ec308412784ce055c5da8079070d022e2e380f280670d64133825f04ca06440f681f106fa08cc0198f7304520dc4062808b024e055e05d80ed17e9049e14e801b0412055c129865d0c9618842fc822d0242049c77982b70b22119c085842b091a434c6584371853a2ed410482530cba18840908ef30216434c5db4229853a313c10482530cba18841b8812080670df412f823303de078c0c8835904ce0a740aa826500f2021402a82e7009a143c1c4803307260824129865d0176192c31082291de61f2c0488b6c8727313c0488b6a871301ac6278387986e039c05d8bf480d70824129865d0cbe18843038ef300d62db2000c29d041218646ea861f02420004779810b00d6434c5b641218412055c090437d83c6055412e43719de6042c8698c5086b3097c13382650176301c63390f301ce01e461e433791820944401426d84da2eca18fc3430ec50c462818ebe86031244440429b8aba1e6a137cb25059e11c40f5829b040e38a44b282211929096e217826f13d509166cb839a81f303e431c830105f62d520bec24507ca05f404b424584b6027a0bec17d062209120bec3db02f9096e0a3829c8487090c0a3c5e7139a0c444bc80f3028e10c4449414792760c444bc85e7139a03cc7f986dd0d2a37b412684171d7e096c4198ea5135a06bc18f8a09139a28342418443028d0c7e73e89ed07ca025a0d7c1e30302136c3e181af025200c212dc31104b625e2018c3d100ee01cc018431193da0c4473b854b01760f946c880968623179c08389cd098627b4449811500ce139c41981b7135a0f2420b90c107ca1b7404b86951a9e109a084c3b5021102a6054841c85e7093c53342ed820e44ba125c5e504950bae17682ea85cf07046a18f1d04b90a965238ad3155508fe11f8af28257309407a8c48820b136c1e88e3f0256101414b8105002e033c82c423f847e0f2440742918eca0f241e588ca851311ec14884b684db2f2c1ff8bc8813318fc04c422789ce0bca105cde3001603ea103c47104da0b3c47d89d91255053e1888e308137130c2b9845f09c615847ba86bb054a0d14102851305721b9c0a783f90136089c1038387163d05f6238877f0f3d019e0be820b03a63634277820b03a60a2406b8066851305f41e28471020e03947d8831e82fb082c079843d0db6191417386a300a6095c0be84711a123a3c0fd80cf002e0a241ed8fdf0786025c4f28db312410b9e10581d3048a0b9c06b801485cf041c1e88318848b27a4238420b822a1eec597820b0fe209141f38832848b1a8c12b84711fbe0912105c4310f9d045608a820b03aa224c42682e71b010c8e131825f07e90b9e37285ef05cd)))) (q (q (ReplayFast.packedGroup 6 0x1b942f790c11d2a03248138053036e19f42a181a91b6e3f2413a84db0a7506a62168e8f002e19f42ab854b0a8606dc05c84148323105c7ba86e50bde05c486040c981e6014c0db81910192082c45e419181e6014c0db829106b61b542428f7511aa0f6c46f40c9882e0fac02980c90e6a23541e483e501fe232473e88ec819313140db8233032215c47ba832d0dca094c2f7866112524304393872908f20d2444c8105035e115c41c851305720d1410281d704460322082c56d1e3604120b8c55d035206dc1058171035206dc0f94171835206dc10781710a26262c22b81ca841f0f9c0d441cb8ada072c1e68f1b08260da20e5c1a9036e072c105c3e71161072e0db81cb03e708840e9c3e7120d072e0fd856d09b606dc1f389071b02144c1b586e68353014c0db81851a7622f447984c3121a15dc11081a9134606bc26d818710c6080c273810508ae3d0c0188d6c835306dc02988bd121a264c20f8463077a17f20c3c67d0002391c06b8f4a824f00a408dc11b140200040c3411b9dfa15ac1ea82af076e0a640e54029821a00a477e88d707b62332014c0f30aba0f540db841f08c613040d48029023610cc34884851d4a3dd44568843024e1a2c4ce82e320d100a6079810d0aba0f5403d84dd03520e2c07984630982046c219866d0d6a35144ce8029091e138427381d303e6420c82d883e8353118c03d81a91c821c5c0e98338824f139c093418192da24ac3cd8820801f138c22f800e826b098c1308a15012a044412a897481d33b440d490ab01d1023e09a81a9147a3dfa01ec6950a160b2431981bd0c5605dc0cf86ad21ba045409c808f01322a4462986a7044a0bc401e40fd934e36dc1fa400981fa002205cc3a907a202e414b838280830604020420781a20d2c6db409b899a31a2023c5030135000e001804680e3140c03841f9a1a2011a0fbc20f008d07d66f9804683e7140c17c40918122011a084c109008d07260e48046813f140c04f41f1a1d2011a0f7cd99008d07ae1c78046829b053402341e5892e011a0e8c277008d06c60d88046804f009c02341c5955e011a0e0c409008d06ce7ae8046835b146402341a792ce011a0cdcaa3008d064e161804682e70ac4023416f94c6011a0b6d03d008d05a652b804682cb140c80141639022011a0afc287008d055e3a9804682ab3cb40234151a12e011a0a5c72b008d050685f8046826318d4023412f916e011a093d081008d04960d680468113022402341218a06210208cc1f3008d043e35b80468217383402341018bc6011a07ec511008d03ee27a804681e313cc02340ed89ae011a075c4d5008d039e269804681ab0d5c02340d1869a011a067c5dd008d031e2818482818b0d4c02340b18bce011a056c529008d02a61568398813702b404d83e707c221ba04dc047015202b41f387150e2639f443988390aca041c208884910ee026c80f40ad81520e1402980470e3202b444980b107d621e417e8e7d10c6103444740b191020f6c43c40ad9d8202a6029841510f20f9c1f2886c814b080c00b40a392120f2448d40098a960022048c5e1016102360b78164811715b41934083879e0ee203ec4c505a501e60b982de80d7031c24d4063879201f202fc1d11271011e02f825b008e0a742f2805f012201e403586db0c7a23c44938a2520a5014e12b80531d19017e045804700c6020c1e383c9011a3814051805f03c9028e02385df0539023603180cd008e1b546928e2d124d020e03180cd008e035411e40478106011c126808d0bbe04c2046c047049a018c1ed88da8107011c1268240808f01e4031808d0792011c4bb89ab036e028a023c08d008e018c1e483c70d46020c0f2404780c602341e483c7078a25a417f82d1008d028e47882511061024603c856511e10236045825b02960ea41e8810700ab109c05d80548117018c1f283db011625a46c289be81171a8c34e8952810f041c1768e830099020e46d81b704a2207203cc3e700c501be08382ed06aa0d3c016804c80d7018c70286291356029c503406380c601bc4eb406380d6257c74c892700f201ac09789cd12be21fc12c887502f615746a5865b0dbe018a035c6a300d501e603c806b80d6052a03cc06f077e275a037c06b07be26d2035c06b00f221d412a8d971cee3a3c06785430a96005c041836d07520f4405d806e8107096c03580791d8e21d203cc06b00f236144f54079924e23442b2806b00f2029c0db8a53042a205203cc92711a215941b6898f00f2278c2e283cb1e9a275a03cc92711a215946a689d71b0628c437384570c8a020c12589cc80d7257c74c80790d3a275c03586d51a4a1b5c346407992be27ac493852b11a1018e70285bb13ba1334031406b9c0a436c4ee8063814e263a02fc0a713e101561ca832b0e61013613d800104e9011e54f824d049e1f32021c56b075a0db42c48e650232038c25c40418146011a001c00100c609d428d8003008209947b183a500be015402681f1008607dc15582e1048a09bc1bf8a9a80c70104021861280bf0d7c0b640558082000c1d2800103ee07ac56e80bb09e60d44155866906661c7433580630a96342c068404f81e22faa026c5dd1be9000e000804d000607ac0fb804f11ba08e2027c04303ea08c4000804f03e207ac02a84711572081c59282211981015600082650086) (q (ReplayFast.packedGroup 6 0x440038093017a0b342058054800f02f40088007000200244ba806c800f024c00880130192168c1318db70622021403683b3019601744cc8fb1013a001c02084150912105c138860f05e503260498011002624e420a84030816015405bc5e5056603940558fb1006209c417b824d07ca232202ac0d901ae0dec18d8054812702f404980110546028c1e881350831028e0098938812700440264055807202f402a40879c621b5469286dd0d2a19e419f83cb09861c946a58e2d093212741e0814f06120574224404f8176364201cc093009e041c01c83d9006d00e601c88bd014602c42b28303049a00e404389ad016e07e43ff40b78072243411081ff0c763cfa051c3030072130c0ff8565049a189c4c9404f809e00e44c9803907b6266a027c093009e077c181804f03ca0f6c45984310dae2182027c303009e079445884310dae217a027c9890606048c05180b70bb2013c48383a10986056c45840b788a622c2051c30303de264448380b705ba22c2049c031012600e402980270012266c00080a301620134084861321b2065c05cc0c50159028e02980391336000448680a301721ffc0ea82db135a0c8c45e825104f902e616d801c812700e404980531325024e05180930072014c3ff8053007222f42b2801d078e032486080b88193014c004801d0b6a0f5c36e81230d420324514816a819300742c48053007224340048e471e3a150c84e83ad13523af404840a38072014c43140938072014c48680a3135a22f404986dd0c6600e4128829d07ae040409183ab20da26a2051c039117a07f4110830c812700e468988bc8073028c0498039003a02e608080968073028c0498027006200e41f080b90162013405d810921b2078205cc3e7131100e6049803907a200c405c83e110c102e601c83d101720f8448440b98126028c01c83c51e3a360c37285ef1cfe02e40ab82bb06fe0e0482040b9878a028c75c855b02760dfc0e240a981e2070201cc093004e00c405180e506323bfc05d82a50c2202c401c823e814b15ac2c4837281470f841f3836113120ea473e8ec101760e544c686b9132102862618166812f000c078816d023207ac0d9802d02be06b2049c30303a614ac10540918b4e098c2d6408787a2024202bc19b009901262be843a80630954004402781a6041c004800104d20fd40138057003a02ec06f80dd025623a411f8131004e02ec0048269020e015c00e800107ea0374474824904c2014c01880490f8e08643e84049844230f407a8c06804f041c00480d31e3a02ec02b801d04d200040998b23025a01240438027014e0592043c00901a63c7402b801d164609a40008086811b0f841ed80da810f07d4073813280af041c029803a8013021c004806100a602342168e8f04f209cc00b859d0176168c49c80570151023605180b9201a0184029829f1271002603080530012000c6db81748013021c04280b9011a0174747827904e6238c728818b208a39dc07d81cd00123db2046c0a3010f034c05c408580c202e406980531b6e09e2030c107014602e402e80870bca0184471808480c3023408380970142079c74780610125025e05c90a3011a02e404385e52146062c2da819500ba0cac0298e8f1cee155c04b80a4810f041c04340b99b2e10b4227903b017603da051c0bb0019025e0018db7007e078c0f4809305060b1414b8516811b435c2f2818b020e09cc0468230810f02ec15140618656283c11d40558cb203bc07c404f80c21634027806100a6015436b8e2b022e0a344a889010b1a0db402d821701e60e5c15081fd0166069202ac3db00c2130c36b805480c3091c1874055862e21da027d08508e10116449902512f100de08383d103a100c612a8066801b00340278b8a804f208c07a870c803b061400e81a701ae009a00ec1b7082e0324029801d006200dc49182f7008a430469d80550d8a190403081a31371018602989231cfa279c14f8e5510f10156029892320423d9422b810513c1011602989230db61914347902120ce115c4f381a321d500de0db84170192014c00e8031006e01540b8843d0db61a3c1f2804480ab0fac029892907920f9436e86db0cf21a3c18580ff00aa0a3448c90211eca115c08289c480ab041c4e583a907a2015201bc0531a7610f436e86db0cf21a3c1f28037008b243409182212042419c147403786160f6c02280ff13f500c602989ed07ca025c1ed877f08e2051c01b401d8192105c0db801d00c219f4747842d0a8607ec2a58557002e00c42778471020e02e404b844d0dce0f8c322892113223b8c6c3808680c3014c26182550002019c1fa8db70062021c4c8890b0afa36041a286e708ae04144d08061071a0b62043c4e509860f24490857d03fa360480f83450dd21b9c22b8ded0d2a1914082850b13be0bec22c82d9086a27941b282091e9a3b8c04b40319d02007e1f38920803b007412a81a8803b06a420b81911eea1b942f78e9512521b9c34786450dd21a5406490270ae2014c000801d1b6e007c810821f09b6061c7a582030061007e22b846908d60414438877d043e1dec03e81fd00a2068c2fd87a4803b105c37285ef21823a5449486e70d1e19143748695019206dc1fa80bb003a041c0888086803b028c00f801d0eee07f411080510346408403e8469028906a620b81911eea) (ReplayFast.packedGroup 6 0x1802009c013016d01160098044811b004c0464071802601c207ac013040d03be0098db681d7004c0a340e7802605f2071c013048501d600980748067004c01940df80260bda02cc01300b10376009847480bf004c02f40db8026183a06cc0131421034e0098de281a3004c4f440cf80261cda065c0130e69032600987068187004c44e40bd8026213a054c01304b90296009871a8147004c38c409f8026232204ec01312f1026e00989ec812f004c42140958026258a049c01311a902460098878811f004c4f340858026248a02ec01311d9015e00987d080a7004c419404980261ef2021c01310310106009880c807f004c417403b80261c22017c01313c100ae00988e6805300fc014802b002e00e2015c02f0ac600ac49486db0c7a0f9c009802900760074238802f1256237c41080410739005e2da83d501d603440b1812505d20a4c0c680168053004c015802907ce25b201dc013007500fe0098029007e010c4b6403f8026002400080310b6a00ac017842b008622042738049007234ec029859100ae20840c2856b07ca27043bf858902d602940488203007e038c047405780560b9401781770341014e018801d00a501260218009000200c46c6804900a7004c07e40498026010c495802f0062220400480011b1a20840bb89a70da227ec2c385b5085615ac01b88df00820db408f81131921010e1f3802b802600a401789db12b200c448d886f0092360437486a120462754015858f127100ae009802912b2246c0178049006221bc4ed8d810dd21a8481189d5008600240008d8d0056203a024c0130086276c0148959006221bc276891b0afa00bc26485630282203c85c88ca808700a44ac80310092007401380530202010c05d8fb10129014e009802912b2012400e891b005e158c4ed842b1d020f1405289388093004c01c89db00522564018886f09da00bc407817705ea232a021c02f0856040402b40298026010c01489db0a56232a014c01300860804017804900a6017408d8ea508e222040bd8d190caa1a3c0a68f6500510176009802f009213242b18d3b11be09342e086d51a4a1a1c0e7405380260124410824f02f200bc0218201046d01260218201046600bc00584710ac601240298ab9203e000c085803907920f8c3928ed31006190c29c4053809200bc2b18043001611c408d803907923a0404b4049805e158c021800b08e204041a3852b1d0201743e340438126004c495402f802600bc238804312ca27d4018801d10f60aec276837711ad010e009802f08e21574021892b11be01244b6824d00a6043401c84cd1c1601de0fe82211dd1014e021804908e2004c2ae81808093004c021803708e21574018801d1102208402089db013e029c01c809b0dba10040a889fa8087010c1f388ca808711c42b8855d008609340ff84548087004c01b856d08e2010c02488fb00a600e426c810d027e4444167405391f615b468386db0d1e04fc810821d01cd012623885710ada1574018908d01ce029c01c84cd1a0e355436d84ed027e212a021c251010a00741f3880e8083004c8574037802624e2017c03700820a2c26d8043030a002400081ab1e9604a403b8073002e0a2401740438152010c02080490386014c042852b01270f9c48d408587ce2562029c89b114a23640298e8100bb046c14840539b021b9432986890dd20804261852f024e00e4465829106c60c7411a8f828093004c1ee80430092119448840498aca02a4021857b07c6423412689588087004c4fb801311be159402084db0152130c2c889db00a6012401c82e500ba25b412684910b82220436e81e31d4619e40bf804280bb16443bf85890ad216d40b58203001200fc00080911aae40247a5901300e611da024c01311be06dc752830112d9010600980a909861644020804911be2084128805d006222040ee84e702ee276c0298eaf0dba348c1a0803880bb004c02488df104202a44b68f3f0cb609aa029c013068234ea024c049015213940298ab900ba159480f405d8f8e28d445240538092010405485910062360437486e50c6617bc02987c7107641b40e188d880a7344c21e8341047d012600980a90b2224ac12484071136012401881bb1095012600980a91256139400288fa8083004c054804112560924488889b0af6014a020c0a9008215f402488c1066e15948464049808201241f1880e809302a4272857d098628d402988a50062360441d86e902ee075402486330372115c836813715ee2362029c56504a24232020c01313ed00de00989d307ce27d2009c013006e017402081ef08e1010602e8013006e16cc02080cf00a6021404988cb12b209340d186430ca61944753886f101e09640d8409387ca0102042c0130082017401b818e8083004c0f2804100ba004c01b88c08083021402e8013006e0104029894c8083093402040858026079202dc22100b5017602e801300a6033c00183df03ca042c01c83cb07b621944a584cd092222fa02ec013019e38ca02dc577027a37da020c013019e0a72009c0130082014c05d843912ea02aa009c0410422010406980c3002602f2020c2470082014c02d805d049a0f7c1ed88be80bb014c1ef83db1295016e02d824d129a0f944ac405b91820f944654055849a233a020c36d0b1a38ac02d8dd8802716347fc40078146))) (q (q (ReplayFast.packedGroup 6 0xa72004c00907e600a2004c001009a000c0028009015a436403c40098002000c0268279017604d2002c0010006002c0568005075a00440b780090099002e00283ad00221694026400981aa00b2002c0010ad6000c00283750012040c6dd81c905aa0222004c02907e600040b9400580520fb4000856b0006040c0e4819309020222000c00500020b6c003c3db0051000600481dd000e000400980910086024c0ea902b00ca00bc36e80a7044e00e2004c0010026010c1288092800f00c4000801301a6001400c829d0bca00da000c0050236001c01480090002004c005800f08620f6c04a400f87b60242005c007005200e40048001036a0f6c2b28013003e0252004c013000e00240144001800e00a4009800100130f6c0494001836e00c400d800b0aca10f436e8679008e001c01480390986139c0a784571dbe001c014833f001200040058013000a0f6c00a808f00d201cc1838305005e0a142b482ea8017002c007401f849a021c042401b800e00da006c00d0129002e1e5800a80333b04002401387c2003a003c0070009003e0028029000f041c2f28019000a1794003806e801b02448128092801702dc01c40058036003401883e7000a2584002801f0dca1a5c0794005803600340028ea50072105c00780130016007c37285ef218211e402540139d4a00e40188023218206bc272801300421ba437390350c8a229c13f821e804700c436a8485004336040104005882e006c00680051eea1b942f78cd5006200f2010c3e711f1001620b800d0062006c2728021000a008c66a86d5090a36044804021801a00c43f8801f0dca1a5c3e7400d882e02ec0078107004a008400f86e50bde43041e2822f00020032012c01b003e1b942f78cd50056045c126802501e500ae00e83e70f6d009600d81170016093441a40218036007c37486e50d2a17bc66a802b006a00cc00e83e7004205840508457082a087476f80548043130c00d801f0dd21a5437285ef19aa00ac01284e5006a00cc1f3801d0c6600fc010803a804b139405f846b0a2500860128021037e05ec3a5403f80360f9c00e8749049a002c38f403b8036007c37285ef218200d401980b700720cf417d86e90d2a01f400e8cd5005615c4373868f001e041c1f58159007e141401d403f803615c4261800f020e0d1462c8c570d36115c629837b165500d600d801f0dca17bc66a802b0ae21b9c34786e90d2a18cc31584e50986003c08383eb1a26067c0ea86ad21ba11f40de850b02a60204234809918ae1a6c62980c101762f92019c4c3001e00d401990250e9900f61f3835c806700d400f86e50bde335401580330f8100ee289821b015209ca01ac01b003e1b942f78cd500561b9c3478645001e0fac124803507ce075c2b886fb0df21f1436981a304fe088423480b5028900d600d801f0dca17bc66a802b0dd21a8412490b5001e01842b886e70d1e1a5431984e50986041c1f58345037a142c191845708d60f9c37c88130132314c595828d000d00ae00d811500560f9c40b402b803600741f383a312c1007e00d8d811eea007a00dc01b006201c400d803101b6105c261802b049a3ca473886db019a18f406f820c8057003c00d8031009e105c1f580cb01861e6c02b8ea50072024c1f283c9013e03fc146805c8037003c08380350036027403380eb00c20c8c026401b882e011400e801b012e015c049803b0d6a1b6c23e8929005600e201dc01b001e0114049801d00ae018404b81d50646030c06780cb020e000420b868f00761b744948039005611f4358862f21ba01fc041805e8057115c2318d5f005500ee00781d5066a15dc27384c3020e0fac31986950d5a11f42858139007a026462e401b801e01140308001003a105c083801b0146029405e80dd009202441108cd5053a077436d836f04c61a643478cb318c6330c1b390210f4a07640ed806a80370004261800f020e0fac273803b02ee07546898251064606740e38c550dba1b6c659801b023a18cc34a868f0b2606f404c850a80770fac12480430442395401f803b125200e402086490d9e40847b280e08083068c73e8040807707f411085770076032436e86db0d2a191434781a31bee40843d280511eca010409c8469073e17ec15d808b00fa00e2022c071006b105c261800f046603640228035012e02bc0198efd00b200e201ac4c3204a093479480bd006a1b6a022c04501e501662ae84c309ce40940bd8093019a018a027c0e30139012e0d7821e806b158403b400f81de00a40468035004e00a41ef83e107b603bc02c80d100ea15742618edf011e138c22f814f1a0600e41f780b7084a003a01ac02907c20f6c077803507da0e7c003828d011e0134068845f1cd604841f88c8a806b00a4077808c802702dc01c8013079600a2009c1f1078a02dc0598013055200d4003810704760d3c06b8975009603a4054800c806b041c1d4804f04760c841ca8325006a0ca41a18a3d1ef5004e08380b3078a039407a81af0296004c73e8411018e02aa009c1f1000e004c03640f581520afa036c1070475004e0598107078a07c400382d700da04d416684150025031e063814307f6093414040b7878a01ec0db80b703da3ff478b8ea5023602a407a8274816f06dc03d83c5016e0994072810d148a114205bc4dd00f60f140c4831f052a) (ReplayFast.packedGroup 3 0x36018800f0051002600480078002001408080030022001c01c8ea502aa01ec0c1810f02d204bc84e8fe8800f000400880ed001600140808029099a001c04a809b1d2a1b6c31e800d0126037c0a487c28023002c0038001000a0404042809501360a6c021400b87c200a2004c0390002005a002c00500520024005800101e20f6c1f0804300ea06ca005c009004e00a415a83db07c20252004c005009a184c0008009000a105c19d8003021600e401483cb0016007414e83f51c5e1b7433c801107c20f6c021401184a206644f983e10125002e000804d0012000c13c81350002013400480d501e200a41d881b30842)) (q (ReplayFast.packedGroup 1 0x7dc0838f070099001601b8001000a04040058007003a002404d8053065e039a004c00b0052002474a86db0c8a001c00683db051a0214049805b011d) (ReplayFast.packedGroup 0 0x8005000e000c05880b8800f001400080c50162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23086 : (runProg 6 (evenMask 217) (s23086,get4 s23086 0) p23086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h47 h62 h64 h74 h78 h91 h94 h96 h103 h106 h109
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s23086 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5157 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u57 Z1248 57),Z5851,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2491,(R Z7239 u31 31),Z2491,Z2491⟩,Z3372⟩,⟨⟨(R u15 Z289 15),Z5297,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u65 Z1700 65),Z6266,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2710,Z7475,Z2710,Z2710⟩,Z3726⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5428 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1942,(R Z6538 u94 94),Z1942,Z1942⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7848 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z4163⟩,⟨⟨(R u117 Z1053 117),Z5675,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6901,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,(R u57 Z3014 57),(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5177,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1398,(R Z5990 u94 94),Z1398,Z1398⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3491⟩,⟨⟨(R u68 Z366 68),(R Z5331 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1765,Z6318,Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z7576,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3789⟩,⟨⟨Z885,(R (R Z5485 u91 91) u109 109),Z885,Z885⟩,⟨Z1975,Z6622,Z1975,Z1975⟩,Z2906,(R (R Z4256 u90 90) u91 91)⟩,⟨⟨Z1100,Z5695,Z1100,Z1100⟩,⟨Z2248,Z6930,Z2248,Z2248⟩,Z3096,Z4676⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5204 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1485,Z6070,Z1485,Z1485⟩,⟨Z2611,(R (R Z7361 u64 64) u94 94),Z2611,Z2611⟩,Z3572⟩,⟨⟨(R u4 Z554 4),(R Z5383 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1831 4),Z6374,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2754 53),(R (R Z7688 u31 31) u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3840⟩,⟨⟨(R Z964 u91 91),Z5525,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2046,Z6694,Z2046,Z2046⟩,(R u121 Z2933 121),(R Z4349 u91 91)⟩,⟨⟨Z1160,Z5801,Z1160,Z1160⟩,⟨(R u47 Z2308 47),(R (R Z7008 u31 31) u64 64),(R u47 Z2308 47),(R u47 Z2308 47)⟩,(R u62 (R Z3183 u61 61) 62),(R Z5074 u90 90)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5251,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1638 96),Z6202,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2672,(R Z7433 u64 64),Z2672,Z2672⟩,Z3603⟩,⟨⟨(R u78 Z693 78),(R Z5403 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1865,Z6450,Z1865,Z1865⟩,⟨Z2806,(R Z7764 u94 94),Z2806,Z2806⟩,Z3880⟩,⟨⟨(R u68 Z999 68),(R Z5563 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2076,Z6787,Z2076,Z2076⟩,(R u57 Z2950 57),Z4487⟩,⟨⟨(R Z1208 u32 32),(R Z5827 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z7186,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3307,(R Z5099 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5161,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1299,Z5861,Z1299,Z1299⟩,⟨Z2496,(R (R Z7248 u31 31) u94 94),Z2496,Z2496⟩,Z3378⟩,⟨⟨(R u4 Z335 4),Z5302,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1734 u42 42),Z6286,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2716,(R Z7485 u64 64),Z2716,Z2716⟩,Z3735⟩,⟨⟨(R u96 Z804 96),(R Z5447 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1948,(R Z6554 u94 94),Z1948,Z1948⟩,(R Z2881 u64 64),Z4187⟩,⟨⟨(R u117 Z1062 117),(R Z5680 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u47 Z2194 47),(R Z6907 u94 94),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u121 Z3028 121),(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5182,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1415 u32 32),Z6010,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7295,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3530⟩,⟨⟨(R u68 Z377 68),(R Z5336 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u103 Z1792 103),Z6330,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u117 Z2741 117),(R (R Z7588 u31 31) u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3801⟩,⟨⟨Z897,(R Z5491 u91 91),Z897,Z897⟩,⟨(R u103 Z2009 103),Z6646,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2910,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R Z1123 u94 94),Z5701,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2269 106),(R Z6936 u94 94),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3100,Z4708⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5214 u91 91) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1498 u94 94),Z6086,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2635,(R Z7394 u64 64),Z2635,Z2635⟩,Z3579⟩,⟨⟨(R u4 Z566 4),(R Z5389 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1837 4),Z6394,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7704 u31 31) u64 64),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3860⟩,⟨⟨(R Z969 u91 91),Z5531,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2057 103),Z6716,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u121 Z2937 121),(R Z4389 u109 109)⟩,⟨⟨Z1176,Z5808,Z1176,Z1176⟩,⟨(R u62 Z2356 62),(R Z7026 u64 64),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3246,(R Z5082 u90 90)⟩⟩,⟨⟨⟨Z228,Z5280,Z228,Z228⟩,⟨(R u96 Z1642 96),Z6218,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2683,(R (R Z7444 u31 31) u94 94),Z2683,Z2683⟩,Z3633⟩,⟨⟨(R u15 Z707 15),(R Z5408 u90 90),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u117 Z1907 117),Z6470,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),(R Z7787 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3884⟩,⟨⟨(R u68 Z1008 68),Z5568,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2100 57),Z6800,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2974 121),Z4512⟩,⟨⟨(R u96 Z1216 96),(R Z5832 u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z7192 u94 94),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,(R Z3311 u126 126),(R Z5107 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5166 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1313 u10 10),Z5954,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2500,(R Z7263 u31 31),Z2500,Z2500⟩,Z3385⟩,⟨⟨(R u4 Z345 4),Z5309,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1741,Z6301,Z1741,Z1741⟩,⟨(R u53 Z2722 53),(R Z7502 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3775⟩,⟨⟨(R u65 Z843 65),(R Z5474 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1961,(R Z6580 u31 31),Z1961,Z1961⟩,Z2896,Z4200⟩,⟨⟨Z1076,(R Z5684 u109 109),Z1076,Z1076⟩,⟨Z2224,Z6915,Z2224,Z2224⟩,Z3052,Z4653⟩⟩,⟨⟨⟨(R u4 Z150 4),Z5189,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),Z6034,(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨Z2581,Z7303,Z2581,Z2581⟩,Z3539⟩,⟨⟨(R u1 Z401 1),(R (R Z5355 u90 90) u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1805,Z6342,Z1805,Z1805⟩,⟨(R u117 Z2745 117),(R Z7632 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3826⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z5496 u91 91),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6658,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u57 Z2918 57),(R Z4293 u90 90)⟩,⟨⟨(R Z1127 u94 94),(R Z5790 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2276,Z6944,Z2276,Z2276⟩,Z3104,(R Z5057 u90 90)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5226,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u62 Z1518 62),Z6174,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2662,(R Z7422 u64 64),Z2662,Z2662⟩,Z3589⟩,⟨⟨(R (R (R Z651 u73 73) u79 79) u109 109),(R (R Z5393 u90 90) u109 109),(R (R (R Z651 u73 73) u79 79) u109 109),(R (R (R Z651 u73 73) u79 79) u109 109)⟩,⟨(R u68 Z1853 68),(R Z6410 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),Z7721,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3866⟩,⟨⟨(R u4 Z978 4),Z5554,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2062 103),(R Z6755 u31 31),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z2941 121),Z4396⟩,⟨⟨Z1180,Z5815,Z1180,Z1180⟩,⟨(R u106 (R u78 Z2387 78) 106),Z7173,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,(R Z3261 u111 111),(R Z5087 u90 90)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z5286 u109 109),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1652 96),Z6234,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2693,(R Z7456 u31 31),Z2693,Z2693⟩,Z3644⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z5414 u90 90),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1926,(R Z6490 u64 64),Z1926,Z1926⟩,⟨(R u117 Z2834 117),(R Z7807 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R Z4127 u90 90)⟩,⟨⟨(R u68 Z1015 68),Z5574,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2123 121),Z6831,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3000 57),Z4604⟩,⟨⟨(R u96 Z1223 96),Z5839,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u47 Z2458 47),Z7200,(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3337,Z5112⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5171 u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1367 u31 31),Z5974,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2504 u111 111),(R Z7277 u64 64),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3470⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5319 u90 90) u91 91) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u106 Z1749 106),(R Z6310 u94 94),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2729 53),(R Z7525 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3783⟩,⟨⟨(R u65 Z854 65),(R Z5480 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,(R (R Z6598 u31 31) u64 64),Z1971,Z1971⟩,Z2902,Z4249⟩,⟨⟨Z1090,Z5690,Z1090,Z1090⟩,⟨Z2239,(R Z6922 u94 94),Z2239,Z2239⟩,(R Z3074 u64 64),Z4660⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5200 u90 90) u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6050,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2605,(R Z7331 u64 64),Z2605,Z2605⟩,Z3550⟩,⟨⟨Z517,(R Z5359 u90 90),Z517,Z517⟩,⟨(R u4 Z1822 4),Z6354,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),(R (R Z7643 u31 31) u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3830⟩,⟨⟨Z922,(R Z5505 u91 91),Z922,Z922⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6672 u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u57 Z2928 57),(R Z4312 u90 90)⟩,⟨⟨(R Z1151 u31 31),(R Z5795 u109 109),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2285,(R Z6983 u31 31),Z2285,Z2285⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),Z5067⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5232,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1588 96),Z6186,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2667,Z7426,Z2667,Z2667⟩,Z3595⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R Z5398 u90 90),(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u68 Z1860 68),Z6434,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2785 117),(R Z7742 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3875⟩,⟨⟨(R u4 Z986 4),(R Z5559 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2067,(R Z6763 u64 64),Z2067,Z2067⟩,(R u121 Z2945 121),Z4420⟩,⟨⟨Z1195,(R Z5820 u109 109),Z1195,Z1195⟩,⟨(R u47 Z2404 47),(R Z7179 u31 31),(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R u96 Z3297 96),(R (R Z5094 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u78 Z269 78),(R Z5291 u109 109),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6253 u94 94),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2705,Z7462,Z2705,Z2705⟩,Z3675⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z5423 u91 91) u109 109),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1933,Z6518,Z1933,Z1933⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7832 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R Z4157 u109 109)⟩,⟨⟨(R u53 Z1032 53),Z5585,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 (R u74 Z2175 74) 106),(R (R Z6847 u64 64) u94 94),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,(R u57 Z3010 57),(R Z4624 u109 109)⟩,⟨⟨Z1231,Z5844,Z1231,Z1231⟩,⟨Z2465,(R Z7226 u64 64),Z2465,Z2465⟩,Z3353,Z5131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5158,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u121 Z1279 121),Z5854,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2492,Z7243,Z2492,Z2492⟩,Z3373⟩,⟨⟨(R Z304 u39 39),Z5298,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1706,Z6270,Z1706,Z1706⟩,⟨Z2713,(R Z7478 u64 64),Z2713,Z2713⟩,Z3727⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5430 u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1945,(R Z6542 u94 94),Z1945,Z1945⟩,⟨Z2859,(R Z7851 u64 64),Z2859,Z2859⟩,Z4164⟩,⟨⟨(R u117 Z1056 117),Z5676,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2183 106),Z6902,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 Z3015 57),(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5178,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1403,Z5998,Z1403,Z1403⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7288,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3493⟩,⟨⟨(R u68 Z367 68),(R (R Z5332 u90 90) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1787 u39 39),Z6322,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2738 117),(R Z7579 u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3792⟩,⟨⟨Z887,(R (R Z5487 u91 91) u109 109),Z887,Z887⟩,⟨Z1976,(R Z6626 u64 64),Z1976,Z1976⟩,Z2907,(R Z4265 u90 90)⟩,⟨⟨Z1101,Z5697,Z1101,Z1101⟩,⟨(R Z2264 u42 42),(R Z6931 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3097,Z4692⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5207 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1495 u94 94),Z6074,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2613,(R (R Z7369 u31 31) u64 64),Z2613,Z2613⟩,Z3574⟩,⟨⟨(R u4 Z555 4),(R Z5385 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1833 4),Z6378,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7693 u94 94),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3854⟩,⟨⟨Z966,Z5526,Z966,Z966⟩,⟨(R Z2052 u39 39),(R Z6698 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2934 121),(R Z4368 u91 91)⟩,⟨⟨Z1161,Z5802,Z1161,Z1161⟩,⟨(R Z2320 u61 61),(R Z7015 u64 64),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3211,(R Z5076 u90 90)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5257,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1639 96),Z6206,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2677,(R Z7434 u94 94),Z2677,Z2677⟩,Z3613⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R Z5404 u90 90),(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨Z1871,(R Z6454 u94 94),Z1871,Z1871⟩,⟨(R u53 Z2807 53),(R Z7782 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3881⟩,⟨⟨(R u68 Z1002 68),(R Z5565 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2082,Z6789,Z2082,Z2082⟩,(R u62 (R u57 Z2951 57) 62),Z4488⟩,⟨⟨(R u96 Z1210 96),(R Z5828 u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u47 Z2413 47),(R Z7187 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,(R u96 Z3308 96),(R Z5101 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5162,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1310,Z5865,Z1310,Z1310⟩,⟨Z2497,(R (R Z7256 u64 64) u94 94),Z2497,Z2497⟩,Z3380⟩,⟨⟨(R u4 Z339 4),Z5303,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1735,(R Z6292 u64 64),Z1735,Z1735⟩,⟨Z2717,(R Z7488 u64 64),Z2717,Z2717⟩,Z3739⟩,⟨⟨Z811,(R Z5451 u91 91),Z811,Z811⟩,⟨Z1949,(R Z6562 u94 94),Z1949,Z1949⟩,(R Z2883 u64 64),Z4188⟩,⟨⟨(R u117 Z1064 117),(R Z5681 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u47 Z2196 47),(R Z6908 u31 31),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u121 Z3036 121),Z4649⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5183,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1419 u32 32),Z6014,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2560,Z7296,Z2560,Z2560⟩,Z3531⟩,⟨⟨(R u68 Z378 68),(R Z5337 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u103 Z1796 103),Z6332,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2742 117),(R (R Z7604 u31 31) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3806⟩,⟨⟨Z903,(R Z5493 u91 91),Z903,Z903⟩,⟨(R u103 Z2010 103),(R Z6650 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2911,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨(R Z1124 u94 94),Z5704,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u106 Z2270 106),(R Z6937 u31 31),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3101,Z4719⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R Z5215 u91 91),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1505,Z6094,Z1505,Z1505⟩,⟨Z2639,(R Z7397 u64 64),Z2639,Z2639⟩,Z3583⟩,⟨⟨Z599,(R (R Z5390 u90 90) u109 109),Z599,Z599⟩,⟨(R u4 Z1838 4),(R Z6398 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),Z7706,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3861⟩,⟨⟨Z970,(R Z5551 u109 109),Z970,Z970⟩,⟨(R u103 Z2058 103),Z6719,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2938 121),(R Z4391 u109 109)⟩,⟨⟨Z1177,Z5810,Z1177,Z1177⟩,⟨(R u62 Z2362 62),(R Z7030 u64 64),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R Z3258 u111 111),(R Z5083 u90 90)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z5282,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1649 96),Z6226,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2684,(R Z7447 u94 94),Z2684,Z2684⟩,Z3635⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5409 u90 90),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6474,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2819 53),(R (R Z7790 u31 31) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3954⟩,⟨⟨(R u68 Z1010 68),Z5569,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2102 57),(R Z6805 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u106 Z2975 106) 121),(R Z4592 u109 109)⟩,⟨⟨(R u96 Z1217 96),(R Z5834 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2454,(R Z7193 u31 31),Z2454,Z2454⟩,Z3317,Z5108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5167 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1349,Z5962,Z1349,Z1349⟩,⟨(R Z2501 u111 111),(R (R Z7264 u31 31) u64 64),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3388⟩,⟨⟨(R u4 Z346 4),Z5311,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u106 Z1743 106),Z6302,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2724 53),(R Z7511 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3776⟩,⟨⟨(R u65 Z845 65),(R Z5475 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1962,(R Z6582 u31 31),Z1962,Z1962⟩,Z2898,(R Z4221 u109 109)⟩,⟨⟨Z1081,(R Z5686 u109 109),Z1081,Z1081⟩,⟨(R Z2236 u111 111),(R Z6916 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3061,Z4655⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5191,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1447,Z6038,Z1447,Z1447⟩,⟨Z2582,Z7305,Z2582,Z2582⟩,Z3540⟩,⟨⟨Z493,(R Z5356 u90 90),Z493,Z493⟩,⟨(R u103 Z1808 103),(R Z6346 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2747 117),(R Z7633 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3827⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5498 u91 91),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u103 Z2026 103),Z6660,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2920 57),(R Z4296 u90 90)⟩,⟨⟨(R Z1128 u94 94),(R Z5791 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2279 106),(R Z6945 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u121 (R u117 Z3142 117) 121),(R Z5058 u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5227 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6176,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2663,Z7423,Z2663,Z2663⟩,Z3591⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z5394 u90 90) u109 109),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u68 Z1854 68),(R Z6414 u31 31),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2780 117),(R Z7729 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3868⟩,⟨⟨(R u4 Z980 4),Z5555,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2064 103),Z6756,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u121 Z2942 121),Z4408⟩,⟨⟨Z1182,(R Z5817 u109 109),Z1182,Z1182⟩,⟨(R u78 Z2389 78),Z7176,(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R Z3263 u111 111),(R Z5088 u91 91)⟩⟩,⟨⟨⟨(R u78 Z262 78),(R Z5287 u109 109),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6236,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2694,(R Z7457 u31 31),Z2694,Z2694⟩,Z3647⟩,⟨⟨(R u15 Z716 15),(R Z5416 u90 90),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1928,(R Z6494 u94 94),Z1928,Z1928⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7814 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,(R Z4128 u90 90)⟩,⟨⟨(R u68 Z1016 68),Z5576,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6833,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,(R u57 Z3001 57),Z4620⟩,⟨⟨Z1224,Z5840,Z1224,Z1224⟩,⟨(R u47 Z2459 47),(R Z7201 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3341,Z5114⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5172,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1394,Z5978,Z1394,Z1394⟩,⟨(R Z2505 u111 111),Z7279,(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3471⟩,⟨⟨(R u4 Z353 4),(R (R Z5320 u90 90) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u106 Z1752 106),(R Z6312 u94 94),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2732 53),(R Z7529 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3784⟩,⟨⟨Z864,(R (R Z5481 u91 91) u109 109),Z864,Z864⟩,⟨Z1972,Z6602,Z1972,Z1972⟩,Z2903,Z4251⟩,⟨⟨Z1093,Z5692,Z1093,Z1093⟩,⟨(R Z2240 u111 111),(R Z6923 u31 31),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3075 u64 64),Z4664⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5201 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1471 u31 31) u61 61),Z6054,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2607,(R Z7342 u64 64),Z2607,Z2607⟩,Z3563⟩,⟨⟨(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R Z5360 u90 90),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91)⟩,⟨(R u4 Z1825 4),Z6358,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),(R Z7646 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3833⟩,⟨⟨Z926,(R Z5507 u91 91),Z926,Z926⟩,⟨Z2030,Z6674,Z2030,Z2030⟩,(R (R u57 Z2929 57) u61 61),(R Z4313 u91 91)⟩,⟨⟨(R Z1153 u31 31),Z5796,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2293 u76 76),(R Z6991 u64 64),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z5070⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5234,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1594,Z6190,Z1594,Z1594⟩,⟨Z2668,Z7429,Z2668,Z2668⟩,Z3596⟩,⟨⟨(R u78 Z687 78),(R Z5399 u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u68 Z1862 68),Z6442,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2786 117),(R Z7755 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3876⟩,⟨⟨(R u4 Z987 4),(R Z5560 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2070,(R Z6778 u64 64),Z2070,Z2070⟩,Z2946,Z4480⟩,⟨⟨Z1198,(R Z5822 u109 109),Z1198,Z1198⟩,⟨(R u47 (R u15 Z2405 15) 47),Z7180,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3298,(R Z5095 u91 91)⟩⟩,⟨⟨⟨(R u78 Z274 78),Z5292,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6254 u94 94),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2706,Z7464,Z2706,Z2706⟩,Z3690⟩,⟨⟨Z758,(R Z5424 u91 91),Z758,Z758⟩,⟨Z1935,Z6526,Z1935,Z1935⟩,⟨(R u117 Z2845 117),(R Z7836 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4159 u109 109)⟩,⟨⟨(R u53 Z1038 53),(R Z5672 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z6862 u64 64),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,(R u57 Z3011 57),(R Z4625 u109 109)⟩,⟨⟨Z1235,Z5846,Z1235,Z1235⟩,⟨Z2467,(R Z7228 u94 94),Z2467,Z2467⟩,Z3355,Z5132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5159,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),Z5856,(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨Z2494,Z7244,Z2494,Z2494⟩,Z3375⟩,⟨⟨(R Z328 u79 79),Z5299,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1712,Z6274,Z1712,Z1712⟩,⟨Z2714,(R Z7482 u64 64),Z2714,Z2714⟩,Z3729⟩,⟨⟨(R u78 Z799 78),(R Z5445 u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1946,(R Z6546 u94 94),Z1946,Z1946⟩,Z2878,Z4169⟩,⟨⟨(R u117 Z1058 117),Z5677,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2189,Z6904,Z2189,Z2189⟩,(R u121 Z3026 121),(R Z4637 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5179,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1404,Z6002,Z1404,Z1404⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7289 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩,⟨⟨(R u68 Z372 68),(R Z5333 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1788 u39 39),Z6326,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2739 117),Z7586,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3794⟩,⟨⟨Z888,(R Z5488 u91 91),Z888,Z888⟩,⟨(R u103 Z2004 103),Z6634,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2908,(R Z4267 u90 90)⟩,⟨⟨Z1114,Z5698,Z1114,Z1114⟩,⟨Z2267,Z6934,Z2267,Z2267⟩,Z3098,Z4693⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5208 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1496 u94 94),Z6078,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2623,Z7386,Z2623,Z2623⟩,Z3575⟩,⟨⟨(R u4 Z563 4),(R Z5386 u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1834 4),Z6382,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),(R (R Z7696 u64 64) u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3858⟩,⟨⟨(R Z967 u91 91),Z5528,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2053 u39 39),(R Z6700 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z2935 121),Z4376⟩,⟨⟨Z1163,Z5806,Z1163,Z1163⟩,⟨Z2348,(R Z7021 u64 64),Z2348,Z2348⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z5080 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5277 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1640 96),Z6210,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2678,Z7439,Z2678,Z2678⟩,Z3620⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5405 u90 90),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u53 Z1879 53),(R Z6458 u31 31),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2808 53),(R Z7783 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3882⟩,⟨⟨(R u68 Z1004 68),Z5566,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2083,(R Z6792 u64 64),Z2083,Z2083⟩,(R u62 (R u57 Z2953 57) 62),Z4493⟩,⟨⟨Z1212,(R Z5829 u109 109),Z1212,Z1212⟩,⟨(R u47 (R u15 Z2414 15) 47),Z7190,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,(R u96 Z3309 96),Z5103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5164,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1311 u10 10),Z5867,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2498,(R Z7257 u31 31),Z2498,Z2498⟩,Z3382⟩,⟨⟨(R u4 Z340 4),Z5304,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1736 u42 42),Z6294,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2718,(R Z7500 u64 64),Z2718,Z2718⟩,Z3746⟩,⟨⟨(R u1 Z814 1),(R Z5453 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1950,(R (R Z6566 u64 64) u94 94),Z1950,Z1950⟩,(R Z2884 u64 64),(R Z4189 u90 90)⟩,⟨⟨(R u117 Z1067 117),(R Z5682 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2198,Z6912,Z2198,Z2198⟩,(R u121 Z3037 121),Z4651⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5184,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1420 u32 32),Z6022,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2576,(R Z7297 u94 94),Z2576,Z2576⟩,Z3534⟩,⟨⟨(R u68 Z379 68),(R Z5339 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u103 Z1802 103),Z6334,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2743 117),(R Z7626 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3809⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z5494 u91 91),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u103 Z2013 103),Z6654,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u57 Z2914 57),(R Z4285 u90 90)⟩,⟨⟨Z1125,Z5706,Z1125,Z1125⟩,⟨(R u106 Z2271 106),Z6941,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3102,Z4720⟩⟩,⟨⟨⟨Z175,(R Z5219 u91 91),Z175,Z175⟩,⟨(R u62 Z1507 62),(R Z6098 u64 64),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2660,Z7405,Z2660,Z2660⟩,Z3585⟩,⟨⟨(R u15 Z615 15),(R (R Z5391 u90 90) u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u68 Z1848 68),Z6402,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7708,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,Z3862⟩,⟨⟨(R u4 Z973 4),Z5552,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2059 103),(R Z6730 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2939 121),(R Z4392 u109 109)⟩,⟨⟨Z1178,Z5811,Z1178,Z1178⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7033 u64 64),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,Z3259,(R Z5084 u90 90)⟩⟩,⟨⟨⟨(R Z250 u14 14),Z5284,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1650 96),(R Z6230 u64 64),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2690,(R (R Z7452 u64 64) u94 94),Z2690,Z2690⟩,Z3641⟩,⟨⟨(R u15 Z710 15),(R Z5411 u90 90),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6478,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2821 53),(R (R Z7793 u31 31) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3970⟩,⟨⟨(R u68 Z1012 68),Z5571,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6817 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 (R u106 Z2980 106) 121),Z4596⟩,⟨⟨(R u96 Z1219 96),(R Z5836 u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u47 Z2455 47),Z7197,(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3319,Z5109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5168 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1363 u31 31),Z5966,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2502 u111 111),Z7266,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3422⟩,⟨⟨(R u4 Z347 4),(R (R Z5313 u90 90) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1744,Z6306,Z1744,Z1744⟩,⟨(R u53 Z2725 53),(R Z7513 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩,⟨⟨(R u65 Z849 65),(R Z5477 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,(R Z6588 u31 31),Z1963,Z1963⟩,Z2900,(R Z4223 u109 109)⟩,⟨⟨Z1087,Z5687,Z1087,Z1087⟩,⟨(R Z2237 u111 111),Z6917,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3072,Z4656⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5193 u90 90) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1455,Z6042,Z1455,Z1455⟩,⟨Z2585,(R Z7306 u64 64),Z2585,Z2585⟩,Z3546⟩,⟨⟨(R u15 Z499 15),(R Z5357 u90 90),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1815,(R Z6348 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R Z7634 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3828⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R Z5500 u91 91),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6666,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u57 Z2922 57),(R Z4309 u90 90)⟩,⟨⟨Z1129,(R Z5792 u109 109),Z1129,Z1129⟩,⟨(R u106 Z2280 106),(R Z6958 u64 64),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u121 (R u117 Z3149 117) 121),Z5064⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5228,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1581 96),Z6178,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2665,(R Z7424 u94 94),Z2665,Z2665⟩,Z3593⟩,⟨⟨(R u78 Z680 78),(R (R Z5396 u90 90) u109 109),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u68 Z1857 68),Z6426,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2782 117),(R (R Z7737 u31 31) u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3873⟩,⟨⟨(R u4 Z982 4),Z5556,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2065 103),Z6758,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u121 Z2943 121),Z4412⟩,⟨⟨Z1186,(R Z5818 u109 109),Z1186,Z1186⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7177,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3295,(R Z5090 u91 91)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z5288 u109 109),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6238,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2703,(R Z7459 u31 31),Z2703,Z2703⟩,Z3649⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5419 u91 91),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1929,(R Z6498 u31 31),Z1929,Z1929⟩,⟨(R u117 Z2836 117),(R Z7826 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4135⟩,⟨⟨Z1023,Z5580,Z1023,Z1023⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6835,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,(R u57 Z3002 57),(R Z4621 u109 109)⟩,⟨⟨(R u96 Z1226 96),Z5842,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u47 Z2461 47),(R Z7214 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3351,Z5129⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5174,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1396,Z5982,Z1396,Z1396⟩,⟨Z2506,Z7281,Z2506,Z2506⟩,Z3472⟩,⟨⟨(R u68 Z361 68),(R (R Z5326 u90 90) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u106 Z1755 106),(R Z6314 u31 31),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2735 53),(R (R Z7530 u64 64) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3786⟩,⟨⟨Z875,(R (R Z5482 u91 91) u109 109),Z875,Z875⟩,⟨Z1973,Z6606,Z1973,Z1973⟩,Z2904,Z4252⟩,⟨⟨Z1098,Z5693,Z1098,Z1098⟩,⟨(R Z2241 u111 111),Z6924,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3085,Z4672⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5202 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1472 u61 61),Z6058,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2608,(R Z7352 u64 64),Z2608,Z2608⟩,Z3566⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z5362 u90 90),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u4 Z1827 4),(R Z6362 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2752 117),(R (R Z7651 u64 64) u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3835⟩,⟨⟨Z935,Z5523,Z935,Z935⟩,⟨Z2042,Z6682,Z2042,Z2042⟩,(R u121 Z2930 121),(R Z4315 u91 91)⟩,⟨⟨(R Z1154 u31 31),Z5797,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u47 Z2296 47),(R (R Z6992 u31 31) u94 94),(R u47 Z2296 47),(R u47 Z2296 47)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),Z5072⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5249,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z6193 u94 94),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2669,Z7430,Z2669,Z2669⟩,Z3601⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z5400 u90 90),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u68 Z1863 68),(R Z6446 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R Z7757 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3877⟩,⟨⟨(R u4 Z989 4),(R Z5561 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2072,Z6781,Z2072,Z2072⟩,(R u62 (R u57 Z2947 57) 62),(R Z4484 u109 109)⟩,⟨⟨(R Z1203 u32 32),(R Z5824 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 Z2407 47),Z7182,(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R u96 Z3299 96),(R Z5096 u91 91)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z5294,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u1 Z1663 1),(R Z6258 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2707,(R Z7467 u64 64),Z2707,Z2707⟩,Z3691⟩,⟨⟨(R u15 Z765 15),(R Z5425 u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1937,(R Z6530 u64 64),Z1937,Z1937⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7839 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R Z4160 u109 109)⟩,⟨⟨(R u53 Z1041 53),Z5673,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6873 u64 64),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,(R u57 Z3012 57),(R Z4627 u109 109)⟩,⟨⟨(R u57 Z1239 57),Z5847,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2469,Z7234,Z2469,Z2469⟩,Z3357,Z5135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5160,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1289,Z5859,Z1289,Z1289⟩,⟨Z2495,(R Z7247 u64 64),Z2495,Z2495⟩,Z3376⟩,⟨⟨Z334,Z5300,Z334,Z334⟩,⟨Z1724,Z6278,Z1724,Z1724⟩,⟨Z2715,Z7484,Z2715,Z2715⟩,Z3733⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5446 u91 91) u109 109),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1947,(R Z6550 u94 94),Z1947,Z1947⟩,(R Z2880 u64 64),Z4185⟩,⟨⟨(R u117 Z1059 117),Z5679,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2191,Z6906,Z2191,Z2191⟩,(R u121 Z3027 121),(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5180,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1410,Z6006,Z1410,Z1410⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7292 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3505⟩,⟨⟨(R u68 Z373 68),(R Z5334 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1789,Z6328,Z1789,Z1789⟩,⟨(R u117 Z2740 117),(R Z7587 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3799⟩,⟨⟨Z890,(R Z5490 u91 91),Z890,Z890⟩,⟨(R u103 Z2007 103),Z6638,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2909,(R (R Z4281 u90 90) u109 109)⟩,⟨⟨Z1115,Z5699,Z1115,Z1115⟩,⟨(R Z2268 u42 42),Z6935,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3099,Z4705⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5213 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1497 u94 94),Z6082,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2634,(R Z7387 u64 64),Z2634,Z2634⟩,Z3577⟩,⟨⟨(R u4 Z564 4),(R Z5387 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1836 4),Z6386,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),(R Z7703 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3859⟩,⟨⟨(R Z968 u91 91),Z5529,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2056,(R Z6710 u64 64),Z2056,Z2056⟩,(R u121 Z2936 121),Z4388⟩,⟨⟨Z1172,Z5807,Z1172,Z1172⟩,⟨(R u62 Z2351 62),Z7023,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3244,(R Z5081 u90 90)⟩⟩,⟨⟨⟨Z225,Z5278,Z225,Z225⟩,⟨(R u96 Z1641 96),Z6214,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2680,(R Z7443 u64 64),Z2680,Z2680⟩,Z3632⟩,⟨⟨(R u15 Z706 15),(R Z5407 u90 90),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6466,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2810 53),(R Z7785 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3883⟩,⟨⟨(R u68 Z1006 68),Z5567,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2095 57),Z6798,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2955 57),Z4496⟩,⟨⟨(R u96 Z1213 96),(R Z5831 u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z7191,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,(R u96 Z3310 96),Z5106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5165 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1312 u10 10),Z5870,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2499,(R Z7259 u31 31),Z2499,Z2499⟩,Z3384⟩,⟨⟨(R u4 Z341 4),Z5306,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1738 u42 42),Z6298,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2721 53),Z7501,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3756⟩,⟨⟨(R u65 Z840 65),(R (R Z5473 u91 91) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R Z6578 u31 31),Z1954,Z1954⟩,(R Z2885 u64 64),(R Z4192 u90 90)⟩,⟨⟨(R u117 Z1069 117),(R Z5683 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z2207 47),Z6913,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u121 Z3039 121),Z4652⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5186,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1438 96),(R Z6026 u64 64),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2579,(R Z7298 u31 31),Z2579,Z2579⟩,Z3536⟩,⟨⟨(R u1 Z398 1),(R Z5354 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u103 Z1803 103),Z6336,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2744 117),(R Z7629 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3823⟩,⟨⟨(R Z913 u66 66),(R Z5495 u91 91),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6656,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u57 Z2917 57),(R Z4287 u90 90)⟩,⟨⟨(R Z1126 u94 94),(R Z5789 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2274,Z6942,Z2274,Z2274⟩,Z3103,Z4728⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5221 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u62 Z1509 62),Z6170,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2661,(R Z7410 u64 64),Z2661,Z2661⟩,Z3586⟩,⟨⟨(R u78 Z633 78),(R (R Z5392 u90 90) u109 109),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u68 Z1851 68),Z6406,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7719,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3864⟩,⟨⟨(R u4 Z976 4),Z5553,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2061 103),Z6749,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 Z2940 121),Z4393⟩,⟨⟨Z1179,Z5813,Z1179,Z1179⟩,⟨(R u106 Z2385 106),(R Z7036 u64 64),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R Z3260 u111 111),(R Z5085 u90 90)⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z5285 u109 109),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u96 Z1651 96),(R Z6232 u64 64),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2692,(R Z7455 u31 31),Z2692,Z2692⟩,Z3642⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5412 u90 90),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1924,Z6486,Z1924,Z1924⟩,⟨(R u117 Z2833 117),(R (R Z7796 u31 31) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4125 u90 90)⟩,⟨⟨(R u68 Z1013 68),Z5573,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6828 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z2999,Z4601⟩,⟨⟨(R u96 Z1222 96),Z5838,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 Z2456 47),Z7198,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3331,Z5111⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z5169 u109 109),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R Z1364 u31 31),Z5970,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2503 u111 111),Z7268,(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3424⟩,⟨⟨(R u4 Z351 4),(R (R Z5318 u90 90) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u106 Z1746 106),(R Z6309 u94 94),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2726 53),(R (R Z7522 u31 31) u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3780⟩,⟨⟨(R u65 Z851 65),(R Z5478 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,(R Z6594 u31 31),Z1966,Z1966⟩,Z2901,Z4233⟩,⟨⟨Z1088,Z5689,Z1088,Z1088⟩,⟨(R Z2238 u111 111),Z6920,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3073 u64 64),Z4659⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5199 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1469 u31 31) u61 61),Z6046,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2602,(R Z7319 u64 64),Z2602,Z2602⟩,Z3548⟩,⟨⟨(R u15 Z512 15),(R Z5358 u90 90),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1818,Z6350,Z1818,Z1818⟩,⟨(R u117 Z2749 117),Z7641,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3829⟩,⟨⟨Z917,(R Z5502 u91 91),Z917,Z917⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z6670 u64 64),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u57 Z2926 57),(R Z4311 u90 90)⟩,⟨⟨Z1135,(R Z5793 u109 109),Z1135,Z1135⟩,⟨(R u106 Z2282 106),(R Z6970 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u62 Z3177 62),(R Z5065 u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5231,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1583 96),Z6182,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2666,(R Z7425 u31 31),Z2666,Z2666⟩,Z3594⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R Z5397 u90 90),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u68 Z1859 68),Z6430,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2783 117),(R (R (R Z7740 u31 31) u64 64) u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3874⟩,⟨⟨(R u4 Z984 4),Z5558,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2066 103),Z6760,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2944 121),Z4417⟩,⟨⟨Z1192,(R Z5819 u109 109),Z1192,Z1192⟩,⟨(R u47 Z2402 47),(R Z7178 u94 94),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3296,(R Z5093 u91 91)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R Z5289 u109 109),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6246,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2704,(R (R Z7460 u31 31) u64 64),Z2704,Z2704⟩,Z3671⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5422 u91 91),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1931,Z6514,Z1931,Z1931⟩,⟨(R u117 Z2843 117),(R Z7829 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4156⟩,⟨⟨(R u53 Z1027 53),Z5583,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2173 106),(R Z6842 u94 94),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z3003 57),(R Z4623 u109 109)⟩,⟨⟨(R u96 Z1228 96),Z5843,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u47 Z2463 47),(R Z7218 u31 31),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3352,(R Z5130 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5175,Z88,Z88⟩,⟨Z1397,Z5986,Z1397,Z1397⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3489⟩,⟨⟨(R u68 Z365 68),(R Z5328 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1761 u66 66),(R Z6316 u31 31),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7567,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3787⟩,⟨⟨Z882,(R (R Z5484 u91 91) u109 109),Z882,Z882⟩,⟨Z1974,Z6614,Z1974,Z1974⟩,Z2905,(R (R Z4253 u90 90) u91 91)⟩,⟨⟨Z1099,Z5694,Z1099,Z1099⟩,⟨Z2242,Z6928,Z2242,Z2242⟩,Z3095,Z4673⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5203 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z6062 u94 94),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2610,(R (R Z7353 u31 31) u94 94),Z2610,Z2610⟩,Z3568⟩,⟨⟨(R u4 Z551 4),(R (R Z5382 u90 90) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1828 4),Z6370,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,(R Z7654 u31 31),Z2753,Z2753⟩,Z3837⟩,⟨⟨Z941,(R Z5524 u109 109),Z941,Z941⟩,⟨Z2044,(R Z6686 u64 64),Z2044,Z2044⟩,(R u121 Z2932 121),(R Z4316 u91 91)⟩,⟨⟨(R Z1155 u31 31),Z5798,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u47 Z2299 47),(R (R Z7000 u64 64) u94 94),(R u47 Z2299 47),(R u47 Z2299 47)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z5073 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5250 u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1637 96),(R Z6194 u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2671,Z7432,Z2671,Z2671⟩,Z3602⟩,⟨⟨(R u78 (R u74 Z691 74) 78),(R Z5402 u90 90),(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨(R u68 Z1864 68),(R Z6448 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2805 u126 126),(R (R Z7762 u64 64) u94 94),(R Z2805 u126 126),(R Z2805 u126 126)⟩,Z3879⟩,⟨⟨(R u4 Z990 4),(R Z5562 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2073,Z6785,Z2073,Z2073⟩,(R u57 Z2948 57),Z4485⟩,⟨⟨(R Z1207 u32 32),(R Z5825 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z7184,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,(R u96 Z3300 96),(R Z5098 u91 91)⟩⟩,⟨⟨⟨Z281,Z5295,Z281,Z281⟩,⟨(R u65 Z1689 65),Z6262,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2709,(R Z7473 u64 64),Z2709,Z2709⟩,Z3696⟩,⟨⟨(R u15 Z767 15),(R Z5427 u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1939,(R (R Z6534 u31 31) u94 94),Z1939,Z1939⟩,⟨(R u117 Z2847 117),(R Z7845 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4161⟩,⟨⟨(R u53 Z1043 53),Z5674,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6880 u64 64),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,(R u57 Z3013 57),(R Z4629 u109 109)⟩,⟨⟨(R u57 Z1242 57),Z5849,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2472,(R Z7237 u64 64),Z2472,Z2472⟩,Z3359,Z5137⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23086 ok23086)
