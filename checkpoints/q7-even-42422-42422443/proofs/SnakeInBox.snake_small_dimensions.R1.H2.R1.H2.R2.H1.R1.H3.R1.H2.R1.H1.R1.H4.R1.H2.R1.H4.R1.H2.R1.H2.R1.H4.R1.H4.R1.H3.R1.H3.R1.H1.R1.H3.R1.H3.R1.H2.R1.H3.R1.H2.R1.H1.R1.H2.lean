import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s14738 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 124809469624400) (lf 548869) (lf 548869)) (lf 9224227823600260169882) (lf 2072821) (lf 86867861291036)) (node (lf 81000833945388945089052676) (lf 14564270277) (lf 3195149) (lf 6443188252)) (node (lf 50031738740763) (lf 66526963769431) (lf 3375481) (lf 1022395190134030348)) (node (lf 15637815465) (lf 109412288176133264657432618) (lf 113258623778868) (lf 1022431474957811738))) (node (node (node (lf 1155205) (lf 1153042460281896972) (lf 1155205) (lf 1155205)) (lf 8389042221) (lf 1693419988264583256) (lf 927837185984806940)) (node (lf 1187857) (lf 121509793849485) (lf 3178785) (lf 837756398552432670)) (node (lf 761885) (lf 68725718605853) (lf 3473791) (lf 140752723214348)) (node (lf 792728653582860428) (lf 8523735087) (lf 1135019265209892940) (lf 1044959919126413348))) (node (node (lf 598033) (lf 1613893) (lf 2072701) (lf 126450682724380)) (node (lf 1812127763) (lf 8781650092566125297862) (lf 3227973) (lf 102261024309300)) (node (lf 253981) (lf 827491) (lf 9060433948) (lf 1022399588717477908)) (node (lf 11879702701) (lf 140753462165712) (lf 126452763508822) (lf 124809335144540))) (node (node (lf 7379454317793767374980) (lf 1035941177349128326) (lf 141304359002361) (lf 112156629106716)) (node (lf 10671546515) (lf 14832836805) (lf 3277145) (lf 112156629221452)) (node (lf 88859811084653856798556166) (lf 1908841) (lf 86870479077406) (lf 1022408384944848918)) (node (lf 16577454231) (lf 2056419) (lf 138547391594592) (lf 15235530942)))) (node (node (node (node (lf 77978150488493595035746308) (lf 124809469689944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1024059) (lf 8523800679) (lf 94561490010140)) (node (lf 918828891447050372) (lf 15638143177) (lf 3244303) (lf 138546787336220)) (node (lf 86871821664394) (lf 16711884953) (lf 3187075) (lf 1022407284762116108)) (node (lf 11745468587) (lf 1859755) (lf 125353251864628) (lf 1044959918455324698))) (node (node (node (lf 1105927) (lf 1153003977508569102) (lf 1105927) (lf 1105927)) (lf 12819325087) (lf 136904835801273) (lf 1026916379263352860)) (node (lf 139277) (lf 121509793800333) (lf 3326241) (lf 8486529181489698734110)) (node (lf 2080563215) (lf 68725718491165) (lf 86870344319004) (lf 1022407284896333838)) (node (lf 1433647) (lf 1958095) (lf 113258623926350) (lf 1022424878693253158))) (node (node (lf 1384583) (lf 15369609413) (lf 139105000128732) (lf 918836583665713180)) (node (lf 10403111059) (lf 12396576851988690042896) (lf 3227975) (lf 138546787385396)) (node (lf 10625756948515482959888) (lf 1859779) (lf 125353251864604) (lf 124806918995988)) (node (lf 1466419) (lf 974965) (lf 138547391594582) (lf 15235268792))) (node (node (lf 1812062219) (lf 5973286983) (lf 141304291885304) (lf 1135019264605519900)) (node (lf 204823) (lf 14832672917) (lf 3473755) (lf 1135019264605683788)) (node (lf 1384489) (lf 66527500738633) (lf 918828890909671468) (lf 1022425977131155478)) (node (lf 1107986675349635222) (lf 9224480056518695862450) (lf 1117018060839911524) (lf 1022438074846249028)))) (node (node (node (node (lf 1204363) (lf 1044959922884509788) (lf 1204363) (lf 1204363)) (lf 8389091373) (lf 16712130791) (lf 94564442800156)) (node (lf 81604190059559036492267526) (lf 13893214411) (lf 3277077) (lf 136347495694364)) (node (lf 237595) (lf 12765696388745191309338) (lf 3416479) (lf 124807321583628)) (node (lf 11745452171) (lf 7315693645) (lf 139646903238708) (lf 124806919127076))) (node (node (node (lf 581639) (lf 1153006176531857422) (lf 581639) (lf 581639)) (lf 12819226783) (lf 9187586568371679461560) (lf 1144009971319816220)) (node (lf 11879456911) (lf 990904631520952460) (lf 3162407) (lf 837764095133827116)) (node (lf 122608365592731) (lf 140202699514015) (lf 95666571690012) (lf 1022424877082640398)) (node (lf 97318524477583) (lf 16040911023) (lf 1117005966212005966) (lf 1022438072832983078))) (node (node (lf 1384581) (lf 98530627489893313900199942) (lf 210015244730486) (lf 102261024309276)) (node (lf 10182728842672787832836) (lf 14027432081) (lf 3178833) (lf 102261024571450)) (node (lf 55528894341157) (lf 107598678076773038304280612) (lf 136348368306204) (lf 1022431474555158548)) (node (lf 12550824099) (lf 111830139851395718072385586) (lf 125353251864666) (lf 124809066774616))) (node (node (lf 13624254603) (lf 5973352521) (lf 3383707) (lf 1035941170838618140)) (node (lf 12416393367) (lf 1098999269854691476) (lf 3318163) (lf 125351037239386)) (node (lf 11342766245) (lf 136904835899593) (lf 94566926254124) (lf 124809469149206)) (node (lf 16711622809) (lf 8121131061) (lf 1144040758115811430) (lf 1022431477910601798)))) (node (node (node (node (lf 106501) (lf 140753059471464) (lf 106501) (lf 106501)) (lf 1024053) (lf 2023655) (lf 1144008871808172060)) (node (lf 6420178585566483398790) (lf 51132727140421) (lf 3227927) (lf 1135033558256893980)) (node (lf 237589) (lf 68725987057755) (lf 3359103) (lf 1022435872064864268)) (node (lf 3020201997) (lf 1957999) (lf 112159112216652) (lf 1022431475628900388))) (node (node (node (lf 1630343) (lf 999883789738131478) (lf 1630343) (lf 1630343)) (lf 1144019321196232862) (lf 1007675) (lf 5771788316)) (node (lf 14027202705) (lf 122609573945543) (lf 3522875) (lf 1135001672419639340)) (node (lf 122608365592719) (lf 139652943691934) (lf 102263641554972) (lf 1022438071222370318)) (node (lf 8781442908838841073806) (lf 17248886993) (lf 8926265430) (lf 15235268784))) (node (node (lf 1646737) (lf 127007486173379) (lf 141304358756543) (lf 1135009369000722460)) (node (lf 83572884127876) (lf 1728707) (lf 3342673) (lf 1144016568389992506)) (node (lf 8412490009117514285188) (lf 57731273252903) (lf 139646903238684) (lf 1044959918052671508)) (node (lf 12819308695) (lf 2007219) (lf 138547525812314) (lf 17181728952))) (node (node (lf 7453250302387237781643) (lf 14027399367) (lf 3260681) (lf 126450683002908)) (node (lf 14564139161) (lf 48934106488855) (lf 3285391) (lf 1035953265466703968)) (node (lf 11879653541) (lf 909421) (lf 1144008872278605868) (lf 124806382174234)) (node (lf 105015911211163) (lf 16980582645) (lf 783713199668314140) (lf 1044959921408114758))))) (node (node (node (node (node (lf 155659) (lf 1044959922079203408) (lf 155659) (lf 155659)) (lf 483381) (lf 2007269) (lf 1116979577059786780)) (node (lf 112709673787531) (lf 15638012101) (lf 3244301) (lf 125351037190172)) (node (lf 50031738707979) (lf 12691792317210438467608) (lf 3408249) (lf 1022398488668962828)) (node (lf 15637881001) (lf 1958115) (lf 113258757996596) (lf 1022435873004388378))) (node (node (node (lf 1220741) (lf 792716007318929422) (lf 1220741) (lf 1220741)) (lf 8389042205) (lf 141303956185305) (lf 95663283355676)) (node (lf 1140973581) (lf 121510062301381) (lf 3211553) (lf 1116979577060327454)) (node (lf 1302559) (lf 68725987057741) (lf 3506559) (lf 1022398488803180558)) (node (lf 96768634470540) (lf 7449731119) (lf 1144026464464650316) (lf 140752723410980))) (node (node (lf 79791760605869320014184452) (lf 11953832472922519257092) (lf 14020088513050675347548) (lf 136347495333916)) (node (lf 3422740499) (lf 8781587041621250719886) (lf 3342661) (lf 1135009369000722484)) (node (lf 794655) (lf 843875) (lf 8926265372) (lf 1022401787740766228)) (node (lf 11879686313) (lf 140753462165680) (lf 126452897726550) (lf 15235530928))) (node (node (lf 1138699) (lf 1646665) (lf 17249067261) (lf 1026932871938015260)) (node (lf 711652314142883974) (lf 14832836757) (lf 3359067) (lf 1135019264605634636)) (node (lf 10847144904496058220550) (lf 66527500755045) (lf 1134993976442454046) (lf 124806919012374)) (node (lf 855785096216887446) (lf 1859795) (lf 139646903238752) (lf 127558584090728)))) (node (node (node (node (lf 1597573) (lf 1044959922616074328) (lf 1597573) (lf 1597573)) (lf 3959857197) (lf 8523800663) (lf 837764092583575580)) (node (lf 918828891648401540) (lf 8560262142083443769540) (lf 3326223) (lf 139646433181724)) (node (lf 102264984453258) (lf 136354006106264) (lf 3219847) (lf 1022408384273760268)) (node (lf 12550774955) (lf 1663147) (lf 126452897726516) (lf 140752723329050))) (node (node (node (lf 122887) (lf 792718206342217742) (lf 122887) (lf 122887)) (lf 17114325179) (lf 9445854497302812360920) (lf 1035923578652311580)) (node (lf 5435957261) (lf 990906280989769924) (lf 3178789) (lf 837764092583641132)) (node (lf 122606218076311) (lf 12839492374438441746460) (lf 86870478536732) (lf 1022408384407977998)) (node (lf 1360147563759878158) (lf 1958063) (lf 113258758144078) (lf 1022425978204897318))) (node (node (lf 1646727) (lf 8412634141899923931268) (lf 2089087) (lf 927843783054671900)) (node (lf 12013756563) (lf 12396644407632502259728) (lf 3260743) (lf 918836585008037946)) (node (lf 2617548835) (lf 1859747) (lf 125353386082332) (lf 124807321649172)) (node (lf 1532083) (lf 958547) (lf 139646903238742) (lf 124807724597316))) (node (node (lf 9597722763) (lf 7047028807) (lf 3195139) (lf 1144026463994478620)) (node (lf 204821) (lf 16443482261) (lf 3490139) (lf 113256140849230)) (node (lf 2751782949) (lf 66527500738601) (lf 927836090164428844) (lf 1022431474689376278)) (node (lf 1107989974287171734) (lf 2007157) (lf 1135032459349426276) (lf 124809469526084)))) (node (node (node (node (lf 1335435) (lf 140752723869788) (lf 1335435) (lf 1335435)) (lf 8389091357) (lf 2040055) (lf 1026915279751708700)) (node (lf 81605370651179753903570950) (lf 13893198019) (lf 3326229) (lf 138546787385372)) (node (lf 6241361947) (lf 12765696388194831515674) (lf 3441021) (lf 1022424876948422668)) (node (lf 12550758563) (lf 7315693613) (lf 102263641866298) (lf 124807321780260))) (node (node (node (lf 1171591) (lf 1153042460818767892) (lf 1171591) (lf 1171591)) (lf 17114325167) (lf 1024123) (lf 102258474123292)) (node (lf 14026940559) (lf 1695823) (lf 3211559) (lf 9297996777246626889772)) (node (lf 105014031999119) (lf 17047478478) (lf 8925904924) (lf 1022425976594284558)) (node (lf 105015240155279) (lf 17114718415) (lf 1135020364721520718) (lf 124809469280294))) (node (node (lf 1646725) (lf 98531217785703672605851654) (lf 210015244730478) (lf 1026922976333217820)) (node (lf 10182836931262867980292) (lf 941365585509941392) (lf 3211601) (lf 1035930175722487866)) (node (lf 88253503491431971867082756) (lf 128108474179749) (lf 136348502523932) (lf 1022435872601735188)) (node (lf 12550824083) (lf 2023669) (lf 126452763508826) (lf 124809335210076))) (node (node (lf 10403045515) (lf 7047094345) (lf 3178761) (lf 1117005965339246620)) (node (lf 14563877015) (lf 1098997070428668052) (lf 3424613) (lf 126450683084890)) (node (lf 11879653543) (lf 16712016073) (lf 1026915281966759980) (lf 1044959918186889238)) (node (lf 136351858360472) (lf 8389566565) (lf 1135043454465704056) (lf 1022435875957178438)))) (node (node (node (node (lf 172037) (lf 8117234002149041668108) (lf 172037) (lf 172037)) (lf 368669) (lf 2039929) (lf 95661001654300)) (node (lf 7600770206283894702214) (lf 44535388872717) (lf 3277079) (lf 1144050653250650140)) (node (lf 6241361941) (lf 53332555816989) (lf 3383707) (lf 1022438071088152588)) (node (lf 97318390292621) (lf 8523735143) (lf 112159112249420) (lf 1022435873675477028))) (node (node (node (lf 139271) (lf 1153006177068728342) (lf 139271) (lf 139271)) (lf 4765294659) (lf 2072827) (lf 6040223772)) (node (lf 1204243) (lf 114912858267791) (lf 3350935) (lf 1144008871808598060)) (node (lf 855771350710796430) (lf 6510321753) (lf 112159246352412) (lf 124809469083662)) (node (lf 8781505959783715651726) (lf 17248886961) (lf 9060483158) (lf 124807724531780))) (node (node (lf 1384601) (lf 927851487757353094) (lf 140204310257855) (lf 1144016568389681180)) (node (lf 10256524826167014998022) (lf 1728659) (lf 3424599) (lf 8486529196882861523002)) (node (lf 1026913085091496068) (lf 9076870068535266394310) (lf 139647037456412) (lf 140752723279892)) (node (lf 12416508055) (lf 2023651) (lf 139646903238746) (lf 124807724646468))) (node (node (lf 1155085) (lf 14564270279) (lf 3293449) (lf 136347495612444)) (node (lf 1269787) (lf 12618104419557713788998) (lf 3482023) (lf 1135032458745249888)) (node (lf 12416524453) (lf 893003) (lf 95666437881902) (lf 124806919045146)) (node (lf 1126004372998078634) (lf 16712114405) (lf 86864908501020) (lf 140752723689542))))) (node (node (node (node (node (lf 286731) (lf 140752723771472) (lf 286731) (lf 286731)) (lf 483373) (lf 8523817079) (lf 1134993975837704220)) (node (lf 774698310208405636) (lf 14564335817) (lf 3260685) (lf 126450683035676)) (node (lf 102815008776339) (lf 12691900407449987383320) (lf 3424633) (lf 1022399588180606988)) (node (lf 3154485291) (lf 1958059) (lf 8926216244) (lf 1022438072027676698))) (node (node (node (lf 1351813) (lf 855766402102116366) (lf 1351813) (lf 1351813)) (lf 8388976669) (lf 141303956185273) (lf 95663551791132)) (node (lf 139279) (lf 114912724033677) (lf 3244321) (lf 1134993975838244894)) (node (lf 2080595991) (lf 53332555702301) (lf 125353386082309) (lf 1022399588314824718)) (node (lf 95119165653132) (lf 1958119) (lf 113258623844430) (lf 124806382272550))) (node (node (lf 1187975) (lf 11953940561512800755716) (lf 1153060609606975708) (lf 138546787024924)) (node (lf 10134659219) (lf 53331750412365) (lf 3162439) (lf 1144016568389681204)) (node (lf 6509797401) (lf 1876195) (lf 6442680327) (lf 1022407285298987028)) (node (lf 11879686289) (lf 130857454665904) (lf 136348368306262) (lf 127558583976040))) (node (node (lf 1006739467) (lf 4899528773) (lf 17249067257) (lf 1035940071326973980)) (node (lf 1253401) (lf 14564237461) (lf 3391835) (lf 1026932871938179148)) (node (lf 15503581351) (lf 66527500755017) (lf 94566925893676) (lf 124807321665558)) (node (lf 1107989974287270054) (lf 1859763) (lf 1035953267547095140) (lf 1022431477776384068)))) (node (node (node (node (lf 1138823) (lf 140752723837016) (lf 1138823) (lf 1138823)) (lf 3959857181) (lf 7986798679) (lf 94563771711516)) (node (lf 1171471) (lf 6107537483) (lf 3195157) (lf 125351037239324)) (node (lf 1946378261) (lf 12765696388745191374922) (lf 3375485) (lf 124806382059532)) (node (lf 11745452195) (lf 1126030763894587562) (lf 136348368306228) (lf 1022408385884373028))) (node (node (node (lf 188423) (lf 855768601125404686) (lf 188423) (lf 188423)) (lf 105015911243935) (lf 9445854497302812360888) (lf 1116988373152940060)) (node (lf 663569) (lf 936861435992506508) (lf 3195173) (lf 94564442865708)) (node (lf 105014032031887) (lf 16980353229) (lf 94566925828124) (lf 124806382075918)) (node (lf 97318524510351) (lf 17114718439) (lf 1026933973664432206) (lf 1022431475763118118))) (node (node (lf 1187973) (lf 1630279) (lf 1720444884832141422) (lf 102260353220636)) (node (lf 14161240211) (lf 12396644407632368042000) (lf 3342663) (lf 927843784262795322)) (node (lf 11208532131) (lf 57731139018789) (lf 126452763508764) (lf 1022424877485293588)) (node (lf 1466531) (lf 974931) (lf 8926265434) (lf 124807858815046))) (node (node (lf 10403029131) (lf 5436416069) (lf 3416479) (lf 113255469662236)) (node (lf 729113) (lf 1098999269854691524) (lf 3539291) (lf 1135033558256894038)) (node (lf 7046766631) (lf 16712016103) (lf 94566926172204) (lf 1022435872735952918)) (node (lf 1107989973884518550) (lf 8389599349) (lf 1144039658604183652) (lf 1044959921273897028)))) (node (node (node (node (lf 1335443) (lf 127558584352872) (lf 1335443) (lf 1335443)) (lf 434221) (lf 17114783975) (lf 1116987273641295900)) (node (lf 96216999387275) (lf 13893197963) (lf 3162391) (lf 139646433230876)) (node (lf 1946378261) (lf 1810525) (lf 3473789) (lf 1022425976460066828)) (node (lf 12550758539) (lf 8389501005) (lf 1135009369605242938) (lf 1022424878559035428))) (node (node (node (lf 1237127) (lf 792718206879088662) (lf 1237127) (lf 1237127)) (lf 17114325151) (lf 1040507) (lf 112155286732828)) (node (lf 11879456909) (lf 44535523106831) (lf 3309863) (lf 1026915279752134700)) (node (lf 122606218043535) (lf 14966964382) (lf 9060122652) (lf 1022431474152505358)) (node (lf 7010555477762724118670) (lf 17114718383) (lf 1144027563976278094) (lf 1044959919260631078))) (node (node (lf 1253521) (lf 98531217821732469624815622) (lf 141304358953183) (lf 1035930175722176540)) (node (lf 10182836931263069331460) (lf 1728595) (lf 3244369) (lf 1116994970223116346)) (node (lf 88255274378863047984037892) (lf 1099005867797004484) (lf 138547391594524) (lf 1022438071625023508)) (node (lf 3557072917) (lf 2007267) (lf 136348368306266) (lf 15235530936))) (node (node (lf 11476885643) (lf 7047159881) (lf 3211529) (lf 6040502300)) (node (lf 12416393365) (lf 1098999269451923604) (lf 3457381) (lf 138546787385434)) (node (lf 12416524455) (lf 16712016041) (lf 1116987274514333740) (lf 140752723296278)) (node (lf 11585104749883086422042) (lf 8389566517) (lf 1144050653720461432) (lf 1022438074980466758)))) (node (node (node (node (lf 303109) (lf 1153002877862707212) (lf 303109) (lf 303109)) (lf 1024045) (lf 13872496543863466164312) (lf 837765192095219740)) (node (lf 7600842263877932630150) (lf 51132727140365) (lf 3293463) (lf 1144052852273938460)) (node (lf 237581) (lf 68725718605901) (lf 3408255) (lf 124809469067276)) (node (lf 97318390243469) (lf 7449927759) (lf 112159112298572) (lf 1022438072698765348))) (node (node (node (lf 204817) (lf 999907979933827108) (lf 204817) (lf 204817)) (lf 5033746499) (lf 2089211) (lf 6442876956)) (node (lf 1543675923) (lf 122609573945487) (lf 3547567) (lf 837765194645454894)) (node (lf 999886538786652302) (lf 6510321745) (lf 113258757996572) (lf 1044959917650018318)) (node (lf 8781505959783715618958) (lf 15638077617) (lf 125353251864662) (lf 124808529838160))) (node (node (lf 1646745) (lf 8486430125394151096454) (lf 9445881521099734106302) (lf 112155958018076)) (node (lf 84023517438318590189256710) (lf 14832836819) (lf 3178841) (lf 927853679867445324)) (node (lf 1026915284114751620) (lf 9076870068535266394278) (lf 774706006252159006) (lf 1022401787874983958)) (node (lf 12819259543) (lf 2023635) (lf 125351037239301) (lf 124808529952848))) (node (node (lf 42334217805837) (lf 15638012103) (lf 3326217) (lf 138546787303452)) (node (lf 50029859676187) (lf 12618104419557713788950) (lf 3424627) (lf 1135033558256894048)) (node (lf 15637749925) (lf 909387) (lf 102263507337268) (lf 1022424877887946778)) (node (lf 1126004372998078618) (lf 2040053) (lf 837756396002066460) (lf 1022435876628267088))))) (node (node (node (node (node (lf 548883) (lf 1022438076188426328) (lf 548883) (lf 548883)) (lf 483357) (lf 8121147479) (lf 1144001175226662940)) (node (lf 918813498284261508) (lf 15638077641) (lf 3162383) (lf 136347495645212)) (node (lf 102815008776331) (lf 16711885001) (lf 3449251) (lf 1022401787203895308)) (node (lf 3959808043) (lf 1859787) (lf 8926265396) (lf 124809469181978))) (node (node (node (lf 1613957) (lf 999881590177972238) (lf 1613957) (lf 1613957)) (lf 12819325103) (lf 141303956054201) (lf 95663954444316)) (node (lf 5435957263) (lf 121510062301325) (lf 3277089) (lf 1144001175227203614)) (node (lf 2080595983) (lf 68725987057693) (lf 126452897726469) (lf 1022401787338113038)) (node (lf 96768634421388) (lf 2089199) (lf 113258623877198) (lf 124807321796646))) (node (node (lf 1253511) (lf 13758963909) (lf 140754468946164) (lf 139646432870428)) (node (lf 10403094675) (lf 101553310987325458780586000) (lf 3211591) (lf 136347495694388)) (node (lf 794653) (lf 1892579) (lf 9060483100) (lf 124806382125076)) (node (lf 797232803100295312) (lf 140753461969072) (lf 136348502523990) (lf 17181728944))) (node (node (lf 1812045835) (lf 5436416071) (lf 17249050873) (lf 1117004865827602460)) (node (lf 1677910037) (lf 16443482309) (lf 3440987) (lf 1035940071327137868)) (node (lf 8486285992611741450374) (lf 66527500754985) (lf 837764097616855084) (lf 1022424877619511318)) (node (lf 1107989974287270038) (lf 1728691) (lf 1035953267681312868) (lf 1022435875822960708)))) (node (node (node (node (lf 1204359) (lf 124809469722716) (lf 1204359) (lf 1204359)) (lf 8389091381) (lf 17114800375) (lf 94564040146972)) (node (lf 43433863667727) (lf 6107553867) (lf 3227925) (lf 126450683084828)) (node (lf 1946378253) (lf 12765696388745191374874) (lf 3391869) (lf 124806918930444)) (node (lf 12550791339) (lf 8389501029) (lf 138547391594548) (lf 124806382256164))) (node (node (node (lf 319495) (lf 999883789201260558) (lf 319495) (lf 319495)) (lf 140200551866527) (lf 9445854497302812229816) (lf 1135002771930857500)) (node (lf 9731956877) (lf 990906280989769868) (lf 3260709) (lf 1135001672419278892)) (node (lf 122606218076303) (lf 16913244364) (lf 95666437472284) (lf 124806918946830)) (node (lf 105015240155303) (lf 16040911055) (lf 1035941172919189582) (lf 1022435873809694758))) (node (node (lf 1253509) (lf 56630687948871) (lf 1720444884832141422) (lf 102260621656092)) (node (lf 83417800140907063963435012) (lf 14027448525) (lf 3457359) (lf 102261024538682)) (node (lf 11476967587) (lf 107598678076773038304280644) (lf 126452897726492) (lf 1022425976996937748)) (node (lf 1466515) (lf 974899) (lf 9060483162) (lf 124808529903696))) (node (node (lf 11476770955) (lf 7047028805) (lf 3514795) (lf 1026933971449659420)) (node (lf 10268893333) (lf 990910679371776148) (lf 3342685) (lf 1135043453861691478)) (node (lf 7046766629) (lf 16712016101) (lf 94566926204972) (lf 1022438071759241238)) (node (lf 16711622825) (lf 8121131109) (lf 1135033558861054054) (lf 140752723673156)))) (node (node (node (node (lf 7158066364012550996100) (lf 17181728990) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 434205) (lf 2089207) (lf 1135001672419213340)) (node (lf 113811198828687) (lf 1679437) (lf 3211543) (lf 1135032458745249820)) (node (lf 1946329101) (lf 53332555817037) (lf 3506557) (lf 1022431474018287628)) (node (lf 1417261) (lf 8389500973) (lf 1144016568860000314) (lf 1022425978070679588))) (node (node (node (lf 1368199) (lf 855768601662275606) (lf 1368199) (lf 1368199)) (lf 140200551768223) (lf 1007707) (lf 113254932578332)) (node (lf 14026940557) (lf 12322920481182758551566) (lf 3457327) (lf 1116987273641721900)) (node (lf 122608365592727) (lf 17047478430) (lf 102263507337244) (lf 1022435872199081998)) (node (lf 8781505959783715651750) (lf 16040714415) (lf 8926216278) (lf 15235219632))) (node (node (lf 1384593) (lf 98531217821735768226848774) (lf 141304358887647) (lf 1116994970222805020)) (node (lf 10268876947) (lf 6107619411) (lf 3260753) (lf 1135009369001033786)) (node (lf 774711505958748292) (lf 1099004218327990436) (lf 138547525812252) (lf 124809469132820)) (node (lf 12819308711) (lf 2007251) (lf 138547391594586) (lf 127558584041576))) (node (node (lf 13624369291) (lf 13490512069) (lf 3227913) (lf 6443155484)) (node (lf 14563877013) (lf 1098999269854576788) (lf 3457387) (lf 1035953265466703962)) (node (lf 15637749927) (lf 9150634525732254580904) (lf 1135001673023848492) (lf 1022408385213284378)) (node (lf 105015911276699) (lf 7852564533) (lf 1144052852743716988) (lf 124809469542470)))) (node (node (node (node (lf 565253) (lf 8560262104693537964044) (lf 565253) (lf 565253)) (lf 1024029) (lf 1693419988264583272) (lf 918829986595848220)) (node (lf 7600842271574581174406) (lf 51132458639373) (lf 3326231) (lf 86867861471262)) (node (lf 6241361933) (lf 51133398229021) (lf 3441023) (lf 1044959917515800588)) (node (lf 96768634470564) (lf 8523735119) (lf 1035940073407561804) (lf 124809469263908))) (node (node (lf 335889) (lf 13356277955) (lf 2056379) (lf 125351036878876)) (node (lf 1812111379) (lf 122609439662223) (lf 3195205) (lf 1135002771931185198)) (node (lf 999903581552459918) (lf 6510288977) (lf 9060401180) (lf 140752723230734)) (node (lf 8781505959233624260750) (lf 17248690353) (lf 125353386082390) (lf 124809066709080))) (node (node (lf 1646761) (lf 1035937878814244998) (lf 9408965512754617893054) (lf 112156226453532)) (node (lf 10256777031044682629126) (lf 14832787605) (lf 3227993) (lf 112156629188684)) (node (lf 10846892702916925472774) (lf 9076870067985174806694) (lf 86870344859678) (lf 1022407285433204758)) (node (lf 12819161239) (lf 2023603) (lf 125353251864672) (lf 124809066823768))) (node (node (lf 80999653353768227677749252) (lf 14027399365) (lf 3178765) (lf 139646433148956)) (node (lf 50031738724379) (lf 1777753) (lf 3252619) (lf 1144052852273938528)) (node (lf 12416589993) (lf 909355) (lf 112159112134708) (lf 1022425977399590938)) (node (lf 1126002723126591642) (lf 16980549861) (lf 86867190202396) (lf 1022438075651555408))))))
set_option maxRecDepth 524288 in
private def p14738 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x114c228837f079e07d244cc189034511c614688988747216c188429385260e320d5c47108a1023e04783a30355235602c824a91a70edc1c648d1831607ea467c46f0a461142466c40507da146a16cc38f07e6110a0cac19505b1212e03780848a37212c186837b06fa146c22148cb908a0c341be844c837702cc0dd4095832202540dd48c98a220c321b8c2430986010a1aac37106a9231e0398098918b11b4281483d849e20f2461c4cd09cd22fe23a84b102bd22c617d84db09cd229607a80d8913701cc04d4883862e0a3426c450b862e13fa1cac395088514261f68505872a0c7428288710885027e059809e8a0f0cb4222450585ae0c7427fc28d061913ee147830c89f30c0420e423f847e097a17bc6af05ed13ae01b84ea86ab0d141aa44f1815a22920d6c43f035913be01688b0835f00dc0d74435886a22fa26cc437113510f621e8882869f0d041a740cf8036033a0aac01d02a9054e00e81528487007c121407f803201fa040c0190101037601680dc81bf00b406f40db805a036a048c02b0121024e015809282c300bc0b04163805e058a0afc02f02bd035600d80d4848b007c12240d38036034a068c01b01a1094e018825284ab00c412a42518062094212bc03104ad114621a8450895f13e4257448589f2121226bc4f909ad132e27c84ca898313fc260448f89fe123a264c4ff09910e0627d8380899b141c28244bb897613ba261c4bb098512fe25d84d8896b12ec26644b189e212d2004c50b001111f628584be88f71424258404388fa010a23ac47b008511ce23a804288d711cc021400988d60022272c43509c907d621c81f4888710cc2214311886e0c42189c43706250c3621b830c861f10dc187435186820d4245ec43d117922ee21e88ba912f00cc44b43d783120f5a421c43b108505c601c817090db0e7c43b48638046218a430c02310c1059e01b816684bf00e412f42618072098212ec03904b9096e01c825a88bb10f422e445f887a117a41fc43d107d05660128158840310fc100408980420222043c021010d036601180d8813b00cc04e435f868e0d7a071c03501c5027e019809e813300cc04c409b8066026a045c02101150d761a3835c86b70d1c1ad4157804a055a0adc02502b50576012815c8497009c12541fb887e07ea0fec43f03f907fe21f81fe86af0d141ab444988761122223c43b088d111621d844490d700dc43541e5804e21b203cc389070e01e443d4137826e07920dcc033006e06e245cc34702ca22e2454c3fb06de10aa42ac3fd115107c6204840b0dd907be0f881ee86ab0fec42a835483df07bc03048c1801a003c08446a58d4a05040a186928d4b1a940a38604917b103c45d45558aaa22f410f853291730db420888b8917f0b5c18744cf89f6133a28dc50d0a33146c28c844c917b08642aa41a1804200940e0818903411ed60b587b4916722cc02141ad835a06cc10048bb874e117245cc3a506b922de1a288b68aab15542f048b787f60dbc1aa4555828e155227ac4fb09e911de27f8477008522d626c8149097612a2450c2cb1142010a279c4f30a0e144a0d7c1af02cd12562848494915b0c6443f4499829222b424c448d8a161232459c48108e922c605e80dc8d5f00d401b81ec89fb085c10d86ae87a3141c27e83d089bf13fc26f48af8942121e2848486915b13fc25244818a16120209bc13703d122ae01a803703d122a6184842e914f0c1423cc04308f21382450c8a108ed229613880ed067e0c1416688a389be228627f84d4913f03e403043d783820eac0dd42f783da079406480f101c50bbe17783d705ed227621e8415075a117226dc50709b512f607c817f0172018225cc4bd0971226e16b830c913310e40808310912f02c404d489582fe07ca449c2cf0585224614180608a1f11e402144f785ae0bf21c0c4f7070111b6236850e90eb10dc146839510e9223e0c7838c911b0924155488b831621ca271c51b09c5114e21a845289cb0e7c22944718866146428e847108da1434272888a909b10fc426488b86220c3c1bd83cb08852226064810890f308a443c48878d8e051c3214873887e072c43942db887e072c11481fc85b30b6416d8016852b10fc115883e85270a541498016889f10d4204839b089d221614888689107118c22e486b868e0d2c0b344eb90d6067c0e0816688df11bc2754881872a0c7443fc43510fa110c286847109c6146442b487d851e0e7c21a83c90796113442d830c8a231444272485b90b6139243dc3490696005a43cc43f0396080243bc40b089921d628e846d09ca1464238850d063a110c1e5830c90e708a40fd444d886a1132438c4e30a36143225bc4fb096d11e627c847882e308fc12e414d804a05c40a6815a8947123428584a290831064420486f804603d4030486d868a0d24125486b82e605c40cf4869887e062c1c6486785220e32432c03702ea0182431c0c701ea0362430c0c701b1217e0cf808580420212256c50b0959131628484c490bb0a1c030485b88da147242cc34506a9215e21a839f051e11341e6830c90ab0a04215485383960fa2428c34504920d5a427c43f039607ea426c1cb031e07ea425c43509c61394238846d0a1a14742218379089921261808407108f0fc421048458a361462421c401089121061a383b102ca0d7a41fc41708bd) (q (ReplayFast.packedGroup 6 0x80c329495d8712069447e81a292b30e244ac895d034a05e40d1495d92b2015c1ea895d089125661a28389069625644b380b512bd259e1ea844912ba25a24adc0250042069209bc94103ca0e241a2834b0096017c09b895912ce257c0ce895b0fae1e440ea892e92d30e241a2834b12bd259e1c48345069604644ad895f82b606924adc4c30e9125661c48958847304443bd413787ca0e240ff805f03ca0f5422383db068e0d2c4ad84630382059c3e487d5026e08e24adc38900be25661a2834b02b6067a4a0c3d5088e0e241dd8925033d23f61a2834b11f924e6196824a83cb0d141a3893912b60f54223844907060f8c4af83c502fe07940f980f512b124be1a28347125e190a0f2c2a9128207923c6c16f02da1e324b2c01f003a1e524b1c27304de1f924afc38912bd258608c81110e85257e1df817b033d2576196890292b70e240bd81a492b303e41794957815202b438b4955926e1a42331c66506c6198a4a5c1191295254e0068045010d2546401833f1015253e015872a929b01ac04e494b823a1c0a3d2c7c502da1e924a4c27b0a65251e400833f101125163a9833f0ea1250e3a782f90e8123be02b88ee9283017402f81f2927f03a4075876d0bf21d4a49ec861008e130a2fcc0ef0bf124ee1a283471273060c1bb805d03e505ee1a2834b02f524de1a28347126b1a3c1b1868c92671f3c3e5829b0e1d24c61f183d505d924be32083630c7d24b61b18814925700c4016876892530b3c19943df868e0a241ef8376924f249c19f833d100d249e3ff833b0ff924961a2834b02fa056a47cc2d7061d14ce1a3834904bd14c6299853500c114be297853100c12016406833f10090a8e151827f049522ae1ed83e51155130e01188f8848b010c26182449247248c38d81170ea9248e08d811f0e05246e3c8834d0f950df648d871b022e043c3aa837d0f09246e08f811302361c1c1be870292232044089891082f705ec0ad49198fee202417c87708d43050435049118f12204408d811f0eb21c7c47cc0c710b301b443d46a782821a9a351c1410d4518ae14783108c430ecc198883e88f311e418145f9818a0362283c4010a0d146e05a808488430b5c47c43f1839610640f3439986ae05f442c437d81ee2182189c0b501720ab2117c399045e18c431183f10c4e0c4c316837d0c4a2454208862e86fb188c1f884670a350c4e11483f1045e18c4311840b0c4e0c040e584210c4608bc318840b0a022114226837d0a0614440fe862501f60a5616b8312845f08bc1d382948a331464280441187f2111a1e7c2f305520bc2117c22f0c450e6648c85f8845f24642fc83990c620e9c11783310c4e18943108411079e18ba208c2d707e20c6427d84e709b6133431584650c5a101c208462b85ae22f444e862d0c56093c47c439987e2189c1cc851b923618ba1ccc39905ae18921ccc51b07e2102c3138399089a147c266851d082218b41fc84450a22244431249218802111a48dc625122b102c16b891a8a37102c1cc844d0a3e133420583f11242189416b851b0c5e119c48a49218c4e102c4908624922b189c20583f1122924861f883190c5e119c48ac62d08230c042104399923217e41f8837906fa0e6420886310816189431382d7123618bc48a891f862a210a48ac2d708162472208c3f10662118c31386250c4218bc1cec2d712290e6648c85f9073218c41178331113a18841ce862a87330e6420883f10c4a189c16b891b0c5e247c18a84010889247e1cc841105ae0df448ec8cf0619246e18c851a8823102c20849198286189a1e7c463079d245e1d383ce922b0c64438c44310e213ea462c40706320c0422188c508392146209885090a70cb44214851887e214a230c40310a110461e7863087e3189c1f889170c5d0fc61f8862d082218c423088bd046a18a60a185f888232464208862907ee186a208c9170c5e24541e583eb12361114312850b08de148c45b82e111521044227862a9237245c233862e922f0fd430d49158c3e2454317891712330fc4316491787d6119c283491587da0fcc31686291227092445b4911862a24421f8c3f10c352446186832d051a187a0cac3e7032606540ff48b585420e320e8c0ad116a0b1a0c9c1d1032607fa0b0c35902c1125605684a509aa052416381230566026a23dc49508f6036c0af812303520262487c0a9003200b405e8473091a243608b80d0921702fc08680d0893f12d424f43df80b60c2a16ec2dd07d10d76135847683d710641d8816506b9078e0f583df03c5242606583e8920f02f40684905800601fa481c06d010d240603a810891ff033c47580dc839f073c00b409b80d602bc04d41e987ca0f6c0f448fd82f2056a0d5c319035523ee18e83210cc122460138890914309c419f80ad114123e6203830105f523de07a81f291eb01a404948f388320d7a478c271100523be02a81f2847f09dc11f41538296054a476c19d02b1182e1018215042e182a355c21d0412086435548e183962382475c48d092d23a6036810891cf0e8422648e58396079a471c48509212386113818f0401237e202845091bb102c22848db82ca07b246cc0c901c506161e6837d0619023e0c2808e91af148c28b84ed88a611441bc84b98792110a1e7c417045611720fac4ed08de12e429181f486ff05441fb835083eb) (ReplayFast.packedGroup 6 0x7b448d87bb025b04a439880b1036604b4092877c934700bc0b68472805b00bc01687a903b61d9a45fc02f0f2a25940a588be934301ac28d407f82f2065c08e807e8e5b0294396407380460d2c1a48073018e005a4cfc7610ee60d643b4499d898601144be47578eae1c74487877093371adc3f848f191e209d413987fc91e323c440546bb84d609a440542a3868a0d2415146b790060d643d6431387060e1c16883130789186626181fe861f20643f7834d0f45041618786bb026e186434a85590d6e0414102865a93270a244c94999822e043c3a1499787060f0c1e387d903060a1a4cac3bf077a20624c9c1810d211aee1878137028e086c35d4179868a0d2c0bc479b8f320cfc3cd4973868a0d1c0c18972879f0f3c125497b87060f1421283c692e70a0c1bb495f8ab2051c2f14579834215e246bc3bb0fb1232e1ed83d508620ee421748a990d607a2152c2a50495224e1f183d505e921ce3fa833d0fe11b162f883630be91a760138345069209fc4bd81ee861f155434e86c5020a1adc18746c58412086436246ff87b60f941a3834b03ce06bc0f4469d8dfe051c34e439187220d3a0bcc17902b121c614082f08dab000c47d46c78192257a35bc143028e181a143c2870d21089611082250a610dd616b88cc86e70dcc1ba80608797119c283431d8a2211b428583cb06391a8e1d4803900660a444494415873e11321d6c3ad082a0d7a18ec31d07291a461a3834506ed13de363869109ee083436a44f789ee1adc10d869089ef1a440c588730d450afe0368016836b0afc0da42fb85f613dc129849f01b513e620384f88d7f09341ad44bd87d60d42207c4e311950fee0f586be879b102c33d4355871e21c213dc3fb074e103c1aa425f84f6097a1b7c31710ea235c228846f079a142a1aac36f12e622a41aa83c1097a10b24c8c463117507d611a81f4889b101422646d386320b6232ac6d3028e195247fc0650121234e1fc844490ef0a0401380330162227a42dc291059e0aaa02ac01100aa036241fc18f11a513ce16b84fa836f06dc27982d8875702f40f24393887e0eaa082c38902090dfe1c9837e8313118c0c4435b882a0d6a360c51109b110e605e88fe872313cc2214381840e080c322429387520a4a0c3c341072210e41d0818707011ac61cf844c8d4f1ac411086c0886b05fc437413b806a00cc09d41cf886a216c43b41cd839a073a187c6a70d2907d61d3883e838303bc0e04101820207d4187498f843e081c36b498b93161b2410b8692931b233c21a488f843e19421d5c3ab111d22ee20b82351175262e10f8989843218f24c0c2cf1301261e1678291055921e610d82170d591abe11b83b386620eca1adc3ad06b5041e013802506ad04161ed81cb045221e408386af020a21ea1afc03700720d7a4c2c0fb11c122be457814886870d0c4c248db8462236a4c2c40d07a10e2e1c581a49307009401081a6876b0ed4119883e93030a44157406f80de021a4bfc0b501152136113884c92df02dc4be48db8832236a116c18f045a0802464c87705ae232428e435183d60d8420f41c1818a038a0dbc38f07e60d420c4c43d07a6111a0a6c3ab031207040db814d033d128e0c5884e84fb21040f5827d04b500560e581fe8027004c00a810886e303ac251411b81d2046a132c26506e1058e0b6816284a300c412848a181da228206ec0c101b9243e074890e80d3029c034493f814e25ba463c26f118d054e0b58152921b03b449f48598042216247dc0eb121905860b6816086a70c6447d417d82fa0d4a04fc2bd013d23b60bc88ec89df039c27741af82e606ba21ec3a708791876117861c88bf01ac22f494d815e2532310c2350c4105c613b8170876f0edc04b81be9133070444c441188ce104244fc17f113d25b605b808a86a70a0c1a9409f826a027a44dc0b3057a04be097889a920b02d44be486781a2065c482485d816e0a9c4814385824e25b213cc18110b901d603b80750719020e041801684bb0ea443341bd84f209720dac1bd070a06d24bec06d010924260c083bd11220aaa3dac0bd0f69241e0738906819b033448440a380ca028c040415f8296057a034c06912dd25ee168824a92f303cc1854977893e09521a9c35306ed25d613e825e91d70aa4043449980ce020206ec0e9024a126406e47b581ce23ac3da497386de0f0a0f0c0f910c907760ee81e107d122f623288bc823702f408d497180d602bc04348d9850a0c2a1aec03106b904ae09588d886e300c411d83709217060c1bb407181d6242a037c06f00e20e324b7c2b50125079600d81e4918f08ec1ac8252825b04b446348d981e6236222fc0af01090ece1d9845e88eb04ac46c4163805e09ac1ac84750962058a475c8eb01a10946265850f00020942169c2b105a5046e08d84a38292128c068485d817221724b6c069012125ae08e81110e0d25a60cf81a5016a021a4b3c2f90ee5258e38b833f0e31257e039887a92bb1e0c19f878090b3254c42c49598f2207543a44941814a1cd209bc3d5088e119c09b492f87c60f5412082f29237039c3dac0bd01b509b64b187ed04da200a3c6c78d0f6a1e820a9c1d502a508e607680eb0ea50796287849101a104de0f287b712b2079411c83e503ca0f544ae819d071225640ff8349068a112409b893912820d143eb891b125e))) (q (ReplayFast.packedGroup 6 0xb404180d882230444138407f806a01fa06cc24701b109c60908784848f0044152802707060e241a2834b078a09c4476851b048e25a2138c011001e0e0c1e2851b016a070c03040e5805a0a940418927004e0f8c1a2834b06920f5402d804701ca0bc406b88a5127a056c00b806b04d223c43bd83850e5d09a63bd81130fa5020e01683db05060ac4041805b01ea1a4442a83bb0f6d020e0168347047e020a0c1c271058e228c181408389a20d141a4802d0506092c14b82a501061fc40be81830f99020e2688345069200b4141824b052e0ac41528927010609a40be8781014e130c3b582f90b7509a6024818109861de2041c4d1068a0d24016828304960a5c15882a5124e020c08987ff02fa060c3e9417d8d22106c278408381f60d141a4802d0506092c14b82a5004e0d2c0be82690d22106c3348035018a020c448426983061f3a0bec269006203b41a28349005a0a0c1258297068e0b3427884d5097e106c26f84a906ee05f4181814902d20be40918477038200743af44d1869e13443f9434f869e00b2268c02d05620a944938283068a0d2412585ab09861e0c3fe8297070e099c16684d1090e01a439b80af12121efa034c12700d116ae3fe803300721a8c39b87f3056a16aa334c4f10f021fc4055c0ab0ed5185634e8972812b0ee4406409189421c7c38c871b0e1203b419d809080cb02941a3802d047e1a14341892b054a1284032871f0e321c6c38287150e120cec17c809182de11e2032c02d054a12840528345069209fc1258297004e0e0c1a580650146120c23f8477090e05a43c68615006e06a400b8061012202e404a812903ae1d8a253c347005a09fc11f868512560d141a4824b052e0f8c1ea82f1054a009c1a5817b094219a401980b300e6005c437806302d205fc253868981521c32253c683094e11cc24080810e320cec38d46858d761fcc13a87f88d0703b4074876c894f143c23984a7090205240408705024a1c1a334c4a112561cf439b87390e521c04392873304ea03b419d816f01520be423c402f806200bc3d5466390060a7438f465f853a028a30cc0ed0fa1128600e80190e110e16015802d068e049c1c2814903521284253848711ea0acc0b886150a1e00743cc80690f2d18560b4886b0f190e1609388af0709183e05689408bb30d1c1a584730f1a1f240d787b68b9f1c8c3a78751056a074228ac01b003a1d12160c383070e253404c8139058112b640589670ff1125e3b9826b0ed1122e15d8170879f0e0c1e043ab859e05c21c8c3830789039e07383aa86a70f8c1a2834907aa21c412542cb891612fc165434f868e08fa152c345069209fc152432790020ad43fb432587e60e3c1c84313868a0d2403682a911aa23aa053c0350192029a158c3e3068a0d241ea8283079d037636e831f0dd502ae17c80dc80f703dc46c402d805a1fac3f784590fb500b6016807b0fdd01fe062887a80f70eec3dd402d815601ec1a283470fda00b43f4807f056224dc18c869706c61a62158c345068e0c6c19086fd06c61bea0d8c353064a06c203fc02d0fd21fb4055807b070e0d141a3807f0e260ac408f812d062e24d2096c345068e198a042c33d023e198203fc137070601fc4bf896d078901fe09b807f0e9a0c4c042402d80fe1d3417187ed0fce1fbc3e5802d02f61e544b2816f0fd60ccc15988a1025a1f92055c0ab0fdd0c9618d831f0dd102ae05583250156119c3f5807f0e9a0b8c19787e7052e24a427887e4864b0f8c1ea82ed084e1f2a0d8c3530d260c5c33440ab815611a2096c3bf0f7502ae09b812d00fe1d341c483e50aa6185410280ab0cae1864389407b864a051c0d8807b0fd60d141a386f10de61bd41f9838f0fde0b6428a850d09ea21141a7844f06c6041427b845911790c9603d81b10d120d14341838f07e60d1c34287ef05b2145428684f5108a0d3c2278363020a119434341b180fe1d341c483e5026e04b430780ab0e2626740ff82050c9d04b609b807f0e9a0474389899d02221df208ac2a712d901ee03f874d00f61a0408a81370226047c3be899d0e25045603d85cf0d020c5403f874d070e1bd419486e103620ac203dc315070e0454096807b056209b415fc6890646197a136c325064e1b8a096c07f0e9a0454389812d064e17640d8c4c302261df2096c1150d12086431d411580fe1d3409b833d0fca045438980b7010b021400888a50f95045609b811f0c1e0d14341834b0c7605740a8879481a702dc153808b026e0cba039c03300e502ae0cc879502f21eea053c34b0692008415f409382e606c4435407f8f961eec03f83bf0fdd01fe3dd80ab0e62034c3898065092e12b448d87a9014e00bc13687e50902006c075807f022e1e54051816b08ee12942448093022a1f6a049c093058a052208ac12d03b21d9a069c34b068a23b43ca891b0f52125c256848d03aa054c0cb851b00da1df405f811501a502ae24b848d006605ec3ca80eb01560084035887b0176075408c80ce8157246c3d48497095a029c0bd826d01d612342408713022e219c3ca816b016205fc0e381a9117d029e3f283450696029c05587bb0e621c4c47689a10f2a065c0a9426d84c609b224bc4971237075c3ed4287830610a4143426d868a0d1c3f2827104da1f9c214890a892f125c0ec87da892f125c1ed83e50ece) (q (ReplayFast.packedGroup 6 0x9dc015808312062572000c02d000a0a8c0488001067e017c0168005054623c41a7802b01da0d141a48011003611cc0218481091a12d4031824b00b202ac041895d000e240c38b40078fe223ec48780070ed609540ed899a80c700b400282a3067e0a5c15480b30e2d0046000802d000a0a8c17489448003017c0168005054623c41a7802b00ca03b41a2834900020a5c12582e9017e004400c847900c6250c0ec874a80c700ac0768019114e11e402e808300c624dc08b871505f21c1423a871c80c71c1c4cc89368023001401682a311e2017c1a78349068a000414b82e9017e0364125805d00b200ac076831312e2021c008806300d2006c041847708f21dfc393848905f224fc3ae812301c501a63a787430e460ad4165806881b300ac076802d054602ac3a8801b08f102fe01682a30c1e25c44ab4001805a00141518091000a00b415188f100be01941a78001005603b405f80d90032010c25f82a305d20b343a840dd816204ba06cc02d05460ba415487510e9e0ad44b88722817f001401682a311e2017c1a7802b01da006c02184bf08f20b3405540b3822e025636a808080cf043c24c4019803a006406e402b805e076c495400181da00b41518027068a019c04a80ab058e135425f848f09be0c1406c800105d21d3c00d807100861dfc015892b0d8e1cca000c4c906ba000412983630bb902ae076802d05461fc401882f910021dac07884750f02020c1748750810704340414095805a0a8c048c0a10c1e255c03588ea80cf03b418184dd098a019c056860f0fe21ef412b80930d6d019e18184e1030609443f84065805a0d1c11f80ed005a0014151895100ce1c7c0328803015a23c43fc8031003211dc2528149024611cc246805f05d211e43ac84ad11f603c405d80e280cf1fe4018802d000a0a8c40180ad12a203b447882e90eb2006c23c8473095a123405380710f11017e016800500ce017c30c82a311e20d141a482e90fa21f3c3878749067e02b4154801b049609dc3e6803108f211cc17c848d0ec601c4053877a810702fc0f240678fae05bc3db88fd0f21017e02f87d680cb00b408b82e90eb1017e002802d00be045c174874880bf017c1ed83d50862255202fc7d1005a0014151833f0f9d001600283e307aa0bc402f811f021e1e1443187d280bf00141f183d505e2020c38d81130e0e218c387400581220f8c1ea802d00be09fc17883450692092c041802707b60f941a3834b012a01941688175026a02a40028067035e05cc437806101de079a033c7c501ca1f02002c02d004e017c13f80950166019404880ed01060d1c0ba81350032019c24580d7000a02ac45940678106017c016827f01220254013806502ea04d400c80b301da1a14017806708ee120c0024065812a017c01a800f008e22ac253817b00c9001604a809101da0d141a4802d00be09fc12582970106009c1a38175026a08fc00240b3868a0d2c0dd40058032020405180050e7a1cac0b1873280cf025404880ed068a0d24016805f04fe092c14b83e307aa0bc40418027069600cc0598175026a02a403381bb82d2056c3c6417587b60f540f7843080cf01cc00c847708d6120c040806300060014033807f0eee11ec3ae41358e3e1c6c072c33b12a9035e1a2834904fe092c1a3803100560eac39940ab805a0d1c342827502e20ae440a40958122017c01683bd0f820cec2a386150f6d0246048809500bd02461f183d5005a017c13f82f1068a0d24125829701061c6405480d70902024400c880b01561a143d7890d1345035e04080a300ce1cdc03987828157017c04187190122202c3f98345069200b413f824b052e02ac39b80930f7d02ae0548019068e0d2c051848308fe121c0558167035223fc09487df03be1db2055c16902ea18641ae4091805a0d1c0b882b9101102161c18389068e0d2c0ba816710ca075c05c81ba80bf020c1c382af0156017c4038719053a021202fc0ab005a0d141a48083070e0abc12582770506098c02f892701da035c18184e109ae039426b80ad059a024400c829d0fea00c4287816f0fa605ec3ce4091868a0d2c38a803102b60242072c0ad005a0d141a48387055e092c14182631022198c16640d781da02ac01683450692020c1c382af049609dc141826300be01740258353124e009c1a380d7122220443fc84ad0cc607043328123049e074206bc387055e0f6c1ea80d702de037407284310fa6047c14e812d0ccd03960bd878d0f2e0be40ed875e81bb1c240bd870e81af03741a2834b01ae056c25040dd8bf224aa06bc0ed015a249c287847309c21204182841b01ae037447b826881bb249c49b40d780e6035c3fa871501ba1cca06bc387055e249c17c80d708ea1c143b7872501bb047c32f40d7870e0e0c161873b064e203c06e8936815700b41a2834901060e1c157824b04ee0a0c131805d00960d4c49380270ffe1ff438b88030fe203b400c811f015200c405580e508f20be406b876b100211d403c40e582de1f3c0bd879881af0be43b58801026a0702055c0c7018a02ac3c04083805a009c1f183d5054a020c05080ad0c1e1ef4019806b10f603941788033004e01ac43d80d7048d0396158818101ae2242041c3e307aa020c17840d980520d1406c836306ce149402140d980520d141a385e70a4e0dac021408381ca) (ReplayFast.packedGroup 6 0x24c1a5834511da00fc24e84b10f26057c3d340038d121cb405687bd08be1f0c03580a1068a0af404d809d02720532000c02d0006000434482a500c50006016800105ca0b84015892306a60e1c157802f00060a5c1a2834b000e006c0b4808100be00640028483091e241c034815b07721e343eb81db0ee500660b780190f6d001e015802f005a000417082e506a60a5c003805f12921c52003c02d00020b94170802b12460d4c1c382af005e0a5c1a380070062241c2488485014608fc38a4031805a000414080310a661fda018c9490ed204ac3bf401b805a000417282e10056248c0218353070e0abc01780eb00360a5c018824d08e609ac032805f000a120c247890700d20ee43c488150256125a034c8170eea04ac3c54005805a000417082e506a60a5c0178387055e019402f89230006028c00283b90f8d019639083b90e3d00ae016800300020b843e0802d054a00ac001833d0f79010e0168001005e1234038802b05c20b941a9829700ca241c02182a500d2029c3b5833d0edd01a6015802d00020b843c0833d0f09010e00087070e0a04ac38e402b805a000417282e100860a9449180030d1200bc1a9829700560194386402b805e03ac016800100860a940018689069e01a41b0801b0502009c1a28347010603e404287a5005611cc13587fb084e13dc1b483650df1020e00187b68103000c3864069808601a404083b90fb102063eb8069805a0004021828101f20a1c40c842706150196240848d0129010e1c18003078a000c016800105020e0c1a28347078e108c1bb805b0085018e00180ad0f79010e016800105020c2a017c02d00020b940018746800f00040168347005e122c003877e805f25243994007868e122c44d87f6800b1e2439e889b1029000e016800105c20b941a98387000a0abc1de8027068e000c019848b012623f43c6800711361b1c40a87f704d61d5a003c02d00020b841728353070e001415783bd0006024c47e878d068e122c0178043077e03ac016800105c20b941a98387000a0abc1de88190e421e2c3fd80a9000d000e0218005005a000417082e506a60a5c032894900c6000c380872700bf02a403888e300cd000e016800105c20b941a98387000a0abc0018281077a035c02180eb01720a5c01380a500be00d4079807900c202ec0b480d103ca124424280a30e3e09ac38a4065805a000417082e506a60e1c00282af077e205a031c043005a000414082e105ca0d4c1c38005055e0ef405c8027129204ac02f87010e7a1ccc392826b121e05b439781e10e55017e021802d00020b841728353070e00141578003052e017c03180a30906123c48383bf0ee9018e3da870480bf0294075801b005a000417082e506a60e1c00282af077a000c14b8347069604a438284970ee61d9405181af0902268c3b04043805a000417082e506a60e1c00282af077e1d6a003c26b0105001605a834b068a23b401682a500060004140802707060e1c002800710ee227c3078035006e00e4161804300be018c3b487250ebe0ad40ea858280c700b400082e105ca0d4c14b80bd120e0dc42488493025212bc25d87390e521cac0a9821d0655017e307802d00020b843ff87350ed604a408d4043870e0e0c01c82c3006e00a401a860f01d600b400082e1068e21cc02187990e6a1dac0ea81290872162c1278582808700b400082e1067a099c3ce876f0f6205ac0734007805a0004170800700860cf43e94043805a0a943e74007805a0a9400380ad0f9d001e0168001000a000c075834b068a23b4172895901aa123424782a5068e1f240d787cf11ae1f5c016800105ca14541708353052e09cc4d185d9092a253a002c02d00020b9405a8281004e001401a889f0e910016016800105ca1d0437f80e9005a000417282a50ea20b843aa833d016a000c1a982970502009c43b889f0e4600e4094874f04ce173a001c02d00020b84172811902421d52000c02d068a0d2400282a300020a0c12582e9052e0aa400181810086001c0be8753022e1c62021c02d000a0a8c0008283068a000c1dd8805069224e41b083150085000e0168001000a0a8c001897b12e5000e00187d080871a341928692800700b4002800105060d141a4824b05520ba44a58002800f1c5c08b8750800700b400282a300020d8418a8345000e0c94001868c800f0d241a2802d000a0004141893905461a4c001c33f0f790006000805f000605bc003801103ae05ec3c94011868a0d2c3d288ed0f19001e000805f000e0004001816f00be05a4008401982f61e3a008c3470696059c0eb8793068a0d2c44c8158800f05ec3c640038002017c0bd878d03ae1f8a000c02d000a0ba400087530472017c001802b005a001415187fd015a23c40418783000e0c4c38c4007800200b400282a311e21d4c02f890f0eda07643ef4003800600b400282a300021ff405688f1068a0d1c1a4817104ee0acc12582e9052e0aa411c8753058e1c6400c811709aa151423b4003805a0d1c11f805f000e00640008719005a001415187fd015a23c40158011052e00b400282a305d208e44a28473022e1204040800303c9004601680050546251c3fe80ad068a0d2412582e900ba08e44a2890f01061db423a895c800f00b400282a300021ff4056805f11e20d141a482e9055208e44a2824b00b2)))) (q (q (ReplayFast.packedGroup 6 0xbcc16a891c808301a4020800b007a00fc031840508a2148428f851d09ea1334288850b05aa01fc1b0836303d601f203fc3ef0046009c1bf841d05fe0bcc200858e80fb081432a406980d20c5c146851d0a22261418840698016113c0344071831e23840e5816508320edc17b4069862e002c146803d007e0fbc20288e101f60c4427384cd06a2051c2a64041801600fc20288cf034214b418b828d0a160c4416a80fb01fa03fc2ae80410acd018e005831d0a0600fc18b88cd007a0b540058875089e00fc1f78505080a013c011802700a60c2c2e084bd05e501060278023004e014c11683d900bd00fe2a8814709ed00f601e80410bbd00f602081470a9100ee0058069004a118401d8361007a00fc2f5836303d617ba01fc063034200fa031c00b007600f4012846100c601c40d0821d0add01c6005836100e20e3c1b188ad03d616ba038c00b0b5a020445640638042009c4c3403d8042009c4c380690be6009423085e9071e13dc01e85b08077002c034802508c2008401381a1130e00ec27b85e90be616c41c7803d915a175201dc021004e261c034802508c200f401d803f8ae208842c3403b804a11840348021004e261c01e803b07da10140118063083a0bfc177803f062a174443f85ac80c70fb40108027130e140c280846d108a110c18c84150b4d00fe012846100760fb4011802705de0c5422181b70a1a211420a856b02a2160201ec5eb0aee16cc20a852109ea0dfc2c7400b807a002c01f85a300d2018c2fb4065809e008c013805300c901a60278023004e014c196806586160bba01fc03d008217b42ed85e3062e0a342bc800b0bea013c010805100a600fc27384db0b960c2c1808421049a21042ac83770d8a01f440f403f807a0c4407d88e1007e165a031c591007a08842bc4041804a009c2018356801700f42ed80270b96178c00585a3110613a427a84e70b22104c16b843707fa04142bc88b7117208842f685f10bee0fdc1bf83430876119c1b081c9088a0b74215400b807a164401385cb0042002c012805308c217b42bc8987117205442da825b066620f42f8403d808200f403480630d5e0192031c04f0046009c02983d300c500f6034804f00460094013805300e200f418582ef062a01fc2e285b10baa13cc237851705b217a4230832e80ff01c401e83ed0046009c027806900a60c2c1778315004a01fc2dc85cd01061424230859c80ff01c401e80850046009c027806900a60c2c177831507da0104012835700fd0216038803d00d201040278023004e014c1f5840306160bbc18a808300fe17142d885e90baa0e3c1ce40838b7217342d485df05ae0d5203fc07f0ba216b42de839d0103068401d407f88660d0416c85130a1a136c26684e300fe16942d38301080e0b5c27c842109b20bf41e8836906c608f407480c305f501fe1c781a1043a15bc1ce856c80e30104032840100d2013c011802700a608dc18582f307ba10f201ec0690082013c011802700a6158c2f085b30be608dc18585c905de0c542eb84f309ce136c210824f0bde00f444e406980d208dc45e4069808201962af8041028e14a2031c3dd00bf0c2c179404384120e02020c1430282150a01fc0ff0ab100f611983b503d621040b2803d077606d201ec00b04f900ee1c783970ae500c61f688c4805f119c469402d87fe041a015c037006a0f9c1ee81ec8037066c42540098012000200cc00110ba00261208892800f00041208930800b24bc00040038082028400080a9014a000c00289570e020ef4049871f0e16001c38a823b06b20064382802d0e0e030409280090036095424f80de8037001c38a800104820e1c17c871d0e320af414282e305a5002600280a900321c140208957014a1c0400180930e160ef438f80070e2a0d640168707024a006c000823b00660284381802b05f21c641428008805b226c38e402b92ee13ba00dc001068a0d1c012801b0bc9006600280a900060294380801912ad006e1a6870880331c440d9809f0e39001600180ad01420014307806b003600643ee401b815a0014001800106960d14476879900360d34401860f012602841ed83e503da01ac1a38349036625d4160401b815a0d2c001834511da00143cc860f01261eb40a58033004201ac43d80bb007a006c25584af092200ac3b580a700fe25843a881d5019d00ae01e803f014211ea00dc14b007e05540cb851a800b000c0528005077e1cfa004c89f0dfd001e15d802a800b00141ea885d0002090401984c307c60bd2002c033004201ac43d800301260ef41a5834511da00ec05083e5000a001c44b809d035206b400d802b01c202ec00083470eba1d7c3b08769133e052c11d81610caa0024259402b868e0d240de401b932a000a003c34b00060d1447683bd00d600cc010887b0176001415982bd0576001a00cc13303660262004c001003e0d141a3814b069a002408186f6800f0f94001809300760284000801f07120d141a387b30f3e1e1c3b887f7102a052c003823b069a0d6446386a90dee131c09980090402040c36d4007824602640d987e0800b0014091812501360af43c34005800601ac019802110f6024c0508005013a0acc15e82bb0f6602ec01e80db0006126c26587f70002231c1de8814800b01ac019802110f6001405d803d01b5001600181b30352) (q (ReplayFast.packedGroup 6 0x7e4218013815201d400f88e90192004c19782a1016610fc0748393116a21a442581f900ae23bc08e401f815201d403680b3012a02b423483a7003e25f447788890175007e43488d10196007a04ac0a900ea025407f407580ea02cc04fc117013e1164089409f822e245c0594077813e25e203ac0a900ea0f5403b811b088d01de05480b3087e01d409080010482038c197407580ee01d40548189066d01de05e80a908b20cda03ac077015202cc21f832f017a11a422a845700ea042406682e701c7261c19a40bd815202cc05e80e3018e240442740bd80ee02a4059843f03ee038c17582df07d2116c19b4077908602f443185f9016602ec2348102803f01dc084401d803e00743fc412186fa01f208ec1e307e2059a059c0a9023a046c059411d924202ca08dc463066d045e054833681d30e9c1d4833880bb01741bb406f884e03a200dc0b5003601ba078c02d09f902ce10b80b2803702d400d88b48167081c10f86c28153051c03840838092011c0f98082806313e4018850306f61b0204bc361049a0d6c32a408b851e02a2044c09704620f5a02ac08900aa022a00bc4190166005a038c98b132201c431e80f100e2222c10a861081e301c40784113839607f2038c8791116263c42982070db21b3c205807108de148c47386bd0b26113c4368655002e1b3203ec3db00f9043e153832e80e31b3c36580710da1043612780988157000412080aa80fb0f541f283e300f9041e1ea83db086101c616b807082070474090882081ff048408c883281fb101428c841e81df03bc447400b801610aa079c87d122903be10480ee81e318f4101865081df080c364401d8002007400f879681db199c18b868681d7000414f82990e2d03a607c889481cf039c074820f04221ab2074c6c904161ae2073c6a70dad027e1448285078901360e181c50099019e01980668103027c04040bb882e02ea010c28500410396089810f0e35038e08e81191039036e06d80a4804702d401140e18096011c18540b1816220c4094883a8163049c0928828810f021c09381251045019e0588022807f00fc03340df8522223206dc207043e086c35940d9870e0aaa06bc02d0c2e0854322406783620afc340403f807e019c19483210dc103560a386a081a3252404840cf8282051c2b040c387120692060c19b071902fe1c481a2817b047408c8121103502ee11588e4809f02d402740a38002069c38687c500fe1e3a00ec01d069a09bc122408580660212050c0a1014502ce1d8835e815b116423440ab870e0ab2054c3a3089902963058633040a1822051c837025220b2050c127024a209204fc127024a209a04ec09d0d3e051c2fd409d8286050431e409b862e11c204cc2d7116213ca032c46500c9025606388e88127053c0ab4091870e0e0c1614087905604a441a408581620132041c035006e078a03fc199069a01fa040c839025220ba03fc6b5028e184a03ec3e905da0904000401782ca005a031c1ff03260f940e9806280f30ecc071406180d21144229846f0309005e1d788f304b2025c11881bf03220634030801701c2236a038c28d063e0c32034c0690a46145c18c84ec80d301f403c80710a4601a203ec0710a4607c4228406988a2114c205806880f301c429188df00fa01e4377407d8a46237c28b831900f901c62918451081601c401788df00fd01c6040841100e1020629188df00f201fe0a3867a80fb1144205807c80e3148c46e852311be01c418a851700fb114422983c906f2110c3774071862a148c28b807100f2114422983c906f2110c03440798a462372038c52311ba148c22983150a46145c1bc807109721142038c523089e1bb2034c3a106da0fea033c1b1007e1bd2005c00b06e50196005827a80c7002c14940618016073202fc00b113d014e005891080a3002c0ca404f801601e200bc00b002d01360058060808310fc41f403f863609b201ec22700e1007e00f826480770674482402585360092016c21f043208743044027849e1082012c0a900cd008e0058061113e06042164021801602e413c889f0859002e2aa892108c6257c010800b009e01340288053043614c2010c21500170084005895b031600ec2be400b801600f42b28575080a239c28f84cd108e15c4180856c804300842b2820d0a590086011800b007a00fc4c18021004a0e2c0168027040616242c6840511ce148402083bf055a15fc0c3828d0b0901060118921007f15dc4ad818b0b1e080c2ca403d88221552005c00b009e013402880530a5e051c2bd4023807a00fc0118564807f013c026805100a6089201ec20912b6062c10c857c8077085c29b400b801600ec2c7884d0b2a06841058576807721340d086aa801710440054023844614b2005c023004e00ec01e804100c60d840d085690016168401f82ef062a06dc0a8857e807f013c029830a801700ec0208053007a018c1b0859d007e0fbc005804f0046009c20080650b360c5402f840505aa103c2cc850109f1018e01d80410b3a00f401f83ef001607ac2cf8363089e147c26684f90b31010601f803d0082018c1b0836303d6174a031c0630082002c01f8405007a11441f7851f099a13e42db40638b9a01060278053007e0104185800b0046009c177831500c60dd42dc40638016008c01382ef062a0a3420285e10802) (ReplayFast.packedGroup 6 0x18b200fc61d003e0824231862e803f189c45d862880030004060401d8002010200dc00111090066000825c802700f411740038316000a008c5fb04321812005c4050799002600081dc800f00044284005863203ca001c43f00c50006000800b07c20014070807c80030014000824100060364003800b00f6001400440038016001c002800900f6004c001801901d6006c008833d023e1c5a00cc361070600fc09b897f0789004e00380050012004c005807a8027001c00180050002004c029880305320cf43304013868a002c1ef4003800e0014005800104820024001807b01b1000e0018013000a0efc4094013800a1f02001c005000e002400287ff002620440058001068a0d1c00c880f12921fd400182c505361c6c4b8805b012219c433983630cdd000e000823b000a1ffc408826f00060e0c12183c508fa1304269848305920acc15a873901ba25c43c280250e35006600287ff1022000400c801b05361c6c01181108037002c27b8345068e1b941b186e6802700140058345068e0a2448587d2802304b40058666800f001c002c005008e012c005830b000a004c02d80108027002c02a8039006a0d141a380e11232171c2df892d0b8500460058055007200d41a283470a7e154c2a5854f06c612b2002c011000a0074008801b000b004400980051296007c09b8179004225640058345068e18fc32086430c120d8c02f402187aa00b4223401f8022004c00f83bf00ad007e002803a80270044009890512c20e241f281ff0149004e0098011068a0d2c476800500160e0c09b810f078211a4016895903ea0272002c00b13260012008c389068a004400f81a3009a028a00fc0110706007c02681370041007e00883830712067c08a83c48033002c4aa40138032004c00f801900ba006e07a801a80270f540278447003204dc0bc805b00ba004c000834500ce118c08282e30052002c1a2834709ee1a34347893707de0e6c07e40298052258a027c05d0032007400983cf00ba016400c800b02f603d40bf80ad08d201b4062806b086a0214027406d87120f940ff83db068e0d2c0f684eb01b501ae000824107b60d1c1a482e3018a01e4130828a80bf1e840cc871e80bb017400c83bf00ba017c00c403b91fa00ea02fc0b9000a0a1402f87d880bb006402d80010482017409b817900d602ac0368959126618d2036c00b02fe23bc0e3884d014901ae09b806790a625fa02ec01900260d141a5805d11da015a02ec05b00160d141a3805d12b2190c31f864106c61f5a02ec3cf005b01bc002401f877e1f62009c01900160eec1de899307aa111c402800b002618f410c86928037002c44a4019805a006409b801b022a1edc1a2817b0145006e1c88019803e002c1a383450036006402e88608037007c016801b026e0e241f281ff12d6029202dc00b002501662618056805b002c01680ad0f7100b60058996803f007c09b8383068a00441e2804d0059004600887b6809b0d141a5815c803f007c1c1834506960f14026815d021e02fa026c383078a0e241a2819f005b04540514021821e0f1200fc00b000a0a243488177068e0d1402c890b03d1004649d800b804222ac00585f9003e008437f400b8822002c18383090042007c47e89590022013401686448077030c000834510321c8403f87a28043007c0058427085203e41ed83d50002090447e8011068a0f3c010830f0a95007e3db800b0706109c21483c28033016c430400b8016041c1ea83db085e0eec00c401d8bf21bfa00cc7b70017001407a886107c201f4005817b068a034c00c8425077e028a00cc00b02f60f54069844701860e241f2801c80170014431800b02f600041a2801f084a00644b180c30053254403f879a8033007c233800b07120f940ff8018803f002c402838907ca07fc1ea8447003305ec06180e68017002c212800507120f940ff801b02f600440008345003225443cd834d0d2e08243294019802203bc349400b800a20141ed83d5003203d40088547001500760ff80da80330e0c05a83c6802301d400c807700ea006400f83470692097c05b82e30222240c14b8003098600dc014800100ce00ec1de8011019e01c40a2801c80cf006403a801f05c60444261804900da029c05b83830712217c0dc817b1151006600f894b00322582011c0010482031c1718022803f02a400f402381b2216200fc075003e008c21387d48047205c00fc01f08ca0cda00fc3cf00ea108c40b807508460f6c1c1806700d6008c171801f00e604c4068845d0665008e03a806701ee108c144800104820f6c1c183d505c60364011406b80ea019c035807785c60df2035c07500020904171833501b225c406840678152252c492807508460a241ed838907aa0c2419a80d100ce02bc035885e8047254c01183c680eb00141ed83d500ea24f403b842f000e119c19788cb015501de002886300eb25ac0028075003704dc00d407581520e241f281ff01aa084c3524059870601da02bc00104820e1c156832e80ab012c0248690803f03943c2811f0e0d004e059807500260d1c1a283e507120e0c0ff801f120a25f44b7805900ae0ddc1e2401f80260e241f280b303f601d409b80ad07ca0e240ff893d02321d6a009c0b30026027a00dc85300a9004e05480b300ea004c00f885d087e03a400d811b078d))) (q (q (ReplayFast.packedGroup 5 0xdbc31a4001802618ec18c801907520b3c148898110b6000412083c506c20c9406f863e8033004c31d80210c8e0064012864506320182012c0210c8e006401788df110d006600c80239086191200cc51d08da18ec36988750c7e006431a40218042008c23288868047008431c840708c619140098301004618dc31d83190062043404c83610d7e1902011c6210037006c008402191760272005c00b0c81006e0a180128033100c124839908c2024c00c40139312004a00bc025028e0042009c0290d25000e001867d04121932001c003082219ea001c0030013011432640038006214c004400b802e007a004c00b0cf9000e0108009000619b2005c2190c71000e33a80030cfa21d4227844d0cf20e8400940038cea19dc14b806908de008400486750cee010407d800305b600fa001c41b0c9a026c00880470cda0224001801e801319d433b8317051a112c159839f082a00ac01682c511020ccc28e80fb099e0adc33e8511011a049c21d84010a16004416a813f001204f2001c66d001618e41d488e70a3a1444101864d1086006c18a80030cea03ec01140478c1a085431c4045840618e200ec2910039010618b8022807f050c008403b8406195a01cc315005d004601c8010802b062c00a4039807e00e4303803b003e0e8401284530a3e13342fd88490bfd00fe2088602807721342fe82030bf500e601b801080630c641f68030806f118c490400d9106230c4244003801a000a01ac00d00c900ce0068050804723e4188828d0041003600680cf01520032007c40b1319003600680230a7208a4113852b006623040074033801a008c29c82290396062c46081fe8047080c29a400f808a00cc01a8049038e021a006c023001e00340858033006a028409d852a80570e7c04540238046155c01b855307f200ac00340378836020a011c023006600d401b80390a5500de01d855b0a8e008c0198035006e04f42a780fb081206ac2a0403991820202011c5470072008c29e40398076156c01b854f089e00e428e40238076008a01cc6a30a760c742a04037807200dc1d288f28077110401d8041007e08d409d4041888207d401d403f8882151c01d83ad0a9e14fc20683310262150429e88bd0632093c2a98301013100ee29588c1006600d405080b101021194056402980522482016c4e90a42215a014c46308ce1a0442986610d2a100427b88df0892147418a851109fe0b5c33b40258d3e085c300402385660cca010c6df028e197200fc6250c46008430e801f0c62189c034846f041218bc44185070c3d008630e82090c5e008400f86310c4e237c28f84cd0c46212430d402188ce) (ReplayFast.packedGroup 4 0x2a4005400d8002000e01b800b0152003400880030452128c10a860c8023002c0548013001a2124280884511bd003600580a900261a2c429866b001a19fa005c01b000f050400b4005873a0022000c00500021044443400180260084323863b000218dc20a851d0a22001c00c8634800f214c002c005004618ca002c00b000e221c00283cb0c89001600086370c7600843238013000a18e2003c6390c7600843238405000218dc358851d0a22001c00f828f130a0a52005c0210c8e18ec00086370c6a002c44384050d62147431c85111106004a005c639000218d431d8637051e0084323839f1102232401c8644800f18ec00086370042191c003828f073e232431c4007800e191431d83190025001e48f80210c8e000431b863b005a139425b851d0a2218ac07d82db002a004404786088003002c319863b0c7200843238001062a001c00f801d0c8a0cb431a828d11920e6c01e8640803b002c3198001088200741974007801618cc01086470c76004c31c8001062a0e8446481cf051a03ec31a832d0c8a0dd448a888707d600cc003400b8016008e10486448017002c31a832d0001002e00083150c760084323863905ae0404008828d11920e841cd800a8003000421d8645087e08243194019910618e2000c02300260084323863b0002)) (q (ReplayFast.packedGroup 3 0x2a000c005000e0002002c0a90001000e00780028003004400980010cb60014310800a800b000432d800d0012195c00b800507e6005200bc00d071e005601a8652800b192c00680050c9d0026325864f0002196c00680150011000600680170c920c8c000864f0a1a0a3427184d90011000600680170c920c8c1ca83f50001005e327800d0032194c1f980168033244c32b800d07da193c00bc9150011005618c82d709f6139c26d80310842009c04b40038006035a008c0030085003e00180f0801b1964001c411006e004400180fb001a004400988530cf61a1c076800f0d35000e008800b05b60004001803a8023) (ReplayFast.packedGroup 0 0x80031116)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14738 : (runProg 6 (evenMask 217) (s14738,get4 s14738 0) p14738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  intro h16 h30 h32 h47 h64 h78 h90 h91 h96 h106 h107 h109 h112 h118 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u32 (R u30 (R u16 Z1609 16) 30) 32)
  have u28 := (R u32 (R u30 (R u16 Z1618 16) 30) 32)
  have u24 := (R u32 (R u30 (R u16 Z1620 16) 30) 32)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s14738 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6662 u47 47),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1499,(R u121 (R u106 Z2978 106) 121),(R (R Z4744 u78 78) u112 112)⟩,⟨Z250,(R u68 Z1859 68),Z3373,(R (R (R Z4876 u78 78) u109 109) u112 112)⟩,⟨Z615,Z2248,Z3858,Z5954⟩,⟨(R u68 Z1015 68),(R u53 Z2736 53),(R Z4270 u90 90),Z6270⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z6880 u64 64),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u30 Z1518 30),(R (R Z3075 u28 28) u64 64),(R Z4773 u78 78)⟩,⟨Z334,Z1959,Z3469,(R Z4972 u112 112)⟩,⟨(R u30 (R u16 Z668 16) 30),Z2358,Z3884,(R Z6026 u64 64)⟩,⟨(R Z1125 u118 118),(R u53 Z2821 53),Z4506,Z6394⟩⟩,⟨⟨(R u4 Z154 4),Z1712,Z3158,(R (R Z4794 u78 78) u90 90)⟩,⟨(R u1 Z398 1),Z2024,Z3635,(R (R Z5333 u90 90) u112 112)⟩,⟨(R u32 (R u16 Z761 16) 32),(R u57 (R u53 Z2512 53) 57),(R (R Z4020 u78 78) u109 109),Z6102⟩,⟨(R u120 Z1212 120),(R u120 (R Z2906 u118 118) 120),(R Z4602 u107 107),(R Z6478 u24 24)⟩⟩,⟨⟨(R u68 Z174 68),(R Z1817 u107 107),Z3291,(R (R Z4842 u78 78) u112 112)⟩,⟨(R u91 Z531 91),(R u106 Z2173 106),Z3729,(R (R Z5680 u109 109) u112 112)⟩,⟨Z940,Z2666,(R Z4096 u112 112),Z6182⟩,⟨(R u91 Z1386 91),(R u121 Z2939 121),(R Z4666 u112 112),(R (R Z6590 u31 31) u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6678 u47 47),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u32 (R u30 Z1504 30) 32),(R u57 Z3010 57),(R (R Z4752 u78 78) u90 90)⟩,⟨(R Z279 u78 78),(R u68 Z1864 68),Z3385,(R (R Z4881 u78 78) u109 109)⟩,⟨(R (R Z647 u78 78) u109 109),(R u106 Z2284 106),Z3866,Z5974⟩,⟨(R u117 Z1053 117),(R u117 Z2748 117),(R Z4290 u90 90),Z6286⟩⟩,⟨⟨⟨Z88,(R Z6916 u64 64),Z88,Z88⟩,(R u91 Z1591 91),Z3098,(R Z4778 u78 78)⟩,⟨(R u16 (R u4 Z345 4) 16),Z1968,Z3475,Z5042⟩,⟨(R u16 Z710 16),Z2368,(R Z3974 u78 78),Z6046⟩,⟨Z1129,(R u120 (R u117 Z2835 117) 120),(R Z4526 u112 112),Z6418⟩⟩,⟨⟨(R u68 Z162 68),(R u106 Z1755 106),(R (R Z3209 u94 94) u118 118),(R Z4814 u78 78)⟩,⟨(R u65 Z424 65),(R Z2053 u56 56),Z3645,(R (R Z5401 u90 90) u112 112)⟩,⟨(R u16 Z780 16),(R u121 (R u117 Z2550 117) 121),(R Z4026 u78 78),(R Z6126 u28 28)⟩,⟨Z1235,(R u57 Z2914 57),(R Z4614 u107 107),(R (R Z6498 u28 28) u31 31)⟩⟩,⟨⟨(R u1 Z186 1),(R u4 Z1827 4),(R (R Z3313 u96 96) u112 112),(R Z4847 u78 78)⟩,⟨(R u16 (R u4 Z551 4) 16),(R u106 Z2180 106),Z3738,(R Z5691 u112 112)⟩,⟨Z970,Z2680,Z4142,Z6206⟩,⟨(R u91 Z1391 91),(R u121 Z2945 121),Z4682,Z6614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6694,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u30 Z1509 30),(R u121 Z3027 121),(R (R Z4761 u78 78) u112 112)⟩,⟨Z302,(R u117 Z1900 117),Z3417,(R (R Z4886 u78 78) u112 112)⟩,⟨(R u30 (R u16 Z655 16) 30),(R Z2319 u47 47),Z3875,(R Z5994 u31 31)⟩,⟨(R u117 Z1065 117),(R u53 Z2759 53),(R Z4310 u90 90),(R Z6358 u28 28)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6931 u64 64),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u91 Z1596 91),Z3102,(R Z4783 u78 78)⟩,⟨(R u68 Z366 68),(R Z1975 u118 118),Z3498,(R Z5108 u112 112)⟩,⟨Z747,Z2447,(R Z3984 u78 78),Z6070⟩,⟨Z1161,(R u117 Z2845 117),Z4542,Z6434⟩⟩,⟨⟨(R u68 Z166 68),Z1787,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z4819 u78 78) u112 112)⟩,⟨(R Z462 u42 42),(R u120 Z2072 120),Z3689,(R (R Z5559 u109 109) u112 112)⟩,⟨Z882,Z2582,(R Z4038 u78 78),Z6146⟩,⟨(R u121 Z1279 121),(R u57 Z2929 57),(R Z4626 u109 109),(R Z6514 u28 28)⟩⟩,⟨⟨(R u65 Z208 65),(R u4 Z1836 4),Z3341,(R Z4854 u78 78)⟩,⟨(R u68 Z580 68),(R u106 Z2185 106),Z3756,(R (R Z5817 u109 109) u112 112)⟩,⟨(R u68 Z999 68),Z2706,(R Z4162 u112 112),(R Z6222 u47 47)⟩,⟨(R u91 Z1430 91),(R u57 Z2950 57),Z4706,Z6630⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6710 u64 64),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u32 (R u30 Z1513 30) 32),(R u121 (R u91 Z3040 91) 121),(R Z4767 u78 78)⟩,⟨Z328,Z1935,Z3425,(R Z4896 u78 78)⟩,⟨(R u30 (R u16 Z664 16) 30),Z2351,Z3880,Z6010⟩,⟨(R u30 Z1093 30),Z2806,(R Z4478 u107 107),Z6378⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7185 u47 47),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1603 u96 96),(R u57 (R u53 Z3123 53) 57),(R (R (R Z4790 u78 78) u90 90) u107 107)⟩,⟨(R u68 Z379 68),Z2008,Z3596,(R Z5176 u112 112)⟩,⟨Z751,(R (R Z2451 u109 109) u112 112),(R Z3996 u78 78),Z6086⟩,⟨Z1178,(R u120 Z2902 120),(R (R Z4594 u107 107) u112 112),(R (R Z6458 u24 24) u31 31)⟩⟩,⟨⟨(R u68 Z170 68),Z1803,Z3247,(R Z4824 u78 78)⟩,⟨(R (R Z487 u78 78) u90 90),(R u121 (R u106 Z2117 106) 121),Z3696,(R Z5571 u112 112)⟩,⟨Z913,Z2623,(R Z4046 u78 78),Z6162⟩,⟨(R u91 Z1373 91),(R u121 Z2934 121),(R Z4644 u109 109),(R (R Z6530 u28 28) u64 64)⟩⟩,⟨⟨Z225,(R u68 Z1851 68),Z3355,(R (R Z4871 u78 78) u107 107)⟩,⟨(R u68 Z592 68),Z2198,Z3823,(R Z5838 u112 112)⟩,⟨(R u68 Z1008 68),(R u53 Z2721 53),Z4186,(R Z6246 u24 24)⟩,⟨Z1487,(R u121 Z2973 121),(R Z4734 u78 78),Z6646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6666,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u32 (R u30 Z1501 30) 32),(R u121 (R u106 Z2980 106) 121),(R Z4748 u78 78)⟩,⟨Z258,(R u68 Z1860 68),Z3375,(R (R Z4877 u78 78) u109 109)⟩,⟨Z619,(R Z2264 u42 42),Z3859,Z5958⟩,⟨(R u68 Z1016 68),(R u117 Z2742 117),(R Z4272 u90 90),Z6274⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z6905 u24 24),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u30 Z1519 30),Z3095,(R (R Z4775 u78 78) u107 107)⟩,⟨(R u4 Z335 4),Z1961,Z3470,(R Z5039 u112 112)⟩,⟨Z705,Z2362,Z3885,Z6030⟩,⟨(R (R Z1126 u94 94) u118 118),(R u53 Z2822 53),Z4510,(R Z6398 u64 64)⟩⟩,⟨⟨(R u4 Z158 4),(R Z1734 u42 42),(R Z3179 u64 64),(R (R Z4796 u78 78) u90 90)⟩,⟨(R u1 Z401 1),Z2026,Z3641,(R Z5338 u90 90)⟩,⟨(R u32 (R u16 Z768 16) 32),(R u57 (R u53 Z2518 53) 57),(R (R Z4022 u78 78) u112 112),Z6106⟩,⟨(R u120 Z1221 120),(R u120 (R Z2907 u118 118) 120),(R Z4604 u107 107),(R (R Z6482 u24 24) u47 47)⟩⟩,⟨⟨Z175,Z1818,(R u120 Z3292 120),(R Z4843 u78 78)⟩,⟨(R Z541 u107 107),(R u106 Z2175 106),Z3733,(R Z5685 u109 109)⟩,⟨(R Z941 u27 27),Z2668,Z4114,(R Z6190 u28 28)⟩,⟨(R u91 Z1388 91),(R u121 Z2942 121),(R Z4670 u112 112),(R Z6594 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6682,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u30 Z1505 30),(R u57 Z3011 57),(R Z4754 u78 78)⟩,⟨(R Z280 u78 78),Z1865,Z3390,(R (R Z4882 u78 78) u109 109)⟩,⟨(R (R Z650 u78 78) u109 109),(R (R Z2293 u107 107) u112 112),Z3868,Z5978⟩,⟨(R u117 Z1058 117),(R u117 Z2751 117),(R Z4296 u90 90),(R Z6290 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z6920 u24 24),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u91 Z1592 91),Z3099,(R Z4779 u78 78)⟩,⟨(R u4 Z347 4),(R Z1971 u118 118),Z3488,(R Z5074 u90 90)⟩,⟨Z744,(R Z2374 u42 42),(R Z3976 u78 78),Z6050⟩,⟨(R (R Z1153 u24 24) u31 31),(R u120 (R u117 Z2836 117) 120),(R Z4528 u112 112),Z6422⟩⟩,⟨⟨(R u68 Z163 68),Z1761,Z3211,(R Z4815 u78 78)⟩,⟨(R u65 Z430 65),(R Z2055 u56 56),Z3647,(R Z5525 u112 112)⟩,⟨(R u1 Z814 1),(R u121 (R u117 Z2551 117) 121),(R Z4028 u78 78),(R Z6134 u31 31)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u57 Z2917 57),(R Z4618 u107 107),(R Z6502 u28 28)⟩⟩,⟨⟨(R u65 Z202 65),(R u4 Z1828 4),Z3319,(R Z4848 u78 78)⟩,⟨(R u16 (R u4 Z557 4) 16),(R u106 Z2181 106),Z3739,(R (R Z5725 u109 109) u112 112)⟩,⟨(R u4 Z973 4),Z2681,Z4146,Z6210⟩,⟨(R u91 Z1392 91),Z2946,Z4686,(R Z6618 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6698 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u30 Z1510 30),(R u121 (R u91 Z3029 91) 121),(R Z4762 u78 78)⟩,⟨Z303,(R u117 Z1909 117),Z3420,(R (R Z4887 u78 78) u112 112)⟩,⟨(R u16 Z656 16),(R Z2321 u47 47),Z3876,Z5998⟩,⟨(R u117 Z1067 117),(R u53 Z2760 53),(R Z4396 u112 112),(R Z6366 u31 31)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7169 u64 64),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u91 Z1597 91),(R u57 (R u53 Z3110 53) 57),(R (R Z4785 u78 78) u90 90)⟩,⟨(R u68 Z367 68),Z1977,Z3500,Z5113⟩,⟨Z748,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R Z3986 u78 78) u90 90),Z6074⟩,⟨Z1163,(R u117 Z2846 117),Z4546,(R Z6438 u47 47)⟩⟩,⟨⟨(R u68 Z167 68),Z1788,(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z4820 u78 78)⟩,⟨(R Z465 u42 42),(R Z2078 u112 112),Z3690,(R Z5567 u112 112)⟩,⟨Z885,Z2602,(R Z4040 u78 78),Z6150⟩,⟨(R u121 Z1280 121),(R u121 Z2930 121),(R Z4630 u109 109),(R Z6518 u28 28)⟩⟩,⟨⟨(R u65 Z212 65),(R u4 Z1837 4),Z3351,(R Z4856 u78 78)⟩,⟨(R u68 Z581 68),(R u106 Z2186 106),Z3778,(R (R Z5818 u109 109) u112 112)⟩,⟨(R u68 Z1002 68),(R u120 Z2709 120),Z4166,Z6226⟩,⟨(R (R Z1446 u90 90) u96 96),(R u57 Z2951 57),Z4722,Z6634⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6744,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u32 (R u30 Z1514 30) 32),Z3052,(R (R Z4768 u78 78) u90 90)⟩,⟨Z329,Z1937,Z3427,(R Z4902 u78 78)⟩,⟨(R u16 Z665 16),Z2352,Z3881,Z6014⟩,⟨Z1105,(R u53 Z2817 53),(R Z4482 u109 109),Z6382⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z7187 u64 64),(R u4 Z144 4),(R u4 Z144 4)⟩,(R u1 Z1663 1),(R u121 (R u117 Z3136 117) 121),(R (R (R Z4791 u78 78) u90 90) u109 109)⟩,⟨Z387,Z2010,Z3613,(R Z5177 u112 112)⟩,⟨(R Z752 u80 80),(R u16 Z2467 16),(R Z4004 u78 78),(R Z6090 u47 47)⟩,⟨Z1179,(R u120 Z2903 120),(R (R Z4596 u107 107) u112 112),(R Z6462 u24 24)⟩⟩,⟨⟨(R u68 Z171 68),(R Z1813 u107 107),Z3256,(R Z4825 u78 78)⟩,⟨(R Z514 u27 27),(R u121 (R u106 Z2119 106) 121),Z3719,Z5572⟩,⟨(R Z914 u90 90),Z2660,(R Z4048 u78 78),(R Z6166 u64 64)⟩,⟨(R u91 Z1375 91),(R u121 Z2936 121),(R Z4646 u109 109),(R Z6570 u31 31)⟩⟩,⟨⟨Z228,(R u68 Z1853 68),Z3357,(R (R Z4873 u78 78) u107 107)⟩,⟨Z599,(R Z2210 u47 47),Z3830,(R Z5841 u112 112)⟩,⟨(R u68 Z1010 68),(R u53 Z2724 53),(R Z4226 u112 112),(R Z6250 u28 28)⟩,⟨(R Z1495 u94 94),(R u121 Z2974 121),(R (R Z4735 u78 78) u90 90),(R Z6650 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6670 u64 64),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u32 (R u30 Z1502 30) 32),(R u57 Z3000 57),(R Z4749 u78 78)⟩,⟨(R Z275 u78 78),(R u68 Z1862 68),Z3376,(R (R Z4878 u78 78) u109 109)⟩,⟨Z637,(R Z2268 u42 42),Z3860,Z5962⟩,⟨(R u53 Z1027 53),(R u117 Z2745 117),(R (R Z4282 u90 90) u109 109),Z6278⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z6908 u31 31),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u30 Z1520 30),Z3096,(R (R Z4776 u78 78) u109 109)⟩,⟨(R u16 (R u4 Z339 4) 16),Z1963,Z3471,(R Z5040 u112 112)⟩,⟨(R u16 Z706 16),Z2363,Z3950,Z6034⟩,⟨(R (R Z1127 u94 94) u118 118),(R u120 (R u117 Z2833 117) 120),(R Z4518 u107 107),(R Z6402 u24 24)⟩⟩,⟨⟨(R u68 Z160 68),(R Z1738 u42 42),(R Z3205 u118 118),(R (R Z4797 u78 78) u90 90)⟩,⟨(R u65 Z415 65),Z2032,Z3642,(R Z5339 u90 90)⟩,⟨(R u16 Z771 16),(R u121 (R u117 Z2538 117) 121),(R (R Z4023 u78 78) u112 112),Z6114⟩,⟨(R u120 Z1224 120),(R u120 (R Z2908 u118 118) 120),(R Z4610 u107 107),(R Z6486 u24 24)⟩⟩,⟨⟨(R u1 Z176 1),(R u4 Z1822 4),(R u120 Z3295 120),(R Z4844 u78 78)⟩,⟨Z546,(R u106 Z2177 106),Z3735,(R Z5687 u112 112)⟩,⟨(R u91 Z961 91),Z2674,(R Z4126 u90 90),(R Z6198 u31 31)⟩,⟨(R u91 Z1389 91),(R u121 Z2943 121),Z4674,Z6606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6686 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u30 Z1506 30),(R u57 Z3013 57),(R (R Z4759 u78 78) u107 107)⟩,⟨Z281,(R u53 Z1879 53),Z3413,(R (R Z4883 u78 78) u112 112)⟩,⟨(R u16 Z653 16),(R Z2316 u47 47),Z3873,(R Z5982 u24 24)⟩,⟨(R u117 Z1062 117),(R (R u117 Z2752 117) u118 118),(R Z4302 u90 90),Z6350⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z6923 u31 31),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1593,Z3100,(R Z4781 u78 78)⟩,⟨(R u16 (R u4 Z352 4) 16),(R Z1973 u118 118),Z3489,(R (R Z5081 u90 90) u112 112)⟩,⟨Z745,(R u106 Z2391 106),(R Z3978 u78 78),(R Z6054 u24 24)⟩,⟨Z1158,(R u117 Z2843 117),Z4530,Z6426⟩⟩,⟨⟨(R u68 Z164 68),Z1765,(R (R Z3232 u47 47) u64 64),(R (R Z4817 u78 78) u107 107)⟩,⟨(R u65 Z431 65),(R Z2056 u56 56),Z3651,(R Z5535 u112 112)⟩,⟨(R u65 Z840 65),Z2576,(R Z4030 u78 78),Z6138⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u57 Z2921 57),(R (R Z4622 u109 109) u112 112),(R Z6506 u28 28)⟩⟩,⟨⟨(R u65 Z206 65),(R u4 Z1831 4),Z3331,(R (R Z4850 u78 78) u107 107)⟩,⟨(R u16 (R u4 Z564 4) 16),(R u106 Z2183 106),Z3741,(R Z5809 u107 107)⟩,⟨(R u4 Z980 4),(R u120 Z2697 120),(R Z4154 u107 107),Z6214⟩,⟨(R u91 Z1393 91),(R u57 Z2947 57),Z4690,Z6622⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6702 u47 47),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 (R u30 Z1511 30) 32),(R u121 Z3036 121),(R Z4765 u78 78)⟩,⟨Z310,(R u117 Z1913 117),Z3422,(R (R Z4888 u78 78) u112 112)⟩,⟨(R u30 Z658 30),Z2348,Z3877,Z6002⟩,⟨(R u117 Z1069 117),(R u53 Z2761 53),Z4414,Z6370⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z7176 u24 24),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u91 Z1598 91),(R u57 (R u53 Z3116 53) 57),(R (R Z4787 u78 78) u90 90)⟩,⟨(R u68 Z372 68),Z1984,Z3505,(R Z5172 u112 112)⟩,⟨Z749,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R Z3988 u78 78) u90 90),Z6078⟩,⟨Z1176,(R u117 Z2847 117),Z4550,Z6442⟩⟩,⟨⟨(R u68 Z168 68),Z1789,Z3243,(R Z4821 u78 78)⟩,⟨(R Z466 u42 42),Z2083,Z3691,(R Z5569 u112 112)⟩,⟨Z887,(R Z2607 u118 118),(R Z4042 u78 78),Z6154⟩,⟨(R u30 Z1305 30),(R u121 Z2932 121),(R Z4638 u109 109),(R (R Z6522 u28 28) u47 47)⟩⟩,⟨⟨(R u65 Z218 65),(R u4 Z1838 4),Z3352,(R (R (R Z4868 u78 78) u107 107) u109 109)⟩,⟨(R u68 Z586 68),(R u106 Z2187 106),Z3780,(R (R Z5821 u109 109) u112 112)⟩,⟨(R u68 Z1004 68),(R u120 Z2710 120),Z4178,(R Z6230 u64 64)⟩,⟨(R Z1473 u31 31),(R u57 Z2953 57),Z4726,Z6638⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6747 u64 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u32 (R u30 Z1515 30) 32),(R Z3073 u64 64),(R Z4770 u78 78)⟩,⟨Z330,Z1939,Z3428,(R Z4903 u78 78)⟩,⟨(R u30 (R u16 Z666 16) 30),Z2356,Z3882,(R Z6018 u47 47)⟩,⟨Z1114,(R u53 Z2818 53),(R Z4486 u112 112),Z6386⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z7549 u47 47),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u1 Z1672 1),(R u121 (R u117 Z3142 117) 121),(R (R (R Z4792 u78 78) u90 90) u112 112)⟩,⟨(R u1 Z389 1),Z2012,Z3620,(R Z5228 u112 112)⟩,⟨(R Z753 u80 80),(R u16 Z2469 16),(R Z4008 u78 78),Z6094⟩,⟨Z1180,(R u120 Z2904 120),(R Z4598 u107 107),(R Z6470 u24 24)⟩⟩,⟨⟨(R u68 Z172 68),Z1814,Z3259,(R (R Z4840 u78 78) u107 107)⟩,⟨Z515,(R u106 Z2163 106),Z3725,(R Z5656 u112 112)⟩,⟨(R Z915 u90 90),Z2661,Z4050,Z6170⟩,⟨(R u91 Z1379 91),(R u121 Z2937 121),(R Z4649 u112 112),(R Z6578 u31 31)⟩⟩,⟨⟨Z248,(R u68 Z1854 68),Z3359,(R (R Z4874 u78 78) u107 107)⟩,⟨Z603,(R Z2212 u47 47),Z3837,(R Z5845 u112 112)⟩,⟨(R u68 Z1012 68),(R u53 Z2728 53),(R Z4258 u90 90),Z6262⟩,⟨(R Z1496 u94 94),(R u121 (R u106 Z2975 106) 121),(R Z4737 u78 78),Z6654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6674,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 (R u30 Z1503 30) 32),(R u57 Z3002 57),(R Z4750 u78 78)⟩,⟨(R Z276 u78 78),(R u68 Z1863 68),Z3382,(R (R Z4880 u78 78) u109 109)⟩,⟨Z639,(R u106 Z2282 106),Z3861,Z5966⟩,⟨(R u53 Z1038 53),(R u117 Z2747 117),(R (R Z4286 u90 90) u112 112),(R Z6282 u47 47)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z6914 u47 47),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u91 Z1590 91),Z3097,(R (R Z4777 u78 78) u112 112)⟩,⟨(R u4 Z341 4),Z1965,Z3472,(R Z5041 u112 112)⟩,⟨(R u16 Z707 16),Z2364,Z3954,Z6038⟩,⟨(R (R Z1128 u94 94) u118 118),(R u120 (R u117 Z2834 117) 120),(R Z4522 u109 109),(R Z6414 u31 31)⟩⟩,⟨⟨(R u68 Z161 68),(R u106 Z1749 106),(R (R Z3206 u94 94) u118 118),(R (R Z4798 u78 78) u90 90)⟩,⟨(R u65 Z418 65),Z2052,Z3644,(R (R Z5400 u90 90) u112 112)⟩,⟨(R u32 (R u16 Z774 16) 32),(R u121 (R u117 Z2544 117) 121),(R (R Z4024 u78 78) u112 112),(R Z6122 u24 24)⟩,⟨(R Z1229 u96 96),(R u120 (R Z2909 u118 118) 120),(R Z4612 u107 107),(R (R Z6490 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R u4 Z1825 4),(R u120 Z3301 120),(R Z4846 u78 78)⟩,⟨(R u4 Z548 4),(R u106 Z2179 106),Z3737,(R Z5688 u112 112)⟩,⟨Z966,Z2675,Z4134,Z6202⟩,⟨(R u91 Z1390 91),(R u121 Z2944 121),Z4676,Z6610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6690 u47 47),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u30 Z1507 30),(R u121 Z3026 121),(R (R Z4760 u78 78) u109 109)⟩,⟨Z301,(R u53 Z1885 53),Z3415,(R (R Z4884 u78 78) u112 112)⟩,⟨(R u16 Z654 16),(R Z2318 u47 47),Z3874,(R Z5986 u28 28)⟩,⟨(R u117 Z1064 117),(R u53 Z2758 53),(R Z4306 u90 90),(R Z6354 u24 24)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z6929 u47 47),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1595,Z3101,(R Z4782 u78 78)⟩,⟨(R u68 Z361 68),(R Z1974 u118 118),Z3493,(R Z5086 u90 90)⟩,⟨Z746,(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z3982 u78 78),(R Z6058 u28 28)⟩,⟨Z1160,(R u117 Z2844 117),Z4534,Z6430⟩⟩,⟨⟨(R u68 Z165 68),Z1782,(R (R Z3233 u31 31) u64 64),(R (R Z4818 u78 78) u109 109)⟩,⟨Z461,(R u120 Z2059 120),Z3684,(R (R Z5552 u107 107) u112 112)⟩,⟨(R u65 Z843 65),Z2581,(R Z4032 u78 78),Z6142⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u57 Z2922 57),(R (R Z4624 u109 109) u112 112),(R Z6510 u28 28)⟩⟩,⟨⟨(R u65 Z207 65),(R u4 Z1834 4),Z3337,(R Z4853 u78 78)⟩,⟨(R u68 Z574 68),(R u106 Z2184 106),Z3749,(R Z5814 u107 107)⟩,⟨(R u4 Z986 4),(R u120 Z2703 120),(R Z4158 u109 109),Z6218⟩,⟨(R u91 Z1429 91),(R u57 Z2948 57),Z4702,(R Z6626 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6706 u47 47) u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u32 (R u30 Z1512 30) 32),(R u121 (R u91 Z3038 91) 121),(R Z4766 u78 78)⟩,⟨Z327,Z1924,Z3424,(R Z4892 u78 78)⟩,⟨(R u16 Z663 16),Z2350,Z3878,Z6006⟩,⟨Z1076,(R u53 Z2762 53),Z4418,Z6374⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7179 u31 31),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1599,(R u57 (R u53 Z3122 53) 57),(R (R Z4788 u78 78) u90 90)⟩,⟨(R u68 Z373 68),(R Z2001 u47 47),Z3540,(R Z5175 u112 112)⟩,⟨Z750,(R (R (R Z2450 u107 107) u109 109) u112 112),(R Z3994 u78 78),Z6082⟩,⟨Z1177,(R u117 Z2848 117),(R (R Z4590 u107 107) u109 109),(R (R Z6450 u24 24) u28 28)⟩⟩,⟨⟨(R u68 Z169 68),Z1790,Z3245,(R Z4823 u78 78)⟩,⟨(R u106 Z470 106),(R u57 Z2095 57),Z3692,(R Z5570 u112 112)⟩,⟨(R Z911 u90 90),(R Z2611 u118 118),(R Z4044 u78 78),(R Z6158 u47 47)⟩,⟨(R u91 Z1372 91),(R u121 Z2933 121),(R Z4642 u109 109),(R Z6526 u28 28)⟩⟩,⟨⟨(R u65 Z219 65),(R u68 Z1848 68),Z3353,(R (R (R Z4869 u78 78) u107 107) u112 112)⟩,⟨(R u68 Z587 68),(R u106 Z2188 106),Z3806,(R Z5823 u109 109)⟩,⟨(R u68 Z1006 68),Z2716,Z4182,Z6242⟩,⟨Z1485,(R u57 Z2955 57),Z4730,(R Z6642 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6876,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u32 (R u30 Z1516 30) 32),(R (R Z3074 u28 28) u64 64),(R Z4772 u78 78)⟩,⟨Z332,Z1942,Z3430,(R (R Z4945 u90 90) u112 112)⟩,⟨(R u16 Z667 16),Z2357,Z3883,Z6022⟩,⟨(R (R Z1124 u94 94) u118 118),(R u53 Z2820 53),Z4494,(R Z6390 u47 47)⟩⟩,⟨⟨(R u4 Z153 4),(R u65 Z1689 65),(R u121 (R u117 Z3149 117) 121),(R (R Z4793 u78 78) u90 90)⟩,⟨(R u1 Z392 1),Z2021,Z3633,(R Z5283 u107 107)⟩,⟨(R Z755 u80 80),(R u16 Z2472 16),(R (R Z4016 u78 78) u107 107),(R Z6098 u64 64)⟩,⟨Z1181,(R u120 Z2905 120),(R Z4600 u107 107),(R Z6474 u24 24)⟩⟩,⟨⟨(R u68 Z173 68),(R Z1815 u107 107),Z3263,(R (R Z4841 u78 78) u109 109)⟩,⟨(R Z519 u27 27),(R u106 Z2169 106),Z3727,(R (R Z5673 u107 107) u112 112)⟩,⟨(R Z938 u27 27),Z2665,(R Z4094 u112 112),Z6178⟩,⟨(R u91 Z1384 91),(R u121 Z2938 121),(R Z4650 u112 112),(R Z6582 u31 31)⟩⟩,⟨⟨Z249,(R u68 Z1857 68),Z3372,(R (R Z4875 u78 78) u107 107)⟩,⟨Z609,Z2242,Z3854,(R Z5852 u112 112)⟩,⟨(R u68 Z1013 68),(R u53 Z2729 53),(R Z4266 u90 90),Z6266⟩,⟨(R Z1498 u94 94),(R u121 Z2977 121),(R (R Z4742 u78 78) u107 107),Z6658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14738 ok14738)
