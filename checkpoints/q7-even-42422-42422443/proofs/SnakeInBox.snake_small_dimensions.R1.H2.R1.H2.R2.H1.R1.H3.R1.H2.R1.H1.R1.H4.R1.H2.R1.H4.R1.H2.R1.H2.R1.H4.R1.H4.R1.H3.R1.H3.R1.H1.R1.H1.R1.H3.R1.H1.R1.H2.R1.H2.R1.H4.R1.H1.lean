import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s38673 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506477) (lf 114359947477072) (lf 90117)) (node (lf 3825541157) (lf 927837185984806940) (lf 3825541157) (lf 3825541157)) (node (lf 4228358193) (lf 1035944469373550646) (lf 4228358193) (lf 4228358193)) (node (lf 811075) (lf 6936669404126758780942) (lf 811075) (lf 811075))) (node (node (lf 1812045835) (lf 3227993) (lf 140752253747248) (lf 1812045835)) (node (lf 26941189349415) (lf 126450683035676) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 9371900864724097204300) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 738678309751390228) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 98965106622492) (lf 1153040265016705092) (lf 10403111059)) (node (lf 1482805) (lf 963864885774172204) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 140754333843470) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566517) (lf 6494001593950499291158) (lf 8389566517) (lf 8389566517))) (node (node (lf 15944730714125) (lf 7516635143) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 1135006070465806388) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441748119) (lf 6936651388628737638412) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358887615) (lf 990900780007997466) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1138823) (lf 3424567) (lf 1153024869706203172) (lf 1138823)) (node (lf 1400875) (lf 98963563118620) (lf 1400875) (lf 1400875)) (node (lf 14161633475) (lf 138546787516470) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 990883187016384526) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 7674737348549831868472) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 7895990184446622285868) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124497688531386380) (lf 954876378217087054) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211023) (lf 990888684977258516) (lf 7584211023) (lf 7584211023))) (node (node (lf 117110136316053) (lf 783720896249823239) (lf 120960238469200) (lf 117110136316053)) (node (lf 101716973625493) (lf 837765192095285294) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 138001327063100) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 8560117995003019984918) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375858191) (lf 112159112249420) (lf 6375858191) (lf 6375858191)) (node (lf 33539064438813) (lf 918833287546896436) (lf 33539064438813) (lf 33539064438813)) (node (lf 5973385241) (lf 1044923083876270092) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 972867690203643940) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3195205) (lf 990896382766727206) (lf 1613957)) (node (lf 12550758563) (lf 963872580610506780) (lf 12550758563) (lf 12550758563)) (node (lf 1630279) (lf 7896161328929044070458) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 990895281644470286) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 927820697673220230) (lf 3391859) (lf 990899682778054716) (lf 927820697673220230)) (node (lf 3288719401) (lf 963864884029079596) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132676) (lf 9298122900026426048596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856716849) (lf 7969876226739257507860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253401) (lf 927837185984806917) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 837765195719196718) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510599237843) (lf 120958628094008) (lf 121510599237843) (lf 121510599237843)) (node (lf 1024123) (lf 747685509408800794) (lf 1024123) (lf 1024123))) (node (node (lf 801734203301724323) (lf 1144030862511161428) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 103916332548268) (lf 98963563429940) (lf 103916332548268) (lf 103916332548268)) (node (lf 16980353237) (lf 1153024868095590412) (lf 16980353237) (lf 16980353237)) (node (lf 3227925) (lf 1044931881311469616) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3457359) (lf 8560118009296671146032) (lf 1187975)) (node (lf 103915460059277) (lf 113255738097692) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286981) (lf 9298194943326812946490) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 1153040261392826382) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 3416479) (lf 1153030369009254462) (lf 11879456909)) (node (lf 97318457409680) (lf 7822338316140471222316) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858300615) (lf 1135024762163953750) (lf 114912858300615) (lf 114912858300615)) (node (lf 111830139851395718072385586) (lf 6936669408524805292054) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139161) (lf 98963563118599) (lf 14564139161) (lf 14564139161)) (node (lf 12416614552) (lf 9298122879135705120814) (lf 12416614552) (lf 12416614552)) (node (lf 8117540287063797563540) (lf 720654015100207116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304224653501) (lf 7010555466210603302938) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88858040197222780681601030) (lf 810742494416699420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228341815) (lf 1144016568389681206) (lf 4228341815) (lf 4228341815)) (node (lf 17248788697) (lf 720657313769357326) (lf 17248788697) (lf 17248788697)) (node (lf 3408159) (lf 936853186835775550) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548871) (lf 3457327) (lf 140751985180760) (lf 548871)) (node (lf 7046897705) (lf 1035923578652311580) (lf 7046897705) (lf 7046897705)) (node (lf 1441185969646010416) (lf 117653784674358) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 15906709669) (lf 828750301896310798) (lf 15906709669) (lf 15906709669))) (node (node (lf 13624254603) (lf 3391835) (lf 7231970454783723536440) (lf 13624254603)) (node (lf 26941189316623) (lf 126451354222620) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107521035) (lf 9298122895628379537484) (lf 6107521035) (lf 6107521035)) (node (lf 8389501005) (lf 846764700808478740) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 112159112134684) (lf 1153049061109858372) (lf 14161240211)) (node (lf 31339638464533) (lf 94565516918828) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226540187664) (lf 1130506870629826582) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980549813) (lf 1153012774138593302) (lf 16980549813) (lf 16980549813))) (node (node (lf 1279055281468424212) (lf 139646903238710) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 9224227824150620029098) (lf 7822257255745224917044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804116066455) (lf 720660612170072076) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118619838) (lf 990910675612794906) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1597579) (lf 3391803) (lf 6936768496512700645414) (lf 1597579)) (node (lf 3959808043) (lf 112155286749212) (lf 3959808043) (lf 3959808043)) (node (lf 97926090784102505085681668) (lf 7822338323837052616762) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726957799) (lf 7674638246268285353998) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 918813498284261508) (lf 3391851) (lf 990906279579484216) (lf 918813498284261508)) (node (lf 105015105904783) (lf 9371729710346070769708) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082829) (lf 8486466157483194499150) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 7010591491709087449108) (lf 7449927727) (lf 7449927727))) (node (node (lf 954862087049461892) (lf 94561624227847) (lf 1153049061915164752) (lf 954862087049461892)) (node (lf 6936804533563976614036) (lf 963865983540707374) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 140754334040102) (lf 14295916691) (lf 14295916691)) (node (lf 17114783959) (lf 1153024868766679062) (lf 17114783959) (lf 17114783959))) (node (node (lf 1288081174635397134) (lf 1135019265209892940) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4094074909) (lf 8486430114392524308532) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 6789194529629104635916) (lf 14564384969) (lf 14564384969)) (node (lf 3293449) (lf 828753601639153702) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3342661) (lf 936839988267057190) (lf 319495)) (node (lf 24741897609229) (lf 1135009369000722460) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217785703672605851654) (lf 9298113878533520130106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274569) (lf 855762000834707470) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187857) (lf 3252619) (lf 990906279847919676) (lf 1187857)) (node (lf 62125695688721) (lf 1135001672419295276) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854107422429315212) (lf 1144030862041104468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111225344864161882050265136) (lf 990900779605344276) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3825410069) (lf 95666437832750) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 7896125293534955274286) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 120958896332860) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072827) (lf 855771900465889306) (lf 2072827) (lf 2072827))) (node (node (lf 10773132750418941878276) (lf 1135024762768031830) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1564735) (lf 9371981916323250487348) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 990899679556829196) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 936849888300892216) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3244369) (lf 1153024870511509552) (lf 1187973)) (node (lf 130304812916909) (lf 1144027563506122780) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047159881) (lf 9372080998813587701818) (lf 7047159881) (lf 7047159881)) (node (lf 1007659) (lf 1153049057485979662) (lf 1007659) (lf 1007659))) (node (node (lf 14027202705) (lf 3539325) (lf 120959030509630) (lf 14027202705)) (node (lf 3691421747) (lf 918828889500385324) (lf 3691421747) (lf 3691421747)) (node (lf 113813078204559) (lf 1135033558256894042) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007219) (lf 1153006177068728342) (lf 2007219) (lf 2007219))) (node (node (lf 50029725442059) (lf 1144013269854748679) (lf 50029725442059) (lf 50029725442059)) (node (lf 1531963) (lf 1035923579323858990) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834291348) (lf 7674485122781442850828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445872513900345131228) (lf 7010591495007622332442) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005338427555) (lf 927836086473162780) (lf 127005338427555) (lf 127005338427555)) (node (lf 8523341883) (lf 112156226453558) (lf 8523341883) (lf 8523341883)) (node (lf 17248788641) (lf 666610816484802574) (lf 17248788641) (lf 17248788641)) (node (lf 3178789) (lf 140750240350270) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3309875) (lf 127554087092318) (lf 286739)) (node (lf 15637749927) (lf 98959670804508) (lf 15637749927) (lf 15637749927)) (node (lf 175925887434800) (lf 1144031961552699446) (lf 175925887434800) (lf 175925887434800)) (node (lf 15906414757) (lf 120957017636878) (lf 15906414757) (lf 15906414757))) (node (node (lf 11476885643) (lf 3539291) (lf 846777891324133432) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 139646433361948) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13893198019) (lf 1135019264605634636) (lf 13893198019) (lf 13893198019)) (node (lf 1941709) (lf 120957017686036) (lf 1941709) (lf 1941709))) (node (node (lf 46731190542357) (lf 8926216220) (lf 1153040265150922822) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 1135001672419770412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448465) (lf 1130506870898262042) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 8560081966206000955414) (lf 2023543) (lf 2023543))) (node (node (lf 4228079639) (lf 963872580610506759) (lf 4228079639) (lf 4228079639)) (node (lf 9224227823600260169882) (lf 837768494254080052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1108004270018969750) (lf 792721504743063564) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249059068) (lf 1044956070164627482) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7010591501604692099110) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 6040240156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117111747289283) (lf 918836586081779770) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288167) (lf 7010591488410552565774) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1171471) (lf 3285391) (lf 972878680890736696) (lf 1171471)) (node (lf 8781505959783715651750) (lf 810742496966901804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 1135020364117262414) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 828743701605318676) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838921751) (lf 954857687928700972) (lf 17181671518) (lf 5838921751)) (node (lf 9002857884217955877012) (lf 1135002771930923054) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 120958091026480) (lf 1744981) (lf 1744981)) (node (lf 7986683961) (lf 1153030366324899862) (lf 7986683961) (lf 7986683961))) (node (node (lf 2886000675) (lf 113258623877198) (lf 2886000675) (lf 2886000675)) (node (lf 8389107741) (lf 954862084565925940) (lf 8389107741) (lf 8389107741)) (node (lf 977398781112287384) (lf 1153018271025725452) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260685) (lf 828759099197292592) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3260743) (lf 140748629196838) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 963882476215304220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 963872582355566650) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 882783598598979598) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473613) (lf 3449251) (lf 1153040264479834172) (lf 3288473613)) (node (lf 7583703081) (lf 7822257251347178405932) (lf 7583703081) (lf 7583703081)) (node (lf 52232238784583) (lf 1144030862041284692) (lf 52232238784583) (lf 52232238784583)) (node (lf 958547) (lf 972858889681436692) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 1135002772535476270) (lf 10805780631) (lf 10805780631)) (node (lf 466999) (lf 927837188266770478) (lf 466999) (lf 466999)) (node (lf 134704738771141) (lf 138003474792510) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711436586065756268) (lf 120957017735194) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11611218085) (lf 138547391594586) (lf 11611218085) (lf 11611218085)) (node (lf 8523341883) (lf 918836583665713206) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 1153035863212032012) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 140749837697080) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253521) (lf 3424597) (lf 1153029268558086192) (lf 1253521)) (node (lf 130304812884109) (lf 116555749425180) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638012103) (lf 927853680941187148) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 7969669061156398088212) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 3441023) (lf 1153049060707205182) (lf 1812111379)) (node (lf 3691405331) (lf 927836087278747692) (lf 3691405331) (lf 3691405331)) (node (lf 8781587041621250719886) (lf 1144052852273938522) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056371) (lf 855771900197453846) (lf 2056371) (lf 2056371))) (node (node (lf 6107127819) (lf 116557158711350) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124558541550665754) (lf 837768490630168628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232775721031) (lf 720657313635139596) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089087) (lf 7010609509406131847194) (lf 2089087) (lf 2089087))) (node (node (lf 1035923583082487942) (lf 1035922479140667420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8523341871) (lf 954876376337989686) (lf 8523341871) (lf 8523341871)) (node (lf 17248690337) (lf 6493929531958414721038) (lf 17248690337) (lf 17248690337)) (node (lf 3162407) (lf 107762877710404) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 6936768495413189017636) (lf 1138821)) (node (lf 12416589993) (lf 954862082686615580) (lf 12416589993) (lf 12416589993)) (node (lf 13624713411) (lf 139646433181750) (lf 13624713411) (lf 13624713411)) (node (lf 129757942939812) (lf 6936714440123032567822) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 42333143932939) (lf 3514795) (lf 855785090578890808) (lf 42333143932939)) (node (lf 91277957943850287122137102) (lf 6862972516317008347180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388921869) (lf 1135019264605814860) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 6493992585651732906004) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980732527781374738436) (lf 138547525812252) (lf 1153049061244076102) (lf 83418980732527781374738436)) (node (lf 103915996995733) (lf 7822230230848925761582) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 140754333941786) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 7674674279463350894614) (lf 974903) (lf 974903))) (node (node (lf 6375858203) (lf 1144016568860000314) (lf 6375858203) (lf 6375858203)) (node (lf 4094124061) (lf 7822338320538517733428) (lf 4094124061) (lf 4094124061)) (node (lf 48934106603545) (lf 936836692819181580) (lf 48934106603545) (lf 48934106603545)) (node (lf 3416479) (lf 792723705108496420) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3440961) (lf 8560118003799113007142) (lf 565253)) (node (lf 11611234443) (lf 139646432886812) (lf 11611234443) (lf 11611234443)) (node (lf 13758963909) (lf 927843783860142138) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365787996358) (lf 828740403070435342) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 113809185431691) (lf 3457393) (lf 140752253812792) (lf 113809185431691)) (node (lf 8781505959233624260750) (lf 837764092583657516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 1144027563506401358) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 990896381558767636) (lf 17114718383) (lf 17114718383))) (node (node (lf 963853893275631750) (lf 810743599364210734) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930775) (lf 7822257252446690033710) (lf 34638441930775) (lf 34638441930775)) (node (lf 64327403610133) (lf 855785090914435128) (lf 64327403610133) (lf 64327403610133)) (node (lf 1693418338862825528) (lf 120956346155030) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 11208532131) (lf 963886877416013908) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 963869283820683316) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765696389844702937114) (lf 7674674273965792755724) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211535) (lf 936845490254381104) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598033) (lf 3457357) (lf 7231952435987167510576) (lf 598033)) (node (lf 103915728511147) (lf 1135019264605519900) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416071) (lf 102262098313274) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 1153030365788028942) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 3187075) (lf 1044938474623057980) (lf 10805715087)) (node (lf 97318524526737) (lf 837764096207568940) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929465414) (lf 1135024762163773526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974899) (lf 140747421237268) (lf 974899) (lf 974899))) (node (node (lf 12416393365) (lf 954862085975212084) (lf 12416393365) (lf 12416393365)) (node (lf 466985) (lf 9298113871936450363438) (lf 466985) (lf 466985)) (node (lf 121510330671253) (lf 16846127198) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675347516) (lf 990882088310046746) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 139646903238768) (lf 1368103) (lf 1368103)) (node (lf 516143) (lf 102260621656118) (lf 516143) (lf 516143)) (node (lf 8523604055) (lf 120955675066380) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 120958896832572) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1646745) (lf 3473751) (lf 1153035865627951152) (lf 1646745)) (node (lf 8707709976289488486540) (lf 1035945568885194780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564335817) (lf 954875277229064268) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 6493947549655459119124) (lf 2056395) (lf 2056395))) (node (node (lf 10134659219) (lf 95666437472284) (lf 7969930296323065118788) (lf 10134659219)) (node (lf 12148170899) (lf 954857685043019820) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 828739303894351884) (lf 1712209) (lf 1712209)) (node (lf 1024117) (lf 120957017702422) (lf 1024117) (lf 1024117))) (node (node (lf 12483518610) (lf 6040240135) (lf 12483518610) (lf 12483518610)) (node (lf 105016045559987) (lf 963869282075590708) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038939215151174) (lf 7231790286609372577804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544365527102) (lf 855768597904474138) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288670247) (lf 810743593928343580) (lf 3288670247) (lf 3288670247)) (node (lf 17047216314) (lf 1135020364117164086) (lf 17047216314) (lf 17047216314)) (node (lf 140752254009504) (lf 675618015739559950) (lf 140752254009504) (lf 140752254009504)) (node (lf 3375405) (lf 108862389338182) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 1044949473497514064) (lf 155653)) (node (lf 7046766629) (lf 954858784151683100) (lf 7046766629) (lf 7046766629)) (node (lf 4228325425) (lf 116555749425206) (lf 4228325425) (lf 4228325425)) (node (lf 811043) (lf 990876589946519566) (lf 811043) (lf 811043))) (node (node (lf 9597722763) (lf 3277145) (lf 140749300285488) (lf 9597722763)) (node (lf 34637904994347) (lf 7516930076) (lf 34637904994347) (lf 34637904994347)) (node (lf 6107537483) (lf 963882476483821644) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 747685509006147604) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 8925921308) (lf 120959433162820) (lf 12013723795)) (node (lf 29140480991253) (lf 9298122878036193493036) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716465226540220488) (lf 828743701940862996) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7852433461) (lf 6789149499130388987926) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537051025429) (lf 9060614198) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911276715) (lf 1144013269854765108) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441649815) (lf 7969669056758351577100) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310388927) (lf 990906277566218266) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1204359) (lf 3473719) (lf 1153040262869221412) (lf 1204359)) (node (lf 3154485291) (lf 1135006070465789980) (lf 3154485291) (lf 3154485291)) (node (lf 945866985711370435) (lf 139646433361974) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 108203214782563847118798918) (lf 747675609777618958) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835723) (lf 3506535) (lf 7969885253729721565240) (lf 112711552835723)) (node (lf 97318524477583) (lf 783720899202629676) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124496039062568972) (lf 9298113889528636407886) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584210991) (lf 792714904586289172) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 810742499852582956) (lf 140752254009424) (lf 810731505810817156)) (node (lf 134702591025301) (lf 918829986595913774) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107586579) (lf 138001461280830) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 1153022669743390742) (lf 7986798647) (lf 7986798647))) (node (node (lf 1288063580033433614) (lf 112157702848517) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 68723570860077) (lf 9371864822732938641460) (lf 68723570860077) (lf 68723570860077)) (node (lf 12691760790363645214744) (lf 140748226920460) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211529) (lf 1044925284241702948) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3227973) (lf 1153025969352065062) (lf 1105927)) (node (lf 12550758539) (lf 102260621656092) (lf 12550758539) (lf 12550758539)) (node (lf 56630687883331) (lf 954865381624414266) (lf 56630687883331) (lf 56630687883331)) (node (lf 1908841) (lf 1153024868229808142) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 1153029269363392572) (lf 7600842263877932630150)) (node (lf 62125695688745) (lf 94564040228908) (lf 62125695688745) (lf 62125695688745)) (node (lf 8117504253868195217548) (lf 1035944469373599828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 990899680093700116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910037) (lf 927837189676056622) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 9297996778346138517550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530437) (lf 101161714303032) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040507) (lf 792721505682587674) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 117656670388310) (lf 1351717) (lf 1351717)) (node (lf 138551150198964) (lf 1135006070466101300) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980353229) (lf 990896381021896716) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 140749300826160) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3490127) (lf 1153022671488221232) (lf 1253511)) (node (lf 103915728511141) (lf 1035941170838618140) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028805) (lf 9371981919621785370682) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 120955809284110) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 3441021) (lf 1153035866567475262) (lf 14026940557)) (node (lf 97318457376912) (lf 7896125292435443646508) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858300559) (lf 1144031961552912470) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023669) (lf 7969687076654419230742) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 1135006071070359604) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 1035923578652672046) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003002018649834406036) (lf 6493893502061884063756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304224522429) (lf 990888685379911706) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88859811084653856798556166) (lf 94561624227868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705591) (lf 927853678659469366) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832836769) (lf 6936642382528994508814) (lf 14832836769) (lf 14832836769)) (node (lf 3490079) (lf 120959031050302) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 14765260894) (lf 155659)) (node (lf 11342766245) (lf 95665028186140) (lf 11342766245) (lf 11342766245)) (node (lf 175926021685304) (lf 1035945568885194806) (lf 175926021685304) (lf 175926021685304)) (node (lf 16443580613) (lf 846764700405825550) (lf 16443580613) (lf 16443580613))) (node (node (lf 10403045515) (lf 3440987) (lf 7674692312553558081592) (lf 10403045515)) (node (lf 34637904994319) (lf 1135033558256893980) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893214411) (lf 9371909871923351961676) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 855771900063236116) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 116557158711324) (lf 990906280519008326) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 1135001672419590188) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396716465226405969936) (lf 1130507970141470742) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007253) (lf 6936768487716607623190) (lf 2007253) (lf 2007253))) (node (node (lf 1279055281468424204) (lf 927843783054671879) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 9224227824150620029082) (lf 7896044232040197341236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108004270019068102) (lf 990876589812301836) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061709118554302) (lf 972862188216320026) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1335443) (lf 3440955) (lf 990888686185218086) (lf 1335443)) (node (lf 3154468875) (lf 113254932594716) (lf 3154468875) (lf 3154468875)) (node (lf 11953832472922519257092) (lf 7896125300132025040954) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777095) (lf 990888684574605326) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3457387) (lf 936849883871707192) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 810742494550982700) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849541) (lf 963883577471844430) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735119) (lf 7231952420594004721684) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087250813060) (lf 837764092583575557) (lf 120960775340120) (lf 954862087250813060)) (node (lf 9002857885867424759972) (lf 95663551856686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 828759095103651888) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 990896381692985366) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613441822734) (lf 1144026464464650316) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8389107765) (lf 927840486801653812) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 6936768482219049484300) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 936839992696242214) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3162439) (lf 1153035864956862502) (lf 581639)) (node (lf 26941055082509) (lf 1144016568389681180) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023109831) (lf 9371900854828492554298) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274537) (lf 1153025967741452302) (lf 7047274537) (lf 7047274537))) (node (node (lf 1140973581) (lf 3375481) (lf 936852082894962748) (lf 1140973581)) (node (lf 3288703017) (lf 1144008871808253996) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898083468) (lf 1035944470044786772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510795824) (lf 990906277163565076) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893717) (lf 1035923580733145134) (lf 5972893717) (lf 5972893717)) (node (lf 3825655861) (lf 918829989012013102) (lf 3825655861) (lf 3825655861)) (node (lf 121510599237829) (lf 140750105632828) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089211) (lf 882793498230161434) (lf 2089211) (lf 2089211))) (node (node (lf 99517413499043) (lf 1135024762163740679) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341815) (lf 1135006070466281524) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451415) (lf 8560172032700990390284) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 120958628397112) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3260753) (lf 990896383437815856) (lf 1253509)) (node (lf 130304007577741) (lf 963886874261880860) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 7822347340931912024140) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 720658413683654676) (lf 614443) (lf 614443))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 1044956072580546622) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 9298077842039919706156) (lf 3959857203) (lf 3959857203)) (node (lf 131405532684431) (lf 1144040757645852762) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023635) (lf 792721505414152214) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 102263507337270) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064422427) (lf 9298194936729743179822) (lf 33539064422427) (lf 33539064422427)) (node (lf 1761367) (lf 990869992742436876) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131196) (lf 990893083426488346) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 783718705347707014) (lf 954857684640038940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4228309039) (lf 112157702848566) (lf 4228309039) (lf 4228309039)) (node (lf 17248755921) (lf 1153002877996924942) (lf 17248755921) (lf 17248755921)) (node (lf 3195173) (lf 936856485370658884) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 17181179998) (lf 548883)) (node (lf 11879653541) (lf 837768490630152220) (lf 11879653541) (lf 11879653541)) (node (lf 1597507) (lf 126450683035702) (lf 1597507) (lf 1597507)) (node (lf 16443285669) (lf 87970460450830) (lf 16443285669) (lf 16443285669))) (node (node (lf 13624369291) (lf 3244383) (lf 1153024871048380472) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 1144052852273938460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893197963) (lf 1144026463994593356) (lf 13893197963) (lf 13893197963)) (node (lf 1941677) (lf 87970863104020) (lf 1941677) (lf 1941677))) (node (node (lf 46732801155093) (lf 6040027143) (lf 120959567380550) (lf 46732801155093)) (node (lf 103916265447603) (lf 1144008871808729132) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027432137) (lf 1130507970409906202) (lf 14027432137) (lf 14027432137)) (node (lf 1040503) (lf 1153018271696814102) (lf 1040503) (lf 1040503))) (node (node (lf 6375563287) (lf 1035930175722176519) (lf 6375563287) (lf 6375563287)) (node (lf 1548349) (lf 9297996781644673400884) (lf 1548349) (lf 1548349)) (node (lf 1108003719927611542) (lf 828750301762093068) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 140752253567002) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3350935) (lf 7305739406784581795878) (lf 106501)) (node (lf 11745468587) (lf 126450682740764) (lf 11745468587) (lf 11745468587)) (node (lf 13758931139) (lf 9298077849736501100602) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 7305739393590442262542) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5301739535) (lf 3375473) (lf 1153040264211398712) (lf 5301739535)) (node (lf 8781442908838841073806) (lf 810742498443296812) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 1144027563506221134) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 1153022669609173012) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546404981246148614) (lf 963864887183458348) (lf 140753059414120) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 1144009971319881774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369429) (lf 140749300326448) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852597337) (lf 1153035863883120662) (lf 7852597337) (lf 7852597337))) (node (node (lf 3422871587) (lf 113258624057422) (lf 3422871587) (lf 3422871587)) (node (lf 68723570810925) (lf 9371900851529957670964) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909840411) (lf 6936804511016068513804) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 846773497706807344) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3342663) (lf 1153049059096592422) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 112156226453532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466157489772093574) (lf 9298122885732774887482) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108541313192) (lf 1153029266276384782) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5435957261) (lf 3473785) (lf 120958896291900) (lf 5435957261)) (node (lf 7583703057) (lf 7896044227642150830124) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 9372081013107238862932) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 1153040261795479572) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 1135002771930857479) (lf 12416393367) (lf 12416393367)) (node (lf 3825655849) (lf 9298086850338686091310) (lf 3825655849) (lf 3825655849)) (node (lf 119311307415701) (lf 138001460740158) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020088513050675347516) (lf 87971265757210) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12148088997) (lf 126452763590758) (lf 12148088997) (lf 12148088997)) (node (lf 4228309039) (lf 927843783054671926) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 990910674673270796) (lf 8523604059) (lf 8523604059)) (node (lf 3375389) (lf 855787294031331388) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384593) (lf 3359063) (lf 990900781484392496) (lf 1384593)) (node (lf 6936768500368374268044) (lf 1135023662652096540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399365) (lf 9298086866831360507980) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 990874391325884436) (lf 1941675) (lf 1941675))) (node (node (lf 3422724115) (lf 3473791) (lf 7674737355146901635140) (lf 3422724115)) (node (lf 92484965266054652776169490) (lf 927836088755142700) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071971074416656526) (lf 1135033558256975974) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1728691) (lf 891800697216483350) (lf 1728691) (lf 1728691))) (node (node (lf 6107389979) (lf 117656670355510) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 918833285130797108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232775720983) (lf 6051198665889813790732) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529118) (lf 990895282449776666) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1035923583015338118) (lf 94565516541980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 140200551866543) (lf 963883575726948406) (lf 140200551866543) (lf 140200551866543)) (node (lf 140752254075088) (lf 6789077437138304417806) (lf 140752254075088) (lf 140752254075088)) (node (lf 3260711) (lf 1044942876427747396) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 7674638258362913259556) (lf 1204357)) (node (lf 15637815465) (lf 963869282075574300) (lf 15637815465) (lf 15637815465)) (node (lf 14161584323) (lf 126451354222646) (lf 14161584323) (lf 14161584323)) (node (lf 134155989450916) (lf 7674584203072756809742) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 42334217805837) (lf 3359079) (lf 1153025970560024632) (lf 42334217805837)) (node (lf 91277957943849737030778894) (lf 7527055302971760164908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388872717) (lf 1144026463994773580) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6789194534027151147028) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 139647037456412) (lf 990910679236673616) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 810743596478529582) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 96767761473584) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 7969822184643240591382) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228046863) (lf 927853682350473292) (lf 4228046863) (lf 4228046863)) (node (lf 8389107771) (lf 7896125296833490157620) (lf 8389107771) (lf 8389107771)) (node (lf 5973401673) (lf 972865489838211084) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 828752502127525924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3473729) (lf 1153022670817132582) (lf 1155205)) (node (lf 11745452195) (lf 918836583665713180) (lf 11745452195) (lf 11745452195)) (node (lf 14295834821) (lf 8486430117691059191866) (lf 14295834821) (lf 14295834821)) (node (lf 1108016365787996326) (lf 8560117990604973473806) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 113811198713999) (lf 3482023) (lf 140749837156408) (lf 113811198713999)) (node (lf 1450033) (lf 918828887084285996) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 9372081009808703979598) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 1153025968144105492) (lf 16040714415) (lf 16040714415))) (node (node (lf 963853893275631750) (lf 95666437537838) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 7896044228741662457902) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308436063486623812) (lf 972878681226281016) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1693418338862694456) (lf 140752253534230) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12013838499) (lf 116557158760532) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021045) (lf 9298122882434240004148) (lf 139100906021045) (lf 139100906021045)) (node (lf 12765696388194831515674) (lf 990893082486964236) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 972874287273410608) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598041) (lf 3359055) (lf 7674674293757002055728) (lf 598041)) (node (lf 97318390292621) (lf 1144026463994478620) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286983) (lf 1135009369000984634) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 990906276760911886) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3219847) (lf 140750105591868) (lf 11879456911)) (node (lf 797232803100295312) (lf 9297996777246626889772) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364581849158054887438) (lf 1144031961552732246) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811091) (lf 1153049057888632852) (lf 811091) (lf 811091))) (node (node (lf 14563877013) (lf 98964972716084) (lf 14563877013) (lf 14563877013)) (node (lf 466969) (lf 963865983809404974) (lf 466969) (lf 466969)) (node (lf 134705007206549) (lf 17181925470) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304224719069) (lf 990883187821690906) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 56628003282983) (lf 139646433361927) (lf 56628003282983) (lf 56628003282983)) (node (lf 8523341871) (lf 1035930175722176566) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 140752253452300) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 103364831199292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646761) (lf 3490135) (lf 990910677089189936) (lf 1646761)) (node (lf 8707709974640019669132) (lf 117655261069340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077641) (lf 8486457149184428113996) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 6789095454835348815892) (lf 2056363) (lf 2056363))) (node (node (lf 10403094675) (lf 95666571690012) (lf 936856480941473860) (lf 10403094675)) (node (lf 12550824099) (lf 954857686519414828) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434573) (lf 1130488178395004942) (lf 62127843434573) (lf 62127843434573)) (node (lf 958549) (lf 87970997321750) (lf 958549) (lf 958549))) (node (node (lf 12483518602) (lf 126452763508790) (lf 12483518602) (lf 12483518602)) (node (lf 105016045559979) (lf 98962086740020) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038939215151126) (lf 7674512144379207122956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457101795695841518534718) (lf 1153025968546758682) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825541159) (lf 95661135872028) (lf 3825541159) (lf 3825541159)) (node (lf 139650796044462) (lf 1144027563506122806) (lf 139650796044462) (lf 139650796044462)) (node (lf 140751985574048) (lf 1153003977508569102) (lf 140751985574048) (lf 140751985574048)) (node (lf 3391789) (lf 1044943975939375174) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 140751448309840) (lf 548869)) (node (lf 3825606697) (lf 963865983540641820) (lf 3825606697) (lf 3825606697)) (node (lf 4094107697) (lf 1135023662652096566) (lf 4094107697) (lf 4094107697)) (node (lf 16443613417) (lf 1153006176531857422) (lf 16443613417) (lf 16443613417))) (node (node (lf 10403029131) (lf 3342681) (lf 1153049059767681072) (lf 10403029131)) (node (lf 26941189349391) (lf 138546787336220) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107553867) (lf 8486466156383682871372) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 792721505279934484) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 102263507337244) (lf 140752253911108) (lf 14161207443)) (node (lf 33538930286629) (lf 9371909854331165917228) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396576851988690042896) (lf 1130488178931875862) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2072821) (lf 7305658333195195957270) (lf 2072821) (lf 2072821))) (node (node (lf 33537051025421) (lf 138546787041285) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911276699) (lf 7527109350565335220276) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804250415255) (lf 990874390789013516) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118619886) (lf 936833391197290522) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1204363) (lf 3522871) (lf 140748494979108) (lf 1204363)) (node (lf 3959791659) (lf 1144013269854748700) (lf 3959791659) (lf 3959791659)) (node (lf 1613893) (lf 1144052852273938486) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1153012773601722382) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552868493) (lf 3539303) (lf 990900782021263416) (lf 112711552868493)) (node (lf 105015240155279) (lf 783720900679024684) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124497688531337228) (lf 9371900865823608832078) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735143) (lf 1153018271562596372) (lf 8523735143) (lf 8523735143))) (node (node (lf 954846693886673028) (lf 94561624227845) (lf 1044949469739335760) (lf 954846693886673028)) (node (lf 103915996881045) (lf 927837185984872494) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 16845635678) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 7674692293861860409366) (lf 7986667575) (lf 7986667575))) (node (node (lf 1288081174635429910) (lf 112159112429644) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 68723570860061) (lf 7822347327737772490804) (lf 68723570860061) (lf 68723570860061)) (node (lf 14564384981) (lf 7674584201973245181964) (lf 14564384981) (lf 14564384981)) (node (lf 3227913) (lf 140748495519780) (lf 3227913) (lf 3227913)))) (node (node (node (lf 122887) (lf 3260741) (lf 891803991993270310) (lf 122887)) (node (lf 1417261) (lf 1035930175722176540) (lf 1417261) (lf 1417261)) (node (lf 56630687948871) (lf 8486457139288823463994) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584161895) (lf 7231979438893234110478) (lf 7584161895) (lf 7584161895))) (node (node (lf 927837190414786694) (lf 3473779) (lf 1153030368875036732) (lf 927837190414786694)) (node (lf 3288719377) (lf 1035922479140749356) (lf 3288719377) (lf 3288719377)) (node (lf 8707800064226900869260) (lf 116555749474388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 882786897133862932) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410071) (lf 954858787440328750) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407757334) (lf 9371783754641110941742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530389) (lf 140749837197368) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 828750302701617178) (lf 1007707) (lf 1007707))) (node (node (lf 88253503491431971867082756) (lf 117656670568534) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 138551150198956) (lf 1144013269855060020) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103053717709) (lf 1153025967607234572) (lf 139103053717709) (lf 139103053717709)) (node (lf 3293461) (lf 846777895753318456) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3178833) (lf 990895283926171696) (lf 1384583)) (node (lf 97318390243469) (lf 113257214492700) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973352521) (lf 1135009369001164858) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 140752253468686) (lf 811083) (lf 811083))) (node (node (lf 11879587985) (lf 3473789) (lf 990910678028714046) (lf 11879587985)) (node (lf 97318323159184) (lf 918828888023990316) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405666967751) (lf 9372081014206750490710) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056437) (lf 990876590483390486) (lf 2056437) (lf 2056437))) (node (node (lf 3959660571) (lf 1144013269854748677) (lf 3959660571) (lf 3959660571)) (node (lf 12416516248) (lf 95665028546606) (lf 12416516248) (lf 12416516248)) (node (lf 9002984002601856041108) (lf 7010402336126691033100) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664395965) (lf 1153018271965249562) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88859811120685952419553286) (lf 837764092583575580) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4228341807) (lf 954875276826345526) (lf 4228341807) (lf 4228341807)) (node (lf 17248788689) (lf 7674512145478718750734) (lf 17248788689) (lf 17248788689)) (node (lf 3522847) (lf 104464342827070) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286731) (lf 3162419) (lf 127558114082920) (lf 286731)) (node (lf 11879653543) (lf 1135002771930857500) (lf 11879653543) (lf 11879653543)) (node (lf 175926021685296) (lf 117655261069366) (lf 175926021685296) (lf 175926021685296)) (node (lf 16443580581) (lf 855771899660582926) (lf 16443580581) (lf 16443580581))) (node (node (lf 11476787339) (lf 3473755) (lf 7969840217733447778360) (lf 11476787339)) (node (lf 25841409253391) (lf 1144040757645852700) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980291) (lf 1035940071327088716) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 936836693356052500) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 117653515763717) (lf 1153035867104346182) (lf 1220629)) (node (lf 64324987297813) (lf 1144008871808548908) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448525) (lf 140754333909014) (lf 14027448525) (lf 14027448525)) (node (lf 2007221) (lf 7010555464011580047382) (lf 2007221) (lf 2007221))) (node (node (lf 1279055281468375052) (lf 954865384510095418) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 9224227824150619963546) (lf 837768492777685044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 972895731106496662) (lf 1153006176397639692) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1148555360443678910) (lf 1153040262198132762) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597587) (lf 3473723) (lf 8560081975002093977638) (lf 1597587)) (node (lf 3959775267) (lf 116553870131228) (lf 3959775267) (lf 3959775267)) (node (lf 11953868501719538221060) (lf 918836584605384762) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777063) (lf 1153018271159943182) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918828891447050372) (lf 3506539) (lf 1153035866164822072) (lf 918828891447050372)) (node (lf 131404458746023) (lf 6862999537914772619308) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 9371909873022863589454) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 7674674278363839266836) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 837764097616855084) (lf 140751984640088) (lf 1237015)) (node (lf 9002857885867424759956) (lf 1035923578652377134) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 936845486160740400) (lf 14430134419) (lf 14430134419)) (node (lf 139654554501334) (lf 855766398881218582) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10805772432) (lf 954876379626373198) (lf 10805772432) (lf 10805772432)) (node (lf 4094009373) (lf 9298086853637220974644) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 7674638245168773726220) (lf 14564368585) (lf 14564368585)) (node (lf 3195149) (lf 1044926383753330726) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3211591) (lf 1153040263003439142) (lf 1171591)) (node (lf 33538393350157) (lf 927853678659469340) (lf 33538393350157) (lf 33538393350157)) (node (lf 7896134315035445444742) (lf 963872580879171642) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584161865) (lf 7305793436785970806798) (lf 7584161865) (lf 7584161865))) (node (node (lf 3288473615) (lf 3408249) (lf 1153035866433257532) (lf 3288473615)) (node (lf 3288702993) (lf 7527109346167288709164) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 9298194957620464107604) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 1153035863748902932) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 95666438012974) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 7896134300734210031662) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007239381) (lf 140750105829436) (lf 134705007239381) (lf 134705007239381)) (node (lf 2056379) (lf 936836693758705690) (lf 2056379) (lf 2056379))) (node (node (lf 11611185315) (lf 1144031962022789206) (lf 11611185315) (lf 11611185315)) (node (lf 4228341807) (lf 1144013269855240244) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 990900779068473356) (lf 6376087639) (lf 6376087639)) (node (lf 3227927) (lf 101165807943736) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384581) (lf 3342673) (lf 1153025970023153712) (lf 1384581)) (node (lf 103915460010125) (lf 116554273030172) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 7896134317226884448332) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 6789077440436839301140) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 3383707) (lf 140752253861950) (lf 1204243)) (node (lf 3959873587) (lf 9371864818334892130348) (lf 3959873587) (lf 3959873587)) (node (lf 1071971074416656582) (lf 138546787516506) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023603) (lf 828750302433181718) (lf 2023603) (lf 2023603))) (node (node (lf 3959644179) (lf 102258474139655) (lf 3959644179) (lf 3959644179)) (node (lf 32439015923739) (lf 1135002771931398190) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106587207) (lf 639588119208902668) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872513899808129212) (lf 828747000140202010) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486285992611741450374) (lf 963864884028997660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216672815) (lf 1135019264605519926) (lf 69823216672815) (lf 69823216672815)) (node (lf 14564335777) (lf 720658413281001486) (lf 14564335777) (lf 14564335777)) (node (lf 3260709) (lf 972885282389688388) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548899) (lf 3391797) (lf 140753058922600) (lf 548899)) (node (lf 12416524453) (lf 918833285130780700) (lf 12416524453) (lf 12416524453)) (node (lf 4765294659) (lf 7516930102) (lf 4765294659) (lf 4765294659)) (node (lf 134156258181316) (lf 1044923084010487822) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 7453250302387237781643) (lf 3277151) (lf 7674701319752812838968) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 6641611587432091074604) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 927853687049044106) (lf 1035940071998275660) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484301) (lf 1044923084413141012) (lf 16980484301) (lf 16980484301))) (node (node (lf 46732801187861) (lf 8926396444) (lf 140752253927494) (lf 46732801187861)) (node (lf 101716973740181) (lf 9372080991117006307372) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432081) (lf 138003474497562) (lf 14027432081) (lf 14027432081)) (node (lf 974951) (lf 7010591492808599076886) (lf 974951) (lf 974951))) (node (node (lf 4228079631) (lf 102263507779642) (lf 4228079631) (lf 4228079631)) (node (lf 4094124085) (lf 9371783757939645825076) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 846764700271607820) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 140747823890458) (lf 3195139) (lf 3195139)))) (node (node (node (lf 172037) (lf 3375425) (lf 7674674288259443916838) (lf 172037)) (node (lf 11611234467) (lf 7516635164) (lf 11611234467) (lf 11611234467)) (node (lf 14295802051) (lf 9371864826031473524794) (lf 14295802051) (lf 14295802051)) (node (lf 131407143297191) (lf 7674674275065304383502) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5301985295) (lf 3408241) (lf 120958627856440) (lf 5301985295)) (node (lf 8781505959783715651726) (lf 9297969755648862617644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 1035941171509903438) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911023) (lf 990895282047123476) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 94566926385196) (lf 140753058463838) (lf 118207768879251)) (node (lf 31339772796967) (lf 7527109347266800336942) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 140754334122032) (lf 46734814781461) (lf 46734814781461)) (node (lf 7047159865) (lf 972859989193064470) (lf 7047159865) (lf 7047159865))) (node (node (lf 3422904355) (lf 1135020364721520718) (lf 3422904355) (lf 3422904355)) (node (lf 68723570810909) (lf 963869282344288308) (lf 68723570810909) (lf 68723570810909)) (node (lf 12765696389844703002698) (lf 7010591487311040937996) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326221) (lf 855780696961564720) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204807) (lf 3391821) (lf 6936804530807277813808) (lf 204807)) (node (lf 90673421238057828838834188) (lf 1035940071326973980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 9371909862027747311674) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 990900779202691086) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3506553) (lf 1044956072446328892) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 837764094731173932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232238784527) (lf 1035945568885227606) (lf 52232238784527) (lf 52232238784527)) (node (lf 974947) (lf 120956211937300) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 1144009971790233646) (lf 14563877015) (lf 14563877015)) (node (lf 3825655833) (lf 954858784554647598) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771093) (lf 140754334384208) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711436586065756220) (lf 1044923084815794202) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12148121765) (lf 138547391594608) (lf 12148121765) (lf 12148121765)) (node (lf 516151) (lf 954865381221548086) (lf 516151) (lf 516151)) (node (lf 69825364418639) (lf 972854491634925580) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391773) (lf 936852087324147772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1646737) (lf 3408215) (lf 1153030368069730352) (lf 1646737)) (node (lf 8707709976289488486564) (lf 1144030862041055260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270277) (lf 9371873843126332932172) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 1153003977911222292) (lf 1958091) (lf 1958091))) (node (node (lf 3422740499) (lf 3506559) (lf 891820484667686980) (lf 3422740499)) (node (lf 12550840499) (lf 9371873825534146887724) (lf 12550840499) (lf 12550840499)) (node (lf 1071971074416623758) (lf 9372081023002843512934) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1126035163149123762) (lf 936836693490270230) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 102264984453258) (lf 6040240133) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178115550791936065562) (lf 927840484519755828) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106488855) (lf 6789068428839538032652) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 1153024869035114522) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1384489) (lf 1135001672419213340) (lf 1384489) (lf 1384489)) (node (lf 12819316910) (lf 113255738097718) (lf 12819316910) (lf 12819316910)) (node (lf 120960776274080) (lf 6936651389728249266190) (lf 120960776274080) (lf 120960776274080)) (node (lf 3309863) (lf 140750643003460) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1153018272636338212) (lf 1335429)) (node (lf 15637881001) (lf 98962086723612) (lf 15637881001) (lf 15637881001)) (node (lf 13624729795) (lf 1135033558256894006) (lf 13624729795) (lf 13624729795)) (node (lf 134156257886372) (lf 7305658328797149446158) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 80999653353768227677749252) (lf 3408231) (lf 990899682509619256) (lf 80999653353768227677749252)) (node (lf 105015240155307) (lf 7600842279266732589100) (lf 105015240155307) (lf 105015240155307)) (node (lf 12249124497688531386436) (lf 9372081008709192351820) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211047) (lf 6936768486617095995412) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980840616371656237060) (lf 783720896249823237) (lf 8560262142076933308496) (lf 83418980840616371656237060)) (node (lf 103916265447589) (lf 810743597954924590) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 101165807984696) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 990893083158052886) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375530511) (lf 954875280114745420) (lf 6375530511) (lf 6375530511)) (node (lf 33539064504349) (lf 918833286070501428) (lf 33539064504349) (lf 33539064504349)) (node (lf 5973401625) (lf 120957017620492) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 846766900637040676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3522881) (lf 990895283255083046) (lf 1220741)) (node (lf 12550791339) (lf 927843783054671900) (lf 12550791339) (lf 12550791339)) (node (lf 14295867589) (lf 927843785336537146) (lf 14295867589) (lf 14295867589)) (node (lf 1071984270166769830) (lf 1153022669206519822) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 113811198697611) (lf 3539313) (lf 1153049060304551992) (lf 113811198697611)) (node (lf 3288719405) (lf 927836086473244716) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 963886874530332756) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712428351662) (lf 7305793440084505690132) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117657945956486) (lf 837765197128482862) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638307680295) (lf 837765194242801710) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308436063486623764) (lf 972878682836893752) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693418338057388088) (lf 140747555454998) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 11476983971) (lf 116557158940756) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021037) (lf 9371909858729212428340) (lf 139100906021037) (lf 139100906021037)) (node (lf 104576584825607806998102042) (lf 1153022669072302092) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178773) (lf 120958091526192) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598057) (lf 3408207) (lf 990893084902883376) (lf 598057)) (node (lf 103915460059301) (lf 954876376337989660) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028807) (lf 1144016568389943354) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 1153035863346249742) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 3375485) (lf 1153049060572987452) (lf 14026940559)) (node (lf 97318457409704) (lf 9371783753541599313964) (lf 97318457409704) (lf 97318457409704)) (node (lf 100949364644900102929465358) (lf 1035945569556414550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811059) (lf 720660612841160726) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 98963563118597) (lf 12416458905) (lf 12416458905)) (node (lf 101716906541208) (lf 8486466139891008454702) (lf 101716906541208) (lf 101716906541208)) (node (lf 134704470204565) (lf 140753058463843) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719037) (lf 1153012774407028762) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 56628003266595) (lf 1144052852743716988) (lf 56628003266595) (lf 56628003266595)) (node (lf 1040447) (lf 102262098051126) (lf 1040447) (lf 1040447)) (node (lf 12913288357382577635406) (lf 140746884366348) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3522845) (lf 1044938478381236284) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7379454317793767374980) (lf 3178841) (lf 1153040263674527792) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 1135024762163740700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 954875278705459276) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 990876590349172756) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 98964972404764) (lf 8560226106682844512324) (lf 12013707411)) (node (lf 12550824083) (lf 9371900847131911159852) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434513) (lf 1130507969604599822) (lf 62127843434513) (lf 62127843434513)) (node (lf 958517) (lf 1044923084547358742) (lf 958517) (lf 958517))) (node (node (lf 102264984453258) (lf 7516635141) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559963) (lf 1035926877187260468) (lf 105016045559963) (lf 105016045559963)) (node (lf 103367511432038389123694614) (lf 1153002877862707212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358953199) (lf 990899680496353306) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7046766631) (lf 837765192095219740) (lf 7046766631) (lf 7046766631)) (node (lf 17047216302) (lf 963886874261880886) (lf 17047216302) (lf 17047216302)) (node (lf 1153042465383121056) (lf 720660612304289806) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3440941) (lf 972891879459455056) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 90119) (lf 3408175) (lf 118757993988184) (lf 90119)) (node (lf 7046832169) (lf 95663551791132) (lf 7046832169) (lf 7046832169)) (node (lf 1441185969646010416) (lf 1144030862041055286) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 15906709701) (lf 792721504877281294) (lf 15906709701) (lf 15906709701))) (node (node (lf 11476770955) (lf 3359067) (lf 7010609525898806263864) (lf 11476770955)) (node (lf 34637904994343) (lf 139646433181724) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107521091) (lf 963882477960216652) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 828750302298963988) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013756563) (lf 102263641554972) (lf 140750642462788) (lf 12013756563)) (node (lf 33538930286613) (lf 1035922479141044268) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901283135817486237712) (lf 828744801452490774) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549845) (lf 990883187553255446) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537050976269) (lf 138547391594550) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911211163) (lf 7600896326860307644468) (lf 105015911211163) (lf 105015911211163)) (node (lf 118211661586583) (lf 1153003977374351372) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106302) (lf 1153035864151556122) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335435) (lf 3359035) (lf 6789194543922755797030) (lf 1335435)) (node (lf 3154468899) (lf 102258474139676) (lf 3154468899) (lf 3154468899)) (node (lf 46734143692867) (lf 7600977394952135344186) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563297027211302) (lf 7010555459613533536270) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 774698310208405636) (lf 3359083) (lf 891813887597920312) (lf 774698310208405636)) (node (lf 131404458762415) (lf 9297942734051098345516) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510062301387) (lf 963883575995449422) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 6936804515414115024916) (lf 7449927759) (lf 7449927759))) (node (node (lf 7822230218758660702340) (lf 94566925910060) (lf 140751447769168) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 954858784151748654) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916739) (lf 936839988602601510) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 990895282181341206) (lf 17114783975) (lf 17114783975))) (node (node (lf 1288081174635429902) (lf 112157702848519) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 4094074925) (lf 927840485325258804) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764553) (lf 7674593209172499939340) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260681) (lf 792724804620124198) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3293509) (lf 1153030367398641702) (lf 188423)) (node (lf 26941055131661) (lf 102262098051100) (lf 26941055131661) (lf 26941055131661)) (node (lf 98530627489893313900199942) (lf 954865383100809274) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 990896381156114446) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 927837190347636870) (lf 3539315) (lf 7969930291925018607676) (lf 927837190347636870)) (node (lf 7583703087) (lf 94565516623916) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132620) (lf 1135023662652145748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992432) (lf 1153029266679037972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893719) (lf 963865986695086126) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 7822338317239982850094) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330785989) (lf 140749837393976) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007675) (lf 846764701211131930) (lf 1007675) (lf 1007675))) (node (node (lf 10773096719422698307588) (lf 1135024762163740677) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 138551150149804) (lf 9298194940028278063156) (lf 138551150149804) (lf 138551150149804)) (node (lf 138553297895628) (lf 7969876222341210996748) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326229) (lf 855785095008075832) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646727) (lf 3211601) (lf 846773493277622320) (lf 1646727)) (node (lf 103915728511117) (lf 1135020364117164060) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047094345) (lf 1144016568390123578) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 140747018584078) (lf 811051) (lf 811051))) (node (node (lf 14027071633) (lf 3506557) (lf 1153040264614051902) (lf 14027071633)) (node (lf 1466419) (lf 8486421102795223040044) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 126451354222682) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007251) (lf 693636812295585814) (lf 2007251) (lf 2007251))) (node (node (lf 6107144219) (lf 1144013270325116980) (lf 6107144219) (lf 6107144219)) (node (lf 101716906541208) (lf 1135002771931217966) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003002017000365523092) (lf 7305550241306580729868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104127525053) (lf 6936804518712649908250) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 127005338443943) (lf 918828887084204060) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705583) (lf 963882476215304246) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832771233) (lf 990873291411587086) (lf 14832771233) (lf 14832771233)) (node (lf 3457315) (lf 1044939577892864062) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 548875) (lf 3277107) (lf 17181671584) (lf 548875)) (node (lf 12416524455) (lf 1144009971319816220) (lf 12416524455) (lf 12416524455)) (node (lf 175926021652528) (lf 1135024762163740726) (lf 175926021652528) (lf 175926021652528)) (node (lf 15637979301) (lf 936836692953399310) (lf 15637979301) (lf 15637979301))) (node (node (lf 13624270987) (lf 3490139) (lf 990895284463042616) (lf 13624270987)) (node (lf 34637770711055) (lf 138546787516444) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 112157702963276) (lf 13758980235) (lf 13758980235)) (node (lf 2072813) (lf 972865490375082004) (lf 2072813) (lf 2072813))) (node (node (lf 46731190509587) (lf 6040027141) (lf 8560262136579375169606) (lf 46731190509587)) (node (lf 93091568025198314593337380) (lf 9371981911925203976236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448521) (lf 137999447965722) (lf 14027448521) (lf 14027448521)) (node (lf 16443416757) (lf 990888685111476246) (lf 16443416757) (lf 16443416757))) (node (node (lf 1812127759) (lf 963872583764852794) (lf 1812127759) (lf 1812127759)) (node (lf 9224218816401005428890) (lf 8486340042399976734772) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1108004270019068054) (lf 747685508469276684) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249067261) (lf 120956614590490) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597603) (lf 3506491) (lf 1153018272770555942) (lf 1597603)) (node (lf 3959775243) (lf 117653515976732) (lf 3959775243) (lf 3959775243)) (node (lf 11953868503918762827780) (lf 8486421110491804434490) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 135805324288199) (lf 6936804512115580141582) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918828891648401540) (lf 3539307) (lf 990910677626060856) (lf 918828891648401540)) (node (lf 7010555477762724118670) (lf 7822230229749414133804) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793849485) (lf 113257214591054) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 990893083023835156) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838675991) (lf 837764092583575559) (lf 1153049062452035672) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 95665028251694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 963886882651390098) (lf 936845487771353136) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986815033) (lf 1153025968278323222) (lf 7986815033) (lf 7986815033))) (node (node (lf 2617548835) (lf 963883578881130574) (lf 2617548835) (lf 2617548835)) (node (lf 8389107757) (lf 954862083089530932) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 990888684440387596) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 140748629737510) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3227975) (lf 140752253665318) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 954875276826345500) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486430125394151096454) (lf 8486466146488078221370) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584161833) (lf 7674728318260832927758) (lf 7584161833) (lf 7584161833))) (node (node (lf 5435957263) (lf 3424633) (lf 990910677894496316) (lf 5435957263)) (node (lf 7583703085) (lf 7600896322462261133356) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139655) (lf 1135023662652325972) (lf 44535523139655) (lf 44535523139655)) (node (lf 958563) (lf 990910675210141716) (lf 958563) (lf 958563))) (node (node (lf 10268893333) (lf 1135002771930857477) (lf 10268893333) (lf 10268893333)) (node (lf 3825655861) (lf 8486430111093989425198) (lf 3825655861) (lf 3825655861)) (node (lf 121510599237781) (lf 140754334220348) (lf 121510599237781) (lf 121510599237781)) (node (lf 2072701) (lf 972865490777735194) (lf 2072701) (lf 2072701))) (node (node (lf 12148056227) (lf 8926396506) (lf 12148056227) (lf 12148056227)) (node (lf 516155) (lf 9372080995515052818484) (lf 516155) (lf 516155)) (node (lf 69825364451407) (lf 990906276626694156) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 1044936279357980728) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646725) (lf 3391829) (lf 990899681972748336) (lf 1646725)) (node (lf 130304812884133) (lf 1035944469373550620) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270279) (lf 927853679464792140) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 6936651393026784149524) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 3408255) (lf 140750239809598) (lf 1543675923)) (node (lf 3691405347) (lf 7896134299634698403884) (lf 3691405347) (lf 3691405347)) (node (lf 936862535504150670) (lf 139646433362010) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056403) (lf 846764700942696470) (lf 2056403) (lf 2056403))) (node (node (lf 6107127827) (lf 112159112134710) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550665770) (lf 1144009971320356910) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48934106587159) (lf 1152999579327774732) (lf 48934106587159) (lf 48934106587159)) (node (lf 9335178535360133824700) (lf 1153022670011826202) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1035920284480454790) (lf 94564040146972) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8523341879) (lf 1144026463994478646) (lf 8523341879) (lf 8523341879)) (node (lf 17248755873) (lf 6124994650483552600078) (lf 17248755873) (lf 17248755873)) (node (lf 3309861) (lf 120959433703492) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 6789194542823244169252) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 927840484519739420) (lf 15637749925) (lf 15637749925)) (node (lf 13356277955) (lf 138546787336246) (lf 13356277955) (lf 13356277955)) (node (lf 134156258181284) (lf 140748226936846) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 1155085) (lf 3318163) (lf 990896383974686776) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 783720896786710572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 9298194953222417596492) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 140748226986004) (lf 16980484269) (lf 16980484269))) (node (node (lf 83417800140907063963435012) (lf 138547391594524) (lf 140750776680518) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 6862999539014284247086) (lf 103915996995749) (lf 103915996995749)) (node (lf 941365585509941392) (lf 137999044821018) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974935) (lf 7305739397988488773654) (lf 974935) (lf 974935))) (node (node (lf 6375563279) (lf 1135009369605242938) (lf 6375563279) (lf 6375563279)) (node (lf 4094124077) (lf 7600977391653600460852) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 855771899526365196) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 1153049058291286042) (lf 3293443) (lf 3293443)))) (node (node (node (lf 303109) (lf 3408193) (lf 990893084231794726) (lf 303109)) (node (lf 12550774955) (lf 138546787041308) (lf 12550774955) (lf 12550774955)) (node (lf 117111747322053) (lf 7822347331036307374138) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805189808295) (lf 990893082621181966) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 1044956072177893432) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 9371756731943835041836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 1135020364117442638) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718415) (lf 1153024868632461332) (lf 17114718415) (lf 17114718415))) (node (node (lf 83573018345606) (lf 1135001673023848492) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638441930791) (lf 7600896323561772761134) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972254741) (lf 846777891659677752) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693418338862825560) (lf 1153040261929697302) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 87650737709102135901454371) (lf 1144027563976278094) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570745373) (lf 8486466143189543338036) (lf 68723570745373) (lf 68723570745373)) (node (lf 12765696389844703002650) (lf 7231952416195958210572) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162383) (lf 891809493980594224) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598023) (lf 3440973) (lf 7010591507102250238000) (lf 598023)) (node (lf 90673421238059478307602444) (lf 112157702848540) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899528773) (lf 1035930175722438714) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 891790797853736974) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3539321) (lf 140752253845564) (lf 9731956877)) (node (lf 97318524526761) (lf 8486340038001930223660) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232104501263) (lf 117655261102166) (lf 52232104501263) (lf 52232104501263)) (node (lf 974931) (lf 140752253517844) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 98964972421172) (lf 10805780629) (lf 10805780629)) (node (lf 466997) (lf 954858786031042606) (lf 466997) (lf 466997)) (node (lf 134705007206597) (lf 14764761182) (lf 134705007206597) (lf 134705007206597)) (node (lf 1711436586065690684) (lf 140748227035162) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6641602578041397330052) (lf 139646433361925) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341879) (lf 963872580610506806) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 1153040261258608652) (lf 6376054863) (lf 6376054863)) (node (lf 3440925) (lf 972880884343177276) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1384601) (lf 3424599) (lf 990906279042613296) (lf 1384601)) (node (lf 8707655931444491223180) (lf 117653784674332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012101) (lf 7896161338824648720460) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 720660612706942996) (lf 1958059) (lf 1958059))) (node (node (lf 3422773267) (lf 3539327) (lf 1153030369411907652) (lf 3422773267)) (node (lf 12148170915) (lf 7896161321232462676012) (lf 12148170915) (lf 12148170915)) (node (lf 1071970524325265550) (lf 1144052852273938544) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 972865490509299734) (lf 2007157) (lf 2007157))) (node (node (lf 10403070090) (lf 8926216246) (lf 10403070090) (lf 10403070090)) (node (lf 94905178124557991190806554) (lf 954862082686631988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232641372183) (lf 6936642381429482881036) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902398014) (lf 990896381961420826) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2751782949) (lf 1144008871808172060) (lf 2751782949) (lf 2751782949)) (node (lf 139650796044462) (lf 113257214492726) (lf 139650796044462) (lf 139650796044462)) (node (lf 140752254075040) (lf 990874390923231246) (lf 140752254075040) (lf 140752254075040)) (node (lf 3162411) (lf 936857584882286662) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1153022670682914852) (lf 1597573)) (node (lf 8560118009301034123428) (lf 1035926877187244060) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14161600707) (lf 1144040757645852726) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7674593210272011567118) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 3424615) (lf 1153029269094957112) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 7822203208151649861676) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827885064449117683724) (lf 7896161339924160348238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523751535) (lf 7674638249566820237332) (lf 8523751535) (lf 8523751535))) (node (node (lf 117110136283283) (lf 783720902088310828) (lf 1153040265822011472) (lf 117110136283283)) (node (lf 103916265447573) (lf 9297969756748374245422) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 103364831240252) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 828744801116946454) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375858199) (lf 963882479369502796) (lf 6375858199) (lf 6375858199)) (node (lf 68723570860085) (lf 8486421107193269551156) (lf 68723570860085) (lf 68723570860085)) (node (lf 5973385289) (lf 87970326233100) (lf 5973385289) (lf 5973385289)) (node (lf 3383707) (lf 936838893184614436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3547567) (lf 1153024869840420902) (lf 1351813)) (node (lf 11745452171) (lf 954865381221548060) (lf 11745452171) (lf 11745452171)) (node (lf 7822338331541218279556) (lf 9298086856935755857978) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108013067185733798) (lf 7674692289463813898254) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 783705509597364358) (lf 3359091) (lf 1153025970828460092) (lf 783705509597364358)) (node (lf 62125695688749) (lf 954857684640120876) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629901) (lf 963886876006727764) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856913457) (lf 7674728321559367811092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117657878806662) (lf 918829990421299246) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638307581975) (lf 8486340039101441851438) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308434414017740820) (lf 120958627897400) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693417238545760312) (lf 1153049058022850582) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12013854883) (lf 1135023663256404052) (lf 12013854883) (lf 12013854883)) (node (lf 139100905971885) (lf 1035926877187555380) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832804045) (lf 990895281510252556) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 96767761432624) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3440975) (lf 828759094768107568) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 963883575726948380) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416069) (lf 1035930176393625658) (lf 5436416069) (lf 5436416069)) (node (lf 1007727) (lf 972855591146553358) (lf 1007727) (lf 1007727))) (node (node (lf 10805715085) (lf 3391869) (lf 1153029269497610302) (lf 10805715085)) (node (lf 797232803100295312) (lf 7600977387255553949740) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644899552838074382) (lf 9298194958719975735382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 679987) (lf 6493947550754970746902) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 98964972896308) (lf 14563942553) (lf 14563942553)) (node (lf 12416614568) (lf 963865985285799982) (lf 12416614568) (lf 12416614568)) (node (lf 9003002018649834406084) (lf 140754334580840) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304224653533) (lf 6936768489915630878746) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 56628540203047) (lf 783720896249823260) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576148527) (lf 1135009369000722486) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832836817) (lf 1153049057351761932) (lf 14832836817) (lf 14832836817)) (node (lf 3359007) (lf 140750106132540) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006739467) (lf 3211609) (lf 120958090985520) (lf 1006739467)) (node (lf 1433647) (lf 1144031961552699420) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 9298113888429124780108) (lf 1663051) (lf 1663051)) (node (lf 1126030764565676202) (lf 1153006176934510612) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 14161191059) (lf 98959536390151) (lf 8560262135479863541828) (lf 14161191059)) (node (lf 837768498751226002) (lf 963864884297777196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 62127843418185) (lf 936826794463068174) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566549) (lf 140748227002390) (lf 8389566549) (lf 8389566549))) (node (node (lf 102264984453258) (lf 8926396470) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399648923) (lf 98963563135028) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441748167) (lf 720658413146783756) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358953151) (lf 1153029267081691162) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3288670245) (lf 918829986595848220) (lf 3288670245) (lf 3288670245)) (node (lf 4228358201) (lf 116554273030198) (lf 4228358201) (lf 4228358201)) (node (lf 843875) (lf 6493947546356924235790) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 120960239009872) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p38673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a162849275a4ea017a3e4c8d90f91230647088c10dc11efe46d87bea507017c04e87ad0f4546463a59190a503055409b527f88a213da410c8d110412ad61d483ad1569230e46888c30dc1205647088148f6f23643db527d87a20f5c5ef47ad91b61eb293dc15f01ca01f293cc0e700f949de212853aa30f017c0e391870f451e9e02f87a7110549d693a87a49103220493ac8c910d149ce02682b882f7450c204417982f600940bc5271844a0e8c1b9526fa2921bfc32c87508ad30dcc41885bc8ac315843738568a4db1a2c1d78756a4d70bf417d91fca4131d2c35c9208906320c441f88908f0f1d2c39386b10f0d49a63a383e324410d1e3928346a3871d248e15239a4721e1a933c8d110ed218e44c8862915b1a7c2e5871d115946063a3816b2301499641f8830a4c7208c930c8bb114147163a383e32389497e47588270eeb1d0c3ba86d906dd49768b888dca4b72374443c8ed104e221c1cd917ea4b31d1c1e591c4a2ff1d1c1e7817324ae0dc4335917ea4af0f3c8a352558e9a1dac374838890b723b442d52538e361a943b9525181b603021a3c131068d493e2228622a49b44dc925c21906cd49261d782bd0819491e24584c0a48b1e9c02f5243842e194a920c51f0af548be2d2922ea47f1d341f9878aa47b1a7c8f8523b8f3e1dca91cc6ed071148de34f8772915722ac33652358e521e12919c445222d237e3a0871d0eed1e663cc88dea38f13ec365479f8e8a23ac477879f0f32237444491c70cb21d5a8efc74509061a248ef52318e9a08f41f986b90f1a1bb41c85205887a13028f8c745243e48148f85217a42e21da917c5250b1d48b637486f30ac548ae3a6823d07e61ae41c486ed0f19481644387730f3e1b34902522991da221a8f8c7450b7216dc33091f08ef31d0c3bc52278d561de2912c40d2447237c4708836a4431c7c3bb521f8e8223ac477879f0f32237444485b90b6e19643688750a43b02d4731521b820205da2c8c101027d0b86293852900610b76170807305b916362c886eb0b19486635687430e3e0fb43ba521791a223c290ac493092200c2909d1cf241d4846225872b0c8213dc27682ab01ba02fa907c7430e361a943ba46278bfe189a906c6b308961cac320520b8916478a904c3f30f0d453e108820b0c2d22b68a78772911f223c33648a78f3e229c33648a98cda0a4c45488e1100d223e45685b50f371e6c44752078b5e01f2902c8dd0ea1480e344916b8b9e1d0c900875111ba1e7c44388eb22d548062e784850d561d0c36686d10ee645bc2da51ff91c222228fec48f091a00c28b7d16f111147ee0168176a3f31bd48fbc0930842042401851f5859e1b1a8f9d1cd11e147c636b8772a3df1c742ea877290b322ec42c476d8b861a543b651ed8d0e13ec240809b094147ae36391e991be238445a51e7a28222ca8f2c68723961b1c40288ed1165478e34c91a4a3c304c42be51df91de1e6444488eb0f3e23743a886d10b69477634f91db8e861dd28ecc2cf0d95475e348867ea3ab1c143478616a3a708f415a51d18d2646928e7d1bd11d54736468889ea397088c15f829286c30d8433651c981c20b8a8e3c7450b6a1b443aa51c585da0dba8e0c66f23811dce3a18772a38717043838768a3831c1430b51bf910e46f647688dc901322ec4044139818e03140128071027146ee0f586b503dd46e602881eb0d6a46128dbc03b2366048a3d3c8b10f4d0cce20b844e86530ca43748332a36b014410682a103d5029e01d8267014d46ce07f80fd0de946c617a8388a35f11b42728516a35b1bb4379858aa35746ac7d882091f8146ae10282071f9d46a63198471233118d631a867ea34f083410582749fe7469c7f9845f2005469e23384631fd546963a682370cfd467e0b0847d233d468e35991a1891619fa8cac233232946660289198a33f0144107807ca33b03ec091519b87ea1ae41fc519983de00bc228519782ba06b28cac6b50565464e029847100f9401680a86c3200946463a683f8a31f1d2c39386f4a31b4624054869904e9462e06f81aca31300ec053518791b61faa425c051109546161058051037207ba425c1ef003a01f2003c051041a07c2000c00f000e000402f84470f42236442545138a2601f23acc79f11ba1d628c1c3e5016a069a8c0c37522ff1b7c2dd517d846e09ec13a838f010a0384054517b8e921a3c382876aa2f31d0c38f83ef0ef545de8bb875911ba1e7c41388bf06de199c37051778cae196c370836f10af230c468882a8ffb03e409442558ffa215c12a866b094545d635d84f6a2e70d447e8517191da209a8b7c79911dd44f615e913c84ab1a3412a516d8696102a8b5c7430d5612143b986d70b6920f647b840d0f3b1e7441e516982e60dda8b3c131034945963ab865b06dd458e0ea9161887a18728afc7010d160ecc3a9515586e21b4c8aa515d91de20a6470882884ab026c12a515b85d60dba8acc35f1fa1455e1ab840aa2ab0dcc32d8752a2a711dc32951518e86221c444879f0f32237447787510caa1dca8a7c66d11de0d8647088a886bf0d8403b835ea29b1be43448752a2971bf41ab873aa2931d1428e85b4a28f1d140b98372a28b0af435683db08121dd48a1c835228323b4475513f8e0e1dba89ec3ad081944ee1d6809b1b2944e61d6809b031544de038807705c9) (ReplayFast.packedGroup 6 0x7c602881f087231d341c840ad807602b2054c03b015104a601e8128824b00f40924123807a048a061c04d0185031e02680c68ed700f43fe413b809e04ea09fc04f027d04f6027813c818b013406240bf809a02fa060c04d018102ae01d80aa815f00ec0574137809e04da095c03d0255075e01f81d6887f010421f43898e9a0e221c5c74d07150e363a6838c871f1d341c747698e82457a325c7490edd19263a4876a89c71d243b4421f809a138a097c7412569049e09e8c1b181a2cbc093866f0ce204bc10f845317ee3554222807320ea07c43f59046843f2cbc09e92c909da1144014802f017e07cc06c8faf0fd63f0a097c12f1aaa19c4337821e825f01cc09786532109087e9648b6b09d904be0399004824f3084093812e83b7137c2428c14824f306c6068721165e1aa42ff898112fa04f437c889f18461af41f8920f099a23ac47988ed1176232c45081270c461cdc39c92bd029a15d40ed8f330c963c4a093cc1b165e308c1f8920f11e2234443b88eb11da237460685d90c92049c0f88f02824f190c606821f024e453c38585b08c93306c3218c0d0e4225fc0ec86210f4a0a2410f807d25ba1cd4788421f8e82087c0e981d10c91227e6068c1b0d6e114c5fb85d724651926563915f16fd04be0978c1b181a1c8459786a90bfe30843a0897f027a192437c80731aaa357c1088fa51a1a18946948f09113e4b6c4688e2511e2066c907902318453e966aa8d351f49343660d8c0d0e422cbc35485ff027a0a1c1448d0d2066308c2ec92b311d623cc47688bb1196228439b85750c4540ce8118d549abf1c8435485ff1abe421479f92db1cd20a24829862503e6226c01788ed08a2232c88c85750e6d408e3a58fa5a5b64b22781c3fd208535565978c0d1836114c5fb80c5016a111472c47938f26005a325c0d5259904be6aa8643181a306c4bf898112fa04f4324864b024e16c4097870b1e05049e4bf8fa50e6a41348c281f3229e408c015870d0e16049c5bf83091da53e9681d90b3229e165c3858c02825f16c43858615229e04bc21a904b1e12051422880d525a6411a781d14f0f4904be3858615229e10d481a8f0308a2035409792d320653c462bc851f1829355659781d90c8625fc32487a5043e074415e8ac69a1b37ec68692da96d702fc01484508c93194c5b58d5500fa1924842813d03e2194c96887a5983640bc96586210b624b5483a4649a00a081c064813d03e2194c788897d1302306c6068b2f0c921fac784904b207604bc39a805f209a1e942d888c90e1621a430a8509086a111422890468fd7306c3248c0d040e0324310828903ba4b7497087eb025e3bfa3f5c98112fa017c3d188db0fd63e92970c0d91cb24b242294fa592fa0af41ab81c5158e2dfc0ea8fa4a5bb38f406c8fd09e23401409e81f10ca64b749708b691e2218847918f31069e114458e841725c71c3430a52e183be337496fc13106a23c8a96ec35120754b563858451082e1852802c1f10ca640145979053051239a406c9014a5a71114966c4592509401632992cc9e2304c45af4f01a00a3f0a6aac1f125aa3554965815f1f8535560388f011e22355496981512029355632286c3165a35541448e5d25b702fc04692d9811e19fa969d2d302be405296bc05f022e1efc3d152d3858e4b4a96ac1f125aa4b2c2d8870b0c2a152c84052d59e024b5432292d6a5ab4b5496bc2c716594b56163871522521b0409e8f3f1aba1be459492d30b2a1cdc46988bb1142188c2bb9134a5a744bc5944f01a59a3c0409e815525961b0c8568735223d3c0678092d1a05e418c19d8f129e033c4436190ad06763cca5b5c1f10ca63c045b58cf316da308496881df02a23eba788d0530d86412a5b5cb6b2596057c0aa8f11183a19147e04f0183e2194c09e8f009e233c443228cdf02623c4a788d02d20c20cec78852d199e62db46108ce103be04c4784512f9e7e44bc2b99134a59f04c479f4f01a59e3c0484290630c8a0d4460e4f0199e62db46108ce10262077c78052cf96d633cc5b68c2119c2077c1a881311e052dae1638b6b16621914966c35121794b2e842907d0e6a418a553d2cb058e0b3c55352cb96da0af458852c989ea13cc20e8450a58f114420f86f4a58b35fc73581811db94b0e12182410dea4b06295852d00613c2e814905506763c2a95fc02d004a1252210c421092a009429752bd8d4a1892271c0dd09c64ada95dc4e12573107422752b7811e030295ac7450e8633c2959c6a90e361dea958ce4b0512410a93fc029092649fa957c5250ac94ab60b0835ca557122c2794f7d9bfa35840c08de09d87008401181769b933b0c7be81811b911d663a08758a55317fc354872303be18928dec74123791d4e3a08752a54f026c6ce47ff91761ffa952d0211d6e0c2484952a39042238a950c4852291456e8a1840a9e83077c81847558e821d52741c22922b5363e7a08d8f03023a0a94fce971b4606047ab525f8a3e172c2db51bd8ea646f492f48619176218294ec5cb0ee5209e6ca81811e8d1d663ac8826a53723a43ce8408a4271d049098752a5330bac1875297844a0e5c92c529590260c3a949c2e906960d0242bc8570dc120164768804a523045448b528f8cee09da946d1711069217e44f88d110bd4a2e3a5874d054a0fea944c6a50c454a1e46487a500bd)) (q (ReplayFast.packedGroup 6 0x260e8d98122824f48cc4c1812700ee194c96951b797d61bec96a91b720954bb60ea832aa5d723bc8ff904aa467049c03b91ef246616ac32992e9a27e44d2973d25311de47fc8ce52e5a37e1d4a970c68b0ea54b769598beaa5b747fc3cc88e0a5ab10943478614a5a744d489f815f2025457e09987c90f2d356e385861483b71c1430a4127824e076c6118d5b181a17649374d5b824e076c61191b103b6308c60d8d5b24a6305447791ff20ea30848ce8bf70d7623bc41491df17d6122c348867f047a457c4448bdca33b4674242920322922fac60192818b7e10f429285a50e16157a0edd2b9181a076c937d23324de4a049668beaa5a3308483ac7050d1e41d2966c50d091616fc902c69124094b2e34a84e2a33b467461052c9811634a295ec08b01814aee286848b09d946769508c030e161a3c8ce84e2a5731ae45b5523397ee306c606845324654ade35c878aa2bf08cc11e915f158d223e44785b6a56b1a243a852b38c864a26348870b087a18528f2d1bf0ea9049e09391e517ee260e4c1924fa362308a4c1d23520a1049e0938b2f249e14345f58983250330349378c1524e2308493fc68f238549c637c926ca4df303460185b10b2e44b2936c6892422497e8df8750a4a349741b9524f824e2cbc5fb80b51cce48fe06e80c4a47321844464983930648d635b8b6aa44f1a542e284e2a4431a5c56352118a3e472e24185b4a23311043114127824e446439491cb0f0a1adc8f7cbf723cb174460a51cb824e446439491bb965e1e1435b8bf7016a399c06280d9202546e624285b4a36f14ec424888aa233308c88c91b18ba630528d4c101026d46762e28a35182a2fac8c6c167090616e28b2c58d0b1614b409b4127824e41460ed8c0c824f049c8be9119226a4594828515f87462f72828d17d000e306c8af90510dc6188430a88b9222d46061148376a2fb086c32951698d6e1e128b2c69305b9457e6068b2f18361e1435b845317ee111405a8e5722ab036c0625119965e260e61183f12231223e0b38a3489df19d42774127981a049c0edc5cd1829049e4c18127181a306c59786a90bfe076c34086950d2e2fac5638223111d076e4c1812703b6190c382861509c6227c89fd0bb0e6a44b245cc41708a1227e2a585b083b7306c59786a9113e2fdc05a81da913f260c09388b9113e1d2489a92c90ca601cc802489f9306227a0edcc1b181a11142ff88c71146218c0ed488f982a1d1428f8483111d22e64c18127183630345978c230e8617641f888b911e623bc8ff91550e0a44fa8aacc1b0d5217fc34086950d2e2fac563822310e2120c60a514d8f261e5a8a2c5970e6d44fe6118c0d0bb241d683a84e2a2330ff487750758b86470c5f58c03182a412e2419148a08f1acc90845698e8e15a2456c7431159410e3a6917ca0671d048bb50238e824592802c04d25b53a0e010927e91db120c8c048e18e8249ba46dc2bf23c923660ab91b691a300ec8c648cf8e824552464c7432289231e390924e918b1d2c91c48bf8e8e45a245dc5ff257922e63a192b291631d1c74148af8bfe4a22455c74324bd226e3a3927091331d0493648978d46472a09cc04f027122163a1922086e71d1c1b94117806a045a311c5ff0c45071e01b81c6838b00dc0e2442b807210aa214c039085110b601c842c814300cc050409d8066027204fc033013d04ce0238132823700d408d40b7808a02da0f1c04903c5078602481e0823b00d408e442f807210ba0e4c0370391079602481e4823300d408c444980961122223c04b088d1dde3a187768c4b17fc31247fb91c21fea3eac8e10fa92156470885490df238443747e791da1f9a439c8ed113521ae4768872903b23b440e47df91da1f7a422c8b110891fce45887f28fdb22c43f647b191621ec2428c8b110d5213e45888509087232442147cd91921f323e0c8c90f8120fe464884e904b20fc412481b907e206a401c83f10051f9641f87e48fbb20fc3ee487b913221ea3f1c8990fc51f6e44c87da90e322ec45541b7917606da436c8bb1171214e46888ce902f234440b484991a221c2419c833109121064198884902320cc436480f9066214a3d4c8970f51202e44b880a8feb225c3fa47ef912e1fba3cac8db0f29203646d88408f5723643d5423191b208c23c9c8d90f251fc646c87f08dc3231c37047f7918a1b823f3c8bf0dc119b6457866c85e7203c17947ab901a0bca3d4c81105e508c63fb8230836f1f9c0db405f8f56017a3d1c7a900bd1e863d1805e8f2f1e8402f40178f2e005a3cac795002d22262e983e902e60dc436f874306e619ac36c86630ef623bc47088890b793e963a1922686df1d1c1b743778e8e0dda1b8c74706e10dd63a383748ea31d043a847578e821d5a788c74122991dee3a1877a8b731d142dc45bd8e8a16f22dac7450b6916de3a285b68b771d142dd4f0980a64ae2781c0532575357e02692b69aab013c9404d29809a4942686c6b9247d2dae3a5923491d7082c8dc48a180a246ea053c0e1014d21de3a4913e8667014c1994591809e16423b6c7490ed91ff635591ee8fd71d348d847a5842246a23c6c03d233907ae02881ea83db01440f641ef80a207ba0f9c05103e511460298450889f014c227444d80a61132229c05308a51e263a587888f171d2c3c547858e961e123b7c74b0f19) (q (ReplayFast.packedGroup 6 0x7aa9bec167243f487c3bb537b84860e329bcc6430c75458e3859162a6ef0ed43808754a6eb08941d19258a6e7214c39d5371816a1abc14b536fa3a249ac1c4536d906216e29b5c6f925694da61748b90a6cf19f413c53658a3e147465f535b82621c9492044dd890a02d435784dca68f0bb41b8524f82aa04f2910c7e5112147e640d86e0918b083c0f844378c86185a087c6b9047a2312059c0b3021e10dc3c7924e886f4d1c61183dd23f2305421b810f016628d40b387130eee23bc8ff87d50e0e402c91085b70bde043428c8562a68f043c3c780b2a3f3043c2e08436911f1e043bf91f9234910de60a80b3021e1e3c61183dd0e261ddc47791ff18061474447410f81663084087935b086e4d1c5f586890df21d4446e88e724521f6c51a83b126c94d1e9a38a34a6cb30545f585cd02ce120c2dd8c0d031214642d2810d26c71c2c2b15347982a174c61186f9076217442e6816717ee30343aa86b7091614342d285250e52163c46e84f3268e04b43ef80b103454d7e33585bc886f3054610843717d6120c344935f14694d862928562a6bf059c9ac91bf0b714d760ae8364886f30540598c21021e4d6c51a816707623e3c80590d302f217bc1be912b21d20f7461193470dc61bac39487270abe30342c8843711723ce42ba9112886310c42af535b8bca17842df8c15146a2fac0b384830d124d6446e88e711d21f7c8b892290fb61e742dd85b90a32147c2e985d1181a308c5fb87290b1e1adc09693470762068c8bf840d0816062c0588bdd05760d5c04b809b09e62dfc56386710cfa0ee413c535987621d5a9abc16506e14d5617a832ca6a70df40bc5351981a4d3e394876ea69b176c7d2534b84de19fa9a4c151026d4d1e1e483d90ede2cbe35c8b2e98371efc3d0486383aa1f46349861c821f30840598c15021e28d4601851d0dfe059c1d8875511ba239c91487db0b6e16ec0c585d108fe120c04b8bf717d614340eec691098d044632c8750821f30846018c150bca147437f8741146a059c43183b111ca238c46e88e710121f7c8b892290fb616dc2dd917f0312174c2e885cd0cd611fc330866517ba043c08a811118462fdc60686b709e61ca43b784ed01620f241f9844b03462cbc60d813305361c543e881dd0f52230a9a2c3bb0c954d0e1cb9341844a0dca99fc6bb0cfd48860c48393075a4884325533d86fa0fe299dc23707114ce617a86f4a4eb08f41fe4507a4ea141a99bc79b11ea1dda8a8c71322a14cd647793338f321d42998c08d018d4cb611b87eaa63f090498cc24305c146c60439188816702cc9918c2323624c6460a53158e264c5298cd32d01664c8c611931f18421c1c601931917d6170c898532d81664c8c61191b1182a02cc9918c23263e30848db8beb2632300c2e09130a6331c4c98c904aa63f02cc9918c230e264cb45fb931f181a1cac225932f180614942d2858aa65f1474988532d81664c8c61186ab090a480c3b98beb11de47fc8a48c030b7e44c2995c7db03154ca627c9327889613b27d2c3dd1f494c9620d843ea6471c9c3588784a643058c1c8531f8a3e1c748a8c6f922a14c7634583af0ea545468a885b50cb2198498dc751239e1dca98cc79b11ea4c5298bc70311854c4637f92db22a216d44779310a62b0f743bb5217a42e15ea41fc83f10d14c4e8a085b5262319843b9530f8c86110431c530d816a392a31fc6390c7e19bc35a9301a29e4c040f5530b8b2a1cda983d1cf0ea54c060dc8616a5cf07642208640a5a3105c22652cb8ea649741b8526f8df21c5c979859722921104445926f0c7146de2e192caa0eb1ac4393846f08fa18e24bec8c3111616d2470c5250abd140e418888888ab08440f5444391ce1d42093c5371db102ce60a80b317ee4c1c09380b317ee143c60a8c1b224e23846068443184246dc98044438e4211549388beb0a0610e44349107108610ac2178443090e4bca470c0b317ee049c60d897d0b52308c92988ef11c247fc96840b3982a306c2e892e7181a02cc83a8c20a5cf30542e88c1b12fa4b9c6115309a3fe16d2983c5cd0ba6303491a8c22a36f147c093850f00f201d435b91690dc646dc0d685faa36f143c2ca846f08fa16b42768c03091646da982c4291066017a83ac4450e42147c83a868f1116470c9338c030b2e15e2981c68f0e0a138a980cc2324a623bc8ff90748167111435387210bfe02cc2cc88c6a5ff231c39b92fd90e6232a937c8530c861cda8cec691087218520edc68f03b5414604580be824f049c9278127233a41428f7c79911994676093923523dd049e60d8715024e0d24937897d1846494c47888ef10a647fc83a8c210df21cec2ca88e117ee467460a526fa4de057480948e1982a23bc3cc91ff23be23845f58c030a1a16fc2f952dd820246ee0a9813693034594016844e92fb1ca495c91ba816725f44c080b324e24b7460152fb863a0d7a451c21d0ca5218e3aa83b114691666242851f113a228c8ff886310f616f426f818f0af902ce22286a7090a147c3a287210bfe1bfc8a4888d1116218493092671186137c26c88c70c4e15e405a80b308ce07f40d985990f461fd40f052f98b82158a97bc6b905620adc11f80c0a5eb0ad415b823b03dd4bce28f8597229215e4978d26711154bbe11e8388a5ab0af420352d38116031a919c3930719) (ReplayFast.packedGroup 6 0x27e44fe83572646283c38983d10e7253c6a1591daa9db120c1c9868529da53c44fe54f38d3e53baa78c22529be53be9918a0ea9db0914a75c3bb13f20b741ab82cf0d930d7c831424790da216432186850c3e17fc34e88710d92128ca7489df048e1b1aa74c7150bfe53741df93d513f227f4a73c35705d6539646088cd0e711b2643687ff0c86280c212861d0386085c364865313fa01e423e822513be0efc4fc812b06ce0d5c759853721651b26342839327aa277c167825709361b228fcd45505d247e2a71d325087e105c2c554e185d21f9aa6eca0b0df2283434794dd23861bec50154df8d3e0f44a2e54dd8da61b3437b878f141e1a7c37e86fb13f2280c2e0864b07260eec1df89fd13be0f441129458a9b7109424e54d986a20f2c94b94d7a51a1022a6ac2cf0811534e11289dea9a3190c15d86c6a99f0f5c4fd54cd8f1e470aa65c7292992531c39c86430c8a282430b86b10c76453c0dc81eaa9930d444fd54c78e3227ea98cc6f329264c641c752478a1a491a8b1c69922c5531605282e2a9870f248ed54c18dda0caaa5fc3250ac120f61ee883d23b552f63419358a9770754349827491ab235447854b98d064e2aa5bd14123b552d643686c6a9671c7c4fd54b18e020e7c3a954afa3ce1dcaa56c43d0acd52ae1cd8756a9531a4c9c154a78dfe1d4209ac02b004a04d4a185491a3665242a52c10502061bd2a51c08301ae4624054945f017e528624586bb2751527e0159348a93b03640d6549b8a9e5242a4cc537292f03bc08d44cb8cde19d426244c3899619c42615495897e12bc33f549385f609041c7549182ae0492a47c6930c2d52360a9820f06c5468621f86912341461e01980d30f2d202e339867d098d13d6386861c89df13bc27a47e98d621dba16ac7a310160b520f1c3db079a0f4c5f041c7809206bc8c381e30fe21fa40e347b5885220cc3da53e580ee4f92955c6b72555522e37186eb0ac552263378675098d4ea634c93a89e6f15dc79b5487a2e2521641a840aa26b1b0c89a5187806e191c8c3548388fa194aa40c16106c951fe0808d54a3d71a0c8f5547d80f60b8aa3dd16d244651e634194778e020eac3a954758262502c79b547388ce1b0c1498299044e08ac067914ca8db21b441d47c58ce219f413a44b98d2e1c2432544a9895212e433f47b3829603bc2ba8132838b150c2a886f480bb041c37a405b81de046202cc31b0245004610581ea8017016c02c805d038a1fbc3e287b3022e002c04e400d80b60164006801128d951c62c1813aa8df03ec092546d813a1ec408c546b810a02a2a34c417089a14942b184b10a2d519e04881768f731eb43dc54658d2619fc12f8616a8c701fc05b54618a9e0492a2fc08301ae03023bad14122e21dd2a2ec74728b621c441688f30ee9516e36a86dd28b3476ca2bd15d06dd47ae8f58750a80f4854a03545585d20d2c1874013a48a017c3e7880f0266004c22348d590a61ce243dc87b11a9514e2e59150a8a3147c28d8cc6a89f0e64512544d8e1e0b842b2544b8caa476aa24c8571161511e3f388caa88b0bb481954438db20dbaa20c0cd1f710c7e0ac831f06cd50fe0678e06a87b0564198528b81b60a949459004a87701e403d8364a85f01cca17543980e601c41b354378a3e146c664543582a60d92a19c6fb0dfa2ecaa18d2c10b1d50be0388364917311ac45c542d90120a5aa15c85311e150a61ca83a707522792a13c3a9081549d61c79275071550963458756a84708dca0e93d4a843056c095541f846e0e32a0ec6e9071d506e8e78756a8331c941ea81310352134c2be541781360632a0ac2fd071d504e1d883ab144150468e78754a81f23748a093c0a81b037c057540b82a204f2a04c0d90189501e359867ea80b02140bb5403811605daa00c0d7015d4ffe0c78e0ca7fb19cc1c753fb8e060d2c17493f9822a0c422bdc7250af54f661ea93d8a7ef0e4417e813ea7eb29ec65f811517714fce2c88ef0a7e30fcc11e92090dda0e429f7c6f90ea915ee28d857aa7db1bfc97047b18f621f0a9f5c2eb072a0dc29f4c3dd079e319a7a5c49b1e954f9e1fc8f48a7cb01c417153e3847a0e429f0d2290fa54f7e3898776a7bb456c9de53db821214bc0148176a7b304c439293ce821f0fcc08753d785ce0e3a9eac697077a19229e6c1d905314b6e96d93cd11de1e6c3bc866122914f4e1d893b2a7a3040409d53cf86960ba41a153cd91ea239c3bc87770caa1b343a853cb82e60f3c467c39b119d4f2634b8648a78f1c4c9ca53c58e1e1bd29e1c5b90f3623d49e0d3bd01654efe359872b089618e29dec3ef11094eee17488c2a77319ac1bb53118a3a1c4c98853b7873e22c29dac0b505314ece37f8754a7631c2432453af8e2a230a9d6c65b0ea54eae11982b4a75308cc33f52a98d124aa29d3c51d0b6d4e9635c83f30edd4e8e0ea8330a2db0eac8b653a184260b8a9cfc4850d5e137a9cec3510e754e6e1bf86f4a72f4e5c7f453999fd23d5c1be8fdea72f0df47ab41a587de04c4455922103494bb638692eca72b1d448e78776a727143424593918d664c9a9c7c69125c54e3633285b4a7171be43a853898d5645e29c3c1d5065115ee09885970af54da61769368a70b053c09b538383aa185a954c68b15d1498e39181df2552498c1a053818bfe1c8c461537f85f6)))) (q (q (ReplayFast.packedGroup 6 0x12148a48a030a4a28144fd8725026215f4220844514121ac431c8643283121d612394b9141921ae3a891bf2371207643a8247141a20745028a07067a283ca6e89f914121c9c35885cd24da49bc4ff8a0325864acc43552c3a9ba20745028a07048e283419e8a0f13f228242e6926d13fe1ac43508a0109164b0c8f189df05ba27eca6794ed059e0d44386835f20bd21ae1238a0d103a281438b8683140e147ca6e926d13fe4bcc50089fb06a21ce446988cb10da1f7c4359419a8321b12979c33d141e27e450486b1048e2834a6e848b23c6277c88cd31d23d2470a4fcc875048e283440e8a050e2e281c19e8a0f29ba1a7432289f914021adc2e689fb06a249b439c89ff11a6122c2869261223213b24fcc71729ba172422292ff24da4bcc2ca89ff140616fc38589f8a9fb1d44a61d1ef0e6d21d619e8a0f140e091c506881d140a1c5c341848514021adc24189ff08fe147ca6e850d09da11042e689fb026215f4999887493f310f42af44438f361a0c221481da9862824322869d067a283c39494c7140e53744fd881d0ede1adc500848506a21ce446988cd24c221b48ff86230882162c1238a0d13f21a0c26886c493f345242d28a02903b27eca618a090c8a1a7419e8a0f0e52531ca6e83c906a21ce446988cb24c221b440e8623238611044ef858b0b2608dc0968d5506860bf408082e9071e0ee44fc54c3867a283c39487e9079227ec1238a0d299e463c38694c2a9f7112c9df94f90b2619046aa8211005607aa0e3c203038d533e4fd83c905ea530ea3d89f8a9673ee47f084031f914e460988efaa637110427c84eca5ff1a842ff864525fd054e0a9813ca5871a6c34e876f0e4e282247dc87311b923e6472886d0d890cf65038247141a1a0ca6e875111ca238c46e92612282533c28c88f9067a282247cc74d0d3e091c50688dd22824a7450294cf0dd623ec47c94b30de64b0c28c931b11ca48a44368683277e190c36284f9272211fc2dd816313f60e4438f94c2a99f1a7c46e9141253a281498d94b30e9a533c504844b277e1acc39586410dea4dfe108937ea99f533c501851d11ba4504472926111c60cf638d920f0c8a0cf2a67d31b0d3e23748a0929d140a1694a7c94cf141153e6225872b0b15533ea67920ea53b1c7494e54f78d2609e298dc247141a1a0c50094f70d3e4c6aa79d3350ff94c6e1238a0d29ba27ec38f931aa96752cca79870b140553de2e78a06a9e753cc37386e3048e2834341869f29ba1d4447288e311ba4984429914123b6281c2e5851d22d6281450094f5067a2824225930b0b150cf63a194dd0bfe22ec461833d13f553d632193bf0c8a2822a79c247141a1a0c34f94dd29661dcc47787990ea60eac4fc870f140e4cbc50145c58b8a21da093d107024e44b2a77c1731dd145863859160a9db0ebc34594dd29da283c1eb931d24262374504914122e2221494b89fd0e9a1bd43958a050b96281aa76c3af0d1653743a5918f0dea282438883510ea6238c42987390c8a282aa75c21305b553a61fe8388a9cb091c50654d385f246cc19842478e0a091aa64d1db0cc60dba9c1c81710a6230c18885330e75091e1238a06a5331ce48fac853116d34ce167825090330d5c94c4247848e1e3c50794cf048e282c8fa89df059e1a1c69986451412190c3c78a0f103227f4347869f0e26476c47988ef11ee21b48ff879d0d964e0c3258393077610241ab89f8a707282c3c78a0f0b82170c50189ff209613ec2e58a01277e28128fac247141634cc3228a090f1e283c40c89fd0d1e1a7c38983bd046e192ca6785c10b8617848ed8a0313fe23bc28e848323fe16d42dd85cf0b96058c5008a05071e112c8d64d33848e1e3c5078a0b0d3e1c4ca6e94cf23b634cc47851c38d0e47d2699c85329921ce240cc68f048e1e3c507871314161a7c1e891db11de20a48ff88f110a623cc436874329ba2064321873906ae27e48e18d330c9617042e18a0313fe147434285bb0d8e0db4202945b10e134ce69983bf29a5470e1238a0b0f1e283c34f865909061b1c4ff82cf0b86277c1df864a9033091c3c78a0f0e26282c34f83d123b623bc4148819090627fc2e1864b0726222240cc2470f1e283c3898a0b0d3e0f448ed88ef105223c440b94dd1032192c1c98d33044a277c1df89f906ae0bac1878d5d8386185a699c39307a2537c1b7868705d6277c1df89f89033091c3c78a0f0e26282c34f83d123b623bc8ff874329ba17042e18a0313fe147434285bb06da537c1ca839713f24e0c4ef436d8cce0db44604247941645ec12386970ece277c16e82cf2101091e1c991b713fe470c5018a070e8a147424182471aba191450486150c2e53b421281c31032277c69994eb13f934ce4ef8645141253cc4ff84830e8a1a1411289df05ba0b3c1288d332997229c3fc481983860e4c34294dd077e4f5413189f913fa0d5c175830f1032204c42c87e7093a1b0c6994d5d848e281c8e18a030a3a1d14a6e8d5d29d22824a6589df077e4f544fc89fd06ae0baca7294ed8e2653baa65c247048a532aa74d4e92997277c16e82cf21091fde43887f6848f46dc4ff8a070906470c501851d0c86091c44688d30b6a174c507932314121c54a6e87370b2e532c50242478c8646dc4ff8a070906470c501851d0e8a53741238a0929e653b44ef83bf27aa) (q (ReplayFast.packedGroup 6 0x4b4623592d09e0711b478148eb837223aa199c46b066556e611283e306dd56de3938454a9af0e5416394d6ab6b1e74207529b87560b1c94d9478a66b4cd48f0558585f256129b7c2370d720fcc9b755b3905e1e6c2dd55b186a21ce240cc6fd1031549e9d484ad04ed015e0a58056a9af0f34a6b952689bb174426e55afa4ca23a43aa53b1877e4ec2ad6c3511f8956ae2e785b8a8b3195432d9458ab5308cc22a463d8d6a18f2132c21304ca0b92ad3c21303ad5696460881f06810c8e0ac812b064654eaaafd55f087d568e23280d50f2d568607180aeab3f1c2c30d458788f216c22aec6950c9515262a4855d0de9156e2ad953a888f020ca2f86bb017d004e2b880130b0e168a009c57109a2111a001c04b0aea004c42780030f9e04caacec047028e4a1a971d2e303ad566e00780b6ab3318cc22755978ce213caacac21927ca0d92006c0db20a1002e006800a823b0c2408e559381c612dca355591855219faac7c66f0cee09d2ac6c093012219faac5c0930929562631584e5089d561e8a781eeab0b0bdc01840e981d2145a008c1b9002149e60a89278a6731d3499c54d9872e5362ac1c2f705f24852ac0c481093955fe167931d2afb47a4365557b858e1b1a656d57b195a174466d557b8bae173465942b78e961ae433f42af856e19dc15755798d460a5a5a7c6b70d721ac45a755778bfe1a7445348418d1e2102abac6730c9555ce4149346aacf559c260557182a246a2ab7c0d9257955b606f956b810a4622ab4c7210b2e4bfaab3c6992312130a02dc14300b5559621f954b083213b2ab1c5e920c95586226953508a10176084805c813f01fc04f51618d22458204fc0cb013d557e3488616aabb01dc03981ac835f06bc0f0555b895202a2a6ec46f00f9513623684e7089939a624b843e885b139c060427d82c239a2139c2730ce609f2011c0250046006c015944c882b14dc20a87b329ba10b2aacc15f1099555e386832c8c5b18b432955558c6607baaa9c7a503ad55460b0847d0b61553e06f80a8aa9b037c8c4554b882e11ac21f502983e640a2aa4c0d30936027aaa3c7292a51551610e807caa8711bc22655418106035c054553f842e464aa9ec0f90275518635b878a91a3021446842ff81f651820ddc1bb05fd54ee8d98124aa73012c20a9304aa6f105c45c844d2a6b1acc31d5533821205f2043c087011219fa9e2c20b2789544e01a9512aa6300d40a584652a2554be13482dcaa5b05549e8552b81ae4622426c03b01be01f2214c457082a111c214880d109954a635b876eaa4f0e541e688b0aa4b0f441128774aa471c7c1eb834b02f6476a25cc3bf097113ae27484eb0cfd54860788309022d095e12580a0849f093c32d82569e1311c43198f0880af015c08c546182b65182a8fc027017d547610e82150c2d546e03880750b61213e4279245000a111aa54c03908c249122adc3230ab652a2a8cc27504f603840545517860e052408b551590da2232a89d2450f860462a88c0d7010602faa87c03f007609ea0a7c14f01f20492a1ec35f287a0d92a86c0db2a170a94171402180420184054550984320d92a83c157035954162f885e709c5540e0a881acaa03055c09554ff86e206243ed882e8b1315c42c454f581f604a23b5c14f0ed553b601280a8a9bb21143e754cf86ea240633585ba91fb23f4480807ca9530564095548d91de20a41b8547183de0ac2946c16100fa086410a8276a3331fc43cb4e69843a0d72680c54f2841220e448926506e12106382864a907f4a3420647c78d3e1c4c8ed47a78e1a52a2004c047001237ea31bc7a70b45162623284d1088e20fc2824587909e220a004c58900923894a468e3d009639642c386331cd2002439a8e60801301247128d01009639642c38637001252943e347a58d2618522c3c0491c4a012c72c8d010f4a07bc01581bf0012161c8cc813a80131c2c00447c782aa51c23d2c04b1cb201ec03b87a51cc2160c228802d02751e960248e25041e38f410887351cd11dae07c81228b13012c72c8d0100121c3ca678e1680ab05542c194dc801316240258e590f4a160c73080091ca61c3430594f51cd1002602a8deb009639643d285831cc215ac29b800880af1f1c42085a280ab1624386876a8013002402a80570b4610b442288828f4b53b4730804b1cb2012471287a51cd2162438694f580923894a4687351c7953b60258e5902aa537623785b0a99f054409e81370206161a2c4ce1702a20124712804b1cb234042c48637294a04da2c4c0491c4a012c72c8d01269200b4015810303de161c03d84508b0f161c2c486f4a33301e403b9198a98f083c0f7541981f2053c09d53c58372075a913c707244d115632084550c714dce30e82170c294bce34c827aa587528c263526f81b24142442c3d7110a0d449b988f0a3c31c7c8ed4a09906e1e643aa433d867a282a502c72b1401280e1dd93b0940314949e249f991961cea463c5ff118d0cf619e8a0690eb054409d481da37e16ea19ec33d29ba17342e889fb140a28041238a0d0d060d44a63875111c6214ca7a8738867b20743758519067a283ca6e887511c6499c42989f914021adc4fd871906a21ce4321864514124efc31c8a0513ff11048f049f990ea23743ef922911c6499c472886d048e2834341881d0dd6146419e8a0f0d42) (ReplayFast.packedGroup 6 0x57f41af95692c66538c20c813f0cfe0ab469d8f0a812757343a682dd047a58c476191fb2c66573caeb82a7054a19fc04991f7092a4ce427784712a9618bc30a5633abd657f421f51fb805247eab18c23d0e9a0e3c1c682f5054e57acafe867f2c3f106421f52c1ab9a1d34b0f82f52b9e49d40b19631152227dc52d8a8725821a1c241851d0122024c2dd87eb0cfe22341fe869b0d7621b436584fb14d158c67d983ad15962c3457683512c5f1474241840f0b7647fc41b561f86be55a47d852c19522246c52d8a8714721bec241851d06a216ec44588532c3e4b04ad893390c8a1cac546562d9f6a17a4835562b88fe19fab14c1671ea12dbe5b783bb0f21589e02f88110a092dbe3168b6f078d589603a962380f206b2b10c1671ec5587e53f90a38e2e165c39d4d5d8c8635725b7c76316de0df485151c18622102c40a8836a14755a41af90a31522587c67750a386be55a4851835f2ad247044fb8b0d2c3f059c7b54b6f8ec6587a554cb6f15522c4ab0fc35f2ad2425aa1bc2cf152136ee7578f6b030236ea851d60d1f9534ee29894370e2e165c69d873b0bc2428ab0ec07b0b615456a8a85baac37084caf8487390e622ca157c2b1055e1aec95e561782aa04eab06d137216303940d64b6f859e0af45b750a3919635066a08d3f0fcd3c6e8588f1b0aee428aaafc093010a131a84ec05d02ed34f68578eaf0a6e427269dc531286e1c5c2cb873b1a7a34eca23462d8c5a557aab4c35706a22e0a939c51d0b7511c6aa5861508e25842785cce3177a2c1460883a7059e3c2a8e0c2cf20b92aa61638aa88c5b1e3c347870507921d34298862d108215742f0961725de08f4aeb961d0dda1bcc17e838d286605dc01480930cfe1aec35a961300f204dc2c795688c5b1e3cb0b823d077a0eec3b1868f0e0a0f243a685312c3257acafe862d0dda0e44939961b0d761ad48e082af0106022c95e817701ba00b4b06561b8cfe0ac415c8093083246846945273ab0e4f1431886168c5b1c1434783bb077a0f243c79617047a5864afe95eb0a6250cc3b1862d0de60bf493986bb0d6a0cccb0d95a7a35a35542c951c18e0a1a3cafe917d2b4e4702b0dd61b2c3918b63478705047a5864af580412bfa1d341c886f51d8601748fb841b264a14bc0bb867f010a022c35d86b50c5a522415783330bd644dc8b2561d87aa308ab0dd6170d6a1aecab4c3d51822307cab48bfaac330becade8390a4e7010411e874d0cfe106421f926b00a249cab0bc3d907aa2ccab0ac6530c2d584e21f9611a6e6194c30a462da78a18b48e055fdabd601ec23b95fcac1b522421f55fd83ae185aaafd55f0f2248acafe555f87921e44aaf96052bfb0f54b0855f78e2a1a74322862525fa1ce2aafc7910792557c37d960d2bee1fa4afe869d0c8a470c45b88532b6258461ec8b30ac1f1a1c129560d87b22db2afdd1c32bdb47d4ad8555f8f221bec29895fb2bee1ae41e487e924624e9437187112abe57b4afec3d5183957ee1ea8c20abdb1a7432295ed2c1157de1ea8ac8aabf0dfc11e95f52b7a557c15882b92bfa036c07d95faaabf07bc03d82112bee186c016955eac171d1428e88c0ac1356c439c960786ae2e02b02c2370d261fa435c93a50dc658041589185229e580e30b91530c39580634982630c2e1874affc47722f957f615882b9226e036c09295fb85ca086419755f986ca0cbaafbc077041e049419755f583a6461415895f3857257c606d82e4abdf1becab455eda3ea470aaf5c61d26e6075a313d2610c4d57a683d8ea10a6e41ba46fc3dd0bb2237aaf3c3d723c157961ee85d30eed578e1ee85d30ef119b6241866d10e2499444688eca6134a7428f85cb261223baaf0c79b0b71577e04280ac8abb170c2ae55dd86820a4caedc8091045530637194c0abb3190c36355d7847a1faaaead2d3018e02341c755d38262173479e55d18e3e45048b891db0cc649629c2c6a3270956c638c95b0ab9f00fc036803d00d60d9419441cb83960702289c5150a255716ae28752ab9b56f4a4955cb91aa1f1aae4c69f074e0b3ca9155c787520e9c4f555c5a4ba4962ae1c39b0ea623748b883d10e3e49643319306ab83174c0b987790eee198c33086d70ad156fe238844cab7b009c0158176a5334a6436355b9804e08d4a8c52558d2e08dc92a557f87da55eca1587c69007200c4745307a60e476aa58c5d319894edea58925d276d4d5e175839d26ad55ee1a787190e7151a62369468a66b1a0c99a455b82b2156a001c45b000554e622b9538909f012c42748858e26221297fc72125fd16662e88598a58f014c96355258d0655fa9c2c6832af519a61cb9524882b116c20a413580d604d207cc0f927090db6334836ca9070874a41545b8cba516a46dc6a311b556de17695b8ab331ac4adb51e18d3e478208ec149023949e60279278aa430524a90425781a2095a316c2110c5954de2359536a933051ca4c41b78c0606da44fc475113d09960708264ab1311c4acc555588e25622a95c47b22f9008e08f8022a8c70844aaa54418e524e92463c6a7118d508e1de9422a87f032ca315389819e5102954c0d5287d27f634192a89177176c9c4471b8e3622ea457c71b115d111e19e89fc81af035c2234083810654aaaddc15728dd002602280088fd31c9c3f448638e1a218a2e2c6950b89))) (q (ReplayFast.packedGroup 6 0x1c156853112320df45d68bc72b2a4f94a3793869d433a840c38e6b1d2606746f04ea19b3e35840ce8d7e978f0df42988bc7069240c4750814f2b7651bcb1695789d433a142f48ea0a06304349c34db586a228da5e3cdb5285e41448cb9579020258ba0acc15928dd2eb60038919070a0df43c0877f055a08dc3c7874d0a620d7c16594f520624f948588fc5081e3a1c41c9637022a061c4b18d931f9609ac13294952085246600387810efe0ab43c785312c620d7c165903127ca04ac8588e872c622eb49f290b105960d7c48c8fc503063d1248cc2372c622eb41c782e705960d7c2988919122e28dc37d8719150a1d1428e91d124d656d42e38d3f0dc12eb69f290b10a6204ac165835f072654bc1318409107258dc5d681151d0d2eb616584091072214c41d880917962c7c5c086fb0e321a8cb04873b0c8619142ca85970c2e2f1c5dd86e729f218ec5d681d9276958de4298821144628dc37d8719252655ec0ec93792c6d58c611b82f507720e3a818c78f06be0b2c6dacfb10bd24172003c2ad265a1e3c2988db529ea58c41af82cb1d521fa400390312c6e045458f8b8103be2f1ab1bca0d146e077c5455635a12e17a47e3532d87724cb26dac2370a620e441c682e705ea0bf41c9963106be0b2c094840904ce36d469c8ea91ed220dc0c08a370df61c64b058a84ac630d7c1659056ac5f46eca1790512af158b60389050ac0f14742e884850b79471e35091c6aaf33efc775819d1c0d55d60ef95f68ab7191436342cb86a2581a156c78f055a0b2c9158aa685970b2c156878f2af21dfc3c083f3070e156c4fa8a8f141a28dc1a895751076103aabac6a3101221b444b9575238558ae28684f28ab71d3416e85312c5617a42e38fb3292a0eb46c88ac9030e0d44742855b1f6158ae83283ad15920d447de905d2beb465c039935caaf30ab491582dd2c590b2e156878f05962a9cab1c3f32a2b08f41c642cb855a54541f982dd0f1e558c2f4957913ea2a3c5068a85146e1d141a88f431f7e103c2d982cb107555e616e8f431f66059c1d68b0aaac70ab4a8a83f305ba1e043bf878f2bea0e3c11086732ac658ac4fa8a8f141a1a8cabc91c30c861914545870d260218eaabcc8b3100a55e47b1819720fd58ae16e962116160eb4832556386be558c51189f5074e0d5c82a5563a0ba5884ab155f585ba0bd41af905d2ac658841ab8a22aac70d5c5e15515871a0e2c33b93e38dda1dba15ac9f5059e2a3a156c5310f1e0f1c156837d07020c9c3f482f52a2a2a9c35c93a5056a0ac4371808b27c50c9e3f482f505ba44dc35c93a528de1b8c1935515855a0df4b1653e3a30a56f40bb81ef01f6083c1974327aa1257d419742ad8f1e0c9c2f483c705ea246c55382dd0e9a3ed41bd878127c62a3c1568ceca7c714c42e3839327c627d45068a85146e1d14ab153e39e8610347df8167032e20ec5858b6710124f8a193c78f078e0bd448d8aa705ba0c9c547962119d90c9e3c783c705ea246c55382dd064d53a67508f63030236ba193c78f078e0bd448d83930e9a14c4a8a8f6320d60dec3bf878120fe3ef42f7840d20f620ec40494e9064e14dc0c0906f1b5e569625684bd0cfd55d60ec81df0c8618ec545556386a2102441d86912c560b2aa8ac3c705ea246c1c9874d1ec641ac3bf907f1f7a103441d880929d250346d78181064f3a841939490a9d327d4506819727c7088cabc491b87e64f8a049c62d0126246c3c854e38bfe1c8c0ef95a4a9b71474846543182ce39da923d3e52161246e11b83bd0d2e543c48d94db0b86491c17a81d52085491e5488531179a0d5c1d4811528620bf40949246a9b708dc1de86970972192c3749431871e2f341ab8531152253d41d48115248f0d7c753491b8d2e0ef411b891b05ea1c241c7855d03aa3f5a846c4830b751ee63dc943e92370ef4846956906be14c434b82370e9a246c0b194f523ee17842e1875b0bd23f5ca6d9431057609949238a5b2c5e2a1aa18cec323f63f5ca878279010a528ca35817700ea040402e843f28621cb430a86312329536eab492c186be3f128fbc3bd1081246e1de956906be14c4a1982370d2e543c3a69493071e0e3437482e705fa157432581290bd23f148fb82bb05b20a9c8d2891b248e350e04380a89237246c5438a39242a1d1428e871914d256d42e88d430dc1491e92394e2a3ef09e4aa08f451f9a065c704508d846e0ef434b83690a6247dc2f085c30eb64b040b18fd729ea536c15d93e52496084c171807523f610fc30a864329d255a4a71908ca9d32a1c2238a5b0a3a1a8c34284832a2a1b1a846cea7211a14dc84454318b1a0734a18872b08e1538e1d48bc52c5e2e8aa6dc23704f202140bb810729d14b0611b83fd0719491e0c181851ae947de1de82370d2e192c37494e89faf5464042827a9e17106433f4d3b81c202ba68dc695248d2dbe1678fb293b755d41c749d78d461b1a049c62d16de024c3c842cdaac63eca165c6870d46088c68d8870855b059c7a14093908217942f485e10e0a1574347853101264b0455482ad02c634ec16782cd0596276c4eb8cef15220eb47eb8fdb1faa11942d085d1250934ee5898acb161a2bb437d851d09061a142dd888d1116216442995b10c861b0ca6d8614855b08f4ae6874d0a620e3c1c682e70dda0bd417e94332bd6) (q (ReplayFast.packedGroup 6 0xd4420488390c2e214cb2c47f7a26e54221b6c7190df615741b682ed0796588457689f72cba2c321b6c55d06a22b7461a82cf0d1e292c1d6809b06da415469d8db286db50bca8e80af05ca36aa089c2ad0f2214c4b2b8f712ad20d7c0898b83072a0db43b18a39022a30640b583f79ed653d4757436d97060d7c2988a39022a3a9ca7a8f6702d63062089cf71055a55a4b2b879107960fdc1c9876325861becab4835f07961c641228113178a0bb43a3851d02d64d1c69f8856822728941b6882b24b2044c28e8a8687ef1c64b2b83cb05da3dc41af82ad2ad21e4434b82450df6001c1fb82331082170c2f287f7073234dc84590870576102441b8db52c162f12843cd370e320bb437d827520aa070c36195b1119a2054b05881917891fde38c83cb05da1d1c37d8a25150e296c1ca8db50a3a120c3428d372116102408986c10fed0fde1e5835f2ad20fdc843944f872a513a7b8d657055a1e4400383bf0e1215747b8551983aa59240149518acbb14740b5965c9ee30fe40bc965f147230641cc8173079e3dc2b2fc6fb05da0f2c38c965f073205947b8565f94b62a1c28e81732cbb55cca6d56598c8656c2b2bc007055a2f841a8879107f20f54b2b84b9172a0ba48e08a4aacaf17a4525817918ba059c7a453798d462024436889726f2470ab2ac69d0c8a57eab28c80910da0a4c363937983b24de2affc8630f4e57fc166564f8bfe1c54b05564b8c861e9a0e5c2f70395590635887270c7547e62cb853c8dc31adca9342ad800e0ab4b20436d87960e546da840905a6535c17586fb2c95044e1e583951b6a1024169964f0e32535c17587470df6199c1b686e123f2207c466881b0225593ea6b839505d61bec1e58db5268e102441582d32c97205c41088531032044e1888113038d59063c7964106ae56b41e782eb23824e0c51b55ad8f1e2924b2083a9078656b2b20c78f07862e4c51183992b5b1e3c1af82cb123155ce3a3888b1122230c932866706ed4e0e1ca8357079e4b0e2058db58e320e5417583570e8e20e441b8d1d1052199c92c4d1d8df64e0a0e3c7192b62071c9494c3fa16a065c71b42b5a096064c1a1881f2c1634fc2f48d1c855b001c1568c3f226e0aec3c795092c1a36d4b2683cf056a0594961840d1592590441b4db5878a2b6c5ef8a49075a56b22ccc4450b32231a61fc0070f1e0ab46da8179187e0f3c37d82330d721d2cb2786992cb6592c43187a703aa4ea432184ad2b624bcc46683932ae5592e3c78c172caa3ddc3c78c170d720a94a938bf90ba23e3ab1dc399150936d66da93e50f1e30fc858963b07ea596c7a44db5a7ca1e3c61f8163216258ec15d83f52a123f1c6da835107325944598562b8e4e54a20e5c23503953d7e338867d04f530fe7af8179187d3d7e3c793e521623d7aa93c48b2c553d7eb1d83f517be54241a88fc6859b08cca93962c855b592c3c78007055a0f1416682b502ca4b0c7af8c20856b28dc15a94d913e93d7eb2692c31ebe0b3c56442cd8f1e0f1456d8c6514920eb416782cc855b0ab411986b90e96549cb2756558d721e3c3a585e91ea63d242e8959117f1549e34c823310c60754a934c3f8f1e292411986b90e962f7c1ea83512c9e1a6462d8167187e58a6b1495f51ed530fe3c78c5b0d721d2c2f48f531e921744ac88c3eac9f14c4b16c69310c63c2cb24559189165644b155621859e5362a16c2cf08194b0eb2683cf06a22836a43934692a708ec0f481c0929f00fc01d8272855b1e3c003964b055a2a9c1e2894f16862834b2681651ebd253e3c783c5154e58ec4a7964d04523d7c0b28a8f0d4650b24a7c78f078a2a9cb1d8adb18ca29241d682230d4650b47af42ad800e592c3c782ad141a253cb2b8b66929f001c3c78b6d05a20b4c5068b4302ca253c4a98b672586125cb1685e10bd217947a78f532c423d32b16d6290bde17c47c78f891f0658862e8859f0b42589a961d63b0a62171c1fa8f76855b1e3cb1d82ad18ca2a3c114839902ca58b2156c78f2c76596416382290f1e14c4b2d965d0d320ab454283992c9e4dc2156cf610f021e3c3a582ad2caa5884533850d09164b0cb15565d8b8e3d8ab2dc16502e62a12b2cc2c70f1e292462d9657ac42059cb2ac5e91e8556ce28e8173090656cc8a3565383b218eaa16d067081a065ca16883a89331264365564789ea591c30b5651a6e208a4b27c83710520dcab26c399072e27d2b16c37322e220d49b8840b06a258b2b25c00702f158fe014963e8837106cb23564990c61e9cb23c477087d591628696438916131ab20c829268558fe016817eac7b01740bf563b879e0f645a153a38e1a4e8ab1cc6dd10e11f563ea8836a7771c649dd5637a872465ab04c0b50ba238e29b8c3d9081949ae04d868d04a518b605a85d1034d12567df8f4303263baa156d3712c0e47fc40340938d1a21c2003c62d01261e3c156800724d60fccb048494ac6b382c777819d1fb558be0c38fd8ac1308dc1dc8bcb857652ea24ad62d17960b2c17491c12c11106620c8494a3831c0c08a83a9238158b661082c7166149ae3c7926b05592f2e5e582c7163d582654782c714194ed62e39096800f1e3c156800707e649ae99682cb06be58d2821ce111df2067480550319f9a3bb40ce8e08978f07649494bad9e8a3f340c98eec92333f142f4908e800f) (ReplayFast.packedGroup 6 0x24ae34c86ff0d061d44474879d11c6214c17884ab058e24761ec840e89572d3c8d242f18c8a1c5439c42ef87ee001c37f86830ea223a43ce88dd2452238c429851d0e9e0d4438c95b121461cec321864d0c9e19142d0891d0956350417785e5078a0bc459f9681254224ac49783af21221fdc833492f95a62b5c9df8ace92571d3c1e282cf0d8627941d890ca85e30b1c1e994d508120ec44f242ef8d061d44474879d11ba48a43a0966d167e5a042da90b51aae121c24487f70fce41fc17782f1059e0b4c497892b22992cfe54c8b3f1e1759dca6a4d4182c61bfc341875106a248c4b368167088d2c8e348861889572c8c34c86ff0d061d4447188532b621914321835121461c64474879d104214743a5874f1a622f8c35c82330f4e4ea41e18d41095612bc30a82790dc60aec3b783c90542102431d83b114892f8e59d8b3f0e521ac431d87e90f4e2f8a698c2c707a6102494d83b10f4e284a5f1c1d907924a4c58b4b238dfe14740b196310d061d441a8835f1a8217942f4966d02c648c437f86830ea2238c42995b106a223a43ce844707623f243618410923b1a0c3a888e90f3a237491487410b7616dc23f8665090e122424287e705de0bc478589fb123a5a0456f491d969e1d2c48e823d23ad247648e844712430ec4208491d859e0b4c48e8921229927ee5a7874b13f64ea456fcb3716764efc59f49fb969e478a1fbc00707ee2f8c56f89fb17a2058c91882dd0a621d3c2e386ff0d061d44474879d11c62124472886d0a3a2aec5148b23075e0b3cb3d841093f70fdc56f8be32d0e058c91882dd090614c43a785c70dfe1a0c3a888e90f3a238c42488e510da237428e874113f634c4b3d8a97059e026cb32567b8dfe4e1416387352cca060429e4d318d061d044fd83b108220b3c1638a9693f7278c4fd82cf04461a8c69888a695bf2f8c37f86830ea2237491488e310a60d44ad890a30c861914b3d904b25422b7ab3dc6ff0d061d44474879d2cda59ccb40967eace7058c9189672acdb23a43ce8f0b858e0f4c2074be38a621bfc341875111ba48a4472851d29b616ec335847f0cc2121456f968910da1ffc3418abb17c60ebc16782512a4a470c35b81c309f2190c276954b0e1a186a1fbc5310e9e171c28e86ff07ee3c2c6a0967b02c61bfc341875111ca21b4918966d2ce7059c19e566da70a19140b38a1114660d5cb3b929a9a831a0c3a888e90f3a237447187410e9e0d4438c835f1a7e35049dd82e72cda0f0c50983b1211d59b60b1823707220e3c1e4965f8726102a785c1630dfe1a0c3a888e310a659b4b18967d0a622dce3a58b212c92218c34986b904663c2a1fbc5310e9e171c37f86830ea2237491488e30a3a1d04a6d85bb08fe1994242965f2ce614c41af8a2916e60d5c08a83f6ace759cc9dd8b84acbf1bfc341875111ba48a4a6d88e310a659f45e883b92456597ab3ed64b2b6159ee37f86830ea223a43ce88e310a659f4b3d569186ae5a3e1ec929aad1b19149c2568b87925352b44c8e90f3a238c4298b7315762f8c1ab90a329aa2f9c1e49546ad0f1bfc341875111d21e74472886d15720ebc16796850fd22f6c34e864523855a161e4840cad031ae4b4094d52d070f243f4876f0e52313ab40cad715a64efc2e88aceacff1bfc341875111d21e74b3f8acd166a0f4ca6a567f8dfe1a0c3a888e90f3a2394436967f29aa0f241e987e9167d59fe54c8ad715a60b1c35193bf0d9613ec56754d5875e535256fc8e90f3a238c42986ff06a256c485186430c8a2b7c1d782cf15cf0f542044adf95be2b8c9df8ae6acfb1ae45b883ab06ae428c5eb87290ede0f24205567b8dfe1a0c3a888e90f3a23944368b2116e24e1416383ab06ae1914204967997b659de1e487e8aceb2c5c5c58b8f058e1a8c9df86cb09f62e1ab39d3bb172e59c635b91d0acbf1bfc341875111c6214cb2f81632c6259b43d386432b622c82b36c6ff0d061d44472886d2cd9597e37f86830ea2237491488e510da14c4a6d965f166a59b6b259384acbf1d2c11b932d0f0258b2a76c1732c0d533e03894ec8feb46cc09440178fea005a156c17329b620c49f5411389f65602003c2ad000e044c6338a91299e597c5e654cf87321bec1ab82eb022a0c44409922922e233bc28e816b299d597e08982ad2cbe2a44b3685c3000e319c25c8b1318460e64b33566f8e2a188ab36c007055a044cb35cc6719362a44677839902d645144489265184659a61e59346accf0d441e59487252d59968458daeacc717fc3538870acc305ac8a2883106e5597e1568790acbb48a4a6d5659805e10ccaf54dab8df636aab2bc5bb0cd60dca851c6fb2145593e37d964e86db1a841b64819872a2062961c7f103c145160b594daa11750347de4fdd880a3f72843c6bb09d936ae38b914486db13ec3624113855a001c089836d17c22b2c51c8c19079e36aa400c25303161f6c4004dab82d60b3c1cb883f26850db608980071b560f0408982ad0f22001c382836c9b571c6408982ad0f221bec003870906da0e4c6d583cb2c4227dc1768747161a14740b58f71a68e55cc6dac82b0b7619944614dab855a1e4400381130e120db43b187610df636d41ea8add059e0d4482e83931b56084c17280e51f9536d608982ad000e2b7416787910e120db43b187610fee54749ae8fbc9b57))))) (q (q (q (ReplayFast.packedGroup 6 0xbbe1ea80070dfe1d44472885905de0aec47188210a6206d417985dd090256042508537012e0fdc1dc835f067a48c41f994f51d510fde11b94f685e70bcc2f485e520010bce89085f120150bbe01c8033094906d644a8893036a491214ac0070dfe0f4c16386830ea20796ada88e8836b56740248344808757b49c2400f800e0fdc24b82ef001e010c0da835b06b21bfc28e86830ea2238c424880d11d21e7446e922910a6239443692610ffe25b455c83af059e07942dd87ef17b65a143f441e5859e0ebc3358661090a583ca9291c301a61934b1341b58086003c17780070dfe1a0c3a880f391d21e74471885305e22f6c3f4968b1571010e00782ef07ee125c003804301e659cc0da41b788063f8a0dac6ff0d061d4446e922911c62124472886d0ffe14742dd85b70cd619842438485125e05a41d782cf2c1e54948e180d30c9a1cd428284890a7505a654b8ac501ef1c9c9d240f386b60d641ab86ff0a3a1a0c3a888e31092203424b88dd2452239443688090e824e1416386a30c86193432287350e5e1b2c29d853d084a03cc2dd80f1052a4e3c5be40f38d4614743358665090e12140794043800e1bfc341875111d21e7446e922911c6214c28e90a305e2010c07b816324622cb47858a9681ef16ec2428b4f01ee53541e487e90ede1ca460540f79582510454b40f587b241aa021c847000d00560788116801f0bbc1fb8007095603d4021886506ae0d2437f851d0d061d4446e88e524c221b447188530fde23a43ce88490e961d045ed896d0d621fa41e4800f002a1b1c32e840d07260ec450980f70e621f9c17392ec81ef1bfc29d842510c5005637f851d0d061d4446e88e524c221b447188530fde2f6c39386b112da0d6c1ac83571092203424b922924ce1d04321864d0e6a1cbc31c853b0a7a1104078801501ee4a842bc82f281ef1a0c0b486cb0d4203da0b4c4fd01ef1734179401580be1e8c41987a90855003e1ad835906ae1bfc28e86830ea22374472926110da238c42987ef048a125c914884905a6003c6d58015254216d423f866127521b1459d9329166d005637f86830ea2238c429851d10922034472886d002a167c39b853b0a7a1b6422f842701e21b14331816702e2045c3de87c30fe21e4c3f681e5039206da00ac5b30dfe1a0c3a888e30a3a212440688dd0e821e5c02f92450f42204441987c310ce1cc400a86a101ee1804301842b0a7e03c408b81690f2903de3f388a701ee06d43d540158dfe1a0c3a888e31092239443688dd0a3a1d0428286c502ce05bc32e81170fce14fc3d580150855219e37f86830ea2238c424851d0a7a03c40b38116801f1bfc28e880d0d061d0432687350d7e1e5c02f853b106610ac300800f002a121c11888a690cb0d6c1ac83570dfe1474341875111ba2394930886d11c6214c3f78849101a20243a09385058e1a8c321864d0e6a1cbc365853d01e2211414ac7270c861ac431d81d90d461fa414a83c9008a033ca3987a30f53180400a87a90fcd21163d38b8e81eb001c37f851d0d061d4446e88e510da238c42980431092203424b922901ea211439f859f0b42219495085b50cc247ac36282d105a61414434896d250d21962e8874b02ce28f4a508446908b1bfc341875111c6214c851851d11ba2394930886d0fde48a442292a105e5211637f86830ea2238c42990a30a3a2374472926110da1fbc2e882f2901b00d401c853e85e724742458bd281eb001c37f86830ea2238c42990a30a3a2374472926110da010c3f788e90f3a48a49c282c70c8603d4950892105e51226434884308550bce51e8a45277e290214ac6b10e4e1fa431d83c9279903d60cc840e8087125c37f86830ea2237491488e310922394436851d0b7616dc335847f0cc219942438485125e24ac1ac835b01e62d3c07a87110e2e1cbc398876f23d61b1429d82d309f2117c282804310d103d628e84970dfe1a0c3a888dd245216ec33586610cca121c24280f306b616dc497848908fe1f7c471885311ca21b43a087e7052a36ac8f586c50e6e0b4c201859f0a0a21a443287cd0f6e02dc0d180f502650a562e6891c81e70d5c37f86830ea2238c42488e510da202446e8741270a0b1c32687350e5e1b2c29d853d0fce10ac079880d108a0bcc43381b30a0a033c14a492b8dfe125c49786830ea2238c429884911ca21b48518847169e24748f586c50e721cfc16882d309f21c442cf85a10a0a1dbc43480430a7e00d4943898b13264c9c4c840438d32109401c84c5250e028c021898b1326411c4c8491d8c8627ea423c6ff0d061d4416388e90f3a2472255c3f70d320bbc00386ff0d061d4446e922911c6214c472886d24c2147411b84ab02c658c43f7884706ae1d2c5be91a312562dd2423c163046e1a6437f86830ea22374914851d0e9648c44238b2d23462c94495c5d12371211e0b182370dfe1a0c3a888e90f3a0b1c2078411079248ca3f7c7410bfe1a7432287150c4a0bc49c287e703660d5c1ac80f703c21fcc17944ab87ee1a641228497000e1bfc341875111ba48a4471884911ca21b428e85bb0b6e11fc3308487090a24ac1ab8359125e12ac9c282c70c9a1cd4365853b09f2109421584c1098a211c2f085e90fde07247dd82651f4124be341875111c6214c472886d24c2191438a862323d61b1439b82d30b11) (ReplayFast.packedGroup 6 0x174495044ab879202cc1a882b5058a129615a93b2858b23a4160c79d08150ad61d783b113e50a5e58e82bd15650a0e58482bd16c9010e007800700864cb437f8283056a4cb411b86ff0e820d441af94130eaa238c47482970f3a10243f493a507a61292141d32d0dfe0a0c15ad4130eaa238c46e881710a648a415a932d046e428c5bf8c15146a303408a954706222fdc17393212c0d0a0e14182bb265a1bfc3a083510e320d7c16086b10d72504c3aa88e310a656c439d82070b3e168416284a5963a2da42ff8488858b0d441e982c51a72425c2f290950a1621a4244896112ba4a1a244c71909550b06996835f06a208dc3a084a511c61dbc14bc85321461c6429886ed0e520e441c48bb927ea53d41c982e91a063472141d32d048a1bfc3a0874f0a62125c344875111c6237442985c7052e0ad48518283165e4d4215ac35716fd0a0e85193510d360d7c60a90971a7e120c14188a6852f14c42e383510e3256c41af93b50e76081c1e985950b3e16847e585f12a0242a469e8eaf01aa552c01a90a500960b52021c00f01660d441f983c9000e1bfc0218a0b0762282429e404381660d441e48007052e23a43ce840f000e1e0405983510e321bfc14b88e310a61cec2d0859f2b62190c85188e90f3a237491488e510c20f2411b874b0e820b1416082b50912102c1d583b10085122629889a3191e269c643851d00be204428584dd18e24efc64a85ff2776122215ac00701660d4414b88e90f3a0f2415a840a89570ba468e42b581661c6437f8351052e237491483c9046e0e4c1d583b1056a58c40b194db15050ad6059835f1782536c0b193d705690a5e3c083c9046e1d2c37f8531094a0aec3a887550cb6195434483ab0762122414b880723fe010e5418a210a3a010a14bc2970162549c05a8a64894b08dc37f87510eaa1a041c983ab076209d40ea8a20891358b45d044878e1a4ce214ac16703110796163840e81e7058c9184043ac62058c2dd847f23c5003e003800f00860d445ec835106ae0d2434186ff01e60794472829483cb0d241ab835101e60792177c69d0c8a1c5431241e590da0794177857907e62caa177c57907921dfc3c08ac326f2304a0f2c69d0c8a470c5614169858e4dc2079cb7b05ea0ee49764043801e001c079804302d21bfc56a931d036a238c1e4885305e21fa462b416980862f6438c86ff03ca428c17895b10c8605a4471882118ae59dc62b86b10a7d05a6341816883cb1a0c466879902d31d5c1d88a428087010c34186ff03ca05a214ac757263a18020f2c043052a0f243f486ff03ca238c42982f118250a5602186ff03ca2394471886d10a6428c178829505de1c9c9d28b2a83cb1a0c3ab83b11461071e1ea81b5a63a488ca6a40438d061bfc0da804307920f4c3f481e5038e238c42990a305df2d8ca208cd480871a0c37f8043038e23a43ce94d50a7a27ba0e3c757263a071a0f2c6830d3a191417895fb119a1e643ab81c787260ec4255404384fe55d4021929b0c860794474879d29aa071a0f2d31d038f2c1c55886b10e4e18ec348870d260106d637f81b507920f4c17787e916c6581491541b5848a1c6437f81b503ca238c47488171042214c3ce90a32b621cec32185a10912102416981c7090e48ac9d283b90e522ed20f2c68303c90bbe34182f1119a1e640f2c4890ead06d6341827f058e55d4021864303ca08dc34c875707260ec454086b10e4e18ec8f18011234e3d7ca62827481e7003c00381b5094a1a0c37f82ef01e6529a177c6ff05de0bc4b3c86ff0b661a0c3a888e90f3a14c45b98b710756102a2d9cbd125361a8c163827f0dfe0bbc17890a30d061d448f588e50c8621b43d39674894b1a0c37f84a502d3529c47188e910a61e7417885b329aa180420482c702d118061d889e2894b1bfc34194a711c6214c17884a50b670f242bcc7e91825129634194a711ca1bfc471885310da14c42528711274a2cac14ad3850c860a52252c2f10e72190c14a84a50d621c9c31d8639274a0044aa584fd8d261862252cb2d094a48aa14ad29b0f4e2dea0dac00f052a001c34186ff036a529c47188e910a61e7485182f109fa0f241e987e9167e313c35c934e89fb535456a41b58e32001c34186ff05de428c17895b10c861d444718821036a30ac61787290d621fa431d87a7079207649498b84836b001c37f86830ea2238c41087192b62190c17890a309fa2f8c35c9683000e1bfc34187510e3256c485182f10e7623a43ce85a10c9e19340da840a838f0ba40e3830e836b001c37f86830ea2238c410864309fa2f8c35c88e90f3a2124472886107562114393863b0c7207642208341068a1b7c406840f05a61afc36181b505e617740ce848109b514fe6268c570e5218ec3d381d925262e3227ec8e90f3a34c2177c6830dfe4ccc4664295801e0a5400386830dfe0bbc3a888e310a60bc4341875111d21e7427e83b10a7a0f243f48b07059e104229ec3b1081513f6341875111d21e741ea94d52cbe12ae91589de85df003c14a8719000e1a0c37f875111c623a4429879d21460bc4ad8873b0c9a193c2d0848905de102c1e487e9191912961f9960485df001c24486ff0d061d44474879d05de2b9a244c393076248ac19e44878f4e2c6a177c0070dfe1a0c3a888e90f3a0b4c36182ef08570ec4213c3d50815)) (q (ReplayFast.packedGroup 6 0x4d3c6da8376a79b040c09f53758eb20dba1d1c3a30eb24dd29dad34f29d94ebe0139598a5d74bac32b865d19aa1d429d4c6b10e4e594a5fbc5d302ce2fdc3b947ab8df61eaa9cec6830ea118fe30a954b0c7d4e360b585b6a6e3191438c91cd10a60bbc19b8738a61f1204362930f09b14da647188dd118648a49c65351a94a04fa313c62710f105b61d2816c93f324ac4fc52f18d3e4cd2480d18505610dde4808376a483351449548bf826217340b3924125e216da049c481012519962e9866490af077c177466587c20bb43a3851d02e64d3c2de866b0cca215c45f52eb8e82230446188ef11c64baa9a7c3e105da05ccab953398c8a188a8b7c713246d22ae455916f25394cce34f929ca65f56340be4dab8e8a1dcc4788dab11dd18062cb85cd1f15146e1d082250d0e1802003c51b000d4ca6042954ea64f05941f4948d23b5229e3578481114d0b4e24282d2a6431d4c32c9272a60319dc13c52eba8961d42211c43308454b568a09171299104468ff8799022249ca961d25f25414a4e1d28754a4ef0e8c9f648b1873e22c292ec1d72bfa5852919c1cd04ed47e6aa5858ca3af434486e87352125469e39486f4a2ef0fe47f4514d8cd21fe244dd25d113523261ab87131191446e18b86f4a18f0d445064793a4461e4a84ac44b0e561acc22a509187b634e2823d5e50ba64baa819d3e30721122624488e2915317fc35481df11513eee0b194da855b0f3c1564fa1a1361d8c84b4f7190a60bc2785c5cf25413aa68ae96689b57230c8ff938c9aaf5164ae14b3f8a362cfa4c5c3990df614744c54a0d87320f2c0b28a0c80871bec0214b3f967e277e3a3882913bd35062e5932e9a7f172c99b88aa9a731ab48ed4d3191ba45043e34d1d8d3e1a0c9834d0386ae509a66ad4b711b932561d8875491930e9c4644c2f87a21c4c3a1835705d60e546178d1d105623c4a644c8da41e593c4774c2f8cce516a5fbd16f274d22c6ad788b097c71ab41ed83b12822476a5bfd0d1218614dc75b4b7d8d160ebc9834b738ba64cba050c07f01960282295c58f0b1a14ac2274b69841a0b6a5a7c79d26e12cfe46690a2965f165c8044b2d80ea51f258ec3572535262e0b5898a960f05947ab4a09a1b6390c0ce8f288c07180c1c849fb870219fa4efc5dd1181010e28e804293af0f3c1b94793875e1e4a4d3c3972ccd268e2428173079e17442b4499382e6536a422c79d108926460b28f4685831fbc16088d690670eec419498b8e8e1c641e582ed1ee125b6ac6963c92c3061c6c4495d877a4cea4a0c7ef1256232a497c3f325dd24ae38c94e092431d1c1768719288e1fba31cc6b10c71247616389d69233431c3b1911a912b1c14449c68f0c39219e1128397079e56ca427c2c7109d21961ab94d6909f1a8c3654847808200fc30e484587aa103a419c3f32bad2046394858a901b036480247f38df62124429873f0e76190c36b92770c291fbe38c939c8f57146c8fc47a986a228e229dc5ff275d001e2cb8dab000e14ea021c39b0796010a3d1c81b11d11e4e1e992d48e630eac1d88a248e5f088c15e926a8d7f021c056469b82ca062a327c39b0e820f2c176872522ed19368b885dc82db0bb437f816c8c0708dc1e34601ac720dd22eec6670dba0dba0b6c51b02d916ce0b98165150d15e61ea8be08ab717a4869435987220e3417a83c6801f06046ce40078c86109430a4001800e1d3c3c88007001e00041e78358899f172495044a5831e398a1acc39b0dfe1d540d380b285a71abc43842cd89a2188a0d4c1652cd105b639290328003003c1e780070dfe003c1cd86830ea623a43ce8001285a0da43a783c50dfe0e6c3418753034e23a43ce88e70fb623748b889e302ca4d5c29e8371155606241a482e7021a555a000c007001e1bfc1cd86830ea6069c46e888711ca45c4474879d0af2239c3ed886d24c2238c3a581a90fd2000435c8a3102ca4d5c1b8818b0dbe00cc0b682cc80031bfc1cd86830ea6069c46e888711d21e742bc8001165906a637f839b0d061d4c0d388dd110e45c4474879d06d21d2c3c083f514624d5c20682bb03510b3629895ff16f906a629882cd16f5069e1cd84a482db0bbc024855a816f01440298640800719f413b400187361bfc341875311ca2374474879d0af21f7c471885310da49843a0869d0c8a1c5417882ef0c4647ac3628dab0e6e0d641ad804905a613e400084cf09a2134cabb81a7035208b40b6813303c21fcc3e7400188b61104001884f000222542ee81a9016202dc27787bb12824a1a2bcc2c70819156e42986830e8217fc34e86450e2a0bc417788c30e6e47ac362835906b606ce0d992c32b4512ae34e855a894b23a43ce832786a2102a021c7192889003e007800700860c9c56c8bdd0dfe4c74474879d11c6214c1a890a318a21ca4252853d148d12961e483d30ede1ae45a0432798b22f7437f8a4707621d54474879d11c6214c28e87412b62190c19387e918be4e043d39368864f0d441e4853c856b122447187548087003c00380430e9e0c9c1e382b506be15e448c4327895614c4252823d2c320bd448d823d0d721fa419393a505621b8c8c281ef00ee083ca37832e894b129429fc3510165129625288e90f3a237491488e310a60ad4851840b0a7e0f645b2457986ae0d445bf453f87b22d7caa38b510a17) (q (ReplayFast.packedGroup 6 0x70c8ea448985d21bec29883510e32204c40d88d70fde00046a38d450fce14cc75995011fa10ad637d95b1119a20541a882e92c2a1c640008d452c1504be332800107261bec298835f06a204bc5e7896512d2289464a90b911c6237447388e910a648a43ed879d2b621fbc2cf85a1178a171c14a84970a6e427c25d84b11b7a42b40c080d30822581c36182070a0d04be09782e90cca00041c986fb06be0d443a2851d056a2a4cb0a924110250ad63a286fb06a2351415a412f800219941c9835f0df60d446788a87025e32546a284888ccb1994000835f06a2424c39883ab07522a4a398c6650e622f3ab0ac3a927f1582eb058a86ac0b02b4aef8243071d004e22d8012abff1734936533f847a4cfaafec51f0b9246e2a5fd161087a52faaf7c64323a956de7e287631f95513e1a88a0d044256dca2783cb2bde2a1c0b99668abdf0d44a4355b7abde57f4aff96050df256dab02c221218e27dc1d18a92abff57bcafe90c704422a4c37c94a7119a59f2afec5c10972431c1108a912c4227daaf7c0430442431c53a551381de544aaf6c6432ae5529e1cd94a6aba347549e2863aab6f088467b96211629566637c87ef119a529e4148799275a49628aec3e922b91cbe1d6872ea8b71a44b2c544b848258629dac39b2c9904d60318134a6d31bfc95a5255877a49528c9d19300fa0134277488f8e9a223a8a4c69710ed230e57293b11739195e28e93690ea6195c32c88c31116452231cc7270c71199e4458891118649943338374a7071ca48cd51c789f2131a1d1c68b0745466e3c2919b0f11248603c89208e131c248db4db58d621c9c008863a93bf1a3c423492180e2145a1bbc4250c86076a1b5c829034f08a41b7404386ee277c1a883cb04420004021836b12421bec0d38db519d92cfe3d3864325310dde1cd839904420004021836b12420d4437d8719167e36d41bb8a669b6b32c437d932319d255d4af78b672572336259fc39b07320dac547498b8d0a471a021c36b07961bec1108043289633c2021c36b0442010c4c58a9286ef14749da436b85da1c641a883cb06d60884000938328b62cfc1bb92b9294e20a440a929706de08a45518247276236d2a53c35128a136d66da8b1aa8b70e641cb9347276227ba9c1c22106d600046779621270650f24efc51d07960d4437d871905da277ca28c837081548061cc839b152524861b5920107961bec490944b8736069e0d387549243088400086fb0a6233c491a932319b233a4a2885970bfe2482a23c9f727622892a1ecb0d27622f12a13c8d724d31e74213520186d6088400083cb06a21c64176920107262cfc9348a0d150d49a691a8376967f1bec59f520184421996000917a86ef283453b436b87961bec38c851d06ed08861b586fb0e3219941a883e304421f1ca2551f98e56511a1b5c3e3044249a43e394b106d6516c2e0884086d7471411083e30f8e56646764221a8b60f8c38c82ed11e223bc410885310520dac1108351252e0d0c09692010a621bec61790a32b621fbc3218595218e27844f687090d1e18542ae91f8a40323bc414929704420dac1f192010b8227ac3878af8a4030daca2d884084430dac477882928b60f8c34b943d284e1bdc37d86fd0c9619241a894a70aba179443182210f4e546423b83990cee29b4ab2920114b9529e50c870f175d509e47888532b62190c3d382ed0e320f8c478882106a20d0c09694a710a61fbc2ca95b10c86428c617943d06d61a5c47791ff28b61c1430a855d2a961634a138a1aa94f23c442995b10c861e9c1f18351287a23dc3ce840b288b0e641ca8a18a87b0dac34b945b0b8221da9a3c399072a28721b5c36b238b0e6ca53436b91de20a41a8929706d622b650689f486d70dac1a895b711e2214ca2d87a70442190c1cc95b10df629ca1b5c8ef10524a5c1b5964d288a27d2387c399268d0dae8e282ed0e320f8c478882106a20d0c09695b711de214ca2d87a722c6088432183992b621cf452c86d10d9e1654241870f14fa15cc9dc836b151e1a14456470f8d2607543878525287a53042c7543d8a4a5474a1e86ed0b1d47161a895b728b658ec110c8f70f3a23bc41483e3238a088420455c3941a2a3aae0c23503d556dea2d877106be0d44ada8791212556d61cc839514454ee641491ff277156ce38587a4a9a313e4902530b8d3e1b12575c68515d5481e3859289087a190c985855e88771c2c2b385630876481aa5dc7a729a252ea9dcd3b90b7956662e99268aaf719d426455738dfa55eaa7bca61277e29daa76c5a50be54ec634b93b0a2bb22248ae95c0a9c3176466c54d786a20d0aa6ac09b0d1a1282a64c58f298b1cac19954b786661592a53c7190df2355a463c645118d51f6292947ca68f05ac9a3547d8b4a53e2a39c16b2119516e1c983e306a25166ae89484a897283454154478896164aa22c3e3268e56dc0b58b0aa84f2ed48a28b9a9b6b1bec1768db49aaf0bb41f18d56a82708cc159532ba65620baa08c5f70b0e17e25e5c1851b4508861108bca88671a448fe843300614fd605a8e38a5271914457443388661302003c6fb000d49461d2929302ca49429cfc0b5273d4bae28e92ea91b719140ef88daa7db059c7c953e382ca4b2a9ebc1670ba64e9a31fc72b0c7d4d3e1c9917a9b6b0d3c08a839d06210dde176874502e6) (ReplayFast.packedGroup 6 0x45aa301c7fb100d0e2e301838aab2f19bcacb56cb857a0b3c4a6447788ee5592a29c51f28a55b2634486f90c8a23e495a4acfad965b2456756cb95aa174c2e68add15a648d43c78ad915b61a0c00086f915a251f429285a5148a2044322869d0e2a1104311889d239a49843cc88b711a61d4c363840505e15b262e88ad4a227448473184d32225443672e84d7221923ee37c88faad6f449c88b84d31ccd5a2635b848b09ed576e6e88f8703023b32a5ac6b10e4e02da200c46f08f213b21ffc6f90d061a7c38995db296a0ffc2009298a96b576c37c86830d3e1c4c3e395cb11e61014a5a55db8d061be4b448756a8db0b1ca36884eaa7f00fca9f4da79b4e36e410781eaa8370ebc34583db283634e2adcc693039a56e2ad3c0f90b1d537637695a6a7f3143426147a38e024fe43d18c94915f22bc52251af8ae215d479e44e188da46bc28b84e10cfd4d0602994dc8c971a5c325532b8742026c995934085370d1caed829aa6830e849a0539982ce4e62ad5c48302ce5adaacdd0c11d6a14dc867480f8752045414a47bb87324572224c50d0be50a660b395aa80bf017c943880f0f76566c22442918532198c14847e1879e17443f051bd8d5a46f2b63c35f2135515e1dd95d6a83b1a5c1de8237283a192a1dbc68b076e1d4a9bdc3a91d11137e24295fd2472137a8f9c0bf20a24dea3bdc6630ef51c6e90791f30e354dd6175870126e94c5e28e9316a54317442dc464d8e8e1d4c47288dd0c9a4a823acc75906e90c6e18d8566a37b46f4b6386d328ad5b1e8ed86cd23794d5e1e79356ad8b1a0c3a954438f3623d4448926507a2510ab61c6410c761074adf56c18e1a00440f5820f06555afe17d824107215af624196b6865b1c34198832d042a4d72454c223057a22a2b5dc4350acd5ae691491410b7216dc33086d70ef55ade2dc93e1227110de3b084370d8d56ae24295aaa82b04a4a7a9414969f0b1c5a788e8ad6b0f54a3d4f4187d63d02b59c3d522d94e8e1e9929aa5db0ee4b1882f527464bb48b18158a97721b4a5d5337a66e16e2b58c39706dd48069008a4b076231a2b57c70d007e00f419755f98e1a01b401f803d00d657e2191c70d06560c8c198546da8da1032b56c7a713c959861129660a43b174490e56ab80862cf2b54c6b12d2d56661cd9598ad4f529c41b8327879e0c9a8c1c51f02e616f20d5c1ab0b79460636f85bc8fc305cc24291830fc247fc41485bd0dbe4602b32d66511d1492698e9223249106ae44887e503555a96474879d2d4710ac05956a1a65a2b829f1c3a527c52da633e84c08547036c1518b68ad3f47bc3ab569d85da2f92b4dc04317cd5a662158beead2f00043c2569588562f9ab49c3ef16f930e65fa822118715a2e1cd83d1260d5a2634f871311ca238c46e886d10a64504363873908061f1ab43c3d707b62c9ab42c5d30bb232f2b41c35114595a062f585ed20254c4e9149312acff31941108c20acfb088451b567b8ba2189a81ed0651c820a2481e42498cd60922b3cc0e128d5510e3bc87770cc6510a950c22905a5189e97292a08afb189c2be5677874a059498386d92595350638e8d40aceb0f5c9785673a5ce15f2b36c69f0ef116663908598acd300048b44b8f971e4ad2b33c5cd24210b3616686c48f271e4c98e56658f3a10aaa7dc001264549de35994fa88570d44215489b913649dab0ac6770edd53f664a8c63a44610aa630d2230a7923ee38a86830c8a53f2177c68305de23ec3a84c5f8d56173c3b9462d87b218b246ac71311aa45ba62bc8e5188b21b49c24bdb8ee2000256bc0431461092612484a2948b291462f8bdb18c61a7c56b8c450e262fdc62b4bdbac2a2f6c630878f18ae2914b27c17928a95856b0a96652c9d5856b0a8c632ccb174c62b565f8d6e13b2b2cc5d32621594e34f95e2ac9f2b5c0008c44ac9b1a7c2ec871d0ee558f6276963988de1142b03c2c71315497e1ab8c4ea2af1a2436b86cd24be472a627c3dd22b64f7a02dc7b100b52e3e8f4884e95af581c62f8bdb18c217043c78c6307ba1c4c3e388f70f3a291461d8ad70d2e12e443b8b8f0726455a61dc69f059e0eb441e4bdb98ae317cb1c85d30b9a17446318c4f1876551c52283c90d060ec43ab88e90f3a2f6c29e5639ac0e58e42f48a4502f258ee0b38f52ac7329140bc9426ac171c2c21e84c326e6144ab03d60718c6315c522817902ce582c7ca5619816a0b1c73391552105551623d9544ac2b585461d85d118ad585691a8c4f0b9a315ab05c5cd0ba2313c91a8c3aac0f315c52281790ba651560b38f94a84f059c7c7524189064c2285bc3570dfa1ce2845c2cf13153fd62e4926c9f0b121435593089abb13ec2e88f8497b70d445ed4d478f321d5a5e7c70517931e3c8db4bbd889611c24b4d42b2539259643084de90370f7452547f3a0fa3a9429b90708e633fd480485371d2d199637e881710a651546ae95728c2b0ef48a445a182ae1e32283c1931e39122617e8390856b34ec845412f86a21bec3328393025e190ca1395b084ab00a40139632825f0ad40978665289e2e541af835104aa42f43b190b684ab0ef455b839306a2141c3478705179a19145e484890c2a10945128531174618fc12a8bbd0b2e1fca12ac09b0d1a0952244c705000246da15ac12f0cca0e4c37d835f056a190c24494550a0f)))) (q (q (ReplayFast.packedGroup 6 0x6e00d836306061be498e88e90f3a0ebc3a1897f06a20f5c205474380da01ac1b2801b06c60c0c37c931d11ba4504122874f0ee201a434f82cf2bce1e44172866920c625ac7718c6286070d8c37c801b06061d0cb3a89268e8724d4181c6931262006c3b883630e9e1e443bb86f90e261d0c035803d007e0104036861910c6190c1b3895f06ae3acc39c8d45213e407c18187e6926308cc00d83630df200ec01f80410d3e1a0c34982772a1e0aec1c996c511ca21b436386430c311dde1b18777003600fc0208931137a0ffc29ac64309f90d8e4ef8535008224dc1b1886312c50d8e00d8535126e00ec119836313521a6401f827713aa1a7c15d92f30726548c4c345358036277c3bb89bf048a14d44cb8c2f1ce2258a29ac9df0a6a3b8c4b1453593be1ddc4df824500d601b418083a706ce0f1c1ab86fb00361d0c01e80411a6e422475389870a6e14d44a0436393be0d8a4b9c53722050d8e3bb89bf0df6006c389874300d600f401d804100da261c4e18ee312c60d8c4e689731b6e35d467c85350a6e27e24b9c777137e270c77189cd00da01ac1b18963007a01044c48973007a010469e849b215217ac85c49898eee26fc4e18ee3139a01b4035836312c6262424d803d25223ab42f28eb2931300f40208973a5223aaa3bbc70b003626244d791670eee1be44cd92b528a6238c42995b112e5266e3bb86f91336366c98e4777935e266c4ef8989003627444e485cb0a3e1ddc4cb8397288651cc48b47778036277c4e889af1392172c8b38713130e3b8c1eb89630eee50acab94d9ba2ce006c389803d0082238c42987370e7216541a485650de65abc8f749af807a010429285a50ac9266e4ef801b007e0104acf870b0c3a190c349893507fe24da4c4c01b007e0104036806f1312277cacf870b1352194c6cd89a128a645ac4cf947d133525a6389803d00821584b808595133e1cdc4b489a08bab1dc44d785d4a2bf0ba41875129808e457a884c03b0082377c884849b22513b8e17a95f893570f5c4b3c3510811212e37c830b06125a7a00dc84b0036259c4d58989807e45824b3c9df1dc6212c00d89dd0df2459c95a88e310a6259c38c898892cf259c386803d00821cdc39c85950692159437996da9dc7212c00d89dd0df2459c95a88e310a63b8a8b3c03f00823d3e321959e9dc7212c00d957313113b4e1ea91669ce30f14ae74dd78dc615926cdc681108d05fe7478d9b03023d3a0bac6830ead006e0358069035a006c3868175007a0104afc86f302fe15924dcc197031e3bea4c7ce13032637b20bfc6b92bf21bb42f087848037263c631801b00d604dc036836702fd25667cd830b1f8905fe00d801902fe2eb20bac06d00d60d946eb801b13721ae43b78785007a01042b0898f003216943c785ef02ea0a940bf89590786253c9da8c631f8905d6020803d0ac21ae44dc87850bde1e3c2d2806d00d60d946eb898f02e9318e1a8835712ad05d600d801902ea318c4ac4dd7807a010438696af1b071bcc2b34c6380da01ac1b2801b026e40c41e189cd073658d24ddc39b2b69263e4c793a5137300f402089998dc61bac2b3498f87e600f4020898f0dd22664379856493331bb42f09208931f08f400d801902ee0e424acc01b00d604ec01e803b131e25ac4ac8904931b3d249ff8ef09107220c2db495982624b12007ce91001e3d42425c84b1332212c4ac801b003205f24acc84b12b2318c4c6897100d6006c95c813b137204c4a7789ba98c701ac03792b90b62360c0218c629b0701ac00d813b007a00ec4b5898f0b2e04c47388d831dc606044824c63807a00ec4b985971f1a3b4c6eb818112052566425800112b1270e4c38043132d25664c689710f1e26fc485c39b0df25a9a425c9c11386277c1f98971109608f41c882f512b226fcb5a89bc90970fcc11e884b0f1e242c4b88351137e1be41d889bd18c65b124e1c9c1138600049f849c3847a27041f9800110971ae4035806900da01bc3c3884b13860ae23f3c8cb0a6a1f9a8f7c977069e256a4e6c987069e258a4e1c01b280527064e08989138604ba4ccc9891382010c4cc49c3931257e4a2782f5133126de4cf85cb134126c68f7873e8bab270c2ea89b0935f26bc2e585c9136d26be4e685cf135d5c0601e80410b4a1582b7fc3d12dfd277e38289deadff0e6c8ed91cf2765221e44388dd27655626ac482a10c6600bc0f653ab9df63cf42f48f38914322849d581eaadfb0f741e78b44adf71c341af56f9a2d24c8c22956f7a8421c34a9d56f58a8a155437a56a9a77e291287ad0f50e0a292287ad0f50e1a1d3c1e18a1307561dc41ab879106be424a87ac70d14260d5c52586f70dc6291c382870b149228fca3c88e310a60bc4b548a44a1e743cc87d84d321e943ce26b84d521e55b9606d96e49103119428288810b455bce2ba8636ade328bc1108a40addf055c07381acaa27050ca8956ed81be541ab75c0df02be06b2b74d18b098d5b9e04080d101395b961529050adc7037c8cb56e181b2465ab6fc0d30f414b5e07792d6adbb1b1c8f496c4841b08340f756dbad5e259ab6cc0d92a0d5b5e1be83c2adab28e4a278a4aada7312cb68d44f180d5b3e07d9402ad3f5a7c39c42db80da01a416d52a1890a4a82312c7210c495b36175839f061d4be629285a5100f1c1c97c47fb8d06) (q (ReplayFast.packedGroup 6 0x14d44ef8951129a250c49f87010d42446448f89090786132a00cc01d1162006c00c894313661a8c4ef89b50d1214d4181803f008251e416388e510da1b1c32180012b3e26b200ec01b00d200ec020806d003a007c17187e6803f22c400c89b3003a01a403784970a2e23f403686c322124c8c329401d916200644d9801b12860b1c034801b00da0b8c458806900de125c28b9078803323f400f801b0032253427d86a113be25443448535003a01b401e88e510da1b143218902807b1a24a3b401f803600644a684fb0d42252c4ef801b2d92254200cc2850d1a088c24088fd0a6a277c00d801909f627543a083b30ed2239447496630f3a274c3f483c906ae5b2c204401980d2006c036801f05be01bc45884970a2e00640618535007600f449c824b0f4635a201ec68d044601a400d806d003e0b7c357848100de22c424b85170a6a277c01e803f1a5e3a7c80d8d2d061a0c2c1b08093116a2394365875313a90a1600f89df126a0a1449b47a3803600f401d801d007e35ec6d28dad06120a246d3401f928a229c1e480b500d201bc45884970a2e23f400c801b018600ec00f80410fd2113c3d1849b1ada13446b348a7914e25144ef89d50d1214d49db8995016a0064034801b1162030c036894705c60064034801b1162030c035803d0076253c48a837d035a3df24a3c03b0082391424d8d64928b14d4034806f1162125c28b80190036030c035803d00da24e405a8de506120d7471a493980d201bc45884970a2e006400d80c3007e24e2453c06900de22c424b85170032006c061803f09f6229c49cc0b51c35229e453801b00d200f403682e3058e3a7a453c535003601a40368309114e0b8c163905a914f01ac0368366850b1a1429a87410e021d4427d86850d5e1204034806f1162125c28b88fd0032006c061801d00da239446e886110da1b2c3628643050a136c67f8441114e18e414081ed1c3d0a1627d86850036007403682850512229c0f58d26916322c447ec30313b2277c4ee801b12aa14d4a3c88e510da4e14321803f0082567c4e048b18a6a1bf445888fd13be006c00e806d058e0d5c4a8947911c6214c178894b03d624ecaf69640916323f429a89df0036275449c96cb07560d5c49a88b1132a24244d2891518c23c42458c53513be2754380801b1162253249cc01b129a0f4c4bf492383363baa47ec9df11fa275400d895100d201b417186b70a6a01ac01e803b003200fc02080bf07b2549c1b389a906ae1a1480b8e9b20b236a4185849b28d923f629a83ab0e021d0400d806900da0b8c266806b003a0d9c491894d06ae34ac0f5897f139e409c1e981df081223f441c851f2775248e29a83ab0e02006ca3c88e311d2214c3ce892306ae0bc4204894b079258aa491c53518c65a3a29ac9df003600fc02089631272257c34186a3058e255c1e986f918c61c640da92990a6a248a499c5cd24e1249e1e1894e922f147c2dd490580365b2c163891e920707acb2044e389c61a5c1e048c9803608a4112891e8f4743cc7278e5109a23932336c7450cd90c0e4ef830313aa1e8c16389050606245c48189370e260c0c4ea87a30d5a2324848896311e61c34436884692070c0c035806d129e240c4cb83b912c60d9c1ab9062922f01a400d806d05be0c0c4ea87a3007e010434988630c3a18644b186f70c8655fc4c34847807e0104423861b0d025762482c7710f21240e38983930f460c0c1f382291a7223bc414837302ca245a3d1c01b0606277c4a84743807e010459144cb8d321a0c01d803f008209cc7af82bb098a13e4abe939c86070c0c48289450e86006c265893d12760f8c97844cb86061d0c34184cb12d61e8c1d28902899724144a28932860724144a289090606132c4998926928b1bdc4c444cb8e860c0c15f8223120a1a0c34f803b008224cc1ed931d075e54945be921311ca13e4388897b09965942499c74307da4bc2181c743120a2424181869f0036251449d891f0dfe1c7cb4949118dfe4bc2484c01b00d200ec01f806d0d3208dc1718276920b24141ed8743121224444b78d3126d1244637c92f10e85242618186f90e861a7c99a8970920b1d0c00d893f060625149b488dd2282579c49d47ab822a1eaa3d1c3e7122117563cc96c4860700f401d804106061c2c4d787a30ac2175448296810985241602087a306061d0c34f803f0df23d3c4b447a38e1626bc18187430d3e16fc48489a1133e26dc38e83b12475175601d8041136e4fe42ea4303a6d623748a088e510da1d0c341869f007e0104acf870b108e190c4d786930d8e1e8c15f89330e86486418147a38e861a7c00d8947248225223a1c74312be1c0448292b511ba450400d894d243225fa3a1c01b129a1ab43d189bd120a1c344d787431389244611491bc920b1e8c01f89bd22c226923d1c7a30dfe006c49d83db0e2634e44778799192a240a3d1c9050f4523f600d801d1366271484a89d28f4723f44ad83ab06960ba43d1891091fb0f5c38f86ff003601ac034806d00de4bac174893917c623f2482c71f0dfe006c4bb8ee3127a2f8c48249778dfe25da4e1d1cf2739266e1eb82cf02f6579a4c4c03f00821a4430e49778e3e0e6c6ab494182f61de2498c69f0d8d204e8a088128fcf41c424d8db08eef1a7c8e14743a482273a1b1c0472a250c0e34f929d12ed) (ReplayFast.packedGroup 6 0x37647c781811da9128604d8687044a120c8a2816b111a224442c87ff24ca128493586c10a350146028821100f90dc60b5839d2bc20dc26a3c1871d2534e617e81769a6f1444287807c9a67174c2ed8a609a63365c7e981871d150fb61f684469a5f2b540b389e49a5b3d947c38d2b8d863e5a336c3a10cd9137e22284de9a4f067c7744d1baa3e07aa336c2250d1a19b267fcb8d05d22f6267cc5b5090616dc0b38a3a99ab0bd41dd927498c71c3417a83bb13b531863cc93d298af1be41cd875497c704c449b48c5818e0314013807303d5187e13f861f03be231471280c501b23eba5c7d3b9103d2df637f932096473aa4af34a058f1e489a460ccd527a50c8e191870d00ee0854a9d95568c47174c1ee880f02ce5ae43e9456d87aa0ba43a2851f0262230440f93ce8a771c5c8e688530a76188c2b6873693f303ec0bb49df83860d2419549dd830e364a4ecd14f03d5126634f8225059e0f441cb8669136e5174459849893ab2374a5549d3842e087419749d18d1a47624e7c2332b812736072826329d5097e071825f1393021caad49c587ae4f724bed14122dd1976330865d12f927063388675095e021caa747b5aa92126c3da49bf859e0af45a549bd8ba616da4a8c6cd0dae2542441c7570eaa1954366923a86e7084c195437182d623d441783710dbe0dca3bdc6df06e10dce44183730db21dea4dbc2250d3e0b3c8a6960e903b1e3ca66866f0f0906be1e681ae8c9b120c40e92b4835f0e6c32640178092005c0d746318c6246124dac1230056075a4d9c0330072372c6db87351b8d090e348874d0cfe478c121945b006126be0718516935b0e6c1e891db11de20a43cc87550da6408a4a4c4fb129126a62ec8131242e17648bc49a586be3e824d0c693046e0ee4b1881d525da3f5a1b3c037009246641b3401980324d024cfc0192c1510ee00c843a933b00648c94433803210ca289c0190a25265e00c9278932b0064ac14989803256124c3c01926dd25fe00c928c92f7006498f497780324c624b8c019280d223e00c888e92df006493d496b803248524b4c01923f90b8600c82e092cf00648cf4031803200c203ec01900f9258e3a6817892bf051cb79495b9b5e41dc24d906e8b3327a44f8859913dd255eab9885f119525563a591a692a347942db494f8dd61bbc373935083db1ae435881ec8c931c14324494d9c2e066c77f494b828e15d4269888092931a245c749478dfe53f232bc7410cad251637f925092871d1498b493f82b65bda26fc5c909bd0e7e1cf9374927b1bcca6e493b8dfe59ea124c65b049124e63b89696926f1c64a6b49358dfe4b0a313c6ff0c4d22fe39288be812b13ec04a492d8e9a4cfa495c7012d99249e33a96c28d4f1dc4a7d45998d4e16623cbc5cd26b50bbe37c82ee82231bfc08844cb82861e5a216c0f1099507de06e842c8083124c02041af83ee06ba48fc7290f1124562e18d1a92131c349aa432b8e1a0caa198c70d0661241602393aa8a371d1c28d49038d76564247ec6ff25d522fe28f88be91931a4ca8c48b18ad651d2453c72b24ed0b4e3a282d28d370e6434d48978d0e34ca42fc6fd125518b60b3862c908f1c34b2341b7836e3ef2418c7132b951f9e01c95388f471c34a6941138d0a044a3cbc0ef022d1da67f490130342385a1b5c3b106d51d0e00c843d0a520b848fe80a309911c3e79d818f1cc9180e6ce8fff09363fba29ac3bb108113d628692bb09de035ca44426f84de097427544cb8306545a00fc01900a6113490a801e86ff0f141e3837f065f1c3419743df849a0614b7343b3803255121b7c15b2dea5bda1b5c3ab075e27821b3c1ff050e06ba186c03301961e5a181c223057e225c301926a85bf1d3417a8a0485b701d40398652850b1c5c35084450c8a188c42f84d8847f1a84436886109f64c3a05ec85310421c641a795730682190c9d4409589021a8426c409381163a0a037c28b05124102036ce2b1c420a1c723406b8a5205da034cfe908063f42020c23f017a025201fc82f24ca1e6c47485bb0cb21d5a01ed22922e245fa01dc70f1062423200fc44d2ac2114431584f2803b1bfc9729272803719bc33b827a80330074035803b003600f449e839b003200fc02084f510c61a0400f88c900d101ae01d801b007a24f41e5893a807b01ac01d8041003200f4431892c80d7007400c839b079a1be4afc82e72b5e069a034c7570032237447491710f3a0dbc20482e706925aba01ec069079a00f2034c0190e1a0af400e83af0d1600ec4ca86a3108e351c45a403d803a00f403483a312fd01a637c801c807b00fc02080190e1a186c32182bd003a0ebc3518847223222d4369836a80773b8c00c401f80365b2c4828934803b006477189df132e007401d803f003e0e4c1cb8273126d007e4ef8997130e007c00d8951045249648b8883507be259a00fc9df0036254416389d4803b006400e804110c5007600d82da80330074321801911fa0c0c01f8041003e567c30d8619133a1b8c3379696803f00743218742803b006c034806d05c6006429a830300d600fc00e89a5007a24d4b65836722c20d5c03789bc803b007400d806900da0b8c00c853513be0c0c035803f058e007c4d4916106ce26fc1ab806f8002418a01ec01b00d201b417189df1212249a00fcc5728f1007600d80191162))) (q (ReplayFast.packedGroup 6 0xb1c54a40038ce2000a22ecf252196067471f405f9c3a3a148018d571f923fdc707910f1d163eac01a814908ba188402f495992b23a0474383051d11443e8008e0f09ae3fda575c6830d0e2baa47cc68311f21c04b624e1d809601240228e1ca21317ac879cfdd1ffd428610995f305b9422623e9242a0df076c23e88929af300d401c80331af1408e3859611039a159ca5a82e083fb04740fe4fd3a04639ac0a28e869f9f07d40f88dc685af036c36082d7017e0314014808f1a531144b2f42a3854634a40e0896b09d93c367868e90823b3f4c06a80d11b31002e6f6800b0d8604747e44d73806a00dc0198d7280173e8c7e78fc11d2a0c240054eeb9f6a3efc0cf8eeaa0c30e1437a505b89de11bc7f75059811613ca81ccf0d0aed3ee67f386c31fc137b68d58e851f7237b46c84e159c2a3bf40cd8fe6a05b0ce419f90369f530ce419f8fa89b071ba46c145778aee383a75fc03500723afa5b4c67316d1409e4b5867e9fe73bac3618efc9fbb3ef4361900c9bdf0b6c39386b10c821c2c722436386c63a123f6c0471bdd07263618fdd03910d8e7f991ab0fda0d8a449c653042e224a7fdcfb91f9210147ea4fef8d6e13cc277849108a13c160238f049efb135c850498f8fd21ae497a498d931a263c6fe819b1db93a167428e8c9d173a2c7be41fd88b207f27cfc26d04e2185a726c74b0efe0de437a445988b23fdc77a8e8d1c9a400a7cdc1ff040a3e6a22cc6c308b13a2e06a8e8a9f3b086c7384de59d1a153c7ff44599bca11647fd4ded89f2034c6f64e859d0a1b0c74a47ed89f237943618dec83933ec43618fce823b3ee48d58e8d1f3e0c2408e87c3059e1fb40e447b78c72107620e844c861b0c343db943e86c73fcc1b18ef49e0b012c0248f049bdf01240228dee9ec313e47f9846708b254dc7fd495992b20c1c1848f9c9e1b13e47d08ef9201a3fbc7e54edf9e1a3d840cd8ede9e1b06540c78f0c929b25347f4423b8ce608ec11992e29f4f05240a590b283fb3a147d38fc103fa37b23dac45f0f69408e0a481431dd938860b0820f06c9016e70b8da300fe016a265ce8d1b32132c7108ef48d830134360501b81923e84026807c9c53032c0698e289fdf119c10483629faf084c10c83289fa736440698fb89f5f25ac8ba4fa19f42034c0678d609f4336640658e0e9f2f3d5c70b818f1dfd37b67dc8fc11dd6119c1b145779dea067480044cb806a38247078ded1c2a052402384cb0412119c60d44298aee10a27bed389255238a27a7c21304320cba78cc6830df25b72551c2cf058e2a8a02dcda31d2e016c77f4ef7904a224254ec2cf058e2a72771c70d13a6463c3294a9b858e2a6a756c0bb01d53aae7568db91c6a388478c4ea79d4e3f7a754cf231ede063c71e4ea7880a3f4274fc6ed016e10d44c44e8b819a383a738c653296a01f272cc459221d393e3a5813b0efe5292005cda101a2002a125c0ef0265002e7d18efd1b4207fc125800b06c5393622e83629c8b4b44226841f883e159a4afc04712bd388603f805a9c3f052c0a18ef69c3715cc02b4de59d2a0d8c77e4dcb80724c126e3cdc71b96081c0fc90389b97371c81381fd20c1371e0fd8209040a40b26dbc155003126a638e89a886ab0d3c510434386aa0d0c0a3873a937b23bc0b391ff137926c637c83ab06ae26c43ab4da7a852284c1cb89e09373060c0c28d70904f209c744498f931a06540c88dec813b02744dc898e813b37f476e819d1ea5016e02d809c9337448c6ed849b220924f6b5b84d509a23962483c221152122f60218a5c90ef190c31c4845844228d231fd44f14710c6e42288bc862f0bd418d8a49144e369c37686e9148e0c5c5258bc90f1e28ec9d8916913ca28f435084fb06a2274416788bd0f3a4d3c204431785ea291c18d8a49144e369c37487c711e2214c1a8868f10ee28fc37d90a32b620bc45208643148a475431f83170ab921de2e084b910ee27941c9899a91fb0d444cd431b85ea289c4838a4b0e3e369c18d88dd22824774523431b85ea289c4838a4b0e3e369c173831b147e23f4521431b927a1bcc37485bf22c210f418d493d85ea4dac51d490785ea289c4838da7127a28f44ca86b7148e1be41a881b513ca36dc22386a31b8d36de3788d7a927b36dc3b882f5144e369c6e587810002291c37c8351147e1a0c35081b51b8e27942238233127a1744521493d8d42133417a8a271b4e0be437986ed05ce1ba46f28a41127a48bc2d2812d01f2158c2b289370b7e0ccc411823f1475379617a8a2706a2369c17c82e70ad604c409f89371e3e208c18994ba9b970bd4376919a8537077c2eb8445053536de17a8a270dda36dc2239529147a291c3578dc78d060d4416387190df24a643c986432d5936de37686b90edd36b60ef82ee9b531c745174da7879e0bd41ea8a269b4b05cc914917126be451a54fc2cf153d0dde342886d10b212741bb86c49b3725a48f14d97877a1db21d9c15d01ce0eca2dbc51f0b9a16da6bdc2331aeb1a4c33f49658e1a446a2d3c5250b4e15921a3c0fb28090a6e05a86af068e0a6c411866b12c935b612c826909d535a625d946a90eb529443a4d678e1a4d12441c3b1262623744414d6595b22bec0218ac6869f0d3c05945998b3227b20dfc1bf03dd355e7078fab05123ee21b8c48306e11b0606d807c8a37) (q (ReplayFast.packedGroup 6 0x19618c8e9c804309e43a58065004202e6a5186e08043019413c85ad0bd617bc35b80212a823fbc27987270fd219c424980a901c202e43e28f9f2a6a06e44b5870b1c9e1d2c385805d013902e603282790bd61adcaa084f3092602a4070867d0ce213bc2d68fef0fd217bc13691090c660acc3858fc080cb09e403286992c8901962d685eb0b5e09e416c806503a2597c05c87271172266205cc5af0b5a0744b2f826f043609cc307953f0d2602e4811421b84361b02137c1d12cbe1adc3a5870b0d2656ccadc8d752a6e08cc4ec41d189d236847d14065a49e09e42f585af0bde0194371877f0e4e266445c965f2c02000c84481d103aa0d74744406585b21e3c2d685af04f21adc3a5826f00ca273cb3883c31aea218c11c8e9f0389273e33884930ca21b047cf800280cb45f4032426f84f20b643c785ef0e963d7c31c8d6d04de273c3d383c2939f17aca94853107720df44e74f5f84f254a416c878f0b5a17ac2f786b70a621d2c7af965f04ba35b445c8d83258e1c34b6b89cf86be273c0054f5f85b216b42f585af0bde3d7c16b80029ebf17ac13190f285b309e42d685eb0b5e1adc7f784f30e4e52d433884931f3a3e8c7af82131f3e01f4a9a82d900213e762f585ad04f23fbc3c785af0bde493c35b84f3092619c43f48fad1f3e000c7ce870b05b23f0630e85431c9a0fd27d6c6b709e6124c3f494b50e4e54d47d6870d077226548c782e103d20fd27d6c7e92dae02727d5cfd91b3a06147a84da1acbe13bc7af82130d81273e7de8da10d863ffa450cef91fc606447a8406f80de01b20e4c1c91bd918d605180a52acd0e2e197838a89970214035438b87160f0a13ec05d06fa4cba13cc74b04f215542a986932b664dcc30e847d0ca61c9c02cc15b236601641b7427984fa1d2c2d785ad0e161a4c72284cb0c6a1c9ca5a86b10c7219443208e71114209e413982391f3d22863498087014a56e471f92bf139e35d231ac4cb0b5a1c2c349827d2c2210f445095410c6a09e2450c8a1249e25b2265c5ad0e16391434985ef0bd616bc13e813d09961c9ca5a86b10fd218e4328864100fa03844cf95b92369132e38586930a6209148be87a70c2e492c13282130d82406c2654fa9a8be0272755c9990edd22862d685af04fa1d2c75580851f521c2c72288a10e4e52d431c865100ba01f471f80a52b712286349870b010a17bc2d685eb0e96584421e802128d65504adc8e3f00e650bc16d805d0efe228421a4fa99d560384132916128d53aae13e8eab1f463c948e881789f4719c49b34f258cde4c02755c5af04fa1d2c7558727296a1ac4385869300ba563471f899f2b7138fe1708e3e9d5709f42d6917d0f4e1c2c349861704263c92265c2f91d223c347ea8eab060e132a792c5eb0bde16b42d786c1249645f429882f92a5a40e474842f99d2258bc6ce417daaae242417c817c9d2b41d420e43679b8e3a2c7f38fa31f823eb41b38fe71f523bf26d0ce951b4206047aa4e8d9e4a3a327cfc60f204511be237845284bb09749a54f259e9a06046cc4e4f82aa393a74ec15b13052406152809c84fb1e3c13e47b78182263239fc7e90d72240221acdc71fba017a13ec27d0aa6218c21a463584664cc221ac5450aaa16bc091878d078603f4726838a84fb16b413e826d086a0d7c38683130c6a1f442a18ee28c6b099c6f744c1838a130221ac27d04da09c42f785af0e9618d4386832f0fa20be4a2f813b22c210d40108989010e021439f46358c6a09f413682710e960f0c3db87270fd20de40e2870b0fa11ede2f785ad0b5e0b6c329870b22c24dcc054946b2a82150c0128e4d0276263231ac27d0c6a1c347cf473f8f02263231ac27d04ce17bc2f583c32b66150c2a88e4d1d1110763a596410c72107431a427d8e961edc39f827d29060c4c39381c510c51cfe39f8dee898f1a642634def8bde442239fc7b70b5e542239ec73d0d9a1cfa3dbc5ad0e963a743c0877f0f6e3c940328def03aa1a4c431832f04ee08e474f4def9d3a1e043db8f250b5a16bc1e1823707e63eac10b80111bde39c27d5c74b000635d2032d0890ca61c2c34987d10006019413b8435038a469411c898907853c962d685af0e963e74131826904b2086c8be8def05b219fc38591610fa256249d7841892db17bc04e47b78bd617bc8798e9d0f0216b43a5826904b219fc3db85ad12da17bc2f585af05ae04f404e4e9d92da16b43f48e9d2112194c8be870b0d261f440328f2504ee10d41e1823913120cba74ece9d04c617bc2f58e889d3b25b474e8f2507860cbc376876f0cde4a3a792c237206619bc13b4e9d8fd225b42f785ad0bd616bc792832f05f23a72792c7e912da17bc2d685eb0b5e0f0c1c582fd1d3b04ec16b898c9d03098c744496d8d2616b44b68d8313323a743f48e8121123c9274ec74b2dae1e041be832f12ca5634a994e818bd617bc2d685af0fd23a24a968e9c92db16b43a5854312da183c7408f252dae1e04771958d1d3e262403291529e4b1fa48be8277070205e24b6c5510a861d2c79287810efe39344b64f25a5a218e42f785ad0bd616bc9e88e891d3b0b5c8214e899fba52ca5d4cfbf08063f925cfcb9f09f62ea2740c70b2d7538fe38596bb00613876385948e9c1f558c0f542b38d720aca6abd01920aa0c2474e4a95804e0234a384621859e) (ReplayFast.packedGroup 6 0xa8416e445d838a01443f486b10e4e41d42f585ef0e1a000c72286390c8219442d7878f1ce20f1407583f3118907162f585ef00a2000c23785e10b5e1e3c92781c508ba54240fed4830bc20be4298948103ea083c0fe445d85f214c4aab83290c320c5c8c293b505b23f5caf88f0d08b90b666e381fc838b16bc0e295090bde17ac0e2948305b1071602880030f1e0f1417a85e1249e11bc2f585ef0a620cbc84481c513324e9416e91851b8e3a2402f816103f9071602880030f1e0f1417a832f21121c342f085eb0bde1d2c2a181c51c9a1df48c28e8905ba08f4850463587320ec41d68ada80b3154c02c959e8c330ca4aab860f1b0505867ee816080a31d2c028815b024603f41b7877f00a217bc2a2855502b6048c07e918f004a1dac3c6861905b61eda30cc00300a2154c2f7855502b6048c012876b0f1a186c4da80730f6d13f69e28926898f031454a80c080a301442f084358bd60d9e21e84c280a30d7c02885e10bde000c3c783c705f20d9c16e82a52456369c927963486cf17842f780030f1e0f1c17c82791b4e2bac2f585951ff63ecc16786c313c226c44fa4279878e48ac19e82c701eb019c7d9405186be1e3c2f085ef00060f1c17c805105ba48ac05ccda71fb101462f785eb00061e3c1e385e10b5a16bc3f482f901ea369c744908905b6014497b80b881eb0be4915833d058e03d212dc2bf13c105867a68d990302379205cc32912b218847d9406786d627d41d38a2280bf0df41e24021851e40aa001c02102c2000c0ad94210b621c3423e919c8007017c0b0874b017200842f585e100f6058402f80a30006131c033838b0e4e096c132860b0c1a1f1431a42658e964272033c0210842019a12dd1c9245605e2033c1610d3217842f58367098e019c3c0805f0e9609e4132825b2b4a13f21b3c6391d2a4b445b442798042058402f84c700ce1e0403d80030bc217ac3c785ef0d321dc42ca846f06ce4694000827920190d9ea2f87c5039a07bc21a40678042058402f807b00ce000c3a5861923921ae43b786e306cd18662f585e10e961864371877d06cd1866051874b0ede19d4ac786350c26073402e8432898f17bc02f945f083b493c04e43678f4a12b4a32430b83063d4213cc645148a3334acc8c0084e70e6c5c441618042546c02f874b02c20e2c358827282c30584010805f2a361d2c34987811a850586010807b0f4e4ab42f785e10bd6017c0b086b923923a22139c6931a8505863a5876f0dc605843d2425d8f8a13ca12ccd5706160c1c80b416184e6519202fc00300421dc42ca85e10bd617bc3c7805f0d325914261880b04f611d430785b1083a056c17c800114d629cc5378a5d0df24bfa02fc02100be056c2d8847d0f4e508202fc0030042546c03d805f0f1e17bc2f585e10ee2165417c8367000229cc52784c704f2097412c811d2a9600646db816106c509e637c8a6b04f22972263c76f0dda28b499d9599147d0d9e2ca86432aa20004539868313624e1c50c42799fea29b212cc4ef2cbe542c7d1405f8d720b8c792400380421e3c001825904e209e43f4952d0716017a13cc7810efe5b5c386827880bf008421087e900060084a8d84c704b251ac24b826d04ce01ec2f785eb0e96528c370898f08de07c402f86e3291d017e7828dc71fa63a1402f8e8b006a3d84943836710d21b0c2828fbf09a23eda263c15b28dd096601080670006546c2f785eb0bc2096434c880b098e5914261847512fe186413e882707161c9c3f482a1124d209e01085e10bd617bca8d800300ce0964261847510161a644bf861904c652243c787a7104e523a30cc4c3098e1a64405874b04ee183c30981cd12d201743bf8e8884d300040fe42598042000c3c7825908fa0e2c3f4837d04d2218cb6b4269ac7e10fa12cc0210e960d74131826904b209f435c867f0c3209ce23a961e80f701ec139406780ce018c2d842f785ee0cba413d6d70dc61dba017d1fb087d000e01085ef0e96000c1308271005e11f41c585b102aa209c8d18fa8904f00bc010838b00061d2c13886b1010e546c054404b8096011c779402f8006099c1ae40038f1e008400186e30e1a1a4c017860d078608dc9d2827d04ed00be3c780210006178438686e30bde17ac01746c19b8e3c14943402f87864e9413e90f2800700840018727005e0e2e23e865304e701dc2d8402f8042000c21085e10efe1e3c2f785eb0dda00bc0a78fe32016067c77c402f9d020e2a001c5eb0bc2008400186992912131cb2284c30ede11d472785b100e2357c4b64003804217842f785eb000619bc33b86b90f021ac413e827721124bec744400380421d2c3c7876f0d82393c1e1800308fa16c403b86532c92218cb16802f2a9656a2001c76f004217bc2f585e1000643cc12ec27304f9000e3b7874b0bde17ac2f0825d104e08cc001867f04d243ca001c5ef1202000a413c3f50edd10860b0961d290109763a5825d0f1e00841e1842112c91b063b78e4f0bde00843a593a50d8211f42d880710d26401404e46c1804209f41aec5ef0bd60b662f090f284fb2cb49f285b084f31d2c13e876e83db06e40f6427385420a94b20905a80431784010426f904e26e44b08e76804300842a985550e9609bc39380590fa109be01085ad0aaa154c10d406580ca0dba10dc6932c2107463a58727231e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c20fec66f2af5079ea1483ad1559074652c84fb14cd07267158f0f031e3d8a0e2c70f1f2505861529154820f3a9c7e140eb8a9e03aa07fcdb11bbe1b0c6e840fd9d4a3b6c3618ecc81d7000c80740b9a2464204361913280df099c69d406d8556346a010c06f00da008483540ab86b20f12028cecb1b9e06047c1400b886a3f8a001c5eb00a2002c0ad946f00a2002c0ad951b2832000c3a585ef0256049438680ff01fa463c1c5893f0efe01ec172835c80a317ac028800b0a9e17bc2a2855500061d2c055878f01721dfc0758e9d00ca020c11d40b9801602ac3c785ad00a215542a9815b0d6e000c3f4876f017209a44519089078a5844a608671024613b401696388173014400580ab0fd2416c2a980030bde50641ae961b2b3d02ae02885450aaa056c35b80fb0f1a05e476195bd23f605dc17a896b0116463cb1c84f0801717ac2f0800b02f2000c05c951b001601ec172878f084202ac82883f3038a48aa055c051000602e4a8d800b00f60b943c785ef2a5a4aac82d80ab0fd21c9c083837d07e61c3417c95bd067a07ac81e836b154e55e2083c6b7274a4144279849304c902e60058051020e1dfc38580b8820f002c028800302c2022c0bb810700d61adc0bc95bd0bc247ec3c785ad0bde1fa43b796390dc613b4338867d2b0e0e241e38ee30c2e428418e8e8882c3002c2f085ef2a5a410a075c74b0de902e635b874b00ba017eade8ec3003305dc4b59058801717ac927800b0f1e014435b80030e9617842f7801901720e2c3f480eb2a4e017c34889032a2103ae3b8809d28020f141378001149e29ac539893314d902e6001800b2a3601ec17285e105410066001800b2a3601ec17285ef0bc21e3c02886b70e9648c4a4080b9071609a439380192a4e544402f4019a4621adc3a5809d280202fc8028029004a1814304852f1c9a121c00c40b9a90203ac91886b7017202fc3bf8029004e023c0f584012ac213b2075d05b0fd259040e894931c1d002e3c7800a81731d2c91881612065002e0288003001617ac89b82dd027a17bc0418041120244dc16e813d0d6e1fa43b7905b0dc61bb4375804d2c360a7c2f0810b0ace22e4151400ba49e000c00580510bd6020c2f085af0b5a17bc07581c9078a09bc1fa8ead133a087405c41c98bde000c02885eb0106002c1e2826f0b5a17843f488a30173186405c40eb8bde000c02885eb0106002c1e285af0bc20d7407583f529020d7c0f38215066207f445c8d8281d701442f785eb0016000c04183c504de14c40e48ffa803309bc19e849512b2096a005c0510bd617bc001800b04d21c2c3bf86b70bd6020c2f085ad0e96006402682d9078e0de407589d329010b66a4989770ace1bd4303838305fa409a075c74b078e0de4726837b13a60cbc2948653039e18244b840198b5e03ac277905b0ca20062134d2310d6e1d2c3f4903320b60b6c0b0c6732009002e9188051000617ac04185ef023a1784298816104d2002c2a8836284d31adc3a5942f1c42590482d9005017e19c4014963c801748c400180510bd6020c2f785e102c214c4744877f013a013413489770ace46ac18a800b002254da134c77f0bde000c91880510bd6020c2f081610b5a14c40e882d9078e0de413444359df2066c708435d86ba3f8477a81911e990d767f9835d0d863ee40c88f5486bb3ed40c88f428657122c9024315823a11646f6408381061adc27992ab092602b2134c74b065e36d4963405f8986202c24584752342105c276405180a217bca8d805f02b651bca0c8125004a0776060809c80bf493c0ee805f062907161e2837f047a1cfa02fc00300a2546cab5807b05ca1e3c2f785eb0bc21dc4aa8838b0fd21c9c02f82f904d2130c0e2860b04c90c5600180512a3601ec172835c84d300047fd8a5d09f6293a0eec00300a2546c03d82e50bde07743be87270efe131c4c641dd80060144a8d807b05ca1e3c2f785eb0ee225b4a2f80c5018248c435c8029078a10843b7954304de0aac320838b1b8e09a20e8c3c7078a0bd41f98011065d02ae04280aa838b123c0ee405180a207141a381d0838b071418a85e10bd6000c195872708ba10768b084fd24090cae0e2928921124582190c2f52c090c562f0878f00a217ac001874b078a0f1c17a81c503a2017c1c083152b4a3aaa18ac74b0cde19d43be84c083a3000c2f78051010610720e2c0030bde014404195df015a0094b0b809c80b31a743508a6280a3178421a81c500a2154c2a2870d00b20c8418a918f2906186a02cc1c503a21e3c028854f0a8a17bc386800300b21c9c8c7848702f208ee7d58317276a3f620f3c6392c82079c15580eb003101660e281d10b5a154c028800306560b748be86b900b21dfca609185042608ec85040598b5a45f4386874b00b10cae0e281d10f1e01442a785450bde000c2a1864321125304195848702f23eac18b8599276a2dba2a1c1c50a9e37ba150c5ef21e507460e2854500a21c340e88553072650642a785eb0bde000c2ca85ad0f1e0f1415087110efa1dfc2a182dd24624b2482145438f1e43cc321865304224dcc33982b115d63bac55386f929861d5a150c1c500a21c343a58064838b0a840e280510bc21176358872720ea1c3472286390c821864a17896685430714358872720ea014438680030fd21784722845d0c82) (ReplayFast.packedGroup 6 0x18d414f442988523efa11ac235006116f63cd85bc938308840218cd0927b24f49f549b986a227124d8cc19289e31724cecc67289e308a483ca47120e28d24c6cf951bba060476c497f9d723ddc0c08dc292db59f4549496787b6456c84849619d26367c0c08f52836f06dc7e5495994ea292c0218a38894b3ce42528f8e927f06540cd8ee4927b20ac40b881892730d441ab8b74924f31a4a278c2480a7013402984ee879b25ac27941a7879a069a491c79f27790fc61e883f092070bb41758b7a87e30fc45a049018fee0cba462c68324790a7614e82a70cfd22a60cb8e0c850f4ac4143828b1c49223e0cf81a11bf5209e413888f032206546fd488f9c0a066c77448279c963cbc0c78f7a8c133b7c30441bb92ca06ea40dc96b210d202e0c08d2c8fa3122cb2f47c59a4a343c0cc8d228f6f1a44b2147a582025012032c06506dd1e3637c91ea80cb1ba4032478b8ee259a23b4c5d1273d126634284988e1f0ea49fd46798e5224e2246c143292d092e0a1824a884719e44e0420b891a108a0f6c20b03d91bc635196508caf0e1444744378e0a10da328c3e92ced186e1e988a88c331a74b6446179e563ddc0c990e88c13389c6f881911bfd18167da89231c0d085610a90e28b331a0c31344e389c605e22c9c3d92df909a604382688b0f0f3c40d455593ca08844f1454d9d923e040c08dcc8a8b4c94aa5859289e3014426a805a898f3b6426390ba89cb399489884d5224501a60348fc289c71d349cd433786720cdc78344c786124092134c269231112fe89391352105070633e81c112d501963788064895f43bc85d8403210511d638594ac88df44846ec849b220511767cd8f9904023ec222cca3b10ca285221acadd289e2b2a214cfcd080a3f6a200d1dd23ce24c21c5d0111f7e1b0c80040d59f7e03548004359858e0b3c550430b9d220c2c7ec4213a0ce436436190ca81d752bc365405b9bce35ac0c08e028007000c991805b02b6084ca3086b701d6546c1c585870b62416c2008493017e0a9405c85e31e010c567a88ef90326402a182cd891afe064c6cf42a99eae3bfc0c990128543037482840eb88ea03ac02d42138006016c109815b060a504417f941905520a82182c21300b60b5e0ad84c68427016c109941905ae0d1c7d442d784265bb402d421385ae016c2a7855300060a840ad953d09e207f43c2878b09c617e4a8481c50f1a4d4c76194c10426144a16bc05b000650642a9854f0bda4c8c23785311336448c79d9131222a441426884288543016c0ad82a10b0e000c991838b1e02016c0ad82a100064c8c1c5858708b10a86150805b068e0a8402d80030a9e517ca0c81c48543016c2a7855300060a8426185ed201d0a8602d854f00064c8c18282a108fa0b6c1ac42a180060b5c337805b0a9e1e2c1829419017211e41508517285e0acc0e242d780b615542a9800326460b5c6ad430580b6153c0ad8003264617b422e81ac85af11f4b0842a188f210d213ec3152215035e1828f8680b7493c02d800301ae139416b84bf095e0a842df827c85af139406b800326461514a3085df05ad151602d80d701c251ac30280030553138c04e42a1a56e0a7415b40d78c0a016c27285df00064c8c3a582a128be035ca88946105525254a008f010a8a152c1c542a180064c8c7cb8f01010a0a8416d80a88a8b0e2c844854d0fa11396302805b00064c8c2a2860908f2166423784e509ce3a0c37080a88b33000c02d86050a8a4c8c3a5860908f2166435b94a32d123a0c05445998006016ca2f85988c13181400185f88c0b5bac02d45ad927a4434b5b45999cca3cec0ce91308acf073430e4551819e0354716454581c617e22a1c697299915062df85f886b3145c2fc42799dfe404c0ce8e1680b7493c001827900b6518435b91690dda150c23a854104fa34341ac4541a8c21adc8b486ed0a864c8c16b85df133216bc45c85408a875b94152928b07ea54bc9fe4541a2d24c8ca9586e30d6e13dc3388617042634dc27ecec301390b5e82d82a505ba2cb49f282d680b7000c13c805b09c7058495b915480b711d402d835982f2027202dc4e30bbe11d47d080031a1a02743b4837d06b2016c19e44f18bf216b407444e38006138a13cc2790006177c271c475201d135e1be810684f3135c23a8003264609e48b486e30dda1bac271847d07164224a418ee30a9617043e883c7020d0ace9a9810684f311d413c84d700064c8c271838b05b64224a41854b0a9a170406287d11a1a0f140834279a49e135c001932308ea138c23e838b0ca608442e085410a9615349b9821b0cde19cc3c2878b05661bb41fa8ee304f20f1c1ac44e3800611d478044d7800611d42fc44c7aa3606b2260c0d101a641e223ac5e308e9123e0688e2888eb17b40af8003264606b4858845d85b602e222cc5e3017110d606e85168843138c1e143eb8d061a1452c43638d0655f4b62435d8bc617b4a4443599d4258d2198c48300390c5626b8e5a860b39740cb912685cb3e4c76b81811bb5096612c8d5685b31c2c02e8e1d039a38fa02dc003058e3f0c16e827d048a14c402d42a381a603540678d6285370fac14d42a188fa0e2c329821722c10a7e9da89e5075e2922134c69904c219fa133c6ff0cad096612c8e9b060a3a6212dc1810306370211dcf3f1e261b0c79942158d86)) (q (ReplayFast.packedGroup 6 0x28b44858a729d6b1ab48ed92191b513a6634f86ab14c938360008a749baf55046d3809c9b573e5c6d3c13d299e04fa4dbc3571d69267e1ca8e98903716946eb405380a6206a23cc5bf133d11b623c846c8e431e3c70641e783ce369a32fc397136d10660448418883b477c8ab923686570cac20e43438e320d0a32ec65d1b5515b6392856c8cbb197c32e457d8e4215f24a5c0cf1295257e22d895e933f1a444cf4f778e0a41ba10ec21d063d3d3e7a795f09ec3550404e466d87ae28b21d0c3a10cd935866f081871ac13d7e07c832e85ef004417b81ea9eab03e494f4f4389064cda74ec5492a750b8617085629ba7374c74e8f889e6701e403b8652964f0f545934e75830239d219fc33f22513cb6ade81ee9c2b3ed43618fe68c0b18143618e149e1b43ac8728735212d3c2e09e8f9688e73f7c2398e969cb340dc1448e3688cf119c2328e5897972f2c7ef4f0780f226d26b1c2e11ac53c160b3816518b13c0603b925c8e771c4ca78873a9df350e40574ef38b861a54b224ec7806a00e4763433fa1360cfc81d4bcb97963d5a778ce1f2171169eac98d8888e7060c7ab446d8a4a11b4239858b0dc6169a6b1c43d0e16159228bc1451ac50a3e16d8516850f0a1c836902f051e38b2680c45b08c243da09ac1351a0112b629286f50abe53142c64419895a106219bd02d066e3c72777ced5030e3762771ceb926c1272607189c89dbf126c44041358a4a04d20f1c1e31666513c5a249dd93ba3f1276ec58d0b1e1cac22749fb8e9a27ea130c26104e219fa762c34b17fd042e29682fd02153ae637186e70b1d3ab66df8ead1ee539ae8478eaf03063daa4b9ced512e644aa72acb63058e339a70fc3571d71358e19c912884fb09f426884d51ca9118e70f8d63028e39aa0f9c1f31d8a447423190f89baf14946eb922e9db73b6c7fe84611fd53b6e232845f1fd93b3628281f388ca3b32061c1f303e2009c03980c284bb563c12e42a7a45e04d2070c0e1054e350a766c45f08ce43fa762c46108d243f2743c03500723b12737c70125e12ad61b58ab49b0339bc77081811b0127764ee8e868d7b18ac35e4e6d875239b2765c525296e2042680c76b1a02163a310c4650c6d04d60958129284204d214bc621052d079e1cc81e69d9308dc34b8f251f4619fa75cc35116ed3ad61a88b789d5b060475a4eab9d663dbc0c08dbc9d4f53a46dd840312fd3a860ab89829d3f56942b04e6d87320ec45c947238e4639b274ec1811d9d39b63548e6c9d3726e45bd4e998e260d5c17583d125aa521274acaff0136320a48cc919223d3a465d78b8d00862dea65ac2e9270232d2740c7631f1d385e70b8c589b733a045864db7902e1c3c5f7448f804e00946db81288547123c1518db89d1f26fc5744e8b857a2c02744c00f06fa3f8a742c00119913a0e322822d86a20f4c1164e278d1a17fc11186a91c4d3a0604d8c929ce30d5c1a88b7a9cdb077c1e982e906965772166c6a10c8a0b3272ec3b127dd396e1af8357213523b638f8c088b93000464042858b920a123fcc0d32c4d19b6112926b0ff248a48b888ec8ccf120c33683a10ccd393ea7a946b1b11379e6f388c69c93173c785879b11ea3e92722d2b3216d38fe33288f09c530d445e84e27a9961cba36dc6ab0db538861108bfe89430e842504e1784423052707d2fd05e11b6e0b584850b9e1b6a365d4df0d96025c23f91c69c1b00046684dff975e4ec457c46678d9e199a01dc16b0075362674b8d891fbd37c60a7929e9bb7376c86b81871dad248ea4484c311724aea01dc3cb0075220eb4d8c76861f0f2c18747798df21cda36ec71d0b96147c44145418a1a1502187c6f9061d1b6e1cc944323021de236ac3b11245199e36d86d50dba199c2dd4defa2c2481c0e6856e9bdb1d1c17587032891069e41681a69bcf22748ff95fc861f0bb41879598902b4774477879929791d0e2128b0d0c8656ca2b7c6990e850c3e32794a70ade207c49b422f8dfa5952116d2630da655d200bc6450e2a17fc3a386fd06ae0bac85b8de72bee23342908523105220541ba830f045e08b400b4de78dfa539a05ec2e9017937960b58ddf8ef6595a6e8c2f1066a14ea6dbc6911b6d373e1a593a29b9b0d441d486fd22bd370e3cd88e71e2110c629384309b6f10f438595ea9b6b4344794857321b5204eaf388130e1d08fe342823e8ccf1d1c3334da18c8a3c626ccc4250225193637c851f0c99364e173832e9b13061c6d14d83801e1d8c137464b877a192a3bcc3d1291a1de26bfce871b2606047a24d479fb6351c6cf430d808a0c3210ac21520d9202e07e880b01fd107eb1c88b9083d35de7a381931ddd2dbe5b78fe49adb15cc2b88ef299ff33fc7a4819f1db935ae70581971e8d358e70f8e8e9ab700d40198d76927f24fc7238f2b031e3dda49fc93f1c0606446fb4d57aa2a47ca216d0831bba3b6486d90bb085a1ec41ef4d258f6e4c92691ce491ef2063c79646179f1e3ce40c886169a37051c0a5814d1cd9343e0fb80292899045e0a5811699ff064c0cc8ef098cf3d5c70b81951fd130064818cfe8acf1a4c2b34b7581c656848d884a896df3d4c0c88efa96d31bac2af4aeb8e3a1c7c5174adb8d061a1c4fa4aad81c651aa4b6c96d14912a5637c93c693b30ea492f49cf93d628b450c95c914e118d6ae38a18853f) (q (ReplayFast.packedGroup 6 0x244e4e99152915322a46984877825204ac01688768b3b3ea42ce490f99de173467148a5816616447a146cd874a194436686d3264d21de03c843e812b25d460480951fb11b0e3618ef490af0c3c51847df82ce596c62d457d8dbe15f209dd5df02751ed62e98a5283cb1ed40f28fc10d120f7454a47b59f8a3eb20f2c1e514a51e8653c8a812cce2952375c8e90f3a1e82316d2a1244218b209dd541015a02bc04e802500e204ea312c597200d16d607d8d468b3b33942e68cf08a7b174cab445218bb2329a00cd5bd003114062c8894c868b2fac1108c30851b385c677421d991231cc6f38c9683f350ec45141e594b6514c52841cb94f2025637c939d11c6214c472886d0d0623ec177861909560bc402481f90a023f52009c5c70026072c6768a8f1932059c24181e519ee16746708729245e03e4957870d012907960b385d32785072e00985c70df2072c5418a5703ca4ad446e92292cce14f453d41e59522174ca29920322a2477c53d8a650a32494ca7c8a888397004c01140958dd602ca011c6f92d4a3252009c5c7043a0fac0098a8514b23e8c0118a7d0a4a1ca4408922f088203e495786f70e1a288c1ab8795151653e453381d12df6174485540238906173428f85b5111a222c430926110da208493388530046299c04a88c706da110443b8a8a804721b493086b700462a2c39387e9079228dc0d9c71706a204c4b39834480471c5c34e86450c4a13fc85b91c303b2110451189f50396597c011896a8027004c529853b150e06cc29e8a7683671be49ce88e310422394436890f122606cc54087e9079228c437c835127b206d47e9401380263e8a0d9d68d104a06ca009c6f9273a237491488e324ce004c0f2853d14a107962e6851f0e2e57f42da8a4d08fe597c4ff8a28802714c429e801282e328aca7c8a3282df0f5449b40138df24e7446e92292cce120c474879d02de004c2dd81730332064c5208857145e0cf41a881e480271be49ce88dd2452599c474879d0a321b5c290801314f21c9c517890b2d6629042438a1a82df16e40b1816f02e20a3229dc6f92cea28c2146cedb0b6a401c7f890010a42015c3da8e931b3e03e47b0421d8b8e14ec10e8c910d0a3e8c0d185250e522044917844101f24abc37b870d17860d5c3ca8ce929f232c4b7d84fb1f91068e66c8c1706a204c41ea8a0d0346316c0b1885716ce0b1c741840f19d220ec41c87270d624de405e8b0b2c622f0a0d1ccd90e2e0d4409883d5141a316c42b8b67058e3a0c2078ce9107620e441a87270d621bc441087df068a0a340d1485787e64fcc918421d8a76059c7d1821d10ae1494394922f01f2159438686eb17d9215e64485cd1ea62fb440dc1310b223bea10ec53b1f46167429e821c8f2b383c27f46eb86a20f541af8f451f8e206c9a98177010a277210ecc0f02ce0d441ea8a0d18a6087466f87270d624e945b082c7081e20ec41c9379017a2c0c4318bba843b271c4e587450c8a089c5b093a507e648ac37186eb1fce3f1c10e85648b3b059c2e685b71fe240047a9889109361f746cf818b2cf251ac1c9942f085114ee3ca8fa30df24e74474879d08562fa429e86f9273a23a43ce83b102d210ac47387db18122cac4ba89790366304c39393a502f22f640b2869b1e963d320d9c6f9273a238c42988e510da1a0c3a0869d0c8a23ec177861909560bc429d859d03f606ca412c6f9273a238c42987410d3a19146e882ee8f4310ac60c47958bf61e543c842318df24e74471885311ca21b446e86830e821a7432288fb05de1864b4684ab05e255dc88c814d009207ec0d882312b451e5629883430a7b1ca491780f90e164aba27fc7151f3d0d0e37c939d11ba48a40b385b711d21e74b4a86f9273a237491481670b6e23a43ce8483211a16e428c86d70a42004c1a1842b076200f45eb43438856302c39387e9090e0f244db853c80271be49ce88e310a6239493088fb0c323e7c178814d00250b260b385b7254216e42418c6c858700f44ea422ba6b246fc2db42278d46120c34285ff0c8a215c44e88a5239a49848ff8361104a22dc469908d044e08ac25586c50da21b7c29185210f2a0b0c16484ff06861e827eccbf529f2304a7ebd6751811206e07d810110353f560a68620918b174c4624daba83236aa221c16708864a8267cd38d19f13e768ef93bd14691b5636a80b29e873f5438f8f9d0daa32647d483ef02ce3d0a7cecf9d19ad1b562e986d49fab33bc67185cd27213f4e50e886313dd2efe5bd81df177d36a66d48fb89f8b3f0453f85cd150d3f062e985d914ed3ee65428a59248229f27dbd20906793eb65498a5b14fe2a1c93692110e021e6c51288e710c622644fb4fa98ba653827d1c7910bf5333e5168221147d300e0008cce9383300c4e08c469f3f1a7499c4f9d8bb24e424bec3b112f93e6e0008a729f3329d47cbc12f14713d265498a5b129229a2454c8a91a8d3bf67f38efd033e4042593c00107b22c9a799c3d1144d36a60ba88dd228247748f08da89c2b38547f04e1385d20d2c8e04e0b9bae25824bec17512fa237267fc47300de4a7a5b7ccff16dd37f62c5858d0e563ccc8d44d61a3d20db2454c1a11ac2382a135c26b115206640d08dfc915309ac7a981951c2509ae7f288a91e91038669d826b01c136ae94f95411b553e063b88001147e) (ReplayFast.packedGroup 6 0x1be451689eb048229c2251d39d152105a600985bf1f461dc40b485fb09460ec437c875511d21e743b8800108562ffa251c001198d127600085fa88d7599472e446785862d6a231cb6305870ec45a794bc82d33e8c00981690b7e1dc416185fb000231248638c04858716fc0b387710bf6300c0008c0506a20f54161944116b20b1c741840f199a20dc9c991ff2542328a161ccc103a3173440d8f5282d33e8c00981690ee216fc0e893830762397400088dd11d200f43ce842b17a907460b481790b7e059c3b885fb076239740008f5311ba173401e8c4082d31dc42df81d1288217ec00083b11cba2c9c47388e90fb61e7414a840b081a04341a48e1f12120ee429f8169153d07460b385bf05861dc42fd81d10b9a118c3b886b72416000465f8bfd15ee1be4120c351038d07463b881d10482118e0008c9e84831b843a594a309161f4435b8691125a13ac80284c5048201cc03888b903d61c9c3f49535070e182ca9d896088bb0d444a341d182ce07442db43ed82ce18b21f1c4450ed10f36929916f19e50e2e2e992532ca633ca1c4d39d26ee0edc5e089a116110e0e1f489450dfe196c331865086271bac72e42db8b663d5a164c167194a0b0e72e91bf25410a168e78e5c8457254490f41d18f36239c72e417182da05c46628cd727a6473c46f417192fa5a142ec86ff1fad05b636a811b82ce2312089c167045503ce34f86a519e503561f0816c80331a0c34f816723e1004e2e38fa30032004c21285590a8e155c06a872912aa046c408922f05ce0f24220812d01e629645428a8f146e120c1f5893710462164930849d09fe0744a7c8a8a81e70b2440884410df21d4447288e310b2498441080f309fe24dc0b881131451072e1cd82c281e724dc51a40d58026155c2a38fa3003203cc2fd842502f2047452c8a8514fa2924b2d8a8f0906173448b83eb1aba0f3c7bc888d1122299c42c926509464fac04b80d51445047608e813994ee290492d8c56823b047442b8a42823b147c2e6927114761be43278a2881e7004c2ab85470a623e8c00c85fb01e64b4408e81cb14b22a1453e8a8f14ce0744545848105090476358831281e71d2c35b80f308d6105c22887270fd2463c24393a50792047472682fb05fa4f341c1833d009625ac4b880b11aea181c16e964103b204e4553849482730b7409c836b11ca238c404882105220b6c51a8a7b27b2288216dc3590426173455140f38d6e597c277847f01620c4c0e58a8514fa2a3c51b8a8b0a3e17340988e8307aa06ac079833c8397072c53d8a5712662a0a0e5c2db121a072c52843138e4e463c31c8641274a4dfa16dc6f9273a237491487a1104a28c4b338a2885931a0c3448a56843b48dc4778799297106fe20e8f9c8377290c8e28a3082ff0f8c1f6413fa77a23c4477885323fe472c3688523110a56c423480571d2503862e980e0827327f49c540e18a762a0a024d2c900d100662e380130aae151c2ac85311f46006439485fb245e046c08e878112aa040c40884170e5215ac3a58137237601dc0388141027e0fd40708049015e10646bd40499d1a05fc1378d7f08ca0f141e181bb1af61e9c6b98f091abe363c7d0804903f618da070c3f50f0225543a594f9027206fcaa080af01c2504a09fc2fb06f200c4137808923a202ba08ec38902f1046e3f495471d95012e35b83cc803300640bc8fa30bf6004c2ab85470ab214c408d804b04d62dbc09f813d004a01c4060404ba5a205e43a5877f0dea4f3402584631c16375c04e8e8d02fe09bc0b083c3023a2594189845d1ae635b4310411b82f2155c2a38559023504e613780d50785046e6eb826f078a0f0c06a87e92a521bb448987a681ab1d2c3bf83f50dea01044ca8989082e597a00ccfa30bf6004c2ab85470ab204e40098fa30a6215642a385570bf6046c00c85470aae0e243f488b90b22156410e80d52a82577c6b489a1285e0b2c81840d5871203549d284e325a622a206ac7e90dda1df406a421d99da32dc6708cf30ba211147fc40d585b63f9480080d509f6087464840d587aa2fe200cc5fb07121fa445c85910a62133435b952909de006437680ed0fd203541c582c919da1734670438b86be0b2c7e3819f1dd90b264d089131e9e0e2a06ac7e9117203541af82cb1f99046e08d8139a4620b24233826b02722dba233ce4d1bae09ba164c74b0d6e0b243bf8e4d0dea573413782fd2a820f32164c6b70fd240cc45c867d2cbd046e08d83890e960b249d284e300ba4b4c0bb808511510b268fd958b0e961bb43be82c90276098499d42c98efa1bb43f491fb2b164b44164802305b7164416d857708ce17442eb84fb19050b6e96492bd05b60e2a233d1fb2b1615dc45489fb08ce0d7c49c903088cf268448986050c222402164cfe51a8e0e4c4fd86810eae237491482c907aa3fe45fa8c13088a30221c4c74b0efe418208dc74b099a1adc00c80ed05fa01748c7877f1172597c277867108fe19f41c483932a82463c45c859102c6046c23383c700460e4c2c8817511d21e7436182770c1e0e2a361c3930576104473885cd136d119e4d0891327de3d3c474879d2d460e2e77e8e15033e1b0c775411b81aa0d7c7e68e710b721e6c47393ee81ab3a4c800846306022684489811b08ce1f0c4288f4f01aa0e2c284466782d6199a4bad60504dd)))) (q (q (ReplayFast.packedGroup 6 0x17040838cc919de04743428db9161a0eb4167816907762f1408a818d0fb221643ff8253049e070c1248425112905a66ca8d3b1f65041e2fd810709f2120c0b394db111a224442c87dd22f60eec1de8168820f170c07985c102ce041c6d18f570ba2026c6528afd0a224ec41de8e4e82d353544078ab6820f041c08ec697077a1922083d5ab15f903ceac994232b4103062d38472812b0a646354023951628dc7418a8e802705a40608023002602542f282a901e64c8c9c18153027a041c03c80771242194c2df9015227e175c0d140f38a1a48d4083811d150a2924b2d80f2834728ac45e8a3c82d3008c04a80130bca34341b484472646068c0b490130ba229945158e8314c5068e9918d0d06d2111c91a901302d2173453d8a791d0628ba0b4ca81150628c46d68a84818303040bc4139945e29ac0218a40820f04e453e40c18026179404a8d0d037e16448d492dd123e4f9426b40238046025400985e5020e030408385e50b8e24840b481a3257208720d1d23f07ea09aa0b4d3231a1a48fc0b441078bca4c8c8fd817902fe34341188079089e09e42c88729123e4d4c0834169813a03e40b4813d0dc63b2a060c5bf0a2a129c25a84b7034648fc060808d056d06ee2928810834737c404e4107a64614ac8b292dd27ca041a0b4c0f9027a04dc23689808047025400985e528c248d4286850f004605a46488ced0d0a068a0b4d461246a1adc991816902ce06ec67081d1184106ee0b38745079206ec64489c71396337c5b08227181d06ee2e6821d2b2647ecade9353012616d40184023a64613e401181bb02d30fcc0b441bb837611ac60a41bb88ce118c30c882517d105a60bc821c8047171c2988343004503ce2e68f94813311ec1474095812a026400985e503760a140b482950bca13e407985c6852b1794286816982d232c2079c52528fa32446768ce901e61a14322930b116e22cc8e691412cde0f343e38441033240546fe8f56850b004c04a85e50b3a404a0ddc095013233c20b8d05104f105a62ed9012826b176c29040958132004c2f284f902d202542df84b102e22a0c5368a870d0652e4472886d2616190c3228a810e564e3c09a873082e3004c2f28099012a12c40b8835f1ce23f420b8c50d09f21be40dd828511ca2374436914102e232bc45d8c1482e31a0c0b8930a850b4e741c4828c837733bc65986830d424e74472886d0d8a05c6321938e812b025404c8a830a762a1a04ac5c702e205a404c80130bca0a54a3e85250a6215ac04a8c8f19ce305434481ba812b133404a82852bcd0a564908231055203e423689af253d025604a8be882e305c42e3423182fe46a413c417182d2026400984f9192633bc34486f90c324ad467588e528fa21644368cb323da56043a1836c82d3026400985e502d216fc2868171150629dc5368a8714c21a0c37f94f282e305c41184169813205a414a8a830d3e29dc38e89ad148628c41eb8da9075e13aa14ac16901322a1a0b4c1690026179414a42c981c24cf46c442958e2608741ee8815114908766d582a8837f0a8413c41698026179472e9013201223a43ce81690ae63bfc6d385911ea9038680980e11dfd05fe06e92bc81c3067c7f4409981320384549801302fe16fc2868a731c92299a0bfc013151e1a7c0df856b0bca13e42e38a5907d614c4241821d14ce173c8b788f311de21648ff817f2b010876547869f09f251f454586450d8a22cc8a0838a837f29f47dc8f850a1a299a0bfd1b9225a16e4291846102c6015c15480f91db1038604c801301c216fc28684a7096a0b2474c81bf2622173c38996ff02fe28f20dfca710ff62972070c4e10132004c2e3829501c21c4c0df821d14ad0a5627c8a5b1522138c53482950e561be47a484a3141e239435a85d1047d138e27c947d0529138604c80130bca3f14809417f8e9a29745328a2b0dfe52e497888e302fe4dc411e8a630d6a19fa164ca7514d2138c548429594b62a4430c8a8c8133004c14a850d0132179427082c8852b0a5404c80130bca05e40b3855702ce49f41fc8f7a8aaf31a42a3c3cf27cd14661fc8f78852b0a5400985e509c3174c80942958132171c00985e5052a0b2665d85d120250a560b38c9d0e9a17942888cf720263d5c2ce95930a4a51f46d18cf50136191458a9015046e37f434984e0813305b400980990a1a16fc2f284b107624fbc47387db05920a5408687308483059c950409980260264120449d82ce174c1ee8f78848317940bc83f904d655047aa8b6e813305b404c80130bca0ec472e88dd2452059c9508fdf17f60f549cb4231995a404a04cc16d013106ee37c83d70762484a04cc0130b8e17941b481bb0a4a53e41d88e5d02ce239c7ef87db272e0a540c583d5006a2fbc0598c1f0906026411841bb9cba237447492290f3a05a4b33969882d310ac6084013802616fc0b48241150a29b40dd8771093906ee2df8a6d150e06ec28c88dd22820f749a6920f11be2984540939314ed146644c93b309d727bc1d589a1143909060b480130b7e3e8c3b882411f3617ea19ec7150599090600985bf02d23e8c1208f810bf509067d18169002616fc12087710b7e17ec37c80010679138e34184c58ba224d219eca5d14e2174434194b910d6239428c851f10c229aca208811067a11043b442418d6e482c2fd87710002) (q (ReplayFast.packedGroup 6 0x4e7415488dd02c64504462838a8853550416444078d3e59d436889a887d72a4453d8a711a822a0a1e6c5cd0bae32ba1c5d64d18110e262e985d919ad0d0e2c39176826b32b409a85d3195909ce1d58272864317342e88bf284cf0ba41d5826683d30eac5ce40538a5a07a40294303875e189a16dccc518b2010c60a42b7ad562caa14cc9a117710a562e685d1193d0a3e36b9336850b174c825879b11ea59b2141ce211885094e5518282849329c45168e8314dd091ea278a10843b190c32296a882d326fc54d8e8e80270b1c54f40078026001c0b4818c83a32b4c9d88b8a831b06340e88a430b822b5c53641d182f21e3c583818d0b82310c3c79383165e31320c6c5c30b8208740c68a4f1476010c514418d843a170c2e0818d03a20ab44c9886711221f940b9878f270609249d88a11048e286a124c17313c627b4123c5cd1da507463c78a27270629042e6904b1116499c2bd418d947e0f3c0b9878f270629ac0e885cd27620632113c2cf074108760b381790f1e3d5a0b4c01302d2001a0e8ca4f143228b4535851f0b9a4f6477b91ca82d308c43c7811d029e05a416e81d1150628745188aa3049107462e1878f02d217040e8811d04620b74123814f043a089c15e8a15145209261a586c884631e3c68642278b8617043c7811d029e05a40e8821d044e091c16e835f06ae0af47d842278f1e288450882271f6e1c9c50f86fb2ca9089e34684830e8a186c3538a1e843b1e3c08e89e113c61c0c174834b043a3434123421d87aa14743a294e30d4e27c20e8c78f023a053c5388a4f14da2864516868509061d141ea834b03a20fcc4d2810e83a327ac5168a19048e1a8c30d8a6f0e4e1ac4ae886430dfa57ea0b4c5c10b861e3c08e814f043a089c118824902d207446478be9059e0f54387834b102e20e420341d1822a04740a78249282e1f643eb87ff102e1cbc3878b2b03a24fc20b4c2490e922f045ce8b7b059e026c1ea81690ece4e5c0b193f105ba2c6c6c883030d7e1ac45df423195622b0c1ea8e12844f331457c8c79175e0b3c04d8249044e058c9f882dd17fe36441a580af28723ec2113c09b0d0a20041118d0d16a908762e085c302ce1e3c08e814f1eae074634787050129063652789eb09064db49a1415990ce27da04ad1fb2b7a58ca003c0130b8617040038179012a06340ac8a43289e28c20acc5870ba605640b9851882b328ec0ac8a3e831b02540bc85c30b8206343b181d1043a31643898c2d07ba1a143e38c3b11e623dc56a886d0f3a340c5c688c90f4e08cc321891d167908761cc899083a3174cb1d418d812a0f748bb40958b86170404a8a4b14b62a1c53a8e0d055a219ca23409582f2170c2e080950ec63a14000816718960e647a3409582f2025416d8c34812b02546648c5d073216cc1e7932b287a04a6175811529fd02560bc8167012a4ec4094851d29b622443ee880f172a04fe01d8b828253151c6254095812a1474a6d88910fba44e456e80f380762b2a04acc4b15fa0f3c99540078026170c2e0809501e61d6c3af85e51c1a1d8c00387b514ae293c52983dd2cda147438986fb11de19748ff82e703a24e9a003c3dd025204fc5418a6d0e261f1c47988f110b2212442989a1000e287453b90b704a6190c5308d9903b504fe1ee85d3031a120c11b869f2cda4c2447791ff209616e40b19631145a505409f412987ba04a45418a6d13de1a1416787130f8e100447988f10c861914436884910a6001c540908b29ed04a61ee85d3031a120c094966d05ea23bc8ff85b903a3058c93a40f3812a004c2e1811d029e03cc0e88a5713ce2854ae48a2883a3170408e814f03a22a0c4f78a1d2b9228c20bdc17b0f8d07461ee85d30252063653881598e26411a094c69f2cda23bc8ff904b143227ac31a8357020f0b3c4a040f3802617040a78f99012b004c2e185c101e6041c3ad875f0bca1d8c2e48129012a323c1ee87c711ee26843ce8d03173902562e9816703a21984af188ab11de47fc9d38c7704a60252094c159191e04a457241598ec6174c0b381592bbe3d4a0acc5d302ce351c7a9815928de44dc21441078b8617043a4811d029e45ec3b28107031a323c63c8b9d15ca045461d8e970e221fd2083c10719250636113917a829f0eec8bd4107990245ec1dd8ba3101e36dc3eb40f38026170c2e0810701e61d6c3af85e50ec608740a789a1046e50540c68bc1050a33120c6c3dd0f8e23dc3ce8d03175e06345da825304622e9a142c11526f508c627d85db200106362ec8624829f5734118832122762c24190913b07ba06343e388f311e22124429800715fe053c2c6954b08e22ef40ed872b15e218ac2ed823e84a72ef411b874909de46b4a51895d071e5b947644231abd658cc43b802923f602b4137414f85ea03e448492dd12e903ce0838013046217042e1917b077a1d941dd8767029e2f046628b09022a026c07985fa829f0f747f4935304a60a140a782a8850b3a5c67f81151f860b3c558425395f204a63898c3a81e7170c2e080f304a600ac0948d7084a757ac43b8d7084930ea41d68ab0831b063457c4231843a041a113c16707ba4e5a10ec48303a3174c0b385b90f3623d42e996532781041e00985c30b82041c3b180010e4207444d08bb307520d5c1af95b683a32bf40c6c3ad01360b3c0b441078b86) (ReplayFast.packedGroup 6 0x1be416383628d9f414c0fdc14503f519c687184d321c119a633488b30eed018e1eb909680c3018c03081ac8c3b1c2c9b0427d84fa444a2edc5db0ba233c22d5c5db0ba630e223bc78f264502de9df847d241a084439586b3016e51f495d85ab1a6e01f427684ef08ee19c405d88a700221b9c30e46cb85ba2aa426046c98f1e1db2361c2bd13e51a9e7458b5e8d1b0b1c21b468193da588452046618a1a248a32fc39b0762289a32bc48b0cad17562ea88368cbb1c344c486f48caf1a6433f4651a8f202f4471464f80020922228d62508a1192634290b723ea0db231bc9bb0c6b18d47368a488c6b39b41d5839b142518b635f8d8c8c4f370cb3341af890a06ba312c8e7279516f634f8687059e089433483970cbe22cc36541af873605cc0d783cf11ba233cb62882f0da216f230dc49b0ff118462c68eb90a4a532447044ad87ba0f3c61a428d895a1c1c2e092f90c22186c67783dd10820e4c347872b051a02cc6738535241e38fc5e0460581f21632256c5c110820e4c308862502764be407c858d0882170438385250dda1d2425684cd0e2218141ee91dd11e623dc930879d09fe102c1a88fd88c4b4be430dc0f9245d1846394881c8c0b18145e2868f0e0e306454383d50752340c33288388c0b33544d84603840a082436341078c06041c51289e111fa2842083c3570c0a28ac51c89e30d420f7408346058cca22dc478931514b629a484589f68c0702cc5328a91144238fc45d45fba89e02ca020c087008117ae16e84c083cb027407c81e48b930eecae68697265a58c476186568b0b4d24a0587292949148e2918585249d11b61e8846c86631a2419845b58dc62da22d9c465230d07ee0fd833b2251169e5298173147515466998a870ba229a2274cbb50bb22f12260d081085f10bc83e85e31f8510be2178f13009e16540038151235210bc789804f0b2a001c7b29083085e3c4c0a88197293a38b2217cfc3085e3d940c99082885f10bc716819d210510be840842f24de0364a838ea51a6a528c6d8812d0bc605e4841858d1a1a3f140c3819f20d20df4836442fa4de0364a838ea5028616cc69a94a31b621304ab785b50aa210bc8389079008e13a484190810bc605e483e892d0ae618843038611210a080c80e45518a62420421790710b66178c841907d0bd6420cadd8ea520f234d406c94a324de55bc6d886bb099a13042a884972c4655922a8c4650ae603bc0a18035008e1414b1388690f9a04cc1a9919720c510be21285fb085e1fcc2f19080885f17ec75281430b6641e42e48d350c0610bca518db1098242042f190830b4e41f2217c5b320f2180c2e4845f0aa210ba301c4cd2ade38b426a90828bf717ec841442f8a0a21a4421842e8bf75b3c2f5c19d1c59172624b849b265236c22dcc55513ed16d669a8033294636c22d9c5e72101169e2b9888089a3134471c90ab09a6429a268c5a71c66134471a45a789aa3df20b8c1711e3515ee5c1812f176515de2e0878f26050c0e345830284cf1c9413344a38b9a128a2bac3ad074e0dac511455787ba23022a5c5b318b9151e712833b1bf514ee65f9235194114b604391888a4752946aa4521a46a000c28cc0070bed13ae34592e110060942169d26911ed06be8b88173079e1dec6d241a7873608a40d786cf0da60b4c0d3438b8ffe21b41c544e38d3a3682270c173171e05ba26bc39507a20d2ca2c44b787520d2c21344b594a212d464584a319121c4c6438c3b07ba2b8c3e388ef11ee47fc3ce84b71a0612e45cd44b7896a322c2518c890b82320c9eb8c76896b128c644878f096a30ac5f383d5023a2b8c25b8b492646321446d8c86896f128c644878f096a30ac08e8ae317ce20cc1f98b9b0f0e321437e9655190d12d62518c890f1e49fc44144a38946321a253c3d50179128e52886f907625b14474879d2d2911ee37c87131a3911ce38083ab0eaa0fbc474879d22d911c600385f488db0e5ca16446b87b24922063d33125b2031a233c8e90f3a23943ff825113be1022231ca33008629ba223c51f0b9a369221bca0729ca111c50584298d06072a203c02d108d04ee93f85c10b4a17bc3c7813b1f8a402a1c5c8970687070c21b413b86861e3c2f785eb0b8216941c584070b2a324c6778cdb0e2e10a45e284b9161a04ec89d86030776154c0bc8d8288530ea41ab914b119a235c414879d26ae104462e82cf0c2a2c32203c3430f1e17bc2e085a50b2a402c2ec838907ba1c4c3e38c3b11e22bfc42984b922962ed21c5c78f0bde17042d292cd026a402a1a1c78f0bde17042d28167201604d42e985cd259a3d440bc861502762c149538c8a85ff055c0a88ee285930ebc98e82cf244908e637286ef0ac508d611c82348567384480581971ea107967498de1032e39da0b8c5750ae6429a089c5b31496059c62e4019800e00640b8800300f652048b980b28033001c0b88595249e0aa413c82ff12c6528c164834307d600640894171800e16fc2a5854f0716493c0f28d0d055209e40b8800d25a650bc159946083cb1d3c0f282a9085209e21c5c007249e0e2a107c20f055d0e2e0bc82a882e305c415443898712243a00cc019071629fc66d83b107aa4e621c5c1311dfd0066b3a84070dfe0062089c683071628e4608811318310066b428a6b003232f21c5c38b17fe046c516438b8dfe))) (q (ReplayFast.packedGroup 6 0x38440d0900a83c726f4af140a7892e029c2bf81e3077a365c2e2800108d9078e053835f2ad20fe43a489b10a9605e47b68f6903c60f54a5083cf0ba22f4a053c66d0afe0fe421c85c50726029c0bc849d0b561df474d44398cda15fc24b846d0efa1a7c3898bf71d210a9e09d942084d31dac15340a78e9252841de8ef30d2e122c05282690d66028c053826d0b862454981875d0872580c8ea88a300ee06b43da454b82ce152a3ecc13b100d1ed61fd81b68f4304bc60c4695872a37b213dc09704f511b623683d30d2a1e8470f87b5180e15ec1d484271072205c42994331b9a56c40e195ee8f6b387c1af878f17921b8c3da8d9724121f4600985ea8f6b0efc0bc81671edd1e865e78a748e1320e4213469588da0f4c38686950776157234ac7090f1e5b4a2dec16513ae0f3c41f446d87a6170c3a4873d0f4216f423684b917121a5458c94a1174a286436d83be8d2b1c4c34f82c7288a20f22dec5c30d2a16f45c4870d0aba0e4c47e8bd488db11b456847a187ba1f1c47b879d1a06333a39ec5c30d2a359c8fb873d059e27ac557877d87ba1f1c8a18d028e7b170c420869f07261c4c41e43d398fa07e46408be50e3e1cf41e98ae11876293a1e9c3d318fe1aae1de917b0bca47da1e9cbe518fa07e464095e711de1e643419359149d07e663e877b18ee07e43c78c7f0d562e645f2830f0efa30a41f98b470d460f4a355c1f90f1e1aac63f477d83f21e3c63f86f90ef631dc63e835107aa0c3c0da96a1185107e6991877d0ef6054c63e8c7718f619145f281f9259d1df65f283510efa31f43bd8c7700062f940988f23281604f400389210bf91df663e877b18ee1d2c8b486e317ca14842c292de8e770fcc1ea909a8d5731f43bd8c7728f21cec47143d387a61aaa3bdc77b099a31f43be8c7f0f1e4ae41df8b470ba258623becc7d0d061df4614839b0eae23a43ce832717c91df663e877b0d4251045a383d917ca1aae63e82c70df21a0c1a887191b9e06d494c86ab17311dee63e8c6b246a551c3c783c918fe1be41df877b18520fcc5f28b4706a2373c0da8b9913422b823bdcc7d0d060e6c0b9969d25951cf66148be506a22834527473b90424f645f246ab8c861e9c57046698d3e19a22bfc4b90bca4ec2236c221157d0efe355828394da0a0c2bf8baf077e11b457c457f85060e4c1118c43096f0d5c1e7948726ad11b666282230e76310a141c28319922ffc2368af906a2088c621890b198e1e3c6ff93b114da05e41ca835f02ca3d9a236c2231886588466242838506088e536846d19921c4c25b8b55212223dc3ce83db044644f457c42239342088a236c6ab0446053e3c7814e8447088c5d7873d199211b466383a906ae4b04364878f023a31e457c809b06be50346d9446d896e2d541ec8baf0e020ed43a78d0308d620dc57c87990afe11b239ec713096e2d545d783a91d8a259a111c4b716aa0e4c1118cc90e7a2ebc389835712cd1cf61118cc9096e2d541dd83b9198e2be4389941a8e47094c2f54223896e2d545ff87190446331c37c846b15f21cf46624223896e2d541dd83bd175e2be415e82230e4611dc66144b7896e332411886ab8d56331a25bcbff14da331438f8c3b2bce2be447b879d134212da3b4c3ab27b24a8c7884751a65a5b1a355c6ab19891cf61a886830df21a8c1638dcf2532592c5d744ab8d061be44638445113a47343ca8799116e5b1420284aa8e7758845ff46ab8d061be43a888e90f3a2ffc2158a6c8d4b0da41f4816502f23dea2e4c70d0b924ec225bc4b7175d15fe2bf866d8b8647da2bfc9a1198e2ffc5d796b5198911b66638f1118f109262d2846d14ea16541248a3f0afe29bc33692b9145a1e3cacc8a728cdb29c421b82c710ca28643368a730f1e4ec42f5466d8d3a0e6c6d0457f88ee29ccacc8a2c849316942368a7514e21ca42ca9441086e0924321864514de11dc3f4863914e615fc516848714320f24328424994e228b4124835108ee1cf45398c4511a511b62d285950e2619b42368ccf0d4a232c8a091db241e29bc35580b714b91a96389914b0ef2286429a8a7288db169433687130b2a190c35291db0e7623c447b8a7310a61e748a58a190a6a28fc538846d0ed11cee2d286f90c861a942ca96830e751a9635286ab14de4efc52e47698f4e27aa05bc44b016d19ce33b867301ba401229ac3bb0a6a1d7e8bd85e58bca17a42f084708eb75634132465d858e1302026c04d0cb91d0e0268dee8a4301342904471809a11c228cc04d0a3108d602682348033013400c4007809a001a025c04d00950ece02683b28e6301346b142e1809a0b820e0c04d03810b6602682d88e5f01347d74725809a366a390c04d1a6d090e02682428adf01342b7471d809a556223cc04d08f110ee026843a886701342194513809a144a388c04d130d1c3e026884c8c0701344bd44fd809a25da177c04d12dd0a06026896a83c301344b44031809a00c203ec04d00f906c61a88a2e81831be4341875111c6214c472886d24c217fc34e864505de23ec38a84ab05e2030430186c5029a11fcad188710fe20a040d881e081831a743228f9f26361b12030c16b0d064d6446e922922e2377a027c0c1201d0136030804d009e13f2377c36f2aad03ae34f80ea8dd744b48d791168dcb3cd40c78e5e8dab1c7469f43638736) (q (ReplayFast.packedGroup 6 0x29ec316927f14f612dc316c5e5058e0f6c3e388f710821e741c989ab145d12de5358a7b04fe0b1c1ed84c105ba4f9425b8a1b145e3ad4575924b05d20d2c4788d45128629da0e3c771038e0ef436446298d6e482a304c68313a915de8b89297045f27b40e3ca7d14fe1be411788e31042214c0e38a41145e06c4ad882ed07961c64178864306824ea453c41c794fa28bc4d08a1b1b9e071c21b422f8d0651e43ab8a1b0736268452041c7838e29f42bb89ed0f1e0fcc4198787143629e41178a2e838f15dc4f686f9145e06c40e345778d5629f4253c4a714fe12dc50d83ab08f60f5c51744a78df20fcc9968a1b28f20d5c471885305e229e42538a2e896f2684b78439d8c221dac30e437b8bce001a17fc39d096d0a3e2e69182851b02dca7c4107851e4d42015c13b0056041c21e8560820f00ac0ab96ed08f100ae30a8c632c6e1c1c3a481070ed63a840ab81230dda06b401589db00e6036498181d70ec21e3c8ea96030c5e18a495f867f06f60bfc09a960d0c12348c201862c820f1854a068c6305fe1c1c3ec84fd0d1e0e4ca66828d026a146c083428d8d1e53343ec84fd07261854631963705fe583414681f91f8a313c82f943713ed0a3630a8c630d1e5334a0696371b760a3463185770c5e14f428d462f98c615dc30a82ff0e0e1d2431742ff8e0e04ec29292f905fe1dac0918611035a47e4015807301ce0364acb925c851b0d7c38387491ce20a3431686491b7618be75081570e5a06b403980e701b226d48ea862f09dd1926966940c8c5b04d485a448386ae2782147d24f01f2522a141c52905fa1bd20fcc35106ae2842087c5350026043c6688bb129622764538410f80260a0c0878705077a1d145e481f9090629c457d823116ae11dc7138cca821f1e3c1af8e1f021e004c08e8bb116ae0b7457d82bd20aa0ea4538401380260ef4147858b8bca2102147c11d0027004c0a7828f092e11b2147c68f0e0a004c04a858b0f1e4fc2009c2830a6a004c57e8bb314ea11b416783ad06ae059c20887d52271004e29a828306be387c324862d0e0a004c8db828f07a5004e29a89cf06be387c009868f0e0a1d242f2866d1f9654046dd954d01be009c04381ad0d6a3c02336c5350d1e1c1439e80948c9344dc8588fd10c6b17947e5462d8a6a273c34787050982179439e862c80270b74009968707fa415a316c095056a3ef4a8094e88b171e3c3e844e9891624b2147c4830d3e0b3c4f585d307ba078c0b3828e854f3bbc86942738ba613a20d9c2a72a02001a03dc58b00f609cc302878f0366314a302c5e5093906ce03d858b0c0905be1ea813102de1b7c0d946058f1e29240bc8c5b0fbe1794300c5cd1f1d162e03d82730df2179424e858b0c0224cc2b68bd88c0357fc52142738ee201ec000807b0f1e2f54624856d147d05d61398b8902ea164e32888e31ee229120e8c689127501ee2c9930303a215ac2e0817900f6502c2f1860517b22f5451381670c011816ae983bf0b2e22c203dc0070006493c03d948101660d445d645cb86be3bc22b6c6f90ad9164e2c981d10a3e125c2e685cb17be29240b38cf911221f9476945cb926607422c9cc5b0df22f64521856dacca4ad20e8c56d2572314c0e8927f1881074695c8c4d0d721d2c28e8a4102f2059c84688910fba164c122880f03a1164e5208167092e2b4c04d868f0c5915b637c92b5257215b45eb458b97ae4dac2b6c8e90f3a10ac520449d8a4a169439495a70c39106e5ef835118a604c45c9835f0dfa15b468382cd81f2493c4a79362814f2cf41668b45014e2cec21b859302ce1b52166c2cd1672029c59d8771000210dc0bc85cd28a90b365a082cd014e2cec38b843708362d142ec9315187623bc54c87990afe52f45a1441b893a2d0c3c785430835127621b86f907625b14474879d08562c8219ac1670b6d0b3658b8335168a2cf41668b39168212743c7858b168512765a080a7066a2d141668b39162e0d5c20d85430939162e0538b3b0e2e0eaca3c862711c62cd44298e44893b2d0c1d583c32126435ca1c919700310b3658b8357014e2cec85188cd10de0b3219ac3351679106e2d58a98866b029c59d85cb162e0d5c37e8b410d3e4ccc46a88f10c86214c8518b392512490459a42cd8f5610da053c2cd1686029c5a28729103a2ce437d8b4108ee291432285ff167a14743a2878f164259544ab8a9927622c5a053c41b066a2d043b882cd168612745a08a450c8a21b438987710eee2a642bf8b17086e19240538b3488371cac19a8b410e260b345a18749083623cc478886d102e214c59e8e491672170429292f90e0e043437a82e72502210459a839306321a141b68b1722960d5c399831088370cd43898c5f16790cd61668b430ad62cdc19a8a4515be1cac9c9947d0896483405b858b0836004444a4335866a2d0224ec8f30b261f1a19ac2cd16860cd459c92f902762cf434f87130ba61dcc4799261252611043024335967a1bec3228b21093a20c438d833519190b36166877116820ffc32186350b2611ea166cb410df22d141668b390a4a19b42d2881108821e5452283f50fd10b365a287290f162cdc0008b410df24c8c522939d0e2a2d0434188e524c221b41668935167918d63a78635075e1e9c54c466d86a22c822d5c2cf0bd5152e22088ae893b0f5459044399d12) (ReplayFast.packedGroup 6 0x17a46a541bd882e555430394630c6606f4781867e845f1c3429141c7a132067471840eb805a4d22050c7b90141026635086f90d0602640e3822f06d65b14472886110da1b14321864501d654944f8422f8d421be402c952513ce08bc321864513e21ac431c938f25124b4433c89ea845f1be4a9286830d8a22dc42995b113c5071ea9289f681331a8437c868300b202640e3964b045e1b120e3d64b038d07563a5870d0eb658c20e3c6a10df21a0c36288b7116a22cc3cc885b2d8a0e4c42986f92b620e6c18b865f125e137421b40998d421be43418099038e1b1445b88b510a61e64ad894791421071e32286430d42071c508947911ca21840758a32838f1be434181c7086e213c45a87992739071e32186a10df21ae40e380eb10ba1e64a5396c528f2284c1c987111429071e3228643143e2954a3c928911ba29bc23192292bfa19e40e38a4481d7121431c84410ba2136204cca25075623e40ea8f9880b3127402c86a104420264075823f046a1be4a928a7513ee0c6c32187a71f2d08fe350868524061be43898575017a5a2c50e89a1148503ae5498a850d0a1a8438985cf01d6317c479886d11e22084240886109b21104362864515161b14321817b058e27d421b8a370f4e18f41eb8bc7144508d604c86f900b21a8424e868503aa0db4117c8b710a656c451c41d58df254944fb86430e161a4c3d38a2528f20eac4718665147105be14d81310bae11142be4099813214c41108059093a05bc117871503aa11042228a7d049206ea117c49d00b2088404c816f0ee21a8434286450e2a1be40ea836d0882111445b88530ef21654a9281bb045d075634286451f3e21cc1b6416f8d4205bc0ea8a8b0df254944f886f9129210dca2083f3094e4cb45198769143d075639386b10fd24e941e48437016a120435082c72c0e22cc402885b05224b9c26d416f86ee075421b86b9046a1c9c99186050aee175c11f882310f223940b7839b1e2105be0b78a36846b2a2c4858a3283ab1a840ea8363151507563a587270d621fa41e482c704521d1c24086a10d0a262c37888b5116620b442a8361100a1774149839313760a7c0ec869310c607543208425082e1e8c24f823504f50dde524807b0df2252421b4099844213ec04c431b8d0a35849b44099893a016411083770ee253ec110849d00b20ddc37d809926d2186446e8a812452133c5ed894914f24ae421b40998442125c24e831b1516448c322809922650dde53986f90c3229bc3f48949086e28b448583f300f50c6e3b88f9a844308843af884084431c1411087670636177ca828006863708842e087630726016424e831b224e0ddc2e883be86ef1d8c1c9847706ee000c48c85970aee12dc686843686ef1d8c95c8437058e10bcb0082dc8637016424086a1093a0c6c1bb883b0b820dec4fb82cf0f5210421bdd3d512b10c6e24086a104a20ddc479422186360da41bd8221080215fc4cf8a10880305ec2aa431b86360dee30a930286370e4c0bd825111e21a3c18d89e50776278433289e286371a3c2bf864b1426199451341a38bbe0dea05ec9ef02f62a1a02cc05914d2100402c853514ce29a42bf85ab142d016629a8a67093a1a140d18a2b00b2172450b831b07920fcc21b884f1d0622dc05e8a6286371dc430a925480b328ac1a88059093a27a44e882cf0635068e29a8a67147a068c51540598a6a299c34f8a6900b21c9c35185430c2a3eda2a1ca2b0a6a299c34f8a69147a068e0d196210a8627a229ac6850df214d4534862d0cc61a8c02c84370e4e4e945158a3d07365712316c62d093a1be434286c5116e214cad88a2a8c5b127437c952513d21a1429a8a690c8619143d38a63142e1fa41e48651145514d637c869f0e2605ec12885752d1627a44798a17147a0ee411b94ba89f7125c2e3449d8c5a13ec53084fb11ca498424e8a5f11ba48a4b33449d89f6192453485350e9e125c27c86690d021794000849d14b91a062f993230b8e298c292881109ff110427f466989f6192453485350b2a092447d80012646298a324c3db0c5b4dac29a457587b651e229ac4fb14ce14d450b85750b571c4c0bd825113d223c440b8853216e190c382948f0386206451e93d50bca192a2bac4fb0c2a29a42ba8543023a068a2bac9e90b5645ec11883c08a6b13ec53385350c2a29a49d889e9059e16ac419807b29b228aa29ac4fb14ce15fc200c17b13d10f6e46e914104a31a7caf195e7146105ee34382cf0e2605ec334840107ae0f6c316843682f715d432488fd0aea190c3898687059e1a7c8ea81c302f63ccc8ed88f30ffe09441128a2682f715d416786810a6a07e41ee817a8d0315d4324c39322f6162c2bac2cf048a1dc43c884c1226e19242ba83510fee19b68588fd08c93091414f88fd1e6611ec51b4575859e1dc43c884c1048a19b43248575078e49340fc90928cdb0f2451b83af08f5192612287710f2216acaeb8393146e18be1ee847a8c5b0ffc51b8a270d0e0b3c38984010792515c34382cf0e2624c445b8853216e284230ac78f0bca3834b6a8535144a0d5c3838a910c2a27dc16783a70d1e28e4332883915cd182634e92988aef29ec09cc1392de2290453e86090aee28ba09cca7b2de229fc51781390a861a0225bca7b04fe12dc53f878f058e130416e93b11436219408e8a40896f))))) (q (q (q (ReplayFast.packedGroup 6 0x69e28f85cd09c1060e5108771045903de07b8a2100b228540c181a71446170c98141a79442060c95c843701ee287450b87710d06069c1168a12830703dc3b885e500022864124839c81ef04e450e80f7142a288c5108685246a1dc40e58a13288210dc35182c700861e3209cc78f246903de91a878f143a551c1e49235144603dc509817303ea278444d92cd143103deaa3848b0306287c511862928820dac1e3828305ba10dc50895cd03be40a2021ca250e96190c3228a1f0d621c9c31d863903b20cdc21b8a1101ee1c641a88a130086588417683cb143227841a092891af6207c50a847f23fe01642258139051e287219bc643144a191450f87270d620cdc31d40f7944a191407b8a1e866f07e4508827f0022475451180010df21e4c50c8e1d13c108b6512822d0c8a287c3c3872707e63edc1af81f9066d08b65128a11045a287c3c3872707e63edc1af8351066f0b1c26093e50cd908b65128a1106be0d44116873b086d0cce52c8059151d0ca632095bf0c750a7614e82dc8643059c2e996bc86370fe435242e9844a16f214dc2dd05061302149ca570523279c0bd8a5a850710dc34686c284e7340488084572221097e3b88272835f17440d74061874a01820b8c3590d4d04b6096817084af1dc42c342439d120be202dc15d00b50106ac6804084731d2c2c242358cf619ca108c74d0505060e9df920d0422112c05b86b309ee0aac0f5872b22ca01c4a8f40158296060c00a4017872a005a10fc15d09e1082611c8e9e8407097c5ba42018a8e38f20fdced7060e42e2099c337026507de2df843d240a1a449b9851283eb1a643a586e129461794b22415d80da0574a518d151aa206646ac41bd87ba044a0aec06d2322528a08cc5a50c2101962fa85f90efe0192036c11900da03e418a41338266410209bc7c90b6504ce19b8f2b0676425a08cd6d900d9034e0b28d2e80db146c007806d0196064c067ce7303023612036c00f01b206b40078e7d1b1604640ae8dbb030e3ab406980cf00d90466007815f1ba6054477285731f1d033e03b820504023d8c0678f5881a7034c7c185f11f2501b60a0800f02a23b9473e8d8b00da03bc09987cf0232011c0af8dd302ba36ec0c38ead0066036489487352952119422d8f911b923e0c2a6860b043e17c4273946903ee0cccaa58421247e009c01286b5048504660078e7d02a23b94077815f1ba605746dd814100ee362c0c38ead00da00cc08c8f59019e53a406882050a3615cc894873508c23e443078dc88233003c0a88ee502be374c0ae8e7d1b1601b40e1832f0dda1bcc9168f8f0ae6163c5fe8c090642174c3c58c10819f098caf840cb81b2540a036c097021a01b402d80cb019d01b608680970302003c06c955d035a465c0a88dbb1dca0cec19c8f5b00da25fa067c1811a2a043404b800f00b6033c6e985ed0a3606742788ee506c2502c2c185231b7613bc3868938819f043404b818100b601fc022800f019e045c04fc09f1dc9045e0868097001e5574b12814b030200d40a88361026e265c8588dbb005a0144a7482050e6a0a443108f910f5a14c429b8dc9087e183c24b82571eb1033e2b5813128163b9204fc097021a060402d819d1f1d015e0c08014809f50e40d640379fbe00dc0278e43019e0a4a027cd4f294600dc6e080d3052500de1b6804f06c600dc86b80072dc22822027c057009e0d8c01b8f29028e3adc0778035212607ec81f809f0a2e42fc86b800721b628240c980d9055641447ba409fa1260d8c86880371e52051c75b81430412430c5bf85a310fa21fc3e487bf04960d34a4c404f86c6434401b8f29028e3adc077814308ca1184234845b219a430c86e90c5009e0ecc849809f02661f2c3df860f254a167c246409f806e3ca46a7833b037a40fa02bc36321a200dc79481471d6e03bc01a8d4d046a0db402b85390a66027c862845b02321f043e6959d022e1ecc174895710be0d4c1019294823321a47ef90d70232179c866411983ea04647ba41f5806e0c6c794411989f20d8c868809f218a116c1b6803705361414284805921b61634277857724de34347e2409f86c643440a3836d00ae435c5bf8531006e3ca4aa58497096212ec8668dc108ca046486d81931eea07d43d78869013e141472184cd2add07d61b190d1006e3ca40a38eb7006a1f34ace81f5049504661b1832880af0d8c86880371e52051c75b80ef0286353c02b811908ca1184234845b0f7a433486190dd218a1f2412581bd207e0cec84983b31fbd07d60fa835326ba424a1b6c363006e36d21b1c36d1fbd051e7ef814705270a4c8664147806e3ca40a3831b1ee9051e86b80371e523f7c07d949b21a2051cadd8559218614c4b6785bf21b636d472193291b82032c26a8ede8637064c86d4037806e3f7a12dd4a31b1100de07c80371d6e05440d680df04b60d8a01bd0db2ae23dd46a780371b82528c0cb8e42806f0db4a05856b21a20a4c86684651d6e55c47ba80f100ae2dfc0a580d306c2424c01b8735063640821b6c5e321ad0d8eab88f7486c350d403991968413424c100820920410ca600390d68413424c104831b8c1e437201bceb7006e070c84992a506520804a9088ff18350a6e26684d32ade390a149c5e721ad0a460a5803508ca5b7a13dc0710242123c8c4423f8e5248ba11acd1f1a92) (q (ReplayFast.packedGroup 6 0x7160f6908e821316849b181092b7a012c1b5413d814617a42f781ad01b20324b12955d0e1e013c03f876b027a06ee85a85071ed504f63b581179ce212940b380ed9c060674772407f8a36374c02d809f008a065ca058e7d1b1615ac03f811681733c74852895f215d028e05c955d2c4a06b407390b12646194c387804f0be6028c2e0812b041d028e85881ad01ce5894aae93230ca6013c97480d901921c3c05180ed0b421dac07ecd2d032608ea051d0b1035a039cb12955d2646194c02792e901b203ac38780fd0726028c095820a81d74c8c91a8fee814717cc2df932306d6028c0dd823f01d6113a051c4530146134465b8cab0c4e31c207ec1ed23ad03b6991865325d2202c07680fd07865b5c686891f28c204f40f88fcf08a608ec0e28939033e09ea0e2c14301de00d426881c5025a32a4323833e841f4ba42f993230b861704105880b01da47ec3b287672c25082e1008203022a0d3c7594203877e17342e8853a84032f042e685d1177248d45d540b9ac4a06b407390b12aba4c8c32985e30172013c0598351217107ce2f4803683db2ad41fb8e6c83cb100c874414d829a052476740cf8bd2263204fc05b013e063c067409f9b16027c73e40ff8f6e10fa076c0fd01fe061c01b40cd80e6083a054d4150b8e02a418587a5208502a62e380f7086e40f482187a5071e079417e830723763ec421b85c71cb1028e73884ef09a231bc6538cb117ea1da45d3401f846e00141c782fd0de61ba4b18949307ee5574b1280cd003e1a640518725097609d40189553041618ac10d401f87ee037c8cb8237000a0e3c37486ed035a057c06685e92846179c21186f305fa4d242c796250e9a528cb1888d9292602a42e380290aca1a4c8e8827511d6183c00f92e909de04d41b5922b01d9071671d819d1e4103b601b84c120760dec71e40cd846e00141c786e907ee1d34b1886ed11b2037c0d6815f245a507437982fd2692163cb12955d29460d64a49869304ea03342f88203038a028c28684b300625844aa9820b0d6a1ac435e40cd8d26528c1e485f3019a02a46a180290f0223ac21f801f07fa1cbc13e813512e60d4a066c0a30865001600280ed0bd200e64208790800b0d641fb80ed0bd247ec2f880df035a057c0a096e3068e2424b129329092e540c11b88d10e9a528c04282450ee248ac31487810efe1e3c00895a5041209943f6860d1d72558401c80cd000a41fa066cde91bf2397c7288e231c72395c19d841480730dac69e836c800b03340f68035007200147438ebf1d82162475e41ed819a07cc6e386c110d207b4144837b05aa00041b6821283db07b476684d309aa41120f6d04906d640d2076c3f701be0d640d6815f2dc60d1c48496252a0608dc468874d29464ca40428d9706ca0d340f6922b0c521ac43c1852b2df200dc26081772b7a03b402e87310c2618347638273040203341bb837b209a1cd481d437b851210dc1d483b1163d0dde8978f3f0d9e42f21b6c295077d0dae49c85d11ce10d363a6823707ee4ca406f81ad02be0d9446888eb06990d9625494950be50d361fb80df26520d64b7195030d320ff4274874d294646540d6815f2c4a00dc26091fb089e163409a834c86b30fdca0f933b010a34e20e2c5c7038908067298e3d1cc208046f58537060e2dda1a9cba517e232846518e6f19490ca619484a319250d3620290ba869700dc6de81871d650d0682892d3054201d46944339a11e433c39a90d4866f0cdc9a98f26866f055c19b8f1d2aba0d9219bc15721621014787402fa81a58941e38ab51d5a00bcacd41c7838e3c52194c5d9096909ee3388e4a84bf02bc25e852c845b0e2413d8cdb1f8a08b466c8c090e3e579c61d88f7035e1e742bf84270696097a13dc22d19b23f1466d83a904be15fc1d681ae845b3f141d88cdb11da336c1c48fc5045a0f7468e422d99b61a7c34186cd189a1c0412f89a1187606ba0dcc0190bf106be0d785d30bb22bfa0d7cb0d0b9a2c12091c2f50a92242204cc9f301324b344f44099824627dc50289f5250227b404c84ab13e10266385812313ee000c2df843d0abe14a42da843122c213340d786b1065206e404c81e129a1048e0d785d313e616fc11689f515b64a243219161087a1a7c389916f0df223cc478886d10a61b1439b920709f216542949205098615840f0827b039e048a116c5c50b7e08b437e80f7027652fa116c9f322de23c442987132512190c2e285bf11aa1cdc2ca94bf090506be1168a87035e28145424247a78a0ca20d7ca8313de06bc37c92b3223106be54186f9045a2a1c4f786a30d3a10dc5408727274a06bc518422d950605ec4f741af8746290a07bc04301ee091c50940f7944206bc477879901ed06be0218251144903de07b81af2972288a0d7c0430bca287451285c30b82285450c825102f623bc4f091ff1f76508a07bc043144a288407b8a13035e288c0bd91f713c106be37c8a21008628941ed939c81ef091c021ca2101ee286c02185cd1439010e0c1878f144608b450c80f71436010c50e9271259a2852021c059142a060c3c78a230df21dc40218a170d4244644f0869901ee286c2558a1f0d621c9c2f280030e96287404c81af09f2284c2fa93a506be203421b81f927e908b65ed818283b326ec01b4183942228740c18a1307c20bb407b8a1b0262) (ReplayFast.packedGroup 6 0x5442c785e50ee2045c02590b480a307e461f8f6a808b00bc1f980112812179437382392aba4d7407f8054805f0fcc00894092aba4d743bf87810bca1d2c38682f504720114a488909065e0ee41be89cd00a2027c0174051aa9a50343488086809700041b640458e1a08e43bf848705ea0fcc00894092aba4d74b1285ef0be21e042f2878f0e9614c45008527089a01141be95bd09960cb409196c108aa055ca838653136642c40648dc706fa0cdc19c80b9080a38ac839907b20ee256c4a540458efe121c17a874b1402180c386823907e650243c09631071e0b741c9804503922a9c129817106ce189c0b44045a81a5bb41044011aaba4d74b1285ef0be20fcc3bf87810bca1d2c008870d05ea121c11c804514020844293805f2c620b7404180512a4e012c0e7832f02ae3a740e4816904a605c42e6846e80a31d2c500935d01b202fca83808f065e0bdc2b0965f0c1e5582022c70d0472121c17a84cd2aba4d74b1283f30e965244484832f07720df44e680831a4a130c03f81ad0282011405f806d00520094141852f12b657a43bd4045805e53a46dd8dd30a360144102804480ff036401794e91b76374c28d8051040a0534022402f85060722008d55d26ba0fcc2f2878f005e028485881f90022016e141905c805f02141f9807f2aba4d742f785f10f0217943c7874b00e24f9402d95272b2e350c00883c72b9a07ac05481c5005e387a054c3c7086e019c81e405b87e64f94038807f2aba4d742f2878f01625444828801100b60a0c03383c703f24152042c3f300fe55742f785f10f0217943c7874b245a02a403893e5010a02fc8289005011a0e3c34983c6810b549cacb84f31a8619f4249843b0e160b840358085292502a603f85ef0bca5574b1285f10efe1e043c781ad21621c3c06c959709e619f4249870b26c60b8413284fd010b48cc1e3407f8efe1d2c0ab95010e16260a008c78f03ea07541f985e5015200440ab85a1014201560fc81ba80230fcc0fa81d500aa02a429885ef0be2179400881f91d5e42bc85490b51e3a03bc2328e1a80ab58942f785f103ea0fcc3c080550152042a02ad5012c4a07d43c085f12aca17bc0ea85e5281600440fc90af216a34f478e857314d500462f785f10efe1e3c0fa81d507e61e042f2803927ca0044042815d022e0154151807e821755941f980b71d72086a054c5ef0be217943c7877101f2502c0a88065016e0284327843680cb1874166405586f20fcc11b874b2a82098413682711392350c277807500e601c406f847100ca01542d28dd680ab16c402a80b7021607c40e040858bca1e3c3c0877f03ea004411b874b29260e3c17e82811ae900461f982370e960df400f83f72a822ab4042825d068e0994008860d05b202a20eac3f306be50bcaca83b92c6251ac1fb40c7886e1d2c1998a670d32031c0ea8a8506be582213ad303036717040d942739d023e5204cc09913d5087e05a8c3c8433294c02c8a8280831aec02041ff82ca04a205bc44b016e42542c6949f08e1050e0a181fe841f08641b94207878a00da0ecc3c303b107fe023803525ad07b62299323026907962928954821303e49b040a3814604240c98dd88213028c0a88d848147054405185e91b0d028e0c985e91bb9013e06982cf1e0900e602796252aba1c3c05180390212028498185c10b8645ec3b287670292061e7558e710a7a26320a4d35302f2495404a40a1821200e40d696252aba1c3c02790b101ce03642608187029242e4759834b215a38f46de85e31f4e0f1cb6b90bb2166091484d84d508ca0a2c050830d0936081c0ff909f217a183c80f4149830e05240f696d7095d052606c820f098207b41e196d7070205242018e4a829307b41e384c101ce052420190e28293130410280d90012039c26a84031d7605240f290ed08ca178c87341e580660324942861b042a079486f420f8982083c0f6c1ed006d083eb6b84031b89061e06c8eab030e083c0cb898c841f37ac0c08d6e830f130410280e72bb6036400480c91cfe38146c68035030e052401b82e507860f1c2f18237131a3e3426a8465250a186c4058f7f03cb183c3498276821300e43b585a1035a03640848ee91c0a06747ca41098ed6042409ec197032637ea084c1090257063c73341098ed63cf201cc5e9014606b406c96252aba1c3c01c81090b421dac25241098bd20364731851b054e4cf4874819b2ae23ce201cc5e9035a0364b12955d0e1e013c8588039021204f4ab8812a827b42c402796252aba1c3c0d680d90bd200e408495710342067c6fb412b9e56067472341099d4e1dac49f40ff822e3dac71b818f1e3900e62f485ef014606b407380d92c4a5574387804f216200e4084812b1b7653a40a68205127217a402885ef1ba658942778045082e04f407f404588ca016c0228d791b92186c0cb8d8a8257028c095813d8bd20fe401587908233184409a4109899a087c3b5812b023204d201cc5e9267a00e2051c1ad01ce036406496252aba1c3c02790b1014617bc2f4878f027a16848fd820b029a0794b6b81ed054e41946df90c91c82433c6ad8109040a011426a84650c36589c73490c083cb17a43c7820b041e0792109c4cd089e09f20f2c1e520fd083e2f785e92c4a55743c7820b0fd2194c78681a1080638aa105d0b51c6e0714b6b81a1212d))) (q (ReplayFast.packedGroup 6 0x1fe37c83512d8a49a4474407798ca2f7456c83510df21e4c44c80a711c601ec4298c31256656c202fc13100bd00be005878f005e2f7c05986f900ee01ec5e881f517b22f4c2218a2680ef029c1618a26805f002c01783510bca316452381791e0a58a2017c05100aa00bc38680430df2002c03b8a4307621754215407780a20154017870d00861a0c2f2805d001601dc2bb842b24464d6203bc05100aa00bc38680430df217943a5805d020e002c098805f2bfe059c8b185a6808701442f2874b00ba041c005878f18a629240988c5b0fbe017a017c00b0f1e00bc37c86fd172500be0288055001617943c7804307aa00bc11f807f00ee2e345c295ff171501fe20d8c5a80ef0d442c994788087014400585e50f1e07d40218c5b2502106a021c077119a47fc3cc9479170e2e34120804280ef1c643a140518ee20004005878f0e9601dc6248c470df22f541ea8351036a2b441df8051014e1ae403d823307a6195c61b817507aa0d440da8ad12c9656c446691ff048228fa028cc4907aa311c37c8351036a2b4438c86830d460b1c59f805080ef1dc4000878f00ee02cc6028429077d01de3b8878f06a2242c5068f9a80db1be41cd94a728a1017e2e681791dcd0176084823e80ab1694001401182e60e6c2e6844711ba1d5c32d801080a331246239691171100860b2815d1f1e380c34d8f890bae166c18640118cb215a2006c39b079e111c28f89a311ba4eb2005c5e5001a004401088a10042004400585e50f1e014402a89390a7e0b2c3418e7106d624d470f823f000611c40bf904280ab002c028853f001a1fa400885e50d6e551ca94800308e2143c5ed809300be387a028c00d0fd2058c008800b069217943c7932d00da551c02a808b00ee0144a88866100fe3ef2028c2f500160d24028805c80ef022c17a932d13f23d3a02ac6b70fd2015411e807680ab4cb402a406d801a1fa403692d325924af411e86b9056201cc796406d801a1fa4036823d0d7201de15c80832b7a0832036c011001a4cb400583490bca015616e81b6804300440058349001a179407c8021235201b42c8807700e24af4a2082e3010a4cb4484956b08720a0c02a408586d62ea2010c0f9001600342f2878f0e9600848198391071a1adc37486f305ea0e4c29185630a7e0b2c49c8e7106d6166470f4021a4620044006874b0cee1dbc371852308e208d41354011801a02442f2800d00160d242f887e9002247ecb128085265a583404680872aba263c0f88020811f0d445924021842600840998b24811b0bd4005834924de5b3c028832e810b00342f785f1001617942d080852ade54a4a458bdb1c3d02163f48087042624e2008c08d127d002e00685e50016023c38682f50472021404683912aba19dc9ae8010810b002c047870d0472003499685ef0be21e3caae960d010a4d744c795d700a25b3c1bf4085a4de1fa48fd96252aba021c227935d03e21634268808500ca2d32047c00b001a023c048d349281655c408187292c2a0e42047c35f001a17940474011a4621dbc8198729046e0042046d23101b2031405f86b7011a40ca047cf1d212e067c85a40878fd2551c7f74085889e163403284d119523d045f940838d72474a03fcaa702e2094c326816880db551c2c84065825a3c6c78f85711e2d017e4fc948a801718d4005835e80b7094c553862702e101567da8fbf0342381a025c20d0571002e00687e900aa012c17a800b0116016c02ec9f9065d016e99687f7285e414411e86b9056256f406681ee8017015402582f5001a179400592dd1ebd015600687e9001a012c02885e5265a015433b83810ede1ca42c880910cfa47eca33834101f605f4a17956b05f2016a02ac7eb063a3f2a028c00d265a08f40e781d30fd21ae439f81ef2141012e00682f50722246c2f2826b046a4cc4aa385f5249e2dba022c193032e37da008c2dd20ba094c0b885cd1eda38e40c78f1e801b1dfc3c085e50f1e0044022838506fa0fcc1e4874b00aa012ca88800d20a20a841fb942f08e20a0c37780f480970df41c383f30e96019402e92dd28fe46a4484847127ca07e402583f700a101761be83f30e96016c036835f03aa1c3402e805e80db40c448481f880cb0e141be838707e61d2c1b780f901f611c4025805b00be07541fb9031165a4f9407481f9041e1c8202fd5bd0e49016e16e82832af1015602a904301f20404a02824280ab5444150824306de11c2025c4a91559011600885e5008a3d44805819702ba3842022c3f307921e3c3b88437008a3e6c00086f9145a29c41a88793253627acb1880f6808b00442f28531008a00bc18a40458f1e1654124800314f602cc5478a830df21fbc43d8796805f03e4032401187e61dfc3c083c90bca1e3c3a585f10bde55749ae8011281200bc92380450096015482e805b086e03dc14180c70e02017c268960908822a0c51887950ca2395202fd29b14c9016e01c807102ae15846dd8e6b04be1064130405583f20daca138e7080970fcc923955d26ba58941be91fb2ae2168400f823f089a56f40eb84550ca6012c55a8338809703dc1418258808b0fcc923802f00225024aae935d0bca1e3ca80804506fa007cab6804a80a30a0c03390548097012c105805a809707e41b582a6808b00bc1f98011281255749ae85ef0efe179402280510072) (q (ReplayFast.packedGroup 6 0x31c1df81670ba609ca063c69f01722e344098bd8817314740f140a9947e292c5218a3b04ae0a12050c01722f64c0c1c985c324fe028407b80a909ae457451840a9950e296c1568a748143005c8bd83bd048a0e4c98185c324fe02841e984ad015207fc5d140a982ca04a43dd88c28143005c8bd83bd0636005c93f96d1079e059400b917b072604a45e2851d027d01b616e868d0111018e00b93030b861a3c93f870504aa02b48bd81b302924a7cb1b81868043018c036801722f60e4c98185c324fe02840108ba117222f045d88503228900861ee80a918b200841df40a98c46174c1e98371188d028600b927f148e29c461780f680db005c8bd83bd24fe4c0c08780630366170c389806d0526411c541406d80da04543118c8f018e0d5c04d8eb31df235f2036cab314422e841908bc080c7005c98181b30b861c148bd927f0d1e018c6688bcd15222c4c1ab8149077a044c08a8e7b2a3a4ab4b1b800680c7005c98181b322f6170c382927f0d1e09141e0810f0af604bc1ab87a1048a025451c811502ce50c4015d6371cf5005e00580170056018c4ce406b8c8a1822031c02b002e00042f2800b0c2a018c0358afd189612e417f8bb280d7005c30a806300561794005806b0142452403680a918aa005c005802b022605e462e85cd04e502a6005802b002e2e541ab85e525f205e43b5835f037501b600580170c2a00ac031806b01420bfc03640a195ba0bfc55b406b802e018c015800b0afe10d2031c0170c2a01ac2f28841059e0eb401580170002002c050813b297e018c61a80a9107615e420640a180c6312a04fc0631869025e167846d077e0e84625406b848a00ac2f283c1108100ae00b8001001618542c58393077a0eec0158cd1176611b457e8357059e1044054883a805701ac09d858b0eba1794005802b026a042408c406ba59a025a015c58b07761794035900b0b4200aa035c58b0eba1d8409d80970bca158c80585f10056557c0354097802e162c1dd83bd0ec21d741c9800b012e2adc1ab809f107219945654097802e18542c583bb00160ef405087610eba0e4c2f282cf056a025c5d18357082220e43328bee815321b43ff86870726026c935824f0cc60d0a050c0170c2a162c1dd83bd0ec21d741c9800b16262f3464d8cef02ce44e43eb86651845025e04d80971b39027e2138aca812f58346d740778bb2174c116406387320b3c17440178bca210404b85e507261d8400b857f1ace018c56789b91571018e00b800b0afe025ca278ac707a2002ca2780170bca1d846b3857f0726025c3e388ef23fe20a42aa83d11bca2b0a00bc3930bca002c050801706be0fe403b809f00c61df4513406386ae018a04fc0b916e101de1c980970016513c4cf8aab22ba01da00bc09f002e02a44ec8a4681431d843ae8393012e179432580a0818f2acc4f989d90ba62c22050c0a1018e278c1288e3f13c1031e05c877d155502e61a882d32bcd028655980b30a7e199438440978142025c2c583930eba1d841dd80b30a7e02e40668665018d02e638980f70cca23c405c40cd938a174c5e040c7907202c205cd5e5150502c61d68426812f028404b85e517ba0d4405880b906be2e441d3908e81730284058870d0aba0d1404b8bdd07ae002c05493df11de47fc62c918d120d02c604b80a117ba0d441c989c50153174c62c40a18e2630ec0bd40978bca0f4411280170d3e0b3c3e388f3012e210204fc0171721025e34383930715024e2ed8cb10ba632ea048c3fd071a355c33b867d09e502366768c6516da1f8465b40898bca1302043c00b0f2102160b392e50b6d020e2df850d29d901feb12955d0ca5006e35c93a1003501b603b85e5001601b400580f702ce2e540bc8399007a05747a887d30072062c0ab8151012e027a03bcb7b01ee2f040058bc52bce23bc4148077171a4d1c0d4407780161794036d1f70f21017eb3f8cf680bb0a7c10340518016247a021d57128fe146201fc7550eae1b44369865b007e0dd2017c171098100861cc836917823c1409440178bf6002e3c7802f001602cc1ea835100da570a005c02f00a2002c2f2878f0e96015400b835100ee0084386805d020e596c506857700be2a12010c02f002e0d443c785e500160d7c4dd83c3211d005e3c785e500a200bc0218021002e020a010c78f0bca002c028802f00aa1c3402e81790042303c60b965b0c010086021964b00161794028802f00aa1c340bc805d07361a0c3ab88e511ba239c474886d22e21f6c3ce9385010a1b1c16883cf08160d6c03f8a310042302203fc3cf0736111c03f40858cc6495c4eb81651461020e07b8b810df21a0c1e793e300c2240a00bc055072a1bf41ab82eb002e1a0c3ab88e3102e24ac18881c30e16523c02e864310961c5c0e58c08802f0bac1ab86fd10ca0e5402a874b130a2cc41e78c170d7208cc0b9801727d624f460e882b22e2070c40b88350622102408682bb245a254c38586931af60b84044827680ff01840d84043805e1e3c021807f044a0b3c03b839b0df25b1446e917124ae16f4518407f80ee0f3c4f18061158501de1cd86f92d8a23a43ce83268087010c56483511159010eb108225072e0b3c2de8a36805f01443c785e5001600bc03b805500fe2f7c041870d0085020e00595ac80ff0a7c1e2817900fe289c5ec81671ee5) (ReplayFast.packedGroup 6 0x178c2d285a90bda2dac33b92b907ea0e4c3419323246a1ca405c816328fe56ec99483850a8a0cb42e5899b06be07a408881fb224644c444e88b5173e0cf45cb40b987260e3c17a835f21720dac89840af8016178c91a92b928120d8c04dc09b06fa02b67c99131032e3992054c0b3015202b40098cb7243a33b2056c3510df20b02054c01316ca2d445ab8b6d03a22d2a050c4e51879026e00592b907e902660059322812f3e542f28f8e812b004c1e3408782ce08aa03bd23f281217f2037c013059501b63b8807680cb004c564806515962b1c036806f157a143455d8ac30ba61072037c013159201945658ac70ff62b0a036c06d00262b240328acb158e1a0c3a08925125201bc5608ac322d62af435d805301822b12029c28d241a112c029406f802601bc032c08700160192043c07900f7002c686407980160142037cacb1592514c561406d80ca01ae009808680cb2b1c0378a9680bb004c13f82c7010e130416e8b2d22fa1e9a015c70b00550146009805c809f3e2c76881811ba900be16e802e807f02644f3403b91ba00fa015d16128b6091a00bc71500d5004e009803b08ee17042e1802b002e019495c80510272018c21b83c9009e08649d8811d0a3a060c0368a89148e17fc38a869480db016422c4065802600ec23b806500f25894003889f1eed01960328013002e45a4371803b0d6e11dc2e085c30346559444981da80cb004c01d84770b82170c229868f0e0a584cb0880290076170c009802b043211dc2e091fb00f6178c03f806d00ca053c2bb407b800e227ca8d815503b901b6015803b0b86004c10c85cd0e0a005c8bd868f08ee178caae807f2c06019418e92e880cb00ec0158013000e58dc03682310aee07e4a05806480db00ec015801700c6047497485cd0aed013e538805907a500ae00980170056013c03693030b82053c16d406d809e00ac0098bc1002e0bfc62c811d0e460fcc05983d51cb5013e009806d002e013c9d8802b012a01ec1df82b7180239c474883d9238101ee1df92b7180239c474883c92381013e036802b0026005c39192b902f2000c98181a3031a11dc027406d8026005c015811d04621c8a015c013002e00ac01d85c100da04740878d0d029e0b740d984c1012e3b62036c02b002e593a015c013002e00ac8db876d0b861b8c3c4935327d900ae0098477002e026c01593032762068c036817900f64ae4001818d009f583403f84c1009e34b203dc013013600ac0368179002e4c0c0d193b108ee0b74260804f1a5a174403f8521153901b600b802b2762026c03d8095002617349c18d65096a219c628402b813601ec009801704ea05e4036820102ce0454a188357005501b604d80a10152004c0bc801708ee059c7c981a30eca01b2054c013002e4f24371919a8143005c04d83c103ce00da04dc095002611dc00b811d1a1a053c16e82750076068c347917b0e0a052412a80ad01364a7c04fc07f1015026e00b8013023a0254382814f0d1e45ec0a482751a1a0b7403d82010e06045404f809b02d1027e0b38e788137004c00b811d029e08040598d0d0a3a11dc3a281670b9a1744a6d8171111604e465a4097822a0a5a03dc095021e01ea04ac01724fd01ee00b927f00f6004c00b820280f7004c00b809526064ec42e083d30fa201ec95c82270b9a2bda04ac01302f211dc00b930322f61c140d18167078201b6b008d2d00fe3d5a01dc017260500860d1900e802701b4010801722f6004c3478a0307264c0c2e1803b012a025c089809f01361a1c1678801031608943e9965d18b9025e04a806d002e004c3478a032606170cb3540958076008400b80130d1e280c2bf93030b861c1493f8749012a025c05080af0d7e02b403a86b50052584a050c1791e0a363404d8c8f0f7630c204bc2cf002e45ec3478a032606170c93f84c1226e05e4b068cff024a0c942034095807601b4010801700261a3c501857f2606170c16e8095012e13040b482bf0942029a04bc095002e45ec009857f05ba00ec03680210d1e280c1c993030b860fc42608169057a59840534095802e004c2bf87228077004c2bf803b1612004c2bf8017161a45ec3478a0315aa00841c980d316462b0a01dc06d0042005c009868f140615fc98185c30a3a00ec56e80f315d900ee036851d0042005c009868f140615fc98185c3012a2ba456c803b158d025603680210d3e02e2037c2dd0cb901b6010801722f6004c3478a030afe0e4c93f83bf00da2bf457d8ad102d62c8c55f406d802e1a3c981927f22f6004c50180210b860f4c1df809b00da311c62582cf098201bc2e98ddc80db008400b927f26060efc2e183d30cce1a3c0098a0300da1a7c4e0406d812e3342010c01700261a3c501857f2606170c93f802114ea0f4c51f89eb093229c2031c2dd05060222010c01700261a3c501857f2606170c0318a4b0042296a031c01724fe4c0c2e1917b0726004c2bf868f1406018c0368a3b22ba294a036c01722f60e4c54185d3209622449328889148d018e14880a900420fa424c80c6804305645434013802e4c0c2e1870522f649fc347802101420f0404a801300c601b41488221125a1244b1996bf07923e5c0bd80c7850a27ba031c0630143008400b93030b8645ec93f83bd02f2028405480c7186a31745ca81131896203c9f094da818f)))) (q (q (ReplayFast.packedGroup 6 0x29c5258713017e15dc10e8a430ba62dcc20e80c122de28fc05b85e511e651f427a92610a95030609485d316e6107451f8083016d02fe52380a7149604a437c89c32c99029e52390f5001648d42908a270aee08e40988f3d0b9a290a052c0a500f901c61cd865f00e21be405380f7147a0d4405f858702b2592c41840bf814e03dc18b839300d600a42bb84ab26462912014c05d0e961c340f2872900520c8ca4086ee814f0c040c3408f8e1610f42b3856f0abd00be1fa802e80ef08a41f386ad0ee901a62f2801880bb002c95b802f80ba00bc0058787123e05bc02580b280bb002c02e80050f1101760b7800b123e00bc02e8b51195630f41e683e521dd01760b7800b123e1e1c0178069090a01740538b5f051e22443cd92650c4901760b7800b123e1e1c01786af016a01741f281731c964b4c7bd40698206042408080d301e612141f19239051d01760538a45043e30f426f8c50809329945448a7b01d610da017c00b123e000c005816f00ba247c3c4802f009205e202ec0772812001a025ccd716ca32bc0758ce68053002c00bc01b0a3100160058049000a146400b8729249e0fcc0df82a8802f1ca400580050a32000c2ca8017037202cc09188bf01d1001602483f300520df40058037248e1304002815507620a0a014c0490e52502c1f983c90016005c393804b0006017409880690b9a3e54375818f1cce036405f802908a101a60a48723165658c458e8b7a80bb3ba479e81970b9a37ec39180d92c62465c7388f22809702cc0988ee91e7a065c6fd80d906a2465c791404982de002c376805d123601a4024944b00950126ab78048809708f435c87270096474a034c05d0dda246c11e86b902de1c9ca1792bd2896531c15c405d8e52002c376816f01de01742808c6680bb491c376816f01de002c00b87270e520304034940b095e55740f8828700ba175c04740c180161bb40b780ef0e5250bc0a9919704f1017684d8e3d03363c8a017cc672816209a00bc00b1a1a03043948727001603941e4802f002e030c09f8c0d163a01745bc40c386a2042c6558cdd016a077c061410b86a23a0c085929b13422eda00bc7290e4e002c017813916522d745af86f906a2000c341801705e2146415d88cd003e1e641c9875681831ca40178629096a051409c80c1165105163948727028a04fc0858e83021105163948727028a26dc1a8805d016505163948727005e18a425a86890df205146058c0d058e005a0a2c7290e4e00bc31484b50ada29e43948e8314f5030e30f903b018638f2072c00b01ca1ca4376816f028a03bc0d48aa1261a2bba0d4c00b0e524cb41af89b7213505be0059460828b0f641ea8b2881df06cc969839081cb0914394807b005d03062b68436805f01ac01740b781822f42029c053016d030606080e5159a039c61a83af11fa30c2072c0e50182039c61a87a70c860ffc61840e581ce30d406086f90e3e2e1461886830d3e03bc072930681df039c1eb8c3481d7077c354816e81cf03ac71480e681d70304618800b0df245a46138c2d088628ea073c0e71862000c00580c10df212d43938a4517a212ac3ca8c270a42502c8d788b081cf30c4616872901821a0c005891f22d2006c6138519098a01541e940e5876a28ea06fc181014200da03ac075150d033603585f680eb0c4c07740738bde541c03a82d70a9e154c06c80e501be039c06480730382266c18f83932832153c2a984c30a62130400490b9040a100c0a280eb03da16b40668c7108f6000c63a40eb81d606a20a2cddd1e7a441c8938033028a117c6e587e72c4e104c88b84cd2a850706a8382d70a9e0394039814709821014a4090b882573e540958f3c83530ca40d441b79dd20674702415582aa17aa0d9c23d2661061e0c383ab025105a607982ed020d016e02d8168836335dc7ed405f82f604ca009c01300bd024e009809280b7004c02d41a980261672033c01300cd063600981d88317004c3ef4187802626ea0c0c0130c6d05fe009896c8047004c011417d802649f20bac013124d05960098ab48157004c0554159802648020aac013154d053e00983c4829b004c5ef41498026305a09fc013181d04ee0098b668273004c5b0413580262a12099c01313e904be0098a36825b004c53e412980262922092c01314cd048e0098a8e823b004c669411980262a4a08bc013166104560098bf88227004c612410f80262d4a085c01319bd04260098ce0820f004c6104103802632da080c01316d903fe0098cf681eb004c58a40f380263192077c01319e103a60098cec81a7004c67940cd802631ca063c01317d903060098c328173004c58540af80262c42056c0130b8d02a606892828143004c1e1409b85fa00c2046c5a5000d01c6009829e8037006c0059323246a1ca4b12808d0a5601c44c09348811b5894a81852a8037004c054809b0016178c2f692352572502400d808d01420e6c1b1401b82be462c00580a916d602b433a866f0e960a74072801a815b002c5b5835d0152178c2d285a90bda48d495c94090e52130400f8169133602b4a3f85448153026c00585e30b4a165491a92b928122dac1e483932dd60d74054409b8bc6002c91a92b92812026c057800b16d64ae40af8013035a42c406f84c11e4a2a9a057c00b0bc617b40af8b6b0cea19bcb7480af0016) (q (ReplayFast.packedGroup 6 0x12c9f480230026012c006871f00561bfc1c493950caa155a02ac02b14f6004c37f83b716024ddc14c404b80aa00ac66b804b0046015400980b301aa3162025c0550166002c038807b00564c8c0254055802600ac02a807d0016023c628807b00e22d7c1f68caa811f059c2e6833511221f9476980b280fb01f4005802b0a62004c0118a7b0306001403885cd090e29949ed83032c62000203ec02b002601f453d85cd04ce02ca03ec02902ce203c3e987dd245223a45be40558052221a015c0550056003629880b3001a004a02ac0132cb214c402a8a828057002c00d85192572004c01483630056004c017829b07720d548ac402b8026002c00d85190b2a1bfc72e88e310a61fbc0594027804e00ac2df9161039a15bc23a402b804e01f494091612512085c21e85bf133215842d790890a260caa013d2cd2512009c015847d0b7e023a015d161004e07349448217087a1c2c2df856f0abe056c0528478804f4584944821700fa4a0478385bf22c24a2410b843d0ca6009c2da815b1369009e2df91612512085c0eb8027087a00ac19581fd0a2a4622057c029002501f62df9161039e4a2410b843d0d2202bc23a85610a5211f40f092050992038c2d7807c815f45840e7870b023e04840f081f6802701ac05a80ff020e0fbc00980c327be23dc3ce83510186048c0588427081e404c05783930576007a05ac0e9016a48d495c810302020fb409140c381d2030c2e88102818703a406185d301fd030e05a800b246902d608380c3016a03fa05dc0bb0a22565a061c0e9021217640918167034902d60598109026201741e480b5014e03cc0b481a701d102d60818109016603a42eb805d079204c428f848501860fcc0808123016a059c0d540c38a3e04c4079816909c103061848e18802b0f7c3d88014817f528c0d8826f015b02b4b6c94a307265b3c2f28bca815b5b641c994a32d9e3eaa055d6e507ed029e00580708133049c30784c6812743bc733819b1e79006e00d805c807b00a4099403b807a00ea043c02927dd0216014803680c7022c90d405580aa05b4031822280ef237c36e88ef18c2088a031c3dd27a623a43ce8029085611ec05940558046018c02a93d311d21e740b6838308562f62031c06b02f2008c3b8818b1f2602b40be818b02f2014468c8f7b07f652840498f9480ab05b41df401d872601540898c0714721be49e988dd003a2f8401e8074803b044c60383b90002007416480b2803b044c51c93d311ce1f6c474879d077200042358b3300c60d2411e868b05ea0e4c1e484030156058c0c4810d065e070c275866b003a01d2031c11300020e4c20882cf0165015602a807702320f5437c8351077200040da8a9080ab0154031845d2da5018e02a83b900c6000203cc16700e9018e02a86f907aa0b240064055872604741ea86fb06a2102c41c88530fde165428c80752aba4d740b3909b26a63dba006ccd106a2251c5484001814e00340008062801b0034000805480b73cec89881931f25015600580a70052008c4f5800522d227a449d868313e5000605f8001014e059c006874b00520154005805d006e01441be8095272e001403d8f930e1a589400d887522d21f442f196f9197e0a543754055814e059c01493d30222237441b9229081a16dc005805d006e01449cb807b003605c2000c02900aa00041ee805b077e01944888b0880b7174c043400180ea00a40b3805515fa0cc4576800127a6044446e889d2452142c9d38af5035e4e4c3658b13161e1aec27f92ba80ab0034032802900aa20dc3cc93ee80ab00a402a871f00b6174c3cf95e480b710ac4f74055885627da006c01700f201ec006800b00520b7402d84c0801b002c2df800d246a122c04c91690a1a11242a0965f0dc601cc20f400d80aa002c0538af30df2005c580800d15b201ec55283ed0535005e02e800b0b4a005a02ac05d0016015400b8683092e029c29880290df203045778085007d030624b80a70a62110c01f40bf87aa019205bc095006d029e03289ef00521be421588370f325b145844071800a45a202cc06b0a3100a61d880290756016407b89a107620ebc4f7806393ee1c4c1ee85d325b657948ef803e80530eac02c83b101ee0e6c18b8393000a01ec00591692baa5734b6080710052002c00c8785065a5bb403192471e4901c621b8e65209e403c1449247098101661d88022808b129402280ec804701dc017805900e204940058135014e15dc95c9323004610da053c48500ba0f24147888b104204bc1768be280e300bc02c80710266269c097407180ee00bc005809900e248d4091870d016e15da03bc02f02fd01c60c68058805f016403b805900d618fc03886f9005e016495c8577061e28ac0068a3080e300bc03880590736029c035803701421c34b6a92b9013215dc1878a35016f592c001852100fe08e489740a780b201de1cd83d108f6211402c402f805e016431f8059086e0e6c03b88dd27dd01c603c85870b72053c02c868b044a0e6ca12839f11ba03dc8b892972d620b9c23382cf146901660538a3d0252291c37c80712d8a23748a080590aee1ff452588e524c2231c04c8a4480b304a452386f9014e01c4b6288dd2282016405b8a3d0d0643d452184c50ba228fc1248fa50b7e1494525936112aa002c39482690632051a053ca470252) (ReplayFast.packedGroup 6 0x6e00d802d808a04aa00dc007001e528cb6c801b004b033c28d401b800e003ca51801701b206b4051955d2a1a5b84b6c80030036009402d8d1b120a17c40dd907f1e72081476a80d1010200cc016824501521194179402d829e02541bc8301065e050c234846108ca449430790fa804b005c003800f294603640d680a300065b84b6c89050b2a17a40d1808925d23b6479e80f1217608140688595224e3b6423295310132050a00dc00703e6434a001c007004a006c034940b005a000c006402d802e003c003802d1e6a013c0c796d91cbd0096012912d0bca44aa016d55d2c4a1c3ca5181510dc90096003815f035a0364b12955d05de17bcafa871d002e003c024812b07f203e4117800b012a10b200bc097000e01ac02380170036502c0db401780d6001caae9625001e4d7402e8151132e502c9a490b1005a00940828f6f00b2005c026872b00fd0176023806b036d011e03580072aba003ca5180d901965b64b7081ad0282057c03881a300ba019c03b950d008d01de77480671ede0cec1fe82ab1eb9017600396d9001e528caae805d264601a4a86809f001901c600396d9001e528c03b807105ca01a203bc00701b206b40af85f32db2032c00794a30036163427382e50aa101c60ae8fc4808b179402240479f1a13047748d8d1ede3e1c73f8573008e092c102813680d3001401140679a4e3dea02ccf8700ce1302007d1910e9a1d2c0078d53037a345a007c007001e06640cb81931a16032c67e400f800e344c0cf81a11a0a032c67d4007800e1d343a583f90f89001e02c800f000e0aca02cc00f00b217841594059801e0274117803b001e02741178055801600ba007c00f01f201c2007d4a300aa0164003800f0045016602a807d0075015603481a3062a016403b800b00a901de03481a3019901a602c800b00e211c402ac22f00f6160c04a8055071d0166a518059007601dc0418b6f060a021c0d880bf011e12541fb824d026601a418a408f82c20a9406d80a70121020e03b924f08e101de02c803b2946343c02a808300ed021e031803a810700ec687805501064f341bc81b1010e0a941fb8012810f037406280a707f9020e9fb8b6e80b3016403ec07d0e1a148c18a407d8bca0aa4117800680f71ba4291407780c60e3a038c06b0551018e005809480ab19dc33e81b3047a08d4276400b80ee2684038806300aa002c1af819f00d63c8a031c23700e22684005835f00ee01ec065807d0332018c7a2407d934201dc02a407b80f601f47e381a11c1101f6ab88489269101ee0e381a1033e37ca03bc9a106be002c03b876b00f65b640308bac80f7268403b876b06be002c81885a100d63aa203bc9a100ee03dc1e48071000a01ec51c811928f6003203dc5d3026a11cc518407793420d7c005874d00ee179403d8fd11d5600e4a518ea880f726841af800b00e201840218e3d033a3c8a03bc9a106be002c03880771c6e067478e80391f9501de4d0835f00161d34a5180611b7501c603589a106be002c85d406f81fa12fa030c37d0e9a528c055405580d6002c3a84051801a00ec03580512c9605d403580510d06021c46e922911c6214c37c8159007656c45f0806102d6015439c86d70db216ec335875880ab01ac042808711ce1f6c46e91710692100c0c48f190982043433182631b260dd2025c23b25d2067c10a800c807705e4050804b03023484025818100760152033cd2b0019015602581811fb5012e0c080df0142156c0c0802300aa012c01cc1510071015606f8181004601546888e012946019c0ab85e91d59019e0c08055293a380202ac1810046064c01c815102ae37d468494a31b01012e0cb819d1dc1012687781951ccd00ee0118d771ad61daca51826e805f004c05b402b888246bc79b86ea804f0b3cb0684c08017002c00bc06f2ad207e40b68e708017001400580de80230bec04d4005800a017400883f3001a00ac01780170f36239ca5c4017804e10dc002800d04820cd45a6800b002d00be013800d001602143918b2b07725ad458d402b804e04ec013810f086e0014006800b022e1744120816711221f9476980170271009e0358027001a09fc32e800d0006491c28c4027801a09fc0029235002f006c00b802705524b4c13c40278e9a160429184870dee0d7c7e88e71127201bc22181f8802f006c28c401382ca019a008c00b22d10036009800d005e00ac0b380130092003400880af002e00ec0098689004e039a00bc02b002601240068011015e072c3ab88dd24520cd400b8c508093003402a899c801b02bc02a802b001a004c0248cd100962a4446e9229066a09046718cb900e2326c2b680b280e301ac041404980e2029c00b8049005617342e88caa809300ac057800b006e01749a980b300e2005c03d80a72646515402440718056003453880a700f632841f68b568023003402a8cd10056004c62383cf00164e0c65f9365002101560388055016600ac2e98013277a477c0138a5680e302cc38f83ef0056174c9be801280ab02cc38f83ef0056174c006801326fa29c2025c0131e2200346688027193500ae60a83d5002600a437c8351058a00341df80130ea61a240138c8e801b012c015853100260fac02a804b001a004c6a08055009600342988013070601dc62c4055809600ac0388389001a503c02a40718166))) (q (ReplayFast.packedGroup 5 0x8400396ef000655c40d18ddb22623cec1be819f21d9006e0198dda802b00840038003001655b2009c04b0019003e006802900460014009812d0232017c12888f11042003c9968034801f00a401180050026046412888f1104204b401a8023000a0ff40148023000a004c08c806b00be04b42ec825111ea1f8cb1881631da6003a009c029004601ac042801306fa00941dc829b0036005416784c1226e0a94785402580460014012802c8027008c002802500260bd4016c0f72d6a28e2009c029005a00e407b947911c62374410914127b2004a01cc029004601ac996829b0036005411e82cf0722130489b93d100722532016c0290046001453f802580d60092014c029007e00ec2e9841d0046002c389817b007900a6035802d0046002c00289f7007601ac0148085059e138c54682df003900fe011800b000a02f201ec03f16e627ba01dc023000a0464005805e8073500c07d8f4e804b0094042402b80561bac7988573222100d607b93d9025d000600080f480670df4013402d80aa00ea013c093111e392c0ce8f2e803300ec005806b005d005e001817902c60f749cb90ef004e174c05c4013801228e446f8a2e801f002400786bb002e044c00985d30291004e004811307ba59b447791ff0032004c0014019825e00dc1cc83ad029a019490580c7231a052200bc019002d0096011817b0aea03dc1dc800080330f74014847a802f02140048a39002e002c04a8015003a403c0468018802f014403a4015804e0002009d33d21dd003e004800f022604bc08a81490e261b6c61d814d00160192007c009005218bc51c8c1917f61be42214009800a001e0bc8003800e005c0018193033201ac00480cb1e5e005c0018193000e5574006806b004a068c004800f2946032cb6c80d9035a028c73a96252a1a01a403780150aa2014c329400980d6005c0018193032e37ec0038151035a0324b12955d0e1e42c407c80250bc6068c03580170006064c0cb80130012035c7308deb098235bc180836108ca00d40a580571c7a1f0c1029244804b01ac003955d2c4a005c0018193032e003c012813d132e17cc1178012804b01ac0388002802700ecaae9637001602540098df5292638bc07c803903ae378c06080f6802b3f1403680788007001c001815101f25894aae870f004a001c00181512162011400a800d059e002c00dc001026500560118007000603e4b1281512aba1c3c01240038006185c0018017000e17a479e819121dd000e0018017001e001caae801b072600b4a5180d92db25b84a8681ad014606140198045049a005401e830107ee00ea022c08920fd00ce75884051d45) (q (ReplayFast.packedGroup 3 0x1d34002800b000201941a880ad0ba609e4afa90ba8013002400c8037000e0ee400b80190026007200bc011023e000c9a981770116009a009c00326a6046c00b4011800e1d3400880030086004c1be825b04f1004e001804301c2004600191fb0026006c937808b002200849778061005d008600980628037000cab8801b26a6009a00dc0130036002cb06401b803e00ba009c0032ae20bd4009802706fa0cb2009c2f50e1a000cab8801b0bc61d3400a926f01b25b84045823d12120cbc84e93530772586c15786310025006e00a85f9003655c4001401b802a17e42f9815f000e000caae9625293a1c7400d4015802a) (ReplayFast.packedGroup 2 0x7800d00d6002400880150002001c001874d000a47ecade80fb068e00c40458279004e56ec0ab90b106fa0ff400f95072c4a01d4005801300e601b422685f31bba00ac2df8e94802716942928edc801702ec02040018002002607c80108003002400383ad0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38673 : (runProg 6 (evenMask 217) (s38673,get4 s38673 0) p38673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h60 h64 h78 h91 h96 h109 h111 h112 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s38673 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,(R (R Z7476 u16 16) u111 111),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),(R Z4773 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u32 Z1608 32),(R Z5468 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6922,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3727,(R (R Z7684 u46 46) u64 64),(R u1 Z180 1)⟩,⟨Z1130,(R (R Z4878 u78 78) u109 109),Z1130,Z1130⟩,⟨(R u53 Z1874 53),Z5671,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,(R Z7068 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),(R Z3988 u78 78),(R Z7811 u64 64),(R u65 Z424 65)⟩,⟨Z1288,(R Z5161 u120 120),Z1288,Z1288⟩,⟨Z2046,(R Z6100 u64 64),Z2046,Z2046⟩,⟨(R u57 Z2953 57),Z7215,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z657,(R (R Z4355 u91 91) u120 120),Z657,Z657⟩,⟨Z1481,(R Z5325 u91 91),Z1481,Z1481⟩,⟨Z2219,Z6754,Z2219,Z2219⟩,⟨Z3246,(R Z7379 u46 46),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3575,(R Z7530 u64 64),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z4795 u78 78) u120 120),Z1023,Z1023⟩,⟨(R u65 Z1703 65),(R (R Z5504 u91 91) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z6967 u46 46),Z2623,Z2623⟩⟩,⟨⟨Z251,Z3789,Z7712,Z251⟩,⟨Z1160,Z5064,Z1160,Z1160⟩,⟨(R Z1948 u46 46),(R Z5713 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2809 53),(R Z7114 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z482,Z4123,(R (R Z7837 u46 46) u111 111),Z482⟩,⟨Z1328,(R Z5208 u91 91),Z1328,Z1328⟩,⟨(R u57 Z2100 57),(R Z6312 u16 16),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3013 57),Z7246,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4482 u109 109),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1508,(R Z5359 u120 120),Z1508,Z1508⟩,⟨(R u60 Z2258 60),(R Z6791 u16 16),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3351,(R Z7406 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3633,(R Z7601 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4817 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1765,Z5542,Z1765,Z1765⟩,⟨(R Z2665 u113 113),(R Z6997 u46 46),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R Z329 u79 79),Z3835,(R Z7744 u46 46),(R Z329 u79 79)⟩,⟨(R u32 Z1187 32),(R Z5093 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1971,Z5759,Z1971,Z1971⟩,⟨Z2869,Z7147,Z2869,Z2869⟩⟩,⟨⟨Z546,Z4209,Z546,Z546⟩,⟨Z1363,(R Z5231 u120 120),Z1363,Z1363⟩,⟨Z2163,(R Z6519 u46 46),Z2163,Z2163⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7294 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z859 u113 113),Z4586,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5393 u109 109) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2386 112),(R Z6847 u64 64),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3415,(R Z7432 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3684,Z7641,(R u68 Z160 68)⟩,⟨Z1110,(R (R Z4851 u78 78) u109 109),Z1110,Z1110⟩,⟨(R u4 Z1833 4),Z5579,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),(R Z7030 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,(R Z7781 u64 64),(R u68 Z372 68)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5128,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2004,(R Z5812 u120 120),Z2004,Z2004⟩,⟨(R u57 Z2929 57),Z7178,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4299 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5283,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2184,(R Z6716 u16 16),Z2184,Z2184⟩,⟨Z3199,Z7334,Z3199,Z3199⟩⟩,⟨⟨Z938,(R Z4752 u78 78),Z938,Z938⟩,⟨(R u15 Z1565 15),(R Z5430 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u112 Z2492 112),(R Z6886 u16 16),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3462,(R Z7455 u16 16),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R (R Z7482 u16 16) u64 64),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),(R Z4779 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5473 u91 91) u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u114 Z2599 114),(R Z6935 u16 16),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3735,Z7689,(R u65 Z208 65)⟩,⟨Z1135,(R (R Z4894 u78 78) u120 120),Z1135,Z1135⟩,⟨(R u53 Z1891 53),Z5678,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2761 53),(R Z7072 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4002 u78 78),(R Z7817 u64 64),(R u65 Z431 65)⟩,⟨Z1302,(R (R Z5168 u109 109) u120 120),Z1302,Z1302⟩,⟨(R Z2055 u48 48),Z6196,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2979 121),(R Z7226 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4366 u91 91),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1495,Z5330,Z1495,Z1495⟩,⟨Z2235,(R Z6764 u16 16),Z2235,Z2235⟩,⟨(R Z3260 u111 111),(R Z7388 u46 46),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7568,(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R (R Z4801 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1734,Z5522,Z1734,Z1734⟩,⟨Z2644,Z6976,Z2644,Z2644⟩⟩,⟨⟨(R Z276 u78 78),Z3803,(R Z7719 u46 46),(R Z276 u78 78)⟩,⟨Z1169,Z5072,Z1169,Z1169⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨(R u53 Z2819 53),Z7119,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4131 u91 91),(R Z7842 u64 64),(R Z491 u78 78)⟩,⟨Z1335,(R Z5213 u91 91),Z1335,Z1335⟩,⟨(R u121 Z2119 121),(R Z6448 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3037 121),(R Z7256 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),Z4506,(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R u32 Z1512 32),Z5368,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u112 Z2273 112),Z6818,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3357,(R Z7412 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,(R Z7620 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,(R Z4824 u78 78),Z1082,Z1082⟩,⟨Z1788,Z5549,Z1788,Z1788⟩,⟨(R u60 Z2674 60),(R Z7006 u111 111),(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨Z334,Z3854,(R Z7755 u46 46),Z334⟩,⟨Z1192,(R Z5100 u91 91),Z1192,Z1192⟩,⟨Z1975,(R Z5767 u109 109),Z1975,Z1975⟩,⟨Z2882,(R Z7154 u46 46),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z560 4),(R Z4222 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,Z5249,Z1394,Z1394⟩,⟨Z2171,(R Z6553 u46 46),Z2171,Z2171⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7298 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z890 u50 50),Z4614,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1553,Z5411,Z1553,Z1553⟩,⟨Z2412,(R Z6859 u46 46),Z2412,Z2412⟩,⟨Z3422,(R Z7438 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,(R Z7651 u64 64),(R u68 Z164 68)⟩,⟨Z1117,(R Z4858 u78 78),Z1117,Z1117⟩,⟨(R u4 Z1838 4),Z5586,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2734 53),(R Z7036 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3879,(R (R Z7791 u46 46) u111 111),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),(R Z5134 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2016,(R Z5830 u109 109),Z2016,Z2016⟩,⟨(R u121 Z2934 121),(R Z7187 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z608,Z4311,Z608,Z608⟩,⟨Z1447,(R Z5303 u120 120),Z1447,Z1447⟩,⟨Z2188,Z6725,Z2188,Z2188⟩,⟨Z3205,Z7344,Z3205,Z3205⟩⟩,⟨⟨Z956,(R Z4757 u78 78),Z956,Z956⟩,⟨(R u15 Z1569 15),(R (R Z5446 u91 91) u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u112 Z2496 112),(R Z6898 u111 111),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3488,(R (R Z7460 u16 16) u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3560,(R (R Z7486 u16 16) u111 111),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5480 u91 91),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u114 Z2605 114),(R (R Z6942 u16 16) u46 46),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u65 Z218 65),Z3741,(R Z7694 u111 111),(R u65 Z218 65)⟩,⟨Z1150,(R (R Z4900 u78 78) u120 120),Z1150,Z1150⟩,⟨(R u117 Z1909 117),(R Z5685 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R (R Z7078 u16 16) u46 46),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z453,(R (R Z4018 u78 78) u109 109),(R Z7826 u64 64),Z453⟩,⟨Z1311,(R Z5188 u120 120),Z1311,Z1311⟩,⟨(R u112 Z2065 112),Z6256,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,Z7236,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z717 15),Z4387,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1499,(R Z5336 u120 120),Z1499,Z1499⟩,⟨(R Z2240 u111 111),(R Z6781 u16 16),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7393 u46 46),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7579,(R u65 Z34 65)⟩,⟨Z1044,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1044,Z1044⟩,⟨Z1743,(R Z5528 u120 120),Z1743,Z1743⟩,⟨Z2648,Z6983,Z2648,Z2648⟩⟩,⟨⟨Z281,Z3823,(R Z7724 u111 111),Z281⟩,⟨Z1177,(R Z5080 u109 109),Z1177,Z1177⟩,⟨Z1961,(R Z5730 u109 109),Z1961,Z1961⟩,⟨(R u117 Z2843 117),(R Z7125 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4150,(R (R (R Z7850 u46 46) u64 64) u111 111),(R u15 Z512 15)⟩,⟨Z1339,(R Z5220 u91 91),Z1339,Z1339⟩,⟨Z2136,(R Z6477 u46 46),Z2136,Z2136⟩,⟨(R u60 Z3062 60),(R Z7277 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4522 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1516 32),(R Z5378 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2292 u124 124),(R Z6828 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3376,(R Z7423 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,(R (R Z7631 u64 64) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R Z4840 u78 78),Z1098,Z1098⟩,⟨Z1815,(R Z5555 u120 120),Z1815,Z1815⟩,⟨(R u114 Z2696 114),(R Z7013 u111 111),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,(R Z7762 u64 64),(R u4 Z346 4)⟩,⟨(R u32 Z1200 32),Z5105,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1982,(R Z5785 u120 120),Z1982,Z1982⟩,⟨(R u57 Z2917 57),(R Z7164 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4246,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z5264 u120 120),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2176,(R Z6588 u46 46),Z2176,Z2176⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7303 u16 16) u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u114 Z903 114),(R Z4642 u109 109),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u32 Z1557 32),(R Z5419 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u15 Z2416 15),(R Z6873 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3428,(R (R Z7443 u16 16) u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3710,(R Z7666 u64 64),(R u68 Z168 68)⟩,⟨Z1122,(R (R Z4864 u78 78) u120 120),Z1122,Z1122⟩,⟨(R u68 Z1854 68),(R Z5659 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),Z7048,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R Z7796 u64 64),(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R Z5140 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2026,(R Z5837 u109 109),Z2026,Z2026⟩,⟨(R u121 Z2941 121),(R Z7193 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4330 u91 91),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1470,(R Z5313 u91 91),Z1470,Z1470⟩,⟨Z2194,(R Z6733 u16 16),Z2194,Z2194⟩,⟨Z3211,Z7353,Z3211,Z3211⟩⟩,⟨⟨(R Z968 u91 91),(R Z4763 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u15 Z1573 15),(R Z5454 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u112 Z2500 112),Z6905,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3498,(R (R Z7465 u16 16) u111 111),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,Z7502,(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R Z4789 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1692 65),(R (R Z5487 u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6949,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨Z237,Z3763,(R Z7702 u111 111),Z237⟩,⟨Z1154,Z5059,Z1154,Z1154⟩,⟨Z1928,(R Z5703 u120 120),Z1928,Z1928⟩,⟨(R u117 Z2789 117),Z7083,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z462,(R Z4044 u78 78),(R Z7832 u64 64),Z462⟩,⟨Z1320,Z5198,Z1320,Z1320⟩,⟨Z2083,(R Z6292 u64 64),Z2083,Z2083⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7242,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u15 Z721 15),Z4418,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u32 Z1503 32),Z5353,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2246,(R Z6787 u16 16),Z2246,Z2246⟩,⟨Z3331,(R Z7399 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3616,Z7586,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4812 u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u114 Z1750 114),(R Z5534 u109 109),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2660 u113 113),(R Z6989 u111 111),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z311,Z3829,(R (R Z7729 u46 46) u64 64),Z311⟩,⟨Z1181,(R Z5088 u91 91),Z1181,Z1181⟩,⟨Z1966,(R Z5749 u120 120),Z1966,Z1966⟩,⟨(R u117 Z2847 117),(R Z7141 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4190,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1347,Z5225,Z1347,Z1347⟩,⟨Z2152,Z6497,Z2152,Z2152⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7287 u46 46) u111 111),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4554,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1531,(R Z5386 u120 120),Z1531,Z1531⟩,⟨(R Z2319 u46 46),Z6833,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3384,(R Z7428 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,Z7635,(R u4 Z154 4)⟩,⟨Z1104,(R Z4847 u78 78),Z1104,Z1104⟩,⟨(R u4 Z1825 4),(R (R Z5562 u109 109) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),(R Z7021 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R Z7766 u111 111),(R u68 Z365 68)⟩,⟨Z1211,(R Z5111 u120 120),Z1211,Z1211⟩,⟨Z1998,(R Z5794 u109 109),Z1998,Z1998⟩,⟨(R u57 Z2922 57),(R (R Z7171 u64 64) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4274,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5275,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2180,(R (R Z6692 u46 46) u111 111),Z2180,Z2180⟩,⟨(R Z3183 u46 46),(R Z7316 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z917,(R Z4718 u120 120),Z917,Z917⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z5423 u91 91) u109 109),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u15 Z2420 15),(R (R Z6878 u46 46) u111 111),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3455,(R (R Z7449 u16 16) u46 46),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3721,(R Z7677 u64 64),(R u68 Z172 68)⟩,⟨Z1126,(R Z4871 u78 78),Z1126,Z1126⟩,⟨(R u68 Z1862 68),(R Z5664 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),Z7056,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3982 u78 78),Z7803,(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5149 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,Z5985,Z2030,Z2030⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z7198 u16 16) u46 46),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4339 u91 91) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1474,(R Z5318 u91 91),Z1474,Z1474⟩,⟨Z2210,Z6740,Z2210,Z2210⟩,⟨(R Z3235 u64 64),(R Z7367 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4768 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5462 u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6914 u111 111),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3527,(R (R Z7471 u16 16) u111 111),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R Z7477 u16 16),(R u1 Z5 1)⟩,⟨(R u4 Z986 4),(R Z4774 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u32 Z1611 32),(R (R Z5469 u91 91) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6928 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3729,(R (R Z7686 u64 64) u111 111),(R u65 Z202 65)⟩,⟨Z1131,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1131,Z1131⟩,⟨(R u53 Z1879 53),(R Z5672 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),(R Z7069 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3990 u78 78) u91 91),(R (R Z7812 u46 46) u111 111),(R u65 Z427 65)⟩,⟨Z1296,Z5163,Z1296,Z1296⟩,⟨(R Z2051 u48 48),Z6125,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2956 57),Z7216,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z658,(R (R Z4356 u91 91) u120 120),Z658,Z658⟩,⟨Z1484,(R Z5326 u91 91),Z1484,Z1484⟩,⟨Z2224,Z6759,Z2224,Z2224⟩,⟨Z3255,(R Z7384 u46 46),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3577,(R Z7560 u64 64),(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),(R Z4797 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1706 u113 113),(R (R Z5505 u91 91) u120 120),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2634,(R Z6968 u111 111),Z2634,Z2634⟩⟩,⟨⟨Z264,Z3791,Z7713,Z264⟩,⟨Z1161,(R Z5065 u109 109),Z1161,Z1161⟩,⟨(R Z1949 u46 46),Z5715,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2810 53),(R Z7115 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4126,(R (R Z7839 u46 46) u64 64),(R Z487 u78 78)⟩,⟨Z1330,(R Z5210 u91 91),Z1330,Z1330⟩,⟨(R u57 Z2102 57),(R Z6316 u16 16),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3014 57),(R Z7247 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),(R Z4497 u120 120),(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨Z1509,Z5362,Z1509,Z1509⟩,⟨(R Z2264 u48 48),(R (R Z6792 u16 16) u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3352,(R Z7409 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3635,(R Z7604 u64 64),Z88⟩,⟨(R u117 Z1069 117),(R (R Z4818 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1779,(R Z5543 u109 109),Z1779,Z1779⟩,⟨Z2666,(R Z7000 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z330,Z3837,(R Z7747 u64 64),Z330⟩,⟨Z1189,(R (R Z5094 u91 91) u109 109),Z1189,Z1189⟩,⟨Z1972,(R Z5763 u109 109),Z1972,Z1972⟩,⟨Z2878,(R Z7148 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z548 4),Z4210,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,Z5233,Z1364,Z1364⟩,⟨Z2164,(R Z6521 u111 111),Z2164,Z2164⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7295 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,(R Z4590 u109 109),Z864,Z864⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5395 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2388 112),(R Z6852 u46 46),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,(R (R Z7433 u16 16) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3686,(R Z7642 u64 64),(R u68 Z161 68)⟩,⟨Z1113,(R Z4854 u78 78),Z1113,Z1113⟩,⟨(R u4 Z1834 4),Z5580,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R (R Z7031 u46 46) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,(R Z7786 u64 64),(R u68 Z373 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5129,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2007,(R Z5813 u120 120),Z2007,Z2007⟩,⟨(R u121 Z2930 121),Z7183,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z599,Z4306,Z599,Z599⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5287 u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2185,Z6719,Z2185,Z2185⟩,⟨Z3200,(R Z7339 u46 46),Z3200,Z3200⟩⟩,⟨⟨Z940,(R (R Z4753 u78 78) u91 91),Z940,Z940⟩,⟨Z1566,(R Z5443 u91 91),Z1566,Z1566⟩,⟨(R u112 Z2493 112),Z6891,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3465,(R (R Z7457 u16 16) u46 46),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R (R (R Z7483 u16 16) u46 46) u111 111),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R (R Z4780 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5476 u91 91),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u114 Z2600 114),(R Z6936 u16 16),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3737,Z7691,(R u65 Z212 65)⟩,⟨Z1137,(R Z4896 u78 78),Z1137,Z1137⟩,⟨(R u117 Z1900 117),Z5679,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R Z7073 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,(R Z4010 u78 78),(R Z7819 u46 46),Z436⟩,⟨Z1305,(R Z5170 u109 109),Z1305,Z1305⟩,⟨(R Z2056 u48 48),Z6200,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7228,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4379,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1496,Z5331,Z1496,Z1496⟩,⟨(R Z2236 u111 111),(R Z6775 u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7389 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R Z7574 u46 46),(R u65 Z31 65)⟩,⟨(R u53 Z1039 53),(R (R Z4802 u78 78) u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1735 u50 50),Z5523,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2645,(R Z6978 u46 46),Z2645,Z2645⟩⟩,⟨⟨Z277,Z3806,(R Z7720 u111 111),Z277⟩,⟨Z1172,(R Z5073 u91 91),Z1172,Z1172⟩,⟨Z1955,(R Z5721 u120 120),Z1955,Z1955⟩,⟨(R u53 Z2820 53),Z7120,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z492 u78 78),Z4133,(R (R Z7843 u46 46) u111 111),(R Z492 u78 78)⟩,⟨Z1336,(R (R Z5214 u91 91) u109 109),Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z6449,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3039 121),(R Z7261 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4510,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1513 32),(R Z5369 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2275 112),Z6819,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3359,(R Z7417 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,(R Z7622 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z4825 u78 78),Z1088,Z1088⟩,⟨Z1808,Z5550,Z1808,Z1808⟩,⟨(R u60 Z2675 60),(R Z7008 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨(R u4 Z335 4),Z3858,(R Z7756 u111 111),(R u4 Z335 4)⟩,⟨(R u32 Z1193 32),(R Z5101 u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1976,(R Z5779 u120 120),Z1976,Z1976⟩,⟨(R Z2883 u64 64),(R Z7159 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4234,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1395 32),(R Z5254 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2173,(R Z6565 u64 64),Z2173,Z2173⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7299 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z895,Z4615,Z895,Z895⟩,⟨(R u32 Z1554 32),(R Z5413 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2413,Z6861,Z2413,Z2413⟩,⟨Z3424,(R (R Z7440 u16 16) u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3692,(R Z7656 u46 46),(R u68 Z165 68)⟩,⟨Z1118,(R Z4859 u78 78),Z1118,Z1118⟩,⟨(R u68 Z1848 68),Z5653,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z7038 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z384,Z3880,(R Z7792 u46 46),Z384⟩,⟨(R u57 Z1242 57),Z5136,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2022,(R Z5831 u109 109),Z2022,Z2022⟩,⟨(R u121 Z2937 121),(R Z7190 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z609,(R Z4314 u91 91),Z609,Z609⟩,⟨Z1455,Z5305,Z1455,Z1455⟩,⟨Z2189,(R Z6727 u46 46),Z2189,Z2189⟩,⟨Z3206,(R Z7349 u46 46),Z3206,Z3206⟩⟩,⟨⟨(R Z964 u91 91),(R Z4758 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u15 Z1570 15),(R (R Z5450 u91 91) u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u112 Z2497 112),(R Z6900 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3489,(R Z7462 u16 16),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R (R (R Z7487 u16 16) u64 64) u111 111),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R Z4785 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1659,(R (R Z5483 u91 91) u109 109),Z1659,Z1659⟩,⟨(R u114 Z2606 114),(R (R Z6943 u16 16) u111 111),(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u65 Z219 65),Z3753,(R Z7696 u64 64),(R u65 Z219 65)⟩,⟨Z1151,(R Z4903 u78 78),Z1151,Z1151⟩,⟨(R u117 Z1913 117),(R Z5686 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R (R Z7079 u16 16) u111 111),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z456,(R (R Z4019 u78 78) u109 109),(R (R Z7827 u46 46) u111 111),Z456⟩,⟨Z1315,(R Z5189 u120 120),Z1315,Z1315⟩,⟨(R u112 Z2067 112),Z6260,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7237 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u15 Z718 15),Z4403,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1500,Z5338,Z1500,Z1500⟩,⟨(R Z2241 u111 111),(R Z6782 u16 16),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3317,(R (R Z7394 u46 46) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,Z7581,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4808 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u114 Z1744 114),Z5530,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2649,Z6985,Z2649,Z2649⟩⟩,⟨⟨(R u15 Z290 15),Z3826,(R Z7726 u64 64),(R u15 Z290 15)⟩,⟨Z1178,(R Z5084 u120 120),Z1178,Z1178⟩,⟨Z1963,(R Z5731 u109 109),Z1963,Z1963⟩,⟨(R u117 Z2844 117),(R Z7127 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z517,Z4154,(R (R Z7851 u46 46) u64 64),Z517⟩,⟨Z1340,(R Z5221 u91 91),Z1340,Z1340⟩,⟨Z2140,(R Z6489 u64 64),Z2140,Z2140⟩,⟨(R u60 Z3066 60),(R Z7282 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4538 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1518,Z5381,Z1518,Z1518⟩,⟨Z2310,Z6829,Z2310,Z2310⟩,⟨Z3378,(R Z7424 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3651,(R Z7632 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R (R Z4841 u78 78) u109 109),Z1100,Z1100⟩,⟨Z1816,Z5557,Z1816,Z1816⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7015 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3862,(R (R Z7763 u46 46) u111 111),(R u4 Z347 4)⟩,⟨(R u32 Z1202 32),Z5106,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1984,Z5788,Z1984,Z1984⟩,⟨(R u57 Z2918 57),(R Z7166 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4247,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u60 Z1403 60),Z5266,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2177,(R Z6592 u111 111),Z2177,Z2177⟩,⟨(R Z3180 u64 64),(R (R Z7304 u16 16) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u114 Z905 114),(R Z4694 u120 120),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u32 Z1558 32),(R Z5420 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u15 Z2417 15),(R Z6874 u46 46),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3451,(R Z7444 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3716,(R Z7669 u46 46),(R u68 Z169 68)⟩,⟨Z1123,(R Z4866 u78 78),Z1123,Z1123⟩,⟨(R u68 Z1857 68),Z5661,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R Z7049 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3884,Z7797,(R u1 Z395 1)⟩,⟨Z1256,(R Z5144 u120 120),Z1256,Z1256⟩,⟨(R Z2027 u111 111),(R Z5864 u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2944 121),(R Z7195 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4334 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1471,(R Z5315 u91 91),Z1471,Z1471⟩,⟨Z2196,Z6734,Z2196,Z2196⟩,⟨(R Z3232 u64 64),(R Z7358 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4764 u78 78) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1594,(R Z5455 u91 91),Z1594,Z1594⟩,⟨(R u112 (R Z2501 u111 111) 112),Z6906,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3503,(R Z7466 u16 16),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,Z7506,(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R Z4790 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1694 65),(R (R Z5499 u91 91) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6953,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨Z248,Z3784,(R Z7704 u64 64),Z248⟩,⟨Z1155,Z5061,Z1155,Z1155⟩,⟨Z1937,(R Z5704 u120 120),Z1937,Z1937⟩,⟨Z2806,Z7107,Z2806,Z2806⟩⟩,⟨⟨Z464,(R Z4048 u78 78),(R Z7833 u46 46),Z464⟩,⟨Z1322,(R Z5200 u109 109),Z1322,Z1322⟩,⟨(R u57 Z2086 57),(R Z6301 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),Z7243,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4470,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1504 32),Z5354,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u60 Z2250 60),(R Z6788 u16 16),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3337,(R Z7400 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3617,(R Z7587 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4814 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u114 Z1752 114),Z5537,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2661 u113 113),Z6990,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z317,Z3830,(R (R Z7731 u64 64) u111 111),Z317⟩,⟨Z1182,(R Z5090 u91 91),Z1182,Z1182⟩,⟨Z1968,Z5752,Z1968,Z1968⟩,⟨(R u117 Z2848 117),(R Z7144 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4194 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1349,Z5226,Z1349,Z1349⟩,⟨(R Z2157 u46 46),Z6513,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7289 u46 46) u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4558 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1533,Z5388,Z1533,Z1533⟩,⟨(R Z2320 u46 46),(R Z6835 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,(R Z7429 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3680,Z7637,(R u4 Z156 4)⟩,⟨Z1105,(R Z4848 u78 78),Z1105,Z1105⟩,⟨(R u4 Z1827 4),(R Z5564 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R Z7023 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,(R (R Z7767 u64 64) u111 111),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),Z5113,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2000,(R Z5795 u109 109),Z2000,Z2000⟩,⟨(R u57 Z2926 57),(R Z7172 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4282 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5277 u109 109),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2181,(R (R Z6708 u64 64) u111 111),Z2181,Z2181⟩,⟨Z3196,(R Z7328 u46 46),Z3196,Z3196⟩⟩,⟨⟨Z924,(R Z4719 u120 120),Z924,Z924⟩,⟨(R u32 Z1562 32),(R Z5426 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u15 Z2421 15),(R (R Z6880 u46 46) u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3456,(R (R Z7450 u16 16) u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3722,(R Z7678 u46 46),(R u68 Z173 68)⟩,⟨Z1127,(R (R Z4872 u78 78) u120 120),Z1127,Z1127⟩,⟨(R u68 Z1863 68),Z5667,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z7057,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3984 u78 78),(R Z7805 u111 111),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5153 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2033,Z6040,Z2033,Z2033⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z7199 u16 16) u111 111),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4350 u91 91),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1475,(R (R Z5319 u91 91) u109 109),Z1475,Z1475⟩,⟨Z2212,Z6742,Z2212,Z2212⟩,⟨Z3237,(R Z7369 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4769 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5463 u91 91),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6916 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3528,(R Z7472 u16 16),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R (R Z7478 u16 16) u64 64),(R u1 Z7 1)⟩,⟨(R u4 Z987 4),(R Z4775 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 Z1617 32),(R Z5471 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u114 Z2597 114),(R Z6931 u64 64),(R u114 Z2597 114),(R u114 Z2597 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3732,(R Z7687 u64 64),(R u65 Z206 65)⟩,⟨Z1132,(R (R Z4881 u78 78) u109 109),Z1132,Z1132⟩,⟨(R u53 Z1885 53),Z5675,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),(R Z7070 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3994 u78 78),(R (R Z7814 u46 46) u64 64),(R u65 Z428 65)⟩,⟨Z1299,Z5164,Z1299,Z1299⟩,⟨(R Z2052 u48 48),Z6172,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7220,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z660,(R Z4361 u91 91),Z660,Z660⟩,⟨Z1485,Z5328,Z1485,Z1485⟩,⟨Z2225,(R Z6760 u46 46),Z2225,Z2225⟩,⟨(R Z3258 u111 111),(R Z7385 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R (R Z7565 u64 64) u111 111),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R Z4798 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1712,(R Z5508 u91 91),Z1712,Z1712⟩,⟨Z2635,(R Z6970 u64 64),Z2635,Z2635⟩⟩,⟨⟨Z270,Z3792,(R Z7714 u46 46),Z270⟩,⟨Z1163,(R Z5069 u120 120),Z1163,Z1163⟩,⟨(R Z1950 u46 46),Z5716,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7117 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4129 u91 91),(R Z7840 u111 111),(R Z488 u78 78)⟩,⟨Z1331,(R Z5211 u91 91),Z1331,Z1331⟩,⟨(R u121 Z2112 121),(R (R Z6340 u16 16) u111 111),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3015 57),Z7251,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z4498 u120 120),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1510,Z5363,Z1510,Z1510⟩,⟨(R u112 Z2269 112),Z6800,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3353,(R (R Z7410 u16 16) u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3637,(R Z7615 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z4821 u78 78),Z1076,Z1076⟩,⟨Z1782,Z5546,Z1782,Z1782⟩,⟨(R u60 Z2671 60),Z7001,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R Z332 u79 79),Z3839,(R Z7753 u64 64),(R Z332 u79 79)⟩,⟨(R u32 Z1190 32),(R Z5097 u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1973,(R (R Z5764 u109 109) u120 120),Z1973,Z1973⟩,⟨(R Z2880 u64 64),(R Z7149 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4214,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1366,Z5234,Z1366,Z1366⟩,⟨Z2166,(R Z6529 u64 64),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7296 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z885,(R Z4606 u120 120),Z885,Z885⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5396 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2391,(R Z6855 u64 64),Z2391,Z2391⟩,⟨Z3418,(R Z7434 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3689,(R Z7648 u46 46),(R u68 Z162 68)⟩,⟨Z1114,(R (R Z4855 u78 78) u120 120),Z1114,Z1114⟩,⟨(R u4 Z1836 4),(R Z5582 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3877,(R Z7787 u46 46),(R u68 Z377 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5130 u109 109),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2009,Z5816,Z2009,Z2009⟩,⟨(R u121 Z2931 121),(R Z7184 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z602 15),Z4309,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5288 u109 109) u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2186,Z6722,Z2186,Z2186⟩,⟨Z3203,(R Z7342 u64 64),Z3203,Z3203⟩⟩,⟨⟨Z942,(R Z4754 u78 78),Z942,Z942⟩,⟨(R u15 Z1567 15),(R Z5444 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u112 Z2494 112),Z6895,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3467,(R (R Z7458 u16 16) u111 111),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3553,(R (R Z7484 u16 16) u46 46),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R Z4782 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5477 u91 91) u120 120),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u114 Z2601 114),(R Z6937 u16 16),(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u65 Z213 65),Z3738,Z7692,(R u65 Z213 65)⟩,⟨Z1141,(R Z4897 u78 78),Z1141,Z1141⟩,⟨(R u117 Z1903 117),(R Z5682 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R Z7076 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,(R Z4013 u78 78),(R Z7822 u64 64),Z440⟩,⟨Z1308,(R Z5171 u109 109),Z1308,Z1308⟩,⟨(R u112 Z2058 112),(R Z6232 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7229,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4382,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1497,(R Z5332 u109 109),Z1497,Z1497⟩,⟨(R Z2237 u111 111),(R Z6778 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3263 u111 111),(R Z7391 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,Z7576,(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),(R (R Z4803 u78 78) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1736 u50 50),(R Z5524 u109 109),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2646,(R Z6981 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R Z279 u78 78),Z3808,(R Z7722 u64 64),(R Z279 u78 78)⟩,⟨Z1173,Z5074,Z1173,Z1173⟩,⟨Z1957,Z5724,Z1957,Z1957⟩,⟨(R u53 Z2821 53),Z7122,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z493,Z4134,(R (R Z7847 u64 64) u111 111),Z493⟩,⟨Z1337,(R Z5217 u91 91),Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z6469,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7262 u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4514,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1514 32),Z5371,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u112 Z2279 112),Z6823,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3373,(R Z7421 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,(R Z7626 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R Z4838 u78 78),Z1090,Z1090⟩,⟨Z1813,(R Z5551 u109 109),Z1813,Z1813⟩,⟨(R u60 Z2683 60),Z7009,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u4 Z340 4),Z3859,(R Z7758 u64 64),(R u4 Z340 4)⟩,⟨(R u32 Z1196 32),Z5103,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1977,Z5781,Z1977,Z1977⟩,⟨(R u57 Z2914 57),(R Z7162 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4238 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,Z5259,Z1396,Z1396⟩,⟨Z2174,(R Z6567 u64 64),Z2174,Z2174⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7301 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u114 Z897 114),Z4618,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u32 Z1555 32),(R Z5414 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u15 Z2414 15),(R Z6865 u46 46),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3425,(R (R Z7441 u16 16) u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3696,(R Z7659 u64 64),(R u68 Z166 68)⟩,⟨Z1119,(R (R Z4860 u78 78) u109 109),Z1119,Z1119⟩,⟨(R u68 Z1851 68),Z5654,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),Z7042,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,Z3881,(R (R Z7793 u46 46) u64 64),Z387⟩,⟨(R u57 Z1248 57),Z5137,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2024 u111 111),(R (R Z5833 u109 109) u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2938 121),(R Z7191 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4315 u91 91),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1464,(R Z5308 u120 120),Z1464,Z1464⟩,⟨Z2191,(R Z6728 u111 111),Z2191,Z2191⟩,⟨Z3208,(R Z7350 u111 111),Z3208,Z3208⟩⟩,⟨⟨Z966,(R Z4759 u78 78),Z966,Z966⟩,⟨Z1571,(R Z5452 u91 91),Z1571,Z1571⟩,⟨(R u112 Z2498 112),(R Z6902 u16 16),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3493,(R Z7463 u16 16),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R (R Z7488 u16 16) u64 64),(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),(R Z4787 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u1 Z1663 1),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z6944 u16 16),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨Z225,Z3754,Z7699,Z225⟩,⟨Z1152,Z5057,Z1152,Z1152⟩,⟨(R Z1919 u109 109),(R Z5698 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2787 117),(R Z7080 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z459,(R (R Z4034 u78 78) u120 120),(R (R Z7829 u46 46) u64 64),Z459⟩,⟨Z1317,Z5192,Z1317,Z1317⟩,⟨(R u112 Z2071 112),(R Z6280 u46 46),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7239,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4406 u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1501 32),Z5339,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2242,(R Z6783 u16 16),Z2242,Z2242⟩,⟨Z3319,(R (R Z7396 u64 64) u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3614,Z7582,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u114 Z1746 114),Z5531,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2658,Z6986,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z301 15),Z3827,(R (R Z7727 u46 46) u111 111),(R u15 Z301 15)⟩,⟨Z1179,Z5086,Z1179,Z1179⟩,⟨Z1964,(R Z5743 u120 120),Z1964,Z1964⟩,⟨(R u117 Z2845 117),(R Z7133 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z523,(R Z4174 u120 120),(R (R Z7852 u64 64) u111 111),Z523⟩,⟨Z1343,Z5223,Z1343,Z1343⟩,⟨Z2145,(R Z6492 u64 64),Z2145,Z2145⟩,⟨(R u60 Z3072 60),(R Z7284 u111 111),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u1 Z828 1),Z4546,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1519,(R Z5382 u109 109),Z1519,Z1519⟩,⟨(R Z2316 u46 46),Z6830,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3380,(R Z7425 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3672,Z7633,(R u4 Z145 4)⟩,⟨Z1101,(R Z4844 u78 78),Z1101,Z1101⟩,⟨Z1818,Z5558,Z1818,Z1818⟩,⟨(R u53 Z2721 53),(R Z7018 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3863,(R Z7764 u46 46),(R u4 Z353 4)⟩,⟨Z1205,(R Z5107 u109 109),Z1205,Z1205⟩,⟨Z1986,(R Z5791 u109 109),Z1986,Z1986⟩,⟨(R u57 Z2920 57),(R (R Z7167 u46 46) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4250,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u60 Z1404 60),(R Z5269 u109 109),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2178,(R Z6672 u64 64),Z2178,Z2178⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7305 u16 16),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u114 Z908 114),(R Z4714 u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5421 u91 91),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2418,(R Z6875 u111 111),Z2418,Z2418⟩,⟨Z3452,(R Z7447 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3718,(R Z7672 u64 64),(R u68 Z170 68)⟩,⟨Z1124,(R Z4867 u78 78),Z1124,Z1124⟩,⟨(R u68 Z1859 68),Z5662,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R Z7052 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3885,(R Z7800 u111 111),(R u1 Z401 1)⟩,⟨(R u121 Z1268 121),Z5147,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2028 u111 111),Z5868,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7196 u16 16),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4337 u91 91) u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1472,(R Z5316 u91 91),Z1472,Z1472⟩,⟨Z2198,Z6737,Z2198,Z2198⟩,⟨(R Z3233 u64 64),(R Z7361 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z970,(R Z4766 u78 78),Z970,Z970⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5456 u91 91) u109 109),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6907,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3505,(R (R Z7467 u16 16) u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7511 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R Z4791 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1698 65),(R Z5501 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6964,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨Z249,Z3786,(R Z7708 u46 46),Z249⟩,⟨Z1157,Z5062,Z1157,Z1157⟩,⟨(R Z1945 u46 46),Z5707,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2807 53),Z7108,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z466,Z4121,Z7835,Z466⟩,⟨Z1325,(R Z5204 u120 120),Z1325,Z1325⟩,⟨(R u57 Z2089 57),(R Z6305 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),(R Z7244 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4474,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1506,(R Z5355 u109 109),Z1506,Z1506⟩,⟨(R u60 Z2252 60),(R (R Z6789 u16 16) u46 46),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3339,(R Z7401 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3619,(R Z7593 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4815 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u114 Z1755 114),(R Z5538 u120 120),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2662 u113 113),(R Z6991 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z323,Z3832,(R Z7732 u64 64),Z323⟩,⟨(R u32 Z1184 32),(R Z5091 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1969,(R Z5753 u109 109),Z1969,Z1969⟩,⟨(R Z2857 u120 120),Z7145,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4198,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1352,(R Z5227 u109 109),Z1352,Z1352⟩,⟨(R Z2159 u46 46),Z6515,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7291 u64 64) u111 111),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4574 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1535,Z5389,Z1535,Z1535⟩,⟨Z2321,(R Z6838 u64 64),Z2321,Z2321⟩,⟨Z3412,(R (R Z7430 u16 16) u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3682,(R Z7639 u46 46),(R u4 Z157 4)⟩,⟨Z1107,(R Z4849 u78 78),Z1107,Z1107⟩,⟨(R u4 Z1828 4),(R Z5565 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),(R Z7026 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,(R Z7768 u64 64),(R u68 Z367 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5114,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2001,(R Z5807 u120 120),Z2001,Z2001⟩,⟨(R u57 Z2927 57),(R Z7173 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4297 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5280,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2182,(R Z6709 u64 64),Z2182,Z2182⟩,⟨Z3197,(R Z7331 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z930,Z4730,Z930,Z930⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5427 u91 91) u120 120),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R Z2422 u48 48),(R (R Z6882 u64 64) u111 111),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3458,(R Z7451 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3725,(R Z7681 u64 64),(R u68 Z174 68)⟩,⟨Z1128,(R Z4874 u78 78),Z1128,Z1128⟩,⟨(R u68 Z1864 68),(R Z5668 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R Z7064 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3986 u78 78),Z7806,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5156,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2040,Z6068,Z2040,Z2040⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7200 u16 16),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4353 u91 91) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1476,(R Z5322 u91 91),Z1476,Z1476⟩,⟨Z2215,(R Z6747 u64 64),Z2215,Z2215⟩,⟨Z3242,(R Z7373 u46 46),Z3242,Z3242⟩⟩,⟨⟨(R u4 Z980 4),(R Z4770 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5464 u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u112 Z2506 112),(R Z6917 u16 16),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3530,(R Z7474 u16 16),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3538,(R (R Z7480 u16 16) u111 111),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R (R Z4776 u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5472 u91 91),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u114 Z2598 114),(R Z6934 u16 16),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3733,Z7688,(R u65 Z207 65)⟩,⟨Z1134,(R (R Z4882 u78 78) u109 109),Z1134,Z1134⟩,⟨(R u53 Z1888 53),(R Z5676 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),(R Z7071 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3996 u78 78),(R (R Z7816 u64 64) u111 111),(R u65 Z430 65)⟩,⟨Z1300,(R Z5167 u109 109),Z1300,Z1300⟩,⟨Z2053,Z6189,Z2053,Z2053⟩,⟨(R u121 Z2978 121),(R Z7223 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z669,(R Z4362 u91 91),Z669,Z669⟩,⟨Z1487,Z5329,Z1487,Z1487⟩,⟨Z2230,(R Z6763 u64 64),Z2230,Z2230⟩,⟨Z3259,(R Z7387 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z7567,(R u65 Z29 65)⟩,⟨(R u53 Z1036 53),(R (R Z4799 u78 78) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1714,Z5521,Z1714,Z1714⟩,⟨Z2639,Z6973,Z2639,Z2639⟩⟩,⟨⟨(R Z275 u78 78),Z3801,(R Z7715 u111 111),(R Z275 u78 78)⟩,⟨Z1164,Z5071,Z1164,Z1164⟩,⟨Z1952,(R Z5717 u109 109),Z1952,Z1952⟩,⟨(R u53 Z2818 53),Z7118,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z490,(R Z4130 u91 91),(R (R Z7841 u64 64) u111 111),Z490⟩,⟨Z1333,(R Z5212 u91 91),Z1333,Z1333⟩,⟨(R u121 Z2117 121),Z6425,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3036 121),(R Z7253 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z4499 u120 120),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u32 Z1511 32),(R Z5365 u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2270,Z6812,Z2270,Z2270⟩,⟨Z3355,(R Z7411 u16 16),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3639,(R Z7617 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1079,(R (R Z4822 u78 78) u120 120),Z1079,Z1079⟩,⟨Z1787,(R Z5547 u120 120),Z1787,Z1787⟩,⟨Z2672,(R Z7005 u46 46),Z2672,Z2672⟩⟩,⟨⟨(R Z333 u79 79),Z3841,Z7754,(R Z333 u79 79)⟩,⟨(R u32 Z1191 32),(R (R Z5098 u91 91) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1974,(R Z5766 u109 109),Z1974,Z1974⟩,⟨(R Z2881 u64 64),(R Z7151 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4218,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1367,Z5248,Z1367,Z1367⟩,⟨Z2167,(R Z6531 u64 64),Z2167,Z2167⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7297 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z887 u50 50),Z4613,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5410,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6858,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3420,(R Z7435 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3690,(R Z7649 u111 111),(R u68 Z163 68)⟩,⟨Z1116,(R Z4857 u78 78),Z1116,Z1116⟩,⟨(R u4 Z1837 4),(R Z5583 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R (R Z7035 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3878,(R Z7790 u64 64),(R u68 Z378 68)⟩,⟨Z1235,Z5133,Z1235,Z1235⟩,⟨Z2010,(R (R Z5828 u109 109) u120 120),Z2010,Z2010⟩,⟨(R u121 Z2933 121),(R Z7185 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z603 15),Z4310,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5290 u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2187,Z6724,Z2187,Z2187⟩,⟨Z3204,Z7343,Z3204,Z3204⟩⟩,⟨⟨Z950,(R Z4756 u78 78),Z950,Z950⟩,⟨Z1568,(R Z5445 u91 91),Z1568,Z1568⟩,⟨(R u112 Z2495 112),(R Z6897 u46 46),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3483,(R Z7459 u16 16),Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3559,(R (R (R Z7485 u16 16) u46 46) u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R Z4783 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5479 u91 91),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u114 Z2602 114),(R Z6940 u16 16),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u65 Z214 65),Z3739,(R Z7693 u46 46),(R u65 Z214 65)⟩,⟨Z1146,(R (R Z4899 u78 78) u120 120),Z1146,Z1146⟩,⟨(R u117 Z1907 117),(R (R Z5683 u109 109) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7077 u16 16),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z447,(R (R Z4017 u78 78) u109 109),Z7825,Z447⟩,⟨Z1310,Z5186,Z1310,Z1310⟩,⟨(R u112 Z2061 112),(R Z6236 u16 16),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2982 121),(R Z7234 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4386,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1498,Z5335,Z1498,Z1498⟩,⟨(R Z2238 u111 111),(R Z6780 u16 16),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u112 Z3293 112),(R (R Z7392 u46 46) u111 111),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,(R Z7577 u64 64),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R (R Z4804 u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1738 u50 50),Z5527,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2647,Z6982,Z2647,Z2647⟩⟩,⟨⟨(R Z280 u78 78),Z3809,(R Z7723 u46 46),(R Z280 u78 78)⟩,⟨Z1176,Z5078,Z1176,Z1176⟩,⟨Z1959,(R (R Z5728 u109 109) u120 120),Z1959,Z1959⟩,⟨(R u53 Z2822 53),(R Z7124 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z500 15),Z4135,(R Z7848 u64 64),(R u15 Z500 15)⟩,⟨Z1338,(R (R Z5218 u91 91) u120 120),Z1338,Z1338⟩,⟨(R Z2131 u109 109),Z6471,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u60 Z3061 60),(R Z7264 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u1 Z814 1),Z4518,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1515 32),(R Z5374 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2281 112),(R Z6825 u46 46),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3375,(R (R Z7422 u16 16) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3645,(R (R Z7629 u46 46) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1097,(R Z4839 u78 78),Z1097,Z1097⟩,⟨Z1814,Z5554,Z1814,Z1814⟩,⟨(R u60 Z2684 60),Z7010,(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R u4 Z341 4),Z3860,(R Z7759 u46 46),(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),Z5104,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1978,(R Z5784 u120 120),Z1978,Z1978⟩,⟨(R u57 Z2916 57),(R Z7163 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4245,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u60 Z1398 60),Z5263,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2175,(R Z6568 u64 64),Z2175,Z2175⟩,⟨Z3158,(R Z7302 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u114 Z899 114),(R (R Z4634 u109 109) u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5417,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2415,(R Z6870 u46 46),Z2415,Z2415⟩,⟨Z3427,(R Z7442 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3708,(R Z7663 u46 46),(R u68 Z167 68)⟩,⟨Z1120,(R Z4863 u78 78),Z1120,Z1120⟩,⟨(R u68 Z1853 68),(R Z5655 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),Z7043,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R (R Z7795 u64 64) u111 111),(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),Z5139,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2025 u111 111),(R (R Z5834 u109 109) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2940 121),(R Z7192 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4322 u91 91),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1469,(R Z5309 u120 120),Z1469,Z1469⟩,⟨Z2193,(R Z6730 u64 64),Z2193,Z2193⟩,⟨Z3209,(R Z7352 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4760 u78 78) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u15 Z1572 15),(R Z5453 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u112 Z2499 112),Z6904,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3495,(R (R Z7464 u16 16) u46 46),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7501,(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R Z4788 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1689 65),(R (R Z5486 u91 91) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R (R Z6945 u16 16) u64 64),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨Z228,Z3756,(R Z7701 u46 46),Z228⟩,⟨Z1153,(R Z5058 u91 91),Z1153,Z1153⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R (R Z7081 u16 16) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z461,(R Z4042 u78 78),(R (R Z7831 u64 64) u111 111),Z461⟩,⟨Z1319,Z5194,Z1319,Z1319⟩,⟨(R Z2079 u120 120),(R Z6284 u111 111),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7241,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u15 Z720 15),Z4414,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1502 32),Z5352,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u60 Z2245 60),(R Z6784 u16 16),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3325,(R Z7397 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3615,(R Z7584 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4811 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1749,Z5532,Z1749,Z1749⟩,⟨Z2659,(R Z6988 u46 46),Z2659,Z2659⟩⟩,⟨⟨Z304,Z3828,(R Z7728 u46 46),Z304⟩,⟨Z1180,Z5087,Z1180,Z1180⟩,⟨Z1965,(R Z5748 u120 120),Z1965,Z1965⟩,⟨(R u117 Z2846 117),(R Z7136 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4182,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1346,Z5224,Z1346,Z1346⟩,⟨Z2151,Z6493,Z2151,Z2151⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7286 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z833,Z4550,Z833,Z833⟩,⟨Z1520,Z5385,Z1520,Z1520⟩,⟨(R Z2318 u46 46),Z6831,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3382,(R Z7427 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3674,Z7634,(R u4 Z147 4)⟩,⟨Z1102,(R (R Z4845 u78 78) u120 120),Z1102,Z1102⟩,⟨(R u4 Z1822 4),(R Z5561 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),(R Z7019 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3864,(R (R Z7765 u46 46) u64 64),(R u68 Z361 68)⟩,⟨Z1209,Z5110,Z1209,Z1209⟩,⟨Z1995,(R (R Z5792 u109 109) u120 120),Z1995,Z1995⟩,⟨(R u57 Z2921 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4254 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5273 u120 120),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2179,(R (R Z6689 u46 46) u111 111),Z2179,Z2179⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7306 u16 16) u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z911,(R Z4717 u120 120),Z911,Z911⟩,⟨(R u32 Z1560 32),(R Z5422 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u15 Z2419 15),(R Z6877 u64 64),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3454,(R Z7448 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3719,(R Z7674 u46 46),(R u68 Z171 68)⟩,⟨Z1125,(R (R Z4868 u78 78) u109 109),Z1125,Z1125⟩,⟨(R u68 Z1860 68),Z5663,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R Z7053 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3886,(R Z7802 u64 64),(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),Z5148,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2029 u111 111),(R Z5871 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2946,(R Z7197 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4338 u91 91) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1473,(R Z5317 u91 91),Z1473,Z1473⟩,⟨Z2207,Z6738,Z2207,Z2207⟩,⟨(R Z3234 u64 64),(R Z7366 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4767 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5460 u91 91) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6913 u46 46),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3517,(R Z7468 u16 16),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R Z7521 u64 64),(R u65 Z23 65)⟩,⟨Z1018,(R Z4794 u78 78),Z1018,Z1018⟩,⟨(R u65 Z1700 65),(R Z5502 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6965,Z2613,Z2613⟩⟩,⟨⟨Z250,Z3787,(R Z7711 u64 64),Z250⟩,⟨Z1158,Z5063,Z1158,Z1158⟩,⟨Z1947,Z5708,Z1947,Z1947⟩,⟨(R u53 Z2808 53),Z7112,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z476,Z4122,(R Z7836 u64 64),Z476⟩,⟨Z1326,Z5206,Z1326,Z1326⟩,⟨(R u57 Z2095 57),(R Z6309 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),(R Z7245 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4478,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1507,Z5358,Z1507,Z1507⟩,⟨(R u60 Z2256 60),(R (R Z6790 u16 16) u111 111),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3341,(R Z7405 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,(R Z7596 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4816 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1760,Z5540,Z1760,Z1760⟩,⟨(R Z2663 u113 113),Z6995,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R Z328 u79 79),Z3833,(R Z7740 u64 64),(R Z328 u79 79)⟩,⟨Z1186,(R Z5092 u91 91),Z1186,Z1186⟩,⟨Z1970,(R Z5757 u120 120),Z1970,Z1970⟩,⟨Z2866,Z7146,Z2866,Z2866⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4206,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨(R Z2161 u46 46),(R Z6517 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7292 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4582,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1544,(R Z5392 u109 109),Z1544,Z1544⟩,⟨(R u112 Z2385 112),(R Z6844 u46 46),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3413,(R (R Z7431 u16 16) u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3683,(R Z7640 u111 111),(R u4 Z158 4)⟩,⟨Z1108,(R Z4850 u78 78),Z1108,Z1108⟩,⟨(R u4 Z1831 4),(R Z5577 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2727 53),(R Z7028 u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,(R Z7775 u64 64),(R u68 Z371 68)⟩,⟨(R Z1231 u120 120),Z5127,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2003,Z5809,Z2003,Z2003⟩,⟨(R u57 Z2928 57),Z7176,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4298 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5281 u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2183,(R Z6712 u64 64),Z2183,Z2183⟩,⟨Z3198,Z7333,Z3198,Z3198⟩⟩,⟨⟨Z935,(R Z4751 u78 78),Z935,Z935⟩,⟨Z1564,(R Z5429 u91 91),Z1564,Z1564⟩,⟨(R u112 Z2491 112),(R Z6883 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3460,(R (R Z7452 u16 16) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3726,(R (R Z7682 u46 46) u111 111),(R u1 Z176 1)⟩,⟨Z1129,(R Z4875 u78 78),Z1129,Z1129⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7067 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3987 u78 78),Z7810,(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),(R Z5157 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2042,Z6077,Z2042,Z2042⟩,⟨(R u57 Z2952 57),(R (R Z7201 u16 16) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4354 u91 91) u120 120),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1479,(R (R Z5323 u91 91) u120 120),Z1479,Z1479⟩,⟨Z2217,(R Z6749 u16 16),Z2217,Z2217⟩,⟨Z3244,(R Z7376 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z982 4),(R Z4772 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1607 32),(R (R Z5465 u91 91) u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6920,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,(R (R Z7475 u16 16) u46 46),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38673 ok38673)
