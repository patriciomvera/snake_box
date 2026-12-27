import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35016 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375413) (lf 999883789201260558) (lf 155653)) (node (lf 3825606697) (lf 138546787287045) (lf 118759872987196) (lf 3825606697)) (node (lf 5973352521) (lf 8855364995867386429492) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 9150666047623862812768) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 3457381) (lf 84672327663636) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 139653412601863) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 1080966172667183162) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 1022431474555158548) (lf 7584194637) (lf 7584194637))) (node (node (lf 810731505810817156) (lf 125351036813317) (lf 96767089967126) (lf 810731505810817156)) (node (lf 12819259559) (lf 125351037141036) (lf 12819259559) (lf 12819259559)) (node (lf 48933972254741) (lf 139651667673164) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 15235072038) (lf 679987) (lf 679987))) (node (node (lf 4228128795) (lf 963872580610506757) (lf 103364830920736) (lf 4228128795)) (node (lf 17114325179) (lf 8486430111093989425198) (lf 17114325179) (lf 17114325179)) (node (lf 16913268957) (lf 1117015860944044116) (lf 16913268957) (lf 16913268957)) (node (lf 139104127525053) (lf 990874390789013516) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335443) (lf 3547567) (lf 91268994875406) (lf 1335443)) (node (lf 3959808043) (lf 1117010363385823237) (lf 8560226106682844512324) (lf 3959808043)) (node (lf 5302214723) (lf 1144031965176578100) (lf 5302214723) (lf 5302214723)) (node (lf 66528037642313) (lf 9150666050922397696102) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 8560027921910960783380) (lf 81605370723237347941498886)) (node (lf 16174686353) (lf 837765192095219756) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412365) (lf 1135009369000984634) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211047) (lf 16845553686) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214797333) (lf 837765197128482862) (lf 8560009910810986151962) (lf 2214797333)) (node (lf 16711622837) (lf 1135030259721961516) (lf 16711622837) (lf 16711622837)) (node (lf 122610110881991) (lf 1026933971449708622) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131061) (lf 1044959920737026108) (lf 8121131061) (lf 8121131061))) (node (node (lf 794657) (lf 927853682350473292) (lf 91270471270436) (lf 794657)) (node (lf 104466222547104) (lf 9298122879135705120814) (lf 104466222547104) (lf 104466222547104)) (node (lf 1585320401054597152) (lf 139654889177172) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3449251) (lf 87970325725196) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171591) (lf 3244369) (lf 999903580410855438) (lf 1171591)) (node (lf 90671650296583557193433100) (lf 17046388741) (lf 14899871824) (lf 90671650296583557193433100)) (node (lf 12248998395249496195084) (lf 9150620987438333214772) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9150666052579048063176) (lf 1022408384273760268) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5435957261) (lf 3187075) (lf 8560136008302017871892) (lf 5435957261)) (node (lf 12550824099) (lf 1116991671687872556) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 1144040761672384570) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 124809469181978) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576596) (lf 837768490630152197) (lf 7969849208440028119066) (lf 7969822190145161576596)) (node (lf 103916399583387) (lf 6862999539014284247086) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769431) (lf 1135020364117262414) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 1044959922079203408) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351717) (lf 139651668025420) (lf 8560172046994641551398) (lf 1351717)) (node (lf 125907840311491) (lf 8855473078959908634670) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714764448) (lf 9150666042126304673878) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293463) (lf 990896381021896716) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384593) (lf 3293529) (lf 14899331086) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 1080989262411497479) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 9150503897146556252218) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 1022405085873045518) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 98964972404780) (lf 122060555845652) (lf 10134659219)) (node (lf 101716973625493) (lf 963882476215304236) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855378520966094717072) (lf 1026932871938080844) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132506789224625) (lf 15235022880) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214813709) (lf 1035926877187244037) (lf 14899429402) (lf 2214813709)) (node (lf 8389107765) (lf 8486340039101441851438) (lf 8389107765) (lf 8389107765)) (node (lf 136904298930377) (lf 117653784674388) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121530463204868280) (lf 7674485122781442850828) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10847144904496058220550) (lf 117653516222469) (lf 103366441533496) (lf 10847144904496058220550)) (node (lf 118211393151171) (lf 8855274923874838855732) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644037) (lf 1080990361923141722) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309863) (lf 7674512145478718750734) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 7674566188674247294990) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 17046741076) (lf 990906279982137406) (lf 11879653543)) (node (lf 14027399367) (lf 963869282075836468) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1144050659827318880) (lf 1908841) (lf 1908841))) (node (node (lf 3020005387) (lf 3408231) (lf 7969714097152671875092) (lf 3020005387)) (node (lf 62125695688749) (lf 1135039055815114759) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439694991) (lf 963872580879171642) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315693613) (lf 1044959918052671508) (lf 7315693613) (lf 7315693613))) (node (node (lf 98966248267908) (lf 131948911886341) (lf 104463671476246) (lf 98966248267908)) (node (lf 104465954128038) (lf 17046339628) (lf 104465954128038) (lf 104465954128038)) (node (lf 102762974708232082422267924) (lf 8486529206778466173004) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007251) (lf 16845766704) (lf 2007251) (lf 2007251))) (node (node (lf 1812127759) (lf 1008908577555300359) (lf 104464342564896) (lf 1812127759)) (node (lf 12819341489) (lf 1144027566727348270) (lf 12819341489) (lf 12819341489)) (node (lf 123710025162959) (lf 1080989262411497556) (lf 123710025162959) (lf 123710025162959)) (node (lf 1139548160517701820) (lf 6936669403027247153164) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 106501) (lf 3211591) (lf 7305739393590442262542) (lf 106501)) (node (lf 12550791339) (lf 139652338728965) (lf 14765555780) (lf 12550791339)) (node (lf 6107521035) (lf 1116991671688183860) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803303) (lf 1144050660229972070) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 783705509597364358) (lf 3539313) (lf 990888684977258516) (lf 783705509597364358)) (node (lf 3557187619) (lf 1026916379263352876) (lf 3557187619) (lf 3557187619)) (node (lf 62127843434569) (lf 8855446063959214129210) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 1022413882771505178) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972959257) (lf 963865983540641797) (lf 8560027925209495666714) (lf 5972959257)) (node (lf 16711622825) (lf 1117018059967332396) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631447) (lf 139651801841742) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 124809469476926) (lf 7852564565) (lf 7852564565))) (node (node (lf 15100813457) (lf 963882479369502796) (lf 990893084097576996) (lf 15100813457)) (node (lf 13356277955) (lf 1080959575597465646) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 1080981565830021206) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178761) (lf 7231916387398939181068) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335889) (lf 3391829) (lf 999906878945787918) (lf 335889)) (node (lf 90673421238057828838834188) (lf 1080987064797626464) (lf 14899937368) (lf 90673421238057828838834188)) (node (lf 12249124497688531337228) (lf 1144046258827952180) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9150666052579047833768) (lf 1022424876948422668) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9731956877) (lf 3416479) (lf 999903580813508628) (lf 9731956877)) (node (lf 33538930286629) (lf 102260219002924) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595529) (lf 9298276008120105762874) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 16845586458) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3959644171) (lf 927840488210939956) (lf 104463939911706) (lf 3959644171)) (node (lf 9224227824150619963546) (lf 8264952088618760306734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769429) (lf 9150593980134220103758) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 1044959922616074328) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 55528894308389) (lf 113255738097669) (lf 8560136023695180660784) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 9298239972726016966702) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 1144050659156230230) (lf 827491) (lf 827491)) (node (lf 3490077) (lf 8560172032700990390284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646761) (lf 3473755) (lf 990874391325884436) (lf 1646761)) (node (lf 105015240155303) (lf 1117018059967332359) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 927843783860142138) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 1022431474152505358) (lf 2056431) (lf 2056431))) (node (node (lf 10403111059) (lf 112155286667269) (lf 127553281785876) (lf 10403111059)) (node (lf 134702322458773) (lf 1117004865827602476) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1135019264605585484) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 1022421580024102948) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4093861901) (lf 1116991671687872517) (lf 999889287967440928) (lf 4093861901)) (node (lf 139100906021045) (lf 1144016571610906670) (lf 139100906021045) (lf 139100906021045)) (node (lf 1117015867454570648) (lf 1135024762163740756) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007675) (lf 5682263784414951669772) (lf 1007675) (lf 1007675))) (node (node (lf 11745419427) (lf 123151745449989) (lf 999917876880801848) (lf 11745419427)) (node (lf 8486430125394151096454) (lf 7600977391653600460852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229124) (lf 1117024657037197402) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506477) (lf 81373390077966) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 87970459942926) (lf 1597573)) (node (lf 12416524453) (lf 117656670388310) (lf 122060556189758) (lf 12416524453)) (node (lf 14564270277) (lf 1035926877187506228) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 9298194966416557129828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 87970862596116) (lf 81000834017446539126980612)) (node (lf 11216124826914795094032) (lf 1135043453861691397) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781650092566125297862) (lf 9150548933142830039098) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 1022405086409916438) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429659287) (lf 138546786959365) (lf 14899396630) (lf 14429659287)) (node (lf 104465551376534) (lf 139652338729004) (lf 104465551376534) (lf 104465551376534)) (node (lf 48934106488855) (lf 9150621000632472748108) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 124809469427768) (lf 1859795) (lf 1859795))) (node (node (lf 1288047087359016974) (lf 1080966174076698682) (lf 999913477223612448) (lf 1288047087359016974)) (node (lf 12819243169) (lf 1026916379263664174) (lf 12819243169) (lf 12819243169)) (node (lf 123160269340878) (lf 1117019159478976596) (lf 123160269340878) (lf 123160269340878)) (node (lf 140204511707326) (lf 999883789067042828) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1155205) (lf 3440973) (lf 990895281644470286) (lf 1155205)) (node (lf 837765199679471754) (lf 126450683035653) (lf 114362497499206) (lf 837765199679471754)) (node (lf 13893198019) (lf 9150593965840568942644) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915945) (lf 1144052859924349040) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927837190347636870) (lf 3539315) (lf 7969822183543728963604) (lf 927837190347636870)) (node (lf 11289668610479358230546) (lf 837768490630152236) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53331750395921) (lf 8486529196882861523002) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194319) (lf 1022425977399590938) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416393367) (lf 1035923578652311557) (lf 6936804518712649908250) (lf 12416393367)) (node (lf 1531963) (lf 1117019159478976556) (lf 1531963) (lf 1531963)) (node (lf 999917878962176150) (lf 8855401038958056620110) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16712114405) (lf 124809469526084) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422855203) (lf 1026932874152804428) (lf 104464611000356) (lf 3422855203)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 8486511197877514797142) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293449) (lf 6936804511016068513804) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253511) (lf 3539285) (lf 990900779202691086) (lf 1253511)) (node (lf 34637904994343) (lf 1135030260326170720) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849485) (lf 7600977394952135344186) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 120955675107340) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 3539325) (lf 8560172037099036901396) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 1026922976333217836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 7896134317226884448332) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 1022420480244023328) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6107389979) (lf 963869285229969460) (lf 990906277566218266) (lf 6107389979)) (node (lf 33539064504365) (lf 1144013273075974190) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048106303450790821912) (lf 9298194954321929224270) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496542763149099064) (lf 2056412) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1026913085091496068) (lf 1035941172919189582) (lf 990899681972748336) (lf 1026913085091496068)) (node (lf 56630151028807) (lf 1144052855495163950) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859779) (lf 1080987063388209242) (lf 1859779) (lf 1859779)) (node (lf 3490079) (lf 118756651761676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 80396297311661228071944203) (lf 3375457) (lf 6789095454835348815892) (lf 80396297311661228071944203)) (node (lf 131404458762415) (lf 139653278638180) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523139655) (lf 9150512904345811009594) (lf 44535523139655) (lf 44535523139655)) (node (lf 1859755) (lf 16845488142) (lf 1859755) (lf 1859755))) (node (node (lf 14161240211) (lf 113254932512773) (lf 990876590483390486) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1026933971449659436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 8486466156383682871372) (lf 5704933395) (lf 5704933395)) (node (lf 958563) (lf 15235055652) (lf 958563) (lf 958563))) (node (node (lf 4093812749) (lf 139650056749061) (lf 96767761055776) (lf 4093812749)) (node (lf 4228341807) (lf 918829987535618094) (lf 4228341807) (lf 4228341807)) (node (lf 1558312547387064394) (lf 126450683035732) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2072701) (lf 6936642381429482881036) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 126450682986501) (lf 14899675192) (lf 1384489)) (node (lf 1646665) (lf 8265060178308352278580) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 139654620708954) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 990874390923231246) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 8560027918612425900046) (lf 1597575)) (node (lf 15637881001) (lf 1035945571099918422) (lf 999907982081310788) (lf 15637881001)) (node (lf 15638143177) (lf 963869282344288308) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642341) (lf 1144046262049177700) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112159649513604) (lf 3506539) (lf 7231862348601457147924) (lf 112159649513604)) (node (lf 11879702673) (lf 139654889250940) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125265038) (lf 1026922976333479994) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 1022435872735952918) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677910037) (lf 17046011911) (lf 7674566195271317061658) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 136347495645228) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103367511405016791359471638) (lf 1144050658485141580) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007157) (lf 1022431477239513148) (lf 2007157) (lf 2007157))) (node (node (lf 1288063580033433614) (lf 1135009369000722437) (lf 14765260832) (lf 1288063580033433614)) (node (lf 12416589985) (lf 139649654358062) (lf 12416589985) (lf 12416589985)) (node (lf 139652943757518) (lf 1135039055815114836) (lf 139652943757518) (lf 139652943757518)) (node (lf 3162371) (lf 7674566187574735667212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122887) (lf 3440975) (lf 7305766415188206534670) (lf 122887)) (node (lf 26941055082509) (lf 136347495645189) (lf 127556637229126) (lf 26941055082509)) (node (lf 44535388921925) (lf 8855464075059188760628) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 1022399588180606988) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473615) (lf 3424633) (lf 7010609506107596963860) (lf 3288473615)) (node (lf 12148170899) (lf 963869282075574316) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 1144039662160740410) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 1022435873004388378) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877013) (lf 1135002771930857477) (lf 990895282449776666) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 139654083772460) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 1008919572671840334) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 124809469542470) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476967587) (lf 1117004865827602437) (lf 14899511332) (lf 11476967587)) (node (lf 55531042054213) (lf 8486529190285791756334) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961569) (lf 1144037465016500310) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162383) (lf 7231970430594467725324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253509) (lf 3473751) (lf 990910674807488526) (lf 1253509)) (node (lf 34637770711055) (lf 1035953267547095140) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 8265060181606887161914) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 15234859020) (lf 614443) (lf 614443))) (node (node (lf 14027071633) (lf 95660598984709) (lf 114359142055956) (lf 14027071633)) (node (lf 103915996995749) (lf 1135009369000722476) (lf 103915996995749) (lf 103915996995749)) (node (lf 132506252353737) (lf 1144027568740614220) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 1022435873407041568) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12483518602) (lf 1008905281503756340) (lf 118757591285786) (lf 12483518602)) (node (lf 68723570860077) (lf 7896044228741662457902) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930391) (lf 1144046260572782670) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 15571116136) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1368103) (lf 1135020364117164037) (lf 118759067680816) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 837768492777685044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280644) (lf 1035953265466703962) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 127552744914956) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13624254603) (lf 3514795) (lf 7969687075554907602964) (lf 13624254603)) (node (lf 131404458745999) (lf 1080990363466727526) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920481182758551566) (lf 102260621869114) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9224444023323630321834) (lf 1022413882368851988) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3556974613) (lf 5637505031) (lf 7969714098252183502870) (lf 3556974613)) (node (lf 12416606359) (lf 139651801792556) (lf 12416606359) (lf 12416606359)) (node (lf 14430134467) (lf 1144031966787190860) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 1022424878693253158) (lf 974931) (lf 974931))) (node (node (lf 1279055281267048460) (lf 918836587491065914) (lf 101165807632416) (lf 1279055281267048460)) (node (lf 1564847) (lf 927837186387722286) (lf 1564847) (lf 1564847)) (node (lf 12765696388194831515674) (lf 17046388820) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065690684) (lf 990873291277369356) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 7046766631) (lf 131948912214023) (lf 8560172059089269456956) (lf 7046766631)) (node (lf 7047028807) (lf 9150503893848021368884) (lf 7047028807) (lf 7047028807)) (node (lf 108202919607636519910162470) (lf 1144039664710877280) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3260721) (lf 6936669404126758780942) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 84671925010446) (lf 548869)) (node (lf 7046832169) (lf 138547391594580) (lf 14765490236) (lf 7046832169)) (node (lf 7047094345) (lf 9150512901047276126260) (lf 7047094345) (lf 7047094345)) (node (lf 1071984270166999238) (lf 9298240000213807661152) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 13624369291) (lf 3506533) (lf 6789122476433113088020) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 139653412872294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606508239) (lf 1116994970223018042) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584194605) (lf 1022435872601735188) (lf 7584194605) (lf 7584194605))) (node (node (lf 83572884127876) (lf 125353251864620) (lf 103364159832086) (lf 83572884127876)) (node (lf 12819259543) (lf 126450682986540) (lf 12819259543) (lf 12819259543)) (node (lf 12544308436063486623812) (lf 8855446073854818779212) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 111830139851395718072385586) (lf 124809469362224) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214780943) (lf 102260621656069) (lf 7969849211738563002400) (lf 2214780943)) (node (lf 140200551866543) (lf 8855364992568851546158) (lf 140200551866543) (lf 140200551866543)) (node (lf 138553499295948) (lf 1135030259721961556) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054703836) (lf 82472767504396) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597587) (lf 3195205) (lf 7674638246268285353998) (lf 1597587)) (node (lf 3154468875) (lf 1117010364392734806) (lf 990910678431367236) (lf 3154468875)) (node (lf 6107553867) (lf 1008905279020679220) (lf 6107553867) (lf 6107553867)) (node (lf 108807751456828358694338600) (lf 9298240003512342544486) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96216999387275) (lf 3457393) (lf 90169885884436) (lf 96216999387275)) (node (lf 1080961229026295952) (lf 918829986595848236) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62127843434573) (lf 139650459713594) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 1022405086678351898) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410069) (lf 918829990421299246) (lf 87971265249306) (lf 3825410069)) (node (lf 1515689) (lf 139653009899564) (lf 1515689) (lf 1515689)) (node (lf 122610110881943) (lf 1080977167783460942) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 15235252284) (lf 8389566565) (lf 8389566565))) (node (node (lf 6509830169) (lf 112155823800325) (lf 6936768495413189017636) (lf 6509830169)) (node (lf 104465954111648) (lf 1144031964773924910) (lf 104465954111648) (lf 104465954111648)) (node (lf 193520556769312) (lf 1008923970718351446) (lf 193520556769312) (lf 193520556769312)) (node (lf 3514795) (lf 6936714439023520940044) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3260753) (lf 8560145012202737745934) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 17046741082) (lf 127557308317776) (lf 90673421238059478307651620)) (node (lf 100344827885064449117683724) (lf 1144040761269731380) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063144) (lf 1022418279878557708) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3288604689) (lf 3219847) (lf 103364025614356) (lf 3288604689)) (node (lf 12550824083) (lf 1135006070465789996) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573325) (lf 9150666026733141884986) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913489) (lf 138003608715290) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 837768495663366196) (lf 990896381961420826) (lf 1269787)) (node (lf 105015911211163) (lf 7527082325669036064814) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882121) (lf 139651801890894) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 15235416144) (lf 2039929) (lf 2039929))) (node (node (lf 29140078338083) (lf 113255335444485) (lf 127554489745446) (lf 29140078338083)) (node (lf 125907840344261) (lf 9298194936729743179822) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714698912) (lf 9298239994716249522262) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375389) (lf 999903580276637708) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1646737) (lf 3359067) (lf 127552879132686) (lf 1646737)) (node (lf 97318524510375) (lf 1080989263955099748) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 1144026468021010490) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 1022408384407977998) (lf 1941707) (lf 1941707))) (node (node (lf 10403094675) (lf 98965106622508) (lf 1044956069761974292) (lf 10403094675)) (node (lf 134702591025301) (lf 112156226453548) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609906966672) (lf 1035940071327039564) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919587536) (lf 1022408385884373028) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 4093911067) (lf 1035926879268028468) (lf 127553684439066) (lf 4093911067)) (node (lf 8389107757) (lf 8855274920576303972398) (lf 8389107757) (lf 8389107757)) (node (lf 136904298930329) (lf 1008923970718318676) (lf 136904298930329) (lf 136904298930329)) (node (lf 136904768684216) (lf 990869992742436876) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10847144907794660253702) (lf 117656670355540) (lf 999903583229427768) (lf 10847144907794660253702)) (node (lf 127008023044291) (lf 9150422829054728552500) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644005) (lf 1117019159478976602) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375405) (lf 990873291411587086) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 7969714093854136991758) (lf 1138821)) (node (lf 12416524455) (lf 17046339591) (lf 114361960628286) (lf 12416524455)) (node (lf 14564270279) (lf 98962086985780) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 1144052858850607200) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5167489035) (lf 3424615) (lf 990879888884105236) (lf 5167489035)) (node (lf 62125695688745) (lf 139654083772421) (lf 62125695688745) (lf 62125695688745)) (node (lf 131406606491847) (lf 8265105217603160948794) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389501005) (lf 15234924564) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237015) (lf 131948911886343) (lf 114359276273686) (lf 1237015)) (node (lf 104465954128022) (lf 1026938369496236076) (lf 104465954128022) (lf 104465954128022)) (node (lf 12544308434414017740820) (lf 9150611993433217990732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 1022420481854636088) (lf 2007219) (lf 2007219))) (node (node (lf 4228079639) (lf 1026922976333217797) (lf 999906880153747488) (lf 4228079639)) (node (lf 12819341473) (lf 963865983540953134) (lf 12819341473) (lf 12819341473)) (node (lf 140202833862871) (lf 1117018059967332436) (lf 140202833862871) (lf 140202833862871)) (node (lf 9335178535360133824700) (lf 7674539165976971395084) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 172037) (lf 3260743) (lf 999900281875922958) (lf 172037)) (node (lf 11745452171) (lf 139652338728967) (lf 14899773508) (lf 11745452171)) (node (lf 13893214411) (lf 139650057060404) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 1144052859253260390) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927820697673220230) (lf 3359091) (lf 8560081965106489327636) (lf 927820697673220230)) (node (lf 3557187603) (lf 1080959575597105196) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192783) (lf 9150593969139103825978) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 1022418280818081818) (lf 7449731119) (lf 7449731119))) (node (node (lf 5973155865) (lf 95663551791109) (lf 90170288537626) (lf 5973155865)) (node (lf 16711622837) (lf 1135032458745249836) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 963883575995449422) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 1044959920871243838) (lf 7852564533) (lf 7852564533))) (node (node (lf 123156108083344) (lf 112156226453509) (lf 999902482375606308) (lf 123156108083344)) (node (lf 14161584323) (lf 1116988373153300526) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 1117010363385856086) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211529) (lf 999895883695128588) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014184452) (lf 3424597) (lf 8560172033800502018062) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 1117015861816655968) (lf 1818844) (lf 90673421238059478307602444)) (node (lf 114912724082829) (lf 9298276004821570879540) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052578913616040) (lf 1022425976460066828) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10805715087) (lf 3441021) (lf 104463537258516) (lf 10805715087)) (node (lf 33538930286613) (lf 963872580610506796) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353743) (lf 1144050657277182010) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 1022407286104293408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6107389979) (lf 98961684070405) (lf 990899680496353306) (lf 6107389979)) (node (lf 9224218816401005428890) (lf 8855247898978539700270) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426865737) (lf 9298167932724164952142) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164280) (lf 15235481688) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528894341157) (lf 113258623877198) (lf 103365904662576) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 1144046258425298990) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843875) (lf 1144052858179518550) (lf 843875) (lf 843875)) (node (lf 3522845) (lf 999907978323214348) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7379454317793767374980) (lf 3490139) (lf 999881590580625428) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 1135032458745249797) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 8265069188806141919290) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 124809469083662) (lf 1958091) (lf 1958091))) (node (node (lf 12013723795) (lf 112159112134700) (lf 5903651740395191353366) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 139651667558444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 139651667624012) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367650955440) (lf 1022424878559035428) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214764557) (lf 1116991672560844852) (lf 7674638256163890004000) (lf 2214764557)) (node (lf 16980091061) (lf 7600977388355065577518) (lf 16980091061) (lf 16980091061)) (node (lf 1117012018962432152) (lf 139652338729044) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072827) (lf 5903624713299868942348) (lf 2072827) (lf 2072827))) (node (node (lf 15503515811) (lf 123154362794068) (lf 118759604551736) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 918833285667848244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 1135039055815114842) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522861) (lf 5682272792713718054926) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 6936714440123032567822) (lf 1138823)) (node (lf 15637749925) (lf 1026938369496236037) (lf 14765506622) (lf 15637749925)) (node (lf 15638012101) (lf 1080962874132299828) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 1144040764490956900) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112709673787531) (lf 3359083) (lf 6125057704176870785044) (lf 112709673787531)) (node (lf 11216124826914660876304) (lf 139654620815480) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191291231262545068174) (lf 9298122885732774887482) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517101) (lf 1022407285433204758) (lf 16980517101) (lf 16980517101))) (node (node (lf 14429642899) (lf 138547391594540) (lf 127553416003606) (lf 14429642899)) (node (lf 1515577) (lf 123151745499180) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788998) (lf 9298194953222417596492) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1859763) (lf 1044959920468590648) (lf 1859763) (lf 1859763))) (node (node (lf 1288063580436119574) (lf 1080966172666970119) (lf 114359947362336) (lf 1288063580436119574)) (node (lf 12685090993) (lf 1080959575597416494) (lf 12685090993) (lf 12685090993)) (node (lf 139653010940118) (lf 1135033558256894036) (lf 139653010940118) (lf 139653010940118)) (node (lf 140204511576254) (lf 8559982881516640485388) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1220741) (lf 3457357) (lf 8560136005003482988558) (lf 1220741)) (node (lf 26941055131685) (lf 126452763508826) (lf 118760544075846) (lf 26941055131685)) (node (lf 13893197963) (lf 9298167918430513791028) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 1144052860461219960) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187857) (lf 3252619) (lf 990893083023835156) (lf 1187857)) (node (lf 1482931) (lf 918833285130780716) (lf 1482931) (lf 1482931)) (node (lf 62127843418129) (lf 8855464078357723643962) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 936833391532834842) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563877015) (lf 1080959575597105157) (lf 999900282681229338) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 139653412601900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 972895731106496662) (lf 9150548944137946316878) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712114357) (lf 1044942873944719428) (lf 16712114357) (lf 16712114357))) (node (node (lf 2886000675) (lf 1035940073407561804) (lf 114360215797796) (lf 2886000675)) (node (lf 55530505150531) (lf 9150593962542034059310) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025179297) (lf 8855446079352376918102) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326217) (lf 999900281741705228) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384583) (lf 3359063) (lf 8560181040999756775438) (lf 1384583)) (node (lf 26941189316623) (lf 139653010202720) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 918836584202731578) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 124809334849548) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 3383707) (lf 107762072190996) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 1035930175722176556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 8265069198701746569292) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312604388730732592) (lf 1022421579755667488) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 102264984453258) (lf 98962086723589) (lf 114359544709146) (lf 102264984453258)) (node (lf 4094124085) (lf 7527109347266800336942) (lf 4094124085) (lf 4094124085)) (node (lf 103972048137830297584074776) (lf 1144040763014561870) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641238745) (lf 127558584352872) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412526037914533249156) (lf 1080977167783411717) (lf 8560172052492199690288) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 7527109350565335220276) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 1117015860944044122) (lf 1859747) (lf 1859747)) (node (lf 3522847) (lf 122060555780108) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597722763) (lf 3408225) (lf 6936669407425293664276) (lf 9597722763)) (node (lf 131403519221903) (lf 139653278367751) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 9298086856935755857978) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056395) (lf 1022401787740766228) (lf 2056395) (lf 2056395))) (node (node (lf 7748434236364146507923) (lf 113254932512775) (lf 999883789738131478) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1080977167783411756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 8855401037858544992332) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 1022413883576811558) (lf 958547) (lf 958547))) (node (node (lf 1279039888104259596) (lf 139650057412660) (lf 7969822190140798730272) (lf 1279039888104259596)) (node (lf 1564859) (lf 8265060175009817395246) (lf 1564859) (lf 1564859)) (node (lf 1558312547387064346) (lf 131948912263252) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1711436586065756268) (lf 7231790286609372577804) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2751782949) (lf 126452763508820) (lf 990896384243122236) (lf 2751782949)) (node (lf 4899528773) (lf 8412634130898297126964) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 139654889177178) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522863) (lf 999881590177972238) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 90169483231246) (lf 1204363)) (node (lf 1400875) (lf 1080981565829988357) (lf 108864805060676) (lf 1400875)) (node (lf 1663051) (lf 8855401024664405458996) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 9298276031209849946212) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112159850864772) (lf 3539307) (lf 7305649324896429572116) (lf 112159850864772)) (node (lf 16174686383) (lf 139654889177095) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092016033906830) (lf 1035930175722438714) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484301) (lf 124809469149206) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797335) (lf 17046757420) (lf 7969714100451206758426) (lf 2214797335)) (node (lf 1405189058262794264) (lf 17046388780) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12618104419007622332438) (lf 1144052857508429900) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 1022435875286089788) (lf 8389599349) (lf 8389599349))) (node (node (lf 1318945) (lf 1135009369605242938) (lf 14899478560) (lf 1318945)) (node (lf 855787295642878112) (lf 963865983809404974) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1843297) (lf 139654083772500) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 7969714092754625363980) (lf 3195139) (lf 3195139)))) (node (node (node (lf 188423) (lf 3457359) (lf 7674701296663068655630) (lf 188423)) (node (lf 33538393350157) (lf 136348368306266) (lf 8560262142076933308496) (lf 33538393350157)) (node (lf 44535388921869) (lf 9150611980239078457396) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835899561) (lf 1022401787203895308) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5435957263) (lf 3449251) (lf 7969840197942238478356) (lf 5435957263)) (node (lf 1532083) (lf 1008905279020367916) (lf 1532083) (lf 1532083)) (node (lf 101553901283135817486237712) (lf 8855473085556978401338) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718415) (lf 124809334964250) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416458905) (lf 1135002772535476270) (lf 8560136011600552755226) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 1135043453861691436) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348821) (lf 1035941170838716494) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982748852) (lf 1044959921408114758) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12013838499) (lf 1117004866700378188) (lf 96768163708966) (lf 12013838499)) (node (lf 55531042086981) (lf 8855464071760653877294) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 8486529212276024311894) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162391) (lf 990895281510252556) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384581) (lf 3490135) (lf 118756785979406) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 1035953267681312868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629957) (lf 8412634134196832010298) (lf 130306960629957) (lf 130306960629957)) (node (lf 109412288176133264657432618) (lf 1022398488803180558) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027202705) (lf 95666437472300) (lf 990910675210141716) (lf 14027202705)) (node (lf 103916265447589) (lf 139650459451436) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353681) (lf 963882476215369804) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 124809335013408) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102264984453258) (lf 1026919677798285317) (lf 122060555894810) (lf 102264984453258)) (node (lf 8389107771) (lf 837765194242801710) (lf 8389107771) (lf 8389107771)) (node (lf 123709622509721) (lf 9298276019115222040654) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905574121688) (lf 5460875833932270125068) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 56628003282983) (lf 139651801792517) (lf 1044956071641022512) (lf 56628003282983)) (node (lf 118210990497987) (lf 8264979113515059462196) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598678076773038304280612) (lf 1080989262411497562) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 5903624714399380570126) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10403045515) (lf 3375461) (lf 990876590349172756) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 1135033558256893957) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920480632667160590) (lf 1008908577555513402) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941613) (lf 1022418280415428628) (lf 1941613) (lf 1941613))) (node (node (lf 5704458261) (lf 117656670355500) (lf 990879889018322966) (lf 5704458261)) (node (lf 12819308711) (lf 117653516222508) (lf 12819308711) (lf 12819308711)) (node (lf 14430134419) (lf 1008918473160212556) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 1022425978204897318) (lf 974899) (lf 974899))) (node (node (lf 1279055281669701644) (lf 927843783054671877) (lf 990895282852429856) (lf 1279055281669701644)) (node (lf 2089151) (lf 7896134300734210031662) (lf 2089151) (lf 2089151)) (node (lf 139103322218701) (lf 1026943867054456916) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 999880490532110348) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288670245) (lf 136347495596037) (lf 107764756545596) (lf 3288670245)) (node (lf 5436416069) (lf 1144026467618357300) (lf 5436416069) (lf 5436416069)) (node (lf 108203214755541699262988326) (lf 8855473106447699329120) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309873) (lf 7010456380421731205134) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155655) (lf 3473717) (lf 6493974567954688507918) (lf 155655)) (node (lf 7046897705) (lf 138546787287047) (lf 14899707964) (lf 7046897705)) (node (lf 7047159881) (lf 9298086853637220974644) (lf 7047159881) (lf 7047159881)) (node (lf 1071984270166999206) (lf 1144046261780742240) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7453250302387237781643) (lf 3539301) (lf 6936696429023057936404) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1135039055815114757) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945487) (lf 1135009369000935482) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501029) (lf 124809334915092) (lf 8389501029) (lf 8389501029))) (node (node (lf 810731505810817156) (lf 126450682658821) (lf 7969849206241004863510) (lf 810731505810817156)) (node (lf 12013854871) (lf 131948912214060) (lf 12013854871) (lf 12013854871)) (node (lf 12544182333624451366932) (lf 9298167931624653324364) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056437) (lf 1044959919931719728) (lf 2056437) (lf 2056437))) (node (node (lf 4228128791) (lf 1008908577555300357) (lf 990896382364074016) (lf 4228128791)) (node (lf 17114325167) (lf 9150512897748741242926) (lf 17114325167) (lf 17114325167)) (node (lf 16913244364) (lf 139653009899604) (lf 16913244364) (lf 16913244364)) (node (lf 1139548161054703804) (lf 5903651734897633214476) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597603) (lf 3342661) (lf 8560081961807954444302) (lf 1597603)) (node (lf 3959775267) (lf 1135024762163740677) (lf 999917877686108228) (lf 3959775267)) (node (lf 5302214667) (lf 1026919677798596660) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404901) (lf 1144046262183395430) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 113811198713999) (lf 3482023) (lf 6789149498030877360148) (lf 113811198713999)) (node (lf 1466419) (lf 95663149137964) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 8412724206189379584058) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 1022407285701640218) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972893717) (lf 927837185984806917) (lf 6936714446720102334490) (lf 5972893717)) (node (lf 1515673) (lf 1035953265466703916) (lf 1515673) (lf 1515673)) (node (lf 119311441649815) (lf 1117005965339295822) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 16845865020) (lf 8389566549) (lf 8389566549))) (node (node (lf 6509830161) (lf 112159112200268) (lf 990888686051000356) (lf 6509830161)) (node (lf 103366442483872) (lf 1008901980485795886) (lf 103366442483872) (lf 103366442483872)) (node (lf 193520556703776) (lf 1026938369496268886) (lf 193520556703776) (lf 193520556703776)) (node (lf 3547567) (lf 999889286625263628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3342673) (lf 104463134605326) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 17046388743) (lf 1044956074325377112) (lf 90673421184014633310388236)) (node (lf 12249124497688531386380) (lf 9150666023434607001652) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8855486620552901755048) (lf 1022420478901846028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436088337) (lf 3375485) (lf 7674701299961603538964) (lf 5436088337)) (node (lf 1482805) (lf 139650056749100) (lf 1482805) (lf 1482805)) (node (lf 132505178595533) (lf 9298239979323086733370) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 1044959918455324698) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 483355) (lf 918833285130780677) (lf 999903581216161818) (lf 483355)) (node (lf 9224227824150620029098) (lf 7600869301964008489006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426882073) (lf 8486511193479468286030) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528440164409) (lf 124809335472216) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 55528357404707) (lf 113258623828046) (lf 990893084902883376) (lf 55528357404707)) (node (lf 918844288368394372) (lf 1144040760867078190) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976446263456) (lf 1144046261109653590) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440925) (lf 104463000387596) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1384601) (lf 3391835) (lf 5903633724897170210836) (lf 1384601)) (node (lf 105015240155307) (lf 1117018059967332357) (lf 105015240155307) (lf 105015240155307)) (node (lf 8117504253868195217548) (lf 927843783457488954) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 1022420479036063758) (lf 1941675) (lf 1941675))) (node (node (lf 12013707411) (lf 102258474057733) (lf 14765162516) (lf 12013707411)) (node (lf 134702859460773) (lf 1008918473160097836) (lf 134702859460773) (lf 134702859460773)) (node (lf 8855446076609906933904) (lf 1080976068271833164) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919587504) (lf 1022418281489170468) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812111373) (lf 1080962875541815348) (lf 6936714450018637217824) (lf 1812111373)) (node (lf 12685107381) (lf 9150422825756193669166) (lf 12685107381) (lf 12685107381)) (node (lf 1117015867454570696) (lf 1080981565829988436) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1024123) (lf 999877191997177868) (lf 1024123) (lf 1024123))) (node (node (lf 11745435815) (lf 6040485893) (lf 104465953177656) (lf 11745435815)) (node (lf 127008023109831) (lf 9297996781644673400884) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474179749) (lf 1135033558256894042) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440941) (lf 999880490666328078) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 990879888481452046) (lf 1204357)) (node (lf 15637749927) (lf 17046757460) (lf 8560262132181328658494) (lf 15637749927)) (node (lf 15638012103) (lf 1008905279020630068) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 8855473108646722584676) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5167521805) (lf 3457383) (lf 999887088138846228) (lf 5167521805)) (node (lf 62125695688721) (lf 139654083944560) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609439662223) (lf 8486466146488078221370) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389500973) (lf 16845537300) (lf 8389500973) (lf 8389500973))) (node (node (lf 10256777027746147745798) (lf 136347495268357) (lf 122060555862038) (lf 10256777027746147745798)) (node (lf 101167016493206) (lf 1080981565829988396) (lf 101167016493206) (lf 101167016493206)) (node (lf 12544308436063486509076) (lf 1144039663368699980) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056419) (lf 1022421581366280248) (lf 2056419) (lf 2056419))) (node (node (lf 4228079631) (lf 1026922978548154426) (lf 107762877497376) (lf 4228079631)) (node (lf 12819308721) (lf 95663552102446) (lf 12819308721) (lf 12819308721)) (node (lf 140202833862863) (lf 1135032458745249876) (lf 140202833862863) (lf 140202833862863)) (node (lf 140203773386943) (lf 7969687071156861091852) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 303109) (lf 3342663) (lf 8560117990604973473806) (lf 303109)) (node (lf 12550758563) (lf 125351037190149) (lf 127556503011396) (lf 12550758563)) (node (lf 13758980291) (lf 8412724202890844700724) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404841) (lf 9298276037806919712880) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 96766955749396) (lf 7600842263877932630150)) (node (lf 3959840803) (lf 1116988373152940076) (lf 3959840803) (lf 3959840803)) (node (lf 62127843434513) (lf 9298167921729048674362) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 846761398985261082) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893333) (lf 95666437832750) (lf 999895884634652698) (lf 10268893333)) (node (lf 16711622825) (lf 139653278367788) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 8412679181188222074958) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 12751495230) (lf 7852433461) (lf 7852433461))) (node (node (lf 2617548835) (lf 112159112249420) (lf 103365099356196) (lf 2617548835)) (node (lf 14161600707) (lf 139649654407214) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 1135024762163773526) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227913) (lf 8560081960708442816524) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1106053) (lf 3473749) (lf 107761669537806) (lf 1106053)) (node (lf 1433647) (lf 1117015861950873696) (lf 15571058792) (lf 1433647)) (node (lf 121509793849541) (lf 1144050656874528820) (lf 121509793849541) (lf 121509793849541)) (node (lf 893003) (lf 1022431474018287628) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 3473789) (lf 7969876226739257507860) (lf 11879456911)) (node (lf 31339638464533) (lf 102260621656108) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573265) (lf 1144052856300470330) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992432) (lf 1022413883174158368) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6107127827) (lf 98964972666932) (lf 107762474844186) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 9150395804158429397038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426865689) (lf 8486529207877977800782) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466033208) (lf 15235530972) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88253503491431971867082756) (lf 1026933971449659397) (lf 999903582692556848) (lf 88253503491431971867082756)) (node (lf 1026932878649892996) (lf 9298276001523035996206) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 1026943867054456922) (lf 1876195) (lf 1876195)) (node (lf 3359007) (lf 999913475881435148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006739467) (lf 3539291) (lf 82473304375316) (lf 1006739467)) (node (lf 131403519221927) (lf 1135032459349426276) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 8486430117691059191866) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 1044959917650018318) (lf 1958059) (lf 1958059))) (node (node (lf 14161207443) (lf 112155286667271) (lf 7010456384819777716246) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 113255335444524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 963882476483821644) (lf 6107603027) (lf 6107603027)) (node (lf 1085497268139327664) (lf 124809469263908) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 4093911061) (lf 1116991671687872519) (lf 990888685782564896) (lf 4093911061)) (node (lf 138551150198964) (lf 918829987132964910) (lf 138551150198964) (lf 138551150198964)) (node (lf 9150593986187843141784) (lf 123151745499220) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089211) (lf 6051198665889813790732) (lf 2089211) (lf 2089211))) (node (node (lf 15503581351) (lf 125351037140997) (lf 1044956072177893432) (lf 15503581351)) (node (lf 8486466157489772093574) (lf 7896125296833490157620) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8707908163813707907236) (lf 139654083772506) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408175) (lf 5903633721598635327502) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 7305649321597894688782) (lf 1204359)) (node (lf 12416589993) (lf 1026938371710943318) (lf 14899724350) (lf 12416589993)) (node (lf 14564335817) (lf 1116991671688134708) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755017) (lf 9150666049822886068324) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 79174300680324) (lf 3391851) (lf 6936714443421567451156) (lf 79174300680324)) (node (lf 11879702697) (lf 139654620708871) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 1144031965579231290) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177933) (lf 1022408384944848918) (lf 16175177933) (lf 16175177933))) (node (node (lf 963853893275631750) (lf 17046011909) (lf 6936696432321592819738) (lf 963853893275631750)) (node (lf 66524279119897) (lf 125351037190188) (lf 66524279119897) (lf 66524279119897)) (node (lf 12617969311018801217558) (lf 1144040762880344140) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1728691) (lf 15235219512) (lf 1728691) (lf 1728691))) (node (node (lf 1288063580436119566) (lf 1116994970222804997) (lf 118757993938976) (lf 1288063580436119566)) (node (lf 12685090977) (lf 1116988373153251374) (lf 12685090977) (lf 12685090977)) (node (lf 139653010940110) (lf 139653412601940) (lf 139653010940110) (lf 139653010940110)) (node (lf 1148555359906676926) (lf 84671790792716) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1351813) (lf 3490125) (lf 103363622961166) (lf 1351813)) (node (lf 24741897609229) (lf 131948912263173) (lf 14765572166) (lf 24741897609229)) (node (lf 927853687049044106) (lf 1144037462734798900) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132506789388489) (lf 1022395190134030348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140973581) (lf 3375481) (lf 999900282278576148) (lf 1140973581)) (node (lf 12550840499) (lf 927840484519739436) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192777) (lf 9150611983537613340730) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 1022431474957811738) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 1080959577006932014) (lf 101165404979226) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 1117024657037197356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999917878962077846) (lf 9298122896727891165262) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16980549861) (lf 15235317828) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422871587) (lf 1080976068271767557) (lf 1044956070835716132) (lf 3422871587)) (node (lf 55531042021443) (lf 9298167915131978907694) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025113761) (lf 9150593984532266614870) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522827) (lf 101164465455116) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1646727) (lf 3408215) (lf 108861181181966) (lf 1646727)) (node (lf 34637904994319) (lf 139653010219104) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960662733) (lf 7896125300132025040954) (lf 130306960662733) (lf 130306960662733)) (node (lf 811083) (lf 124809469067276) (lf 811083) (lf 811083))) (node (node (lf 14026940557) (lf 98965106622469) (lf 990906277163565076) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 1080966172666970156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556881) (lf 8412643151291691417676) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074449) (lf 1022425977802244128) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403070090) (lf 98964972716084) (lf 990910675612794906) (lf 10403070090)) (node (lf 68723570860085) (lf 7600896323561772761134) (lf 68723570860085) (lf 68723570860085)) (node (lf 103972048137830297449857048) (lf 9150666037728258162766) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905641238713) (lf 1859806) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026919682161262724) (lf 1080977169192976462) (lf 114361021104176) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 7600896326860307644468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 1135030259721961562) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 14765096972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10403029131) (lf 3473761) (lf 7010456383720266088468) (lf 10403029131)) (node (lf 96218744414351) (lf 139653278654564) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920481182758551622) (lf 1144027567532654650) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056363) (lf 1022405086275698708) (lf 2056363) (lf 2056363))) (node (node (lf 1220629) (lf 5637505029) (lf 84672461881366) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1117005965339246636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107586627) (lf 9150548943038434689100) (lf 6107586627) (lf 6107586627)) (node (lf 958515) (lf 1022420480646676518) (lf 958515) (lf 958515))) (node (node (lf 1279055281669750804) (lf 139650056749063) (lf 990893083829141536) (lf 1279055281669750804)) (node (lf 12819325103) (lf 8855355985369596788782) (lf 12819325103) (lf 12819325103)) (node (lf 1558312547386998810) (lf 136347495645268) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 14020088513050675347516) (lf 7674512144379207122956) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288670247) (lf 131948912214021) (lf 104466221613116) (lf 3288670247)) (node (lf 5436416071) (lf 8486421107193269551156) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 8486529217773582450784) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 82472901722126) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335435) (lf 3522875) (lf 7305658328797149446158) (lf 1335435)) (node (lf 3154485291) (lf 1080981567239487574) (lf 7969930296323065118788) (lf 3154485291)) (node (lf 5302231115) (lf 9150548929844295155764) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738633) (lf 1144050660095754340) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5301739535) (lf 3285391) (lf 7969732111551181389844) (lf 5301739535)) (node (lf 132503030849681) (lf 139654889267324) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712209) (lf 1080966172667232314) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366860) (lf 1044959918186889238) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 3825410071) (lf 810743599364210734) (lf 990879889286758426) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 1080987063388209196) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110882003) (lf 113255738146894) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131109) (lf 124809335242812) (lf 8121131109) (lf 8121131109))) (node (node (lf 270361) (lf 139650459451397) (lf 127554087092256) (lf 270361)) (node (lf 104466222612656) (lf 8412679163596036030510) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332287299617) (lf 1135043453861691476) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293443) (lf 990879888347234316) (lf 3293443) (lf 3293443)))) (node (node (node (lf 319495) (lf 3490127) (lf 7969849201842958352398) (lf 319495)) (node (lf 59927477755949) (lf 138546787336197) (lf 118761215164496) (lf 59927477755949)) (node (lf 44535388872717) (lf 1144039661758087220) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 1022405085738827788) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214731789) (lf 3473785) (lf 990895282047123476) (lf 2214731789)) (node (lf 1466531) (lf 1026919677798285356) (lf 1466531) (lf 1466531)) (node (lf 101553901350691461298454544) (lf 9150620990736868098106) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718383) (lf 138003474497562) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563942553) (lf 139649654046725) (lf 103364428267546) (lf 14563942553)) (node (lf 105016045559963) (lf 139654620708908) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882133) (lf 1080977167783510094) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 15235334214) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476983971) (lf 1135019265209892940) (lf 103365233573926) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 9298185929530488422446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 9298194958719975735382) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211543) (lf 999902480764993548) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646725) (lf 3227993) (lf 122060555796494) (lf 1646725)) (node (lf 91277957880799342247591950) (lf 1080989262411497477) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121509793800333) (lf 8486421110491804434490) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 1022399588314824718) (lf 1958125) (lf 1958125))) (node (node (lf 7674638256168252850316) (lf 95666571690028) (lf 8560262109091584475156) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 927853678659469356) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609906966728) (lf 112156226519116) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856689) (lf 138003474546720) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 102264984453258) (lf 1026919680013271092) (lf 1044956070164627482) (lf 102264984453258)) (node (lf 4094074925) (lf 8264979110216524578862) (lf 4094074925) (lf 4094074925)) (node (lf 136903762043081) (lf 1144050658619359310) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905574121656) (lf 5903597691702104670220) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 56628003266595) (lf 139651802243150) (lf 14765391920) (lf 56628003266595)) (node (lf 118211393167559) (lf 8412553066105004310580) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598382910851810972958756) (lf 1117018059967332442) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162407) (lf 6051198666989325418510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11476787339) (lf 3391845) (lf 999883789603913748) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1135033558861054054) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300559) (lf 1026922976333430842) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194661) (lf 1022420479438716948) (lf 7584194661) (lf 7584194661))) (node (node (lf 5704687637) (lf 6040158213) (lf 999887088273063958) (lf 5704687637)) (node (lf 12819308695) (lf 6040485932) (lf 12819308695) (lf 12819308695)) (node (lf 117661905731730) (lf 1035940071327088716) (lf 117661905731730) (lf 117661905731730)) (node (lf 811091) (lf 124809469280294) (lf 811091) (lf 811091))) (node (node (lf 2214813719) (lf 102260219002885) (lf 999902482107170848) (lf 2214813719)) (node (lf 17114325167) (lf 8265069182209072152622) (lf 17114325167) (lf 17114325167)) (node (lf 138553499295948) (lf 1035951066443415636) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436585663037500) (lf 8559955859918876213260) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825541157) (lf 136348368306260) (lf 114361826410556) (lf 3825541157)) (node (lf 5973286981) (lf 927840484922605620) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 9298194964217533874272) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195187) (lf 7969687072256372719630) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 548883) (lf 3506485) (lf 7010483402019495477262) (lf 548883)) (node (lf 11342766245) (lf 17046339589) (lf 127555966140476) (lf 11342766245)) (node (lf 13490512069) (lf 1144027567130001460) (lf 13490512069) (lf 13490512069)) (node (lf 1071983720075411622) (lf 9298276029010826690656) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 3359079) (lf 7674566191972782178324) (lf 1155085)) (node (lf 1450033) (lf 1135039056419192944) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 139650459664442) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693645) (lf 124809469132820) (lf 7315693645) (lf 7315693645))) (node (node (lf 98966046916740) (lf 126450682658823) (lf 999903580947726358) (lf 98966046916740)) (node (lf 12819161239) (lf 136347495596076) (lf 12819161239) (lf 12819161239)) (node (lf 12544308436063486623764) (lf 1144037464345411660) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007267) (lf 15235153968) (lf 2007267) (lf 2007267))) (node (node (lf 4228128783) (lf 1008908580038639674) (lf 999903581618815008) (lf 4228128783)) (node (lf 12819341497) (lf 9298086850338686091310) (lf 12819341497) (lf 12819341497)) (node (lf 138553499295948) (lf 1035953265466703956) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054572732) (lf 6789095450437302304780) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 96766553096206) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1135024762768031830) (lf 8560262135479863541828) (lf 11745452195)) (node (lf 6107521091) (lf 1080962874132348980) (lf 6107521091) (lf 6107521091)) (node (lf 136904835916005) (lf 9298276032309361573990) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113811198697611) (lf 3506545) (lf 6936768486617095995412) (lf 113811198697611)) (node (lf 3959857203) (lf 95663551791148) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 8486511182484352008250) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927759) (lf 1022408385213284378) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825475609) (lf 95666437783598) (lf 999889287564787738) (lf 3825475609)) (node (lf 2039993) (lf 1080989262411497516) (lf 2039993) (lf 2039993)) (node (lf 122609976631495) (lf 1135020364117213262) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 1022431477373730878) (lf 8389566517) (lf 8389566517))) (node (node (lf 15100813465) (lf 963882476215304197) (lf 96768029491236) (lf 15100813465)) (node (lf 4765294659) (lf 1026916379263713326) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 1035945568885227606) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3383707) (lf 90169349013516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3375445) (lf 7305793436785970806798) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 17046757466) (lf 14765719640) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 9298239976024551850036) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150634525732254580904) (lf 1022421578413490188) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5436219409) (lf 3391869) (lf 990896381558767636) (lf 5436219409)) (node (lf 31339638579237) (lf 918836583665713196) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573321) (lf 1144046259230605370) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 15234973722) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 745499) (lf 918833288956182580) (lf 8560145018799807512602) (lf 745499)) (node (lf 9224227824150620029082) (lf 810743596075876398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287332425) (lf 8855446074954330406990) (lf 53332287332425) (lf 53332287332425)) (node (lf 66527500640313) (lf 124809469689944) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 55528894275619) (lf 113255335444487) (lf 101166881374256) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 9150666020136072118318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013430876934635680) (lf 9298276023513268551766) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473693) (lf 990899679556829196) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1646745) (lf 3440987) (lf 7969669061156398088212) (lf 1646745)) (node (lf 97318524510351) (lf 1117018060839911524) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 7896134307331279798330) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 1022425976594284558) (lf 1958115) (lf 1958115))) (node (node (lf 14161191059) (lf 102263507337260) (lf 14899380244) (lf 14161191059)) (node (lf 134702859460757) (lf 1035940071326973996) (lf 134702859460757) (lf 134702859460757)) (node (lf 8855446076609772716176) (lf 1117004865827668044) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8892402629997261095088) (lf 1022420480512458788) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 4093861909) (lf 1080962874132037639) (lf 990882088712699936) (lf 4093861909)) (node (lf 16980091067) (lf 9297996778346138517550) (lf 16980091067) (lf 16980091067)) (node (lf 1008925627905540248) (lf 1117010363385823316) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007707) (lf 78074720927756) (lf 1007707) (lf 1007707))) (node (node (lf 15503532199) (lf 8926216276) (lf 114361557975096) (lf 15503532199)) (node (lf 7896134315035445444742) (lf 1144016572013559860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705543946405) (lf 139653412601946) (lf 134705543946405) (lf 134705543946405)) (node (lf 3457325) (lf 8559955861018387841038) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 999887087736193038) (lf 1335429)) (node (lf 11879653541) (lf 117653784674309) (lf 118760007204926) (lf 11879653541)) (node (lf 14027399365) (lf 1026919677798547508) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498697) (lf 9150621013826612281444) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5167751181) (lf 3506535) (lf 8560009907512451268628) (lf 5167751181)) (node (lf 11215841098488869093392) (lf 139654083772423) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131406606491791) (lf 8855401027962940342330) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315497005) (lf 1022401787874983958) (lf 7315497005) (lf 7315497005))) (node (node (lf 118207768879251) (lf 136348368306220) (lf 14765178902) (lf 118207768879251)) (node (lf 104465954029718) (lf 1117010363385823276) (lf 104465954029718) (lf 104465954029718)) (node (lf 1761367) (lf 8855473095452583051340) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 1022435875017654328) (lf 2056403) (lf 2056403))) (node (node (lf 4228046863) (lf 1080966172666970117) (lf 108862389141536) (lf 4228046863)) (node (lf 12819308705) (lf 1008901980485746734) (lf 12819308705) (lf 12819308705)) (node (lf 140202699579599) (lf 139653278367828) (lf 140202699579599) (lf 140202699579599)) (node (lf 140204511707358) (lf 990876589812301836) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 565253) (lf 3375437) (lf 101164599672846) (lf 565253)) (node (lf 12550758539) (lf 125353251864666) (lf 8560226107782356140102) (lf 12550758539)) (node (lf 13758980235) (lf 8855446060660679245876) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 1144050660901060720) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837190414786694) (lf 3506547) (lf 6936804515414115024916) (lf 927837190414786694)) (node (lf 3959840787) (lf 139649654046764) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192781) (lf 1144037463137452090) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 1022420479841370138) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805780631) (lf 1026916381478387758) (lf 96767358402586) (lf 10805780631)) (node (lf 16711622809) (lf 1080990361923141676) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962176198) (lf 8486466157483194499150) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980582645) (lf 16845881406) (lf 16980582645) (lf 16980582645))) (node (node (lf 2885984291) (lf 1026932871938015237) (lf 999903581887250468) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 8412724199592309817390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 139652338761814) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260681) (lf 96766418878476) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187975) (lf 3490133) (lf 7969885230639977381902) (lf 1187975)) (node (lf 26941189349415) (lf 1135030259721961477) (lf 15571075176) (lf 26941189349415)) (node (lf 112713566560397) (lf 1144052855897817140) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 1022435872064864268) (lf 892971) (lf 892971))) (node (node (lf 14026940559) (lf 3506557) (lf 990899680093700116) (lf 14026940559)) (node (lf 33538661720085) (lf 1008908577555300396) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178595473) (lf 927853679062138956) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225344864161882050265136) (lf 1022418281220735008) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6107127819) (lf 98961684070407) (lf 990900780007997466) (lf 6107127819)) (node (lf 1548349) (lf 9297969756748374245422) (lf 1548349) (lf 1548349)) (node (lf 103971162662587912732344344) (lf 9150621001731984375886) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543862660726840) (lf 1859804) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 810740302977712260) (lf 1026933973664432206) (lf 104465416306736) (lf 810740302977712260)) (node (lf 1630279) (lf 1144050656471875630) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 1035951066443415642) (lf 1892579) (lf 1892579)) (node (lf 3408159) (lf 114358605185036) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1812045835) (lf 3318163) (lf 5903651739295679725588) (lf 1812045835)) (node (lf 105015240155279) (lf 139653278367749) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 8855364999165921312826) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 15234875406) (lf 1859787) (lf 1859787))) (node (node (lf 12013756563) (lf 112159246352428) (lf 7969687076654419230742) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 113255738097708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933443) (lf 8265105227498765598796) (lf 5704933443) (lf 5704933443)) (node (lf 974965) (lf 1044959919126413348) (lf 974965) (lf 974965))) (node (node (lf 4093911053) (lf 1135006071070359604) (lf 999895885037305888) (lf 4093911053)) (node (lf 1564735) (lf 7896125293534955274286) (lf 1564735) (lf 1564735)) (node (lf 1117015867454455960) (lf 125351037190228) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2056379) (lf 6789068428839538032652) (lf 2056379) (lf 2056379))) (node (node (lf 8486285992611741450374) (lf 125353251864660) (lf 14765457464) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 918833286070501428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 1135043453861691482) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 7010438366023221690382) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 7674584203072756809742) (lf 1335431)) (node (lf 15637815465) (lf 1026938371845161046) (lf 127556100358206) (lf 15637815465)) (node (lf 15638077641) (lf 139650057011252) (lf 15638077641) (lf 15638077641)) (node (lf 66527500754985) (lf 9298240002412830916708) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918813498284261508) (lf 3457387) (lf 7010501419716539875348) (lf 918813498284261508)) (node (lf 132503030849705) (lf 139654889177093) (lf 132503030849705) (lf 132503030849705)) (node (lf 8781650092566125297806) (lf 1008908577555562554) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484325) (lf 1022425977131155478) (lf 16980484325) (lf 16980484325))) (node (node (lf 1253401) (lf 17046741036) (lf 7010483408616565243930) (lf 1253401)) (node (lf 1405154423310975000) (lf 131948912263212) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12618104419557713788950) (lf 1144046260438564940) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1126034062429536434) (lf 1022425979681292348) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1288063580436086798) (lf 1116994971095728186) (lf 122060555943968) (lf 1288063580436086798)) (node (lf 12685025441) (lf 1135002771931168814) (lf 12685025441) (lf 12685025441)) (node (lf 1144037465621446862) (lf 1117024657037197396) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1148555359906676926) (lf 6936696424625011425292) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1613957) (lf 3408207) (lf 7231979438893234110478) (lf 1613957)) (node (lf 33538393350181) (lf 131950321729626) (lf 14899789894) (lf 33538393350181)) (node (lf 1679437) (lf 8486529193584326639668) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 1022398488668962828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2214731791) (lf 3408249) (lf 101165002326036) (lf 2214731791)) (node (lf 12148170915) (lf 98961684070444) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192721) (lf 9298185936127558189114) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 972862188551864346) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393365) (lf 1116988374025961518) (lf 7010609509406131847194) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 1135039055815114796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 999917328870719638) (lf 1144031966921408590) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549813) (lf 13154345028) (lf 16980549813) (lf 16980549813))) (node (node (lf 11208532131) (lf 1080976069681348684) (lf 14765293604) (lf 11208532131)) (node (lf 55530505183301) (lf 1144037462332145710) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890961617) (lf 9298167937122211463254) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195149) (lf 7010609501709550452748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187973) (lf 3424599) (lf 114358739402766) (lf 1187973)) (node (lf 25841409253391) (lf 1035953265466703877) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301325) (lf 918836584605384762) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 1044959917515800588) (lf 811051) (lf 811051))) (node (node (lf 11879587985) (lf 17046757381) (lf 8560226080294565445652) (lf 11879587985)) (node (lf 93091568025198314593222676) (lf 1116994970222805036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178579089) (lf 8855365009061525962828) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074417) (lf 1022431475360464928) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12483518610) (lf 1008905279020367877) (lf 999917874867535898) (lf 12483518610)) (node (lf 4094124077) (lf 837765193840148526) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509769) (lf 9298239990318203011150) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641107641) (lf 2056414) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1026919682362613892) (lf 1117005966212005966) (lf 990910677089189936) (lf 1026919682362613892)) (node (lf 98531217821732469624815622) (lf 837768492375031860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 139653009899610) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 14899314700) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476770955) (lf 3490145) (lf 7674539170375017906196) (lf 11476770955)) (node (lf 105015105904783) (lf 1080990363332509798) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364581849158054887438) (lf 963872580610719802) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1663147) (lf 1022407285298987028) (lf 1663147) (lf 1663147))) (node (node (lf 3556941843) (lf 8926167084) (lf 7010483406417541988374) (lf 3556941843)) (node (lf 12819308723) (lf 1135020364117164076) (lf 12819308723) (lf 12819308723)) (node (lf 6107586579) (lf 9298122895628379537484) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 1022421580158320678) (lf 974947) (lf 974947))) (node (node (lf 1279055281669750796) (lf 918836583665713157) (lf 999900283083882528) (lf 1279055281669750796)) (node (lf 17114325179) (lf 1144026467215704110) (lf 17114325179) (lf 17114325179)) (node (lf 12765696388194831515674) (lf 138546787336276) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756220) (lf 7969660049559096819724) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3825541159) (lf 131950321729620) (lf 990899682778054716) (lf 3825541159)) (node (lf 5973286983) (lf 8855355988668131672116) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 8855464099248444571744) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 5903651735997144842254) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 8560036925811680657422) (lf 1597579)) (node (lf 3959791659) (lf 1080981567373705302) (lf 999913479639531588) (lf 3959791659)) (node (lf 6107537483) (lf 9298122882434240004148) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738601) (lf 1144052859119042660) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5301985295) (lf 3408241) (lf 990882087907393556) (lf 5301985295)) (node (lf 16174686377) (lf 810743593928343596) (lf 16174686377) (lf 16174686377)) (node (lf 44535523156041) (lf 1116994970223067194) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 15234940950) (lf 1957999) (lf 1957999))) (node (node (lf 5972893719) (lf 837765192095219717) (lf 999887088541499418) (lf 5972893719)) (node (lf 1515701) (lf 1117015860944044076) (lf 1515701) (lf 1515701)) (node (lf 119311441748119) (lf 1008919572671791182) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131093) (lf 138003474776124) (lf 8121131093) (lf 8121131093))) (node (node (lf 270353) (lf 139650460065850) (lf 6936723459416915230756) (lf 270353)) (node (lf 104466222612640) (lf 9150548926545760272430) (lf 104466222612640) (lf 104466222612640)) (node (lf 193520556769360) (lf 139654620708948) (lf 193520556769360) (lf 193520556769360)) (node (lf 3416479) (lf 999887087601975308) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3211601) (lf 990896381156114446) (lf 581639)) (node (lf 33538124849165) (lf 138546787336199) (lf 14765654096) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 8855473082258443518004) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905372803241) (lf 1022407284762116108) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473613) (lf 3506553) (lf 999902481301864468) (lf 3288473613)) (node (lf 1466515) (lf 1080962874132037676) (lf 1466515) (lf 1466515)) (node (lf 101553901350691461164236816) (lf 9298194943326812946490) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040714415) (lf 122056126259226) (lf 16040714415) (lf 16040714415))) (node (node (lf 14564139161) (lf 139649654759470) (lf 7674701303260138422298) (lf 14564139161)) (node (lf 103916399648923) (lf 139654889177132) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106603545) (lf 1117005965339344974) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147479) (lf 1022435876628267088) (lf 8121147479) (lf 8121147479))) (node (node (lf 8338730055520019054755) (lf 139651667558405) (lf 104464745218086) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 1144039661355434030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 1144040763551432790) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277079) (lf 103363488743436) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253521) (lf 3277145) (lf 14765113358) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 1080989263820882020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 8855355991966666555450) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941731) (lf 1022401787338113038) (lf 1941731) (lf 1941731))) (node (node (lf 1543675923) (lf 98959536521221) (lf 118757188632596) (lf 1543675923)) (node (lf 134702859493557) (lf 112155823800364) (lf 134702859493557) (lf 134702859493557)) (node (lf 8265082710607389065360) (lf 1008918473160163404) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057660081) (lf 124809469231136) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214813717) (lf 1026919677798285319) (lf 14765211674) (lf 2214813717)) (node (lf 68723570810925) (lf 8412553062806469427246) (lf 68723570810925) (lf 68723570810925)) (node (lf 136903762043033) (lf 1144052857642647630) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905573990584) (lf 7010402336126691033100) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10846892702916925472774) (lf 139651801792519) (lf 14899609648) (lf 10846892702916925472774)) (node (lf 127008023060679) (lf 8486340042399976734772) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076771388835266596) (lf 139653278367834) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 7305577264003856629774) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13624270987) (lf 3424613) (lf 8559982885914686996500) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 139653412855910) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945543) (lf 1035930175722389562) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389533805) (lf 1022425976996937748) (lf 8389533805) (lf 8389533805))) (node (node (lf 99516071190675) (lf 9060433964) (lf 87970996813846) (lf 99516071190675)) (node (lf 12416508055) (lf 123151745450028) (lf 12416508055) (lf 12416508055)) (node (lf 48933972369477) (lf 1117004865827717196) (lf 48933972369477) (lf 48933972369477)) (node (lf 811059) (lf 1044959919260631078) (lf 811059) (lf 811059))) (node (node (lf 2214813711) (lf 102263507550266) (lf 8560136014899087638560) (lf 2214813711)) (node (lf 12819325103) (lf 8412643134799017001006) (lf 12819325103) (lf 12819325103)) (node (lf 15034196172) (lf 1080987063388209236) (lf 15034196172) (lf 15034196172)) (node (lf 139104664395965) (lf 81373255860236) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7046766629) (lf 136347495596039) (lf 990910677894496316) (lf 7046766629)) (node (lf 7047028805) (lf 8265069185507607035956) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 1144040764222521440) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309875) (lf 990876589946519566) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p35016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f92501ca0312df25bc459c73311654e4633686e8a71f1fbc40c5293a5261c0a9c6c5890b8922ce0198035056622ca513c1cb1dcd26f64de8035144e3bc29c3c1f31dfd424e01b922c94fb1ac426586e294a30c9c1b98308944f426c399896f140700dc445938714d926f65288a2714fa426c399896f140600dc4458a6d00660134008803500ba03f49c4909921260eec1f489bd0d624e2e26286e2a71325bc9c3c1cb12254896357879094a3289c026800f00b64e0c0f74a27940600dc4458a6d00b2017435686030dc64e1c23f84c509960f944de8a51144e159c1dd853b24494e1e9c286ad0c060134008805d1eae0f9c54c931f2696148417d8762a70b1ab4302486390c6234c438859ea7071acc14d86e4a1370c9c3ae5093806600d4850909b0be6424a445c5cd270520e644588bb10714e0e39886330bd14e06452888091670c9c17847ad91661eb4025537f897a4d669ac804aa6fb1c8c34285c905e20bbc0e0834f0bb61dd49bdc87f1176232a134c26903dd4d969b393650ebd1eee46087baa6f3158c035536582764d929bbcac526eb0d5456d5373824e4b329b8c3b925994dbe26d806aa6db010c0228310a6d71cac456c8bb115a1c0a3dcc8c10f714da6193875e90b31d0428988590be91ede46187b6a6cf04f49b2c0d700d54d8e021804506194d861ac835511c14d7e06c806a9eaf1c14193875d0c7a1d7c9b08f570ab24d7a7abc5671ea216ac7ab53618e0a0c9c3af856326bf16047a8535d908e141a2aac5550f5f012c3d7885ea6b7012c25f9359a6b21eb242ec4bf10ba4d6645988408fb322cc3ec4a7594e229d40355357819e01aa0acc13f00d5055e0ac801b02ad4d56150829f00d54d4e10f8359066d1dce92c87250c9a1dca2bcc337103a15e29a8c311061203a40988114a69f06842d2534d85860b0498053078eda1af4983481d903a2084436534b8eda1ad43c844e389c6218a42bc8bb10ad20f643c883ca693036c035529d8ed2052c94e534790422072446c8a511194d1662693438cc219741bd8790a68321cc2d1533fa50e231299ec6cd050e09f299dc76902a215d299cc8c910e54b862e592e0a66f0334055533584524be2999c3d30be94cc63498784a65f1a3c0479284a65b023c1dd8446a657042c0cc52dd85764b72994c4c509294a06209806a8f0f1dbc3c387890e164a0244ac7af00952036459880c906f196c23c8895119220da993c861102321bc408532589e6145a991c6010c8d1e9e3d387e2a6431acc3744897912e196a98fc6af0f1d1de63b287788f3f1e7c463531d89461b4298dc76f04520dd41a45319a60219e298bc8d310c54c56031806703554c4e1f2925090ef1ac437147958d5e1e523d1c7a310ed49963b79264a597012c965831c8ad314ec28b45658aca019c2b453118ede0e043c9530f8ede0e043cb530d886610c401345fd8b9617f2985c5cf0d6e0f9430353098e4a30523bec7250ef94c1e1c18790a60b173c2e981eea607069c192839e91271e9c449865a8ef71dec32d88c511a6224a435c7a310d521964648864a4e71dbc15d9272a60310bc2168026a5ff008c0aa52fd8c1617da97dc5d10ba6009a97cc3730ede0aec1a64833914a20ca97bc57b0d361e2297ac68309464bce20e808f08894bc636692ef918e232444f52ed8d3219e2975c5cd0e6a1a5c2f552e9a312432c0b58fc48fe70a2436847a58f4a1fca973c2bb06ce4b72972c8bb11154b8e10e828904b5497692e865aa5c30f4c2fe4859911a229442c52df8cb621a44528896a5bb19b43349272a5b713ac28952d98cfe4b5e3b28772a5ab15c422292d390c6234c41752d190c6234c46247ef914a1fba967c0b1015e006c02f8114a59b0c6c02592cb901e1ebe44e87aea5930afc38b80ed06154b1e02285ff04da07ba17ac035040e06dc0e942eb85d61c2c17a40e781ce039438b52c5856a0d12961c2b306154b06019873302114afe28e8716a57b06dc0e881cf0e720bba95dc1b703a14ae60de8230a56f1adc95ac42b0cf104060718100a567080418b52b181c604dc08045278a4e1c5a957c40908fe1392956c047081a01aa955d19d0d92464a954c5cf0eda1c5a04ac03101291f5e46187d6904f230441352a18eda4a82268c4d100d5205640a88c90f9d4a9e3d392a5918a1dea951c7651026206c3d387a3118a21ac2b985750de619343bd52a18d7a0df43c8529f86e2027c0ca529d86721c042bb529b83960d743d052998ed61a5c39a8784a52f0cb4197806aa52b105c0355293915a22ec40b529181c2041a3d0c3bb0e52023c2e485df10fe1e84947c7e5106249a4946c659088d4a2e02f8566a51320d432d87a311314a1e469881289c7234c43844dd89ba018c27152858942107422252698d1e49a2931c5c90e561a24931528381fa141a940c665068949fe15a82f2a4fb17342f4527b86ba072c07e9094a4f310443ad527782a20cea93ac2bb0e2d49ce1b98344a4e31dac3c3526f8e4e1a341af8774a4db1dbc15d8344a4d7232440a5269811e0922933c2a70665499615d82290689498e0e585dea4c3054411085730e020cea92fc1a10b4549764648894a4b71c6c3458774a4b31d9c2768570a4af0ea42038731079149563b38151066d494e0478176a4a3173c35c81ed0c0d190e110821f1559190632080690c85) (ReplayFast.packedGroup 6 0x73601681cc877f00bc1df43bd805e0ef2048c0290121043601d810c814300e405041e1807a07820efc03d03bd078e01e81e287af00fc1eb43d5807e0f521ecc03f07b117de2e585f6909323244244879919221f23dac8d30f69214e46988869087234c42947cd91a61f323fcc89d0ff120ae44e8842904322744154071904201c2404c82110111fae41087ea8fa720843e947cb90421f2a42dc87910b5213e43c884e906b21e441a47d190f21f423e4c8790f912246452889690ff2294451486f917622e2401c8bb1005212e45d884a904b22ec43f481f903e2092422c81f112120b640f88449047207c41642b190de0ac23fdc86f0ff51f8643787e08fb721bc3ed47b191861ec23cdc8c30f351ffe46188228f3323043cc47dd91821f72381c8b10e051ff645787028f6b22ac381465b9136196a3d9c8990cb50ac63ff82b08f631ff415840718f6a01c2025c7b300951eae3d8804a8f531eac025479d8f52012a004c79d00111e6e3cd8008a5fb1a842e592fc86671da4199433b8ed20cea19ac76906690ce63b48338a4b71d9492d45758ece15d22b8c7670ae115ce3b385728aef1d9c2bb45db8b92176a2eec5c90bb9177e2e485dea5371a3c94d53bd80824ef2912c76d24494cde0209336a70b173c9c253a1898a4e82490c69512414e2634a93889eaf1dac7ab47958eda1e52998c76b26614c7e3b6931ea58f082496353d181a6025297bc76b25ed4b163b792c4a577081c95d52b180664ac2080c03302014f3e03a809483df01140f743eb808e0faa1f7c04707dd0fa602383e887cf011c1f343ed808e0fb23c9c76d0f251e463b687908f1f1db43c747978eda1e5a0e8c03503a10d363b7834c813300c404c41bf8ba606fa1d7c5d1075d041e0198106820700cc08140ad808202b2058c0410161181e2e78606a52300cc948411580860452057c041015d02a602080a88157010405540978062025a04dc031013504160198104821300cc08445eb8b9a17aa302c5cf0c09180e2e78602839f00d40e741d7806a075a0e9c03503a5075601a81d4878f00dc1e343c5806e0f121e5c03707950f2601b83c8879b00dc1e643458ede0d121a3c76f068d0d263b7834886971dbc1a5526f8eca49ba2f6c5cd0bd917be2e685ee8f171dac3c547898ed61e223c2c76b0f091e0e3b58782a77f01049df4ca18eca32829dac7652769222e348888aa60b01149825257806e495a11dc1512546495211bc23b046e3e9a9e6c37702ad4f2e1a783a4a793027c1e990548f331e6400453c7818e0fd49bf407f815201f403f8678a78b0fac2e883ad0e2d4f0e338822f045a1c5c9e0c4f909f6009a9dfc0cf08fa4ef603f80aaa77708a41bf828099431d9c3b48ca0a7731cc4319875aa76f1a240e58242a76b1d9c6f953b3808e14d293cc41d094211e28dfd04504a646fa2f4c73124f217a29cdc11127354ec685b815f22694ebe9bc85c6a30b3f04863816b23094de62b09378a75b057c0b58f8ea75704cc098875ea753157c29953a18d6210ac24b539b8abe14d29b0d36d004203a40f78310a67343840b58fd2865318fc194875ca34345a484682cd22ed24ee1dd893aa297447487d818920193f1e009801502a924ee867914b02ca3f1a490c6b1098a1ba2267c6b1099e1ba2264c6b10c7a1324371488186560baa026c8b30099204e3b2893a809b0134005805700b2204c14d86b30dd2220419383792671220614d86b304520dd41408327074606ac26580aa902722cc7ab8813244a25cc44093a11242468299cc36d07394686193836d2735231e99c88c6902722049d0881312434d844a1835f11cd204e9d093a910260dec4b9481386de1d9401b888b124224bc4c691a31026234c462926e92430dbc3b291a112420a9c10f8333254b204c46992a4a343072c0058057009a02a4193800f006a016c8d091ad03de0e2453651a1806a406c9cd83892342094c8d347a78f4e204a9d4c36f27421d9401b888b275224744ae89430d0a1c8c110814512760cda9d4c36f27421c9c3b280371116236c473890323461a1449d53a78e12147c3af53a1809a016c007805d002201649d053a58b9221ec40085db05a21824189875ca54b1c8c342876525494e8e39186850eeb1d943ba53a1864e0aec1b98a5106164c140f786290d5a1b8c3b186030a4a159c26583e6a73f20143f3c8a50fcd4e76385875ca73700cc01a91ad21860b348f05389806200dc269846ca54f108c92c526782ca3a8a3bbc7650eed468e1109266a33f42447d0901382ca448a7cbc1cb23593e2635884cb0dd129b63148a038d5a1b9241dc8a5107526f64b78f9702ca44524b7c15f02d63e2249dd2a71025220644092a115312206501896f064e24ec02d804d137a18a400781ef2712182401b888b14da1724395901306120a9415d899b0ed20884489868906a2176c43d887f1102234c45d88a510261f9440283390492059416a50139276015c005804d006a0e441b9838b133602a44898351233e468c1299012a71300dc4458a6d064e4e6c18482b327114e6e019803507160bac9c44a0394064e6614d8379272f0c9c1d15395910222944024a039276280c4b78037111629b44de8609064e4e541d1837b15314e5639585c9050e244c344821d0bb621fc45d87e504860d3c1a8839f06e6266a9c9c87f1176)) (q (ReplayFast.packedGroup 6 0x2f8418f830aa9c31cbc193909b06160c3c1068ff9857a07ba451c3710442228a597c64f0671242e6378c8f16c6242c65d4af385660c84176499386e2264a04ec9090139264e110815108461aac04f8479253e11eca54819904c203141fa81f50526046c3fd409d86f64d2c3c886bb1ff202741a78b0d10d6233c436934725421dc40a385810b5e162ca7094bb0eea193c5978993131e320465d8af318dd538618f830b06120e8c10482a303de017c0108114813b0d3c586886b119e21b49a38771054a0acca5d87750c9e537c4c9898f190232ec637809d191e162c2c054df82a20ce27fcc37b0f221aec95094df0b5e0e7c1d08325063e051c0ab8109293644548399137113a061c06980af1ff12cbe19c9255054e0dc45a54b0da99a054464092a718dd2bce04e8c8e921324241c082bb260e4d2c3c8866d0d3e1aec1a68143299a21a441d92e71792388c6ab85810846027c2c5847b07a6370a484c38126961e4433686bb29be162c484490b813e0f4c23d490985760d340a194cd10d6233c1a2834f28ce52ec3ba868d160a24244858af3165e027458654df8ee21602a6ec6850d1a2c9aa6dc14729b313b42b954d78d7a0e0c3cb54d58776177aa69cbf709423002a68c2b527864b12a67c4230d5611eaa66c5730aea13b42118d22a9970cfc38b54c9a61a19e23d2c09f083a09843d2865aa93b0d6c0a5949ca98f1564a5a54c5898610aca34c6b728d1530e39c927ca983212442a54bf80e6009aa5ec68d25ad52ee3938725182552b61ba94aca8871c9ca2145178a7a145aa5cc53d0a0552de29e9324a96b1ccc195875ea967051c2b952bd8d564af2a58c22f069152be304860488b7116c33c54ad8452519aa55c3610e4e1ddaa54c09f0d56097a882c17d03024412a53c71b0e4a365aa52c7b51189528e03480650add49e604f86ab24f115a62758568a94320742ba549f89e613b46b244798846027c3558478a93b4a8c19a549b86c20d6c5f0470390121c0aa4cc06100ca06aaa4bc65d0f21525638587910cda0d12a49d49306c20d7459b5493988e0d8c55f54918cb215daa47d2d10ae922fe3d188bea91b017c273548b828a0cd2a44c2b505dd521e19e8156a90b1a641e454838e4a500c968896ea9030a9c19c547f843e0cdaa3ec6bf0cf151ee2758502a8f30ad438b5477918e168a25dd359097551d63cf92d6a8e71a1439192d6a8e301f4058546f80ee0252a36c8cf28d71f240bb546987ca1242a33c3652589519638b83ab0789518e35a878ea8c30dd4a14545f8e5a22b2a2ec609079e180aa2dc86b0ae5516630485390e910cb639786270d2e4a649ef85eb06d60cb4a2bc1bb039d515607e83610a161dd4a29c84f119d51460a293fca8671c8c342886910d64e0446785db0eea07041a782eaa85b1c6c39f942d0a7a49641e788672866180aa27c71d09e614f49ec54198af65062a26c6b52897181c301820d0c9551260be9108a88f07ec14854458456028c140544386c21dd2a20c725280550fe0d0919a903f0ef440f804aa87b1a5c39a8782a87701fc24a5439914a1d24a1bc853116950d620c9232a86721bc30487488bd318e42f443c38d320f0c93e541b8d2e506a9ecc3bb27b150c603d80a8a85f1cbc9ef84190ebd4d063cf88b6911f10743bd485b8e3a18343a5453f8a76146e3b99340836b108c2798889111e219441e885b0aee11ec0c4851a813b0f4c353842309e61d9c3a085cb0e4a496443488671076223442b88ad08f611d445285fd0a26027c04e840303f206d429f87ab0fc2077aa16c4f30a7a4964289885710cd1fee3fd87aaa85704dc082542984520d12a13d41f0ae950960e588d2a84701ec0585421a33a46543a3917885231eac3fd8290a6a71a1c9a953d9a7b225ba94ed29d249d507e9688774a83b1a343ba540d8342051ca06477390ca1e7c3b947bb821a1eec3ce541b8e6a49f2a0cc69b0f05505e03d9336a82b01ec05554138b721d8aa08c299052a01aaa07c37d0d7a1e5a929c1a124a550362b984e389c6168aa05c5d92813140ca03c84f110550162bf8782a8071a2c96b53fd84424ff2a00c36725314fb634593ed27ff4b4496b53fd86b61dd49fdd33f066d4fe606780aea7ef20ec43453f58d361e129f9c54124914fc62a4859ea7df03640d5509d8a9203f40e5909ca7db13cc9f5c41f0ae14fa635d858d0f1d4f9e41d84788ef71d94110835b0ef54f9680881851fe94f8e10092cca7c3083c0eb53df8e5e1d729eec2170c894f6e2118570a7b3140c9ebc84b10cd4f5634485daa7a71c7c2a48748a78f107c2ba53a58f561fec149537d8c1217629b6c21726c31cc43225353877617629a8c5410e914cce110833aa5c7060c8cd52d58d761e3a967c0cd015d4af610e8890892719ac249529da3e21d1c924527787520faa930c8670ae5468e3cc879c94a314f43a4496f883e4962469c72b2749232601f93c691871d949be45798ed215e2460c76725a922ee1b8926080ff010403f48b9857e4d8242cc5cb10b122c620f929c915f4db49a847738eca1dca455c035257917a62e685e8914b1d0499947a18d1e1e82451c76924ed22760b6896e91371da48d14269808a09a244cc2bb14a1225e3b49352910f1a94971487d80864b3a2fdc5cb0bf517e62e585f8866f1da419b45d98b9217622fac5cb0be9) (q (ReplayFast.packedGroup 6 0x2162acbc76d2aa1565610f8332ab271a6c5555591856a49fc17681370205563e43c889eab1b18642ec48a98fd622a2ac5c3212585562639383550ee953463b794d0ab0f1c9496b5585ab0204cc08a851f060655fa798c5d11e61560e31f804d00d53cc61f885cd1e720f241f98f30ab0303ac076957f8ea61c5a087c0210036043ca96557d81ce55c2abdc0ed01d61c5aabcc07301920252abbc1330a4a0452236c65d0cd6119a232c46d0cc61192abac46108a219e2ab9c2c1045a0d2aab8c13502054ad61e483c50d324ad2ab7c6650cee11a236ac41709ce1b6c36a8678aadb1d64aac956b8d22191a24cc5b70dd1124e2498498aad31ad43cb55678b3a4922ab2c0db09cd558e22b84e6aac319743358468aabf557c2a4854115f5557e583853b161d5576364924eaab701a403084e4877f182c1df55598eb21922978c67f25e1555e1598308aaab1ae40f6860488b31cdc3c5444b8896116433c555381de1c5aaa8c2b30e2d553e0dd81d28bcb1794325554d81c6040aaa5c2f90e2d55261828716aa8f17941e4554580ea025aaa1c08102a9028615f802680db01b4050554180e60324055553f8e260c32978d2f125ad54f610881d0a50300dc9404007912a012c3df8823021a001c1ea553b88021674062937eaa7313cc2758d76aa6f1cfc2a08512aa6b02e405b916aa00b031405d90049e8310047a055338fb61eaaa98c4f309d635e2a97d52f189a1cb46cf552f8e3e1c8460b552da78214c2a2ac72728a949de2039276aa5706b40e655299d120b3c77755278792118a585c6850d1a2c2aa92c01f012920561b88221253e205419b552386c61a343bc52758ede49d2a90c1390211547e09e856700c606aaa8ec08f02f5546e20e92bcaa330aa40e182d4aa2f0b0c1a5551589d6141aa89c0d10135544606580aeaa1f1adca86c1eb0c0d542e03a8154aa1301ec0aa52e18192026a04ec09d25c237b2a83c1ed115d54160c49006aa07200c16955018e6e0da415a87850cca0d2aa7fc0fd05a54b8611e809d0b0216bc2c5858d1a7a37aca4d92e1184e222458b879f24dd53f63d185a2a5c336a415d838118024b9c9a588af0d3e37840ec874125c153ee1b394f6a9f31c6c3bb54f785760dcc1a354f586c65076392941c98030aec1c08c0125cd53ce15d8381068d53c629d85a2a9ab1a1ca6a54ef883e111aa76c0fd0a1553ae98b87c2a9cf03c427e801f02a9365e2a0853b1b2d5396397875aa9c703a408a54b3917207bc00e8154a92b0874a5452e787021e42600c66d06992cde1109254961b07041d885ee813b027459b8c0125ce16bc2bd8b0d10d2219c436883310964d1ca4a549f80be040aa4ac1571b36345c276841f293e0d3c1b59494a93f4a6470c87290d0e0eec2858447010e05c44de52e7a93e300443693470afe1a6c55592e7069e52566638c4916720a9c10f94dea5cf15fc34d886710961e1438c872f29293006973857b18020d9c94c94b2a99b0d9ca5dc66524e552ce433884b10d24e046cd8e191a2e13b439486870776142c2ef80f501fa0704624873724fd527ea6d8d9aa8531adc1f28602a5cf16542c9836725320aec1b992e7068e0d14a148665045e1e14384872f29c6055419180e911720f9430185330832192aa4ace051b36312471784ed0a924a0a9eac1cb0e56176a59bcb3729292c369ea8b0ca92b1604600cc0127ab1624a4f94b29803051ca664b37813a300459b85810b5616bc2c4886b119e4f54718886b119e21b49a3886710ae055c0a38cc7294e0d6c3ba8d9b1c5e3714327853d0e7e4954992818522354f5619394b50ebe1c6439894951c612f0634292d691370d5444d4b3790d6233c433884b10d24e042c085ab0b5e1624a4d8bc1166e370c62384f327aa38b46cc949b188e1c8429e9282a7ab0c9c3af87630e321cc43048e1703964f52a4dc373063e0d941cf4c01813a16542d585af180238c443588cf2936529c663835b0eea1a3459c549b90d6233c19394b50ebe52ec3989495a9361dd43428e18980321ac4678e3117832f046008c1ba94e1dda600c327296a1d7ca5d873129ba1dd25e0c373069e0e7c18f949295130c9c1cf490b8e6217ba484c7370f0908f61bb8367292a525c3c2419186260c2a04ec37b0f221aec34f865d26964a8404e8909161a21a4433886d0fde1f4c9a3819102a208f4555890b0b5616bc2c58157293e259c5448bc1054e304c60d8c45169614f41b89140978305443b388a306722e4c5e38bc10cae53aa544c34f29ca0e841b8822111460a1c15394a91801259e193872f0ebd242e5558b0d10da4d1c54487d310d220ec3f788670b22242c0a8876702ae259ca7382a711460ce45c98bc71782195c27694eb8e3e53a639e88aca9cf30046178b4b1327068494f496782a20d3ca718325021253941b888a320ea0a9c015896718020d5c4c954e586a62d2aa71c30b073e0e7408894e181ae06aa555c73706d61e12544c1510e160a943c288a3069e0ce410f8aaa847b20ec3f7876715122a145e48e231aae0dc411085cb0846027c4c99255112208f412f490b864e1cbca7085230ebd06461bd87910d762c3443687d310ce212c434883b0d3e4d2c9508767198a32045b18cbb18de13b42e58423013e242c2c58ca9028e06840c8810b29c2330c38f85490e7a141c45680fd054a) (ReplayFast.packedGroup 6 0x5a2ab47c70b06155a3606893cead17027c82b54398e8214f4a1c56898e124da2b43c32706155a161e9860b10b15a0e2968114ad03225442f8552aaa71a442f540f181e2554ab3fc3a707a91efe3df810c835b06b40ef567d805e0fec44a567b881601aa6fbcdf71c490f661ec882300951b6e36d864aac770b34b1d56798b7259de09e856eaceb0b1418b5673857e1c5ab38c01b012959be20983c8acdb10341f5566b88ba025ab34c13f0eb2599e20c856aaccb034404a56638752101c1e256618b1e571a1eac3f507a9597e10c806aacbb55ec08a430386061c5ab2dc0e102290bde17b8716acb3084c956563981c658e2b2bc00d002a01aab2ac00b002601aa960d2c10205594e0738102aca3017c031856eac9f55ecb2152c1a582039ab26c4cd26f1592e03b80790cf159262918828ac8f105409985230acd551e2099546abf3081cafc48298266538a23ec03101a201aa1f9c47d090e19e21dec3f3074e0f541de87ff105109ce2c792d484cf1a4453e424b84ce09cc33c409184720242120c2410c9e092a2f2c4130bc959162d781aaac8704cc2918114ac8300f4b1fc7ab2c7b204418b41e1807a0fe42f987ab0fc20782076c52901da0452b1dc1fd062d58e609c8102a517018c9455637843208442f54821891a5052001c821112a000c1ea529581b64a52171c2e32565227644e8f6902c63dc2722ce4502de058c71d56358a223a72b11c07b25f53c2e75c859d1d690b2e1658ee51e160b3c73d4e69816e39a276cce75024a3b626c3c6111b0d34463058d10986f17342e78c371876184461c5387ac464e1c7775633825204847414eaf819201cc0544e459d5e058472256318036040ab17c1390add58b608182eeac5710441e45629ac4a0bbab13c7132c4b0c2c73ec12d01c2040a622cc4518810b2e1658e7d059239da165c2cb059a3b9ab11c1ff03f23b8a775c02f005a3baab10d62102da058c73956219cfa057c757561f817a0314726561d88ba0f2ab0dd6151c8a05ac73e561582da5852b0cc013009e025ab0bc2e11e7158560b78e369de73bcc78281f51dfd3bce10181f91de54c9e2059326ac273a0c2ce8e80ac233b5c0af8eb4ac1f224440c8338ac1b16ec3c1560b826a0422b04c1752c0f1f2440d4d919b16182c6c8560581c6041a622c60b1889580e080805124ad3ce62e685d31e7158066fb8df50c3237ea6fbc60d0c2237daaffd28710013a967558ea5059a39ca9d2c0c327493a5e01f803b1d2d57f638885cf0ba214cc298847f07d157ee7ac8f4b0e8e3c52a48d4910671074e2e685d30426074aab1d3d70a0d502e34383bb28154f162798572a6c717342e883c8a64f173c2e8852107d50f1e229840f078d4c8e3899362a4af00cc92b52b3826e0422729ce5302d63a123fdc0d52ac50a3e3fd828e9e8f4f749ef4f398422074a767cecf1d960b3473a4e9b9e723d1c2888e9a919311cc464525781c601d497d4e718b9a173c54ac06700ca191219ac86d268e0cd2534c4230ae927fe06d84e4929f1cd43c547af81de0572174c03b05d23fd22a8c7af0a9d0c6e18d93270aa1178e3d58811256514ae32e866505010c1616681051fd10bd61668fe885d300f4810803f20aa0c1417f902f05ea1ccc39c83ad20b614ac206840720c60ba4826452b8e721ccc01e9021007e41542f3904d14d2418c174c74712be27fc80d850105d23fa21d6c1330a4a102c2b542f5807a408417f902f060a00fc82a92911fd214ac82d81330a4a102c2b592570e621d4c82682f5075a418a295d2911fd200f481082ff205e0c1401f90550bc6140482684070a55178e01e9021129e0b3480d82f50bc61cc4831874713fd14ae9488fe9060a00fc82a92570752179c2f0852b20c529a6106932292bf1d1c2eb8a688bcf0ea41e4452b860a00f481082ff205e1d1c4ff896d0a020b34826901b0bce0f221d6d01b059a175c4af4305807a408401f90551ce20eb40998525081615ac021830505fe1d7430093c4875b00f4810803f20aa39c473783ad0a5655221d6d05b007a408401f9055075a1804afd9063060e0bfc9a5902f0e8e2a521d6c03d204200fc82a8e711cde0eb418382ff259204521d6c06707d60eb4aa455fb8c021d6aafcc1b7039d54de2799536abef0aec18555f5858208b41a255f38bde084c93e55f1a24a3e8c0b29094abdf04e4080558d8e3a5632af6c0d301b6119aaf5c0cb286157a636f86d90cf1579e2798576abcb1abc98755e386e60e8aaf0c6eb07321d8aaefd29700d618fc3b149098d5a18a4371451b8a92146a1b4c3691211577627995d28ddb4d54375c6ed0cba1baaaedc69509a61b8a452c5cb1149576635792e6abaf04bc08a55d5a5a249baae9d2d725a24f6aae8c6bb25cd573e39f85412b9b4b5c9a08748ab974b442b855c9879e127424854398d46172c3089438ab8f1aec3cb485390a62312ae2c3e50a5d570e30c8748ab8301d41a455bf86ce49ca95bc5cf256d56f61bd934aab7707bc18454378e9250dc2fa54bba9761e22adcc43f093a1b8aadbc6250d5a1b8aadac1510aed56ce44987e2ab631634a3155ad883e13b4ad655afa70221a2ad6c87b262e15c2ad5c3990ebd56a641a8882ab4f084c0eb55a588260f32ad1d3db10d6233c3bc55a1a5a215caacfc6bb2b3b0dec3c8559b862614e43af559987a6)))) (q (q (ReplayFast.packedGroup 6 0x13ec07954e98b9653a2be0d57909295efeb258098aeb3231498b973509da232c42588cd10665d64a7757bda5a251caba3d74706715eee5d681ed1bcd5ee635b8602af6f13acbab57b5822a0c2abd9c7312c595ec61dd96acaf5f03f44b957ad8d7e125abd5c1230a0d5ea629c850683c3078423d57a7a81e2ea2447c68b0d56223abd2c6ab11215e8e3218336aee74a1c98b84ed02965dcabd0c6092aa95e7e02280470c0d4c3e350930eaf3b1a2cbcdc41f08895e660a19334af2f06dc0f757958d42184439e85f6af27194422257918d3249f2bc7c02b005e142abc6c6110e7a1d2abc5c6990bd9117e15d845eaf130544b9c57578b965d5abc3c0e7020d5bfe15e96feaf0b213c40346c387761ca42e4841f0d024e04419889126a61b0c21f4af38e662bcabc1c6890bb15e0639e85f4aeff56a4a77577d909e1ff2bbdc5cb0d4e2242455c8ab05d55de60a59769103a0cdabbbc6a711255dd601283c12c59294638f8a50aee715dc32c8336ae471c7cb9154b989d652e2bb8c65906715dbe1dd958caedb01d40ad576b83da0c22bb4c14b2e695d9e0f6830cae0b5554b829250a9234c5c9439490aecb1f2c0ba4a518e7e2942bb1c0672ec3019432542478fce091a853d0a72e5a3dc2a75d73529d605e2bafc4a30d955d7612381772eb71f243f44477879e11dabacc1650a155d5e3a088aca95f0764a57575583b20c4c184575389da1a9411087690d025cd4ba186f70dfe0ceaba8c53d0a0d0cee3b4886710da22b49a38657067506d61e981b511495d0e20f9742ae9f1634ae3574d82a2107c2bc45178e7e145aba5c42b08d10576011815cae9303c40ae57478dfe2242ba2c08f0d1e091aba1d2df2e695d0685e8fbb02d645eab9fc53d1b955cf60b8917aae7704dcaa6573989da5cde2118576a63b1a8c98e530f8c221b32711ce170c1a388a22fc381069a19b4987444f889e117c33c572f8e520eecb97973589da5cce20f8576ae63592c04b558fab1e1b32b97d5af0bbd5cb6069809aae5719743358462ae531ca433e861909da0eec20f85d92b5e15da932c6a50d9917ae1bf9264878b58b42f583c4a5ff007c97f5727ac964f42b92c04b105a12e2b91c73f0a7a1d32b90c13902090f8e02383e3004d082e10581eea48b14f4922571fa5be15dab8ec0d5279d5c6e3058e2aae3309f413d86bf282950ee33686710cee50eab8bc13302295c563088e12ae2713b42bb571181fa3122b87d5f90bdd5c3613e933705095c2e16096f5069957ceaf9864924f917aeb168069082617aab84c1ef061d17ae0e785eaae0f1a0c12354398e3e50e2b16c5ef2be6073aac8d1d7215214048e855018d2a1ac421593a1092255e42f384668cb7107c32d8891268e21a4458527f8e6e5404b7a927ea9431e441b794a1066d54f603a80988f1715ec3c5527f856a5644071927f2a7a0bbaac8c2b52b22074403282112c595c1610c840d0c955c0e11492c4ae03162ca0756ff844e07a40df56fd99ce023c58356fb850e1baab7cc6850e46176aa47c1eb037d135620f948f28e5134626a84d0adef1c743918d9cac1f088435487692c1d5b96973866d2dc94cf635c955503da182499e56f5803a00840aa5427883e509ab79c6a51b355bc63808576ab670a2410e95b3048d5bbe047835d1f45570604c80772b815bb61af821d051249bcb75d3b72b2b1fac468536f89b24dba44dd589267e226aa45c2a706a6522aac1c2a706a256526c3c6191b0d1e9635587a48f7f085c3df431b82560c6a1fbc63d2b0500061fb800083c307e40f0553b825254ea9e1c76f2785230620f88c091771da445d547b8e4a51eab39d3052ce5043e02c810ea7b31ca49ec48ab840e22aa9afc04326bd024605f8090aadb1064ab655598432556242dc73d10b5596e24293f8825b04b4b2d56478b62591a2f2c2130bc954ae0f9952aab1b19f4ac655578642555a452c6a7114956de34895b680db02d40365535841e0742a6ec0bb2a694016063900484d319fca6e40c9841209a2003c0c9000d5ba609a954c85d300e417445e7880e179ab73c41126c54aee01a92baadcb0e0493656b785725ada1e1c6350785598eb318602adc7193433d864f2dca35ec57f868d0d06360c6bf873526622aac1a783671ada303463d82a702965b8ab72c68915fd5b8e2ba96e1903a0ce2b6fc6332dbb1cc484d56db88ae1ba2b6cc4190add056610a8158adaf083c0e756d5842e192a171c13705c55b4e20080c70f395b4606a809a8f171a6c3c556cf881211fc1f647bfa6aa1922171c2e32ca5001e03995410d7e02a2001c6bf2861000601f8511000e000c00087bea987073ca6181d0ad9b1cc42f556cb819e1214a0a56c98d7e1252b63d67102055b1606993cead870334a1856c18cda19dc24d56bf81aa115caa25295842e4a52b5ec083010219e2b5dc0db042e1b8415156b981b2139ab5bc2b7004d5ad6358842b0d2a19e29afc12f26bd51e63b79478ad671a5421593a12d63092cb57c0cd00fd5ab620e843ead574bbc36856a98e5e5062b53c7090ebd5a9629a93a70a5d0a0e20483e884f70a0c336827a97031aec35e86b517015a8e2e586a11125253e34b894ead4318a43b1569f86f61e4ab4ec37b24495216a428468ad3723349c085dead330aecb4bc3732d0d5a560659414ad270c7c96156918956) (ReplayFast.packedGroup 6 0x78483a8dcd3052325cadf837329f64cf41b3822d2c0a2c4c61181d524f560a6c1490751b9a186433e81e10e3e2c4c1ab9839184603f4153983b83964f549cad39505a960e61598737306f0c7c1b582ef05da39f4c1ad2bb061960ce2bf943ca0eb375c0f086970e6a17343b5823d06f64a8464b8aab174a308c07e8157028a0dc4bc39074959f2b3c94d8c58b0631ac426297c10bce118aaffc2a7043e072c19c95ff05a960be04783bb0d124e0441987e726a61124ba286092df71274b7d582d8d5a5172c15c1d5212b072c1ae9094a6430a6c9905607ac0e05e29aec73f26b960a66eb969d1ba1609e0af90deb04b5af40a9535d8e3e13ac29e87b526b9608e14486cc858f176c163874a8ae3141c9eb8570b03319dc14058178226009a9f3c86909464f9ac09c6930f11604695d830eb00b0ce4c01d28710f55f8e159831f06115f86b578494afbf4b7cb9c57b58c4a1b92bd2c6ab083a224abbbc19b074558961ac933f283936de0a8925510364d1c43588d11b6d575621197a4aba3051c0bc52938f221e4c35d85909b6f1dd4326971283c307846db8e0a8cab13b407e871f054e052c1a98dcf0aee196432a929306715466465884b0a0d0f061e083aea9e703f48735459a8525164ae250db8b965dda7a2c60d27a936de0f08dd7164634e6a7a8ca1918a0b8e98b94da83c334e4650838105761db43a185811bfa30cc07e81e10aca36dc29e8f4521b60b8cb1241e19a7232845908dfd18660d7407e8dd509da0e0438f96611a964a9c434886710da1fbc41d887f1096200c3e585072a3215346ea83812cc2352c21192251c061a8c5908dfd18660d743418a4f260e051c5da81750512087404f819f0d9a078412e54af8bd657d40f7533d85760d9418f932bad260c2473e88aa9a7332841c08d3922ab1e4cae88590a28722e40748323061537f61c083652d26519ca7980e92a85351603283232f6934e6650914307024894b3082bb0e3e4c1c8aa867f25ae231498b97e11a8a37f4a6d8d389bfb1ad4352867f25ae23343f788c5262e4a9c589821d0512027c97894af04b9351638f91550cfe4b5c4629317303237f41898773061222246a251559ba230bc6a38b1d2baa4a9a8a1c38106ca5a4ca3394f30226550a6fed81906260c240ec981099430dec6504df58cfe36c61b893fc9b4718646fa45e38402178a650cca11b46375465684ed029636c4619835301fa53646e7c2a70e3e219c436886b1096200c9a3850705a60ce43a286570ff936c66d18dd5195a052c9128e030b021d0c159831f061236c42b28db70a7a055c8aa4db183b23754656814b0b0259846a581572f12450c4348371111a2ed4bca81ed1bf9368e912871f2fc6232c462884b262e36c46d18c9717b613b407e85070a7a322cb3097de9b4736c438f92252fc6231498b88cb0b024cac6e786b528ba60046d14dcf994216049128db126561c7cbf188c5262e60046e7532b8e3e5f8c4629287262e233443f9661265660046e88d3918460d6c0a2867f0d460a9c19c981704364cf2995d6610e3e5f8c4629317119a2234c0981571ba2600c61181453032076407e8313061e4a4483d4db18e3e4894bf182b3063e5a4c9958309021607646d857e3a5ae608433f8ca89b63232c46293171b621ad4a2e8da32fc653626d8c8cb10ae23344468db130054cae912871f2cc24cac654867f27fe5f7a995d66105660c7c18481d9244a1c7c99581d90e3e07b4c02982186b61ddaa2ec73f0a7a13ac42b886f0a2651745284dcf8e3e325c6e88da31b9e308c33f84eb0e7e172c15394a52b11607e0a8981da5462cdac0dd2d129b14cae995867f30364b5c46293173025606e64b8d39174a08841b886ab013e0984a3a87ec9a8b076495397951a894cae6e88ca91a8e2ec43b9969302a20dc404f87cf26555f8e0a88c8aa96f4a1ca6f4db1a96e5e54bf18db0a96f37ec6d9873d296d606633f871f25ae232c462886f262e5e346e792a71a89605e64b8ba5184660561b8889aac1f172cb075813b0025f7ac08cb133006308c429926eb01f035cc06c2090545602e13492d6b0132cdc5d85807a5be5e22c02c8cd118a223498b980130073744bca8dce966f0dc459b580182a25362682cd051a96128c70157ffaffe2fc2050c2bd0141478690092070e8e4782bffcc2f09462ffabfed6d12e5a1ba2bfdc6930f054cfe99f8896aff30b6438b42f3806a00cc17957f78e020ccab31d29b1b9949f6356927c929f15fc4a7527d8c4a598c93e55b9855e0ab43cc87d50399569634383bb083e1abc349896f10d24e0441995b926a50f36ad283cd081e1b8aadcc6092b715d661dd9758afeb4394923850124515fce8af815f21c95f0626297c12fb95fc62e6873524e95fbe1438920ad675acc49057ed8e6a17babf5d19921ca05ac7ea57e9a7fe4a9abf3c14510295f961a08678afc714f439f9324afc32e949538b7cafbf325c9538c6aafbb1a54262974aafb72074a6c57d982865362bebc4c52fab10ac23357d383b25e52be8c7010a0d5d26b5e97489f0b05c47c244e389c65362bb0d6d908325d82be7c6b50c055f3620883ccaf974a24b5648638942218c4b757c9806e00d42f754098e3e0eeca04976eaf8f032c03f53d989da4f62ba8c4eb2ea1145e2758516af8b212c2814247843a091c46657c38226)) (q (ReplayFast.packedGroup 6 0x51c8b0915f0b5a16342d5857b22a631b48ac8c5d0a7a128c65e8cbb0d261abc94193b9079a45323b9c7730b1662ea3b9cca7193609cc636853f197e31fc3b985390a92259c65e477398fe4a9c433884b09da14fc65f886317be317229fcc7f0ee6329c39298b7196214fc1b78cc116c22b4c646453f996262dc3b98ca70a7e62fc5b08cc0b17f31fc3b98ca72312323429d951f241d2d86139922518da12ac65d453f8ee61dc42c0853e95a753c4439879f15a514fe6608cb1233214fc1be8b608a7f1dcc6538c7f04e6323429f8c9ab16f1dcc65381a118fe1dcc65385a510e61e7cc5f4cb18ee6068465347739982326c63f98b7191a13acc678c5d0e4a1dcc45b93e918da574c33d867f0d0a32ec65884d30d5e1b8c304863314a232f2c5bd8cf18ba31fc3928c9b09da3304139987518da32ecc5b95d2b19f31fca2088c5262e25bc64d43eb88160faac66c07b02a54fae34586f90dde4ffc9f558cb86f64a4a5b0cc6d16c2027ca88905eb193051cc63c15722bd597e20b965ea5070ec41dd888b19612306347808f11812f7e34d8aab17be1cb494148c7895619fc2cf88c725ad63163989368b1871e7ca3958c1a54e03f42769562b17f1c94569d4bd15a5024e04980dcb17b160423158bb993662e60ab814722c10f761ee8492b16f19f433f8cb1197e1cd4a0c44a98e3e19fc2548a50b16b1cbc3c151958eae147c38b518da31a46542809090b167107c347808f088a0feca7758b1826a0402c57c287048162b69a983bb2efd4a3e047868f251d62ae00d805f020951f6114947caf275e4c36553db89e64f6ac54d6f9314f4deca3953c782964f1ac52c14b14d122b634a88acb147107c44858a1a5d657e43024f458d123d12c23c5cd308d627e3929820ae7b05acb9e57758d325dd2b85c22d2e15043e028810ea9ab1ca4a6a57d78d2a5f5a9a9c72926a55bde39496f6a91f0af4a4753d58d124f52aacc4192ab162763498aaaac8300b4b20589b8c1218343018e2ab133182430686031c49625e030864aad5b0eec9909383093a1824b5695a926a562565d08bc307a62e1a93cc83b24f161ee343987ab1270d4c1ab8ac4a6734ce48cb44df882a137ac48c6950d5e134c97b86e907121e42c47cddf2b6e379ac46c4d308d21194ab0842d2cde576a456c4d30dd1195e433886d115a4d1c32b8338b1170d4459f58898d5e576ac43c73728311b9e2e786ad2e4e1b9a22cc69b08b1621639b836b24e1146601f803b0a31620ec148c2ab10313b42758daea6834d04a3957c98d2e5f22c3dc3bb30f561fe31285ecb0fb1e9c93453418c1a4d0222cc36b08b15f2e20e97cab0f71284b5658798d4612ac3655877902e0ce29a0d34127a561d62c5931eb0e70884199531d8d024c72c38c6b1092961be25586d0a9931ac4a64586d961a49a2c35c769043e1a0c44855c38e3a570aa7ec1a129f961a62578be8aadb0864ab658678e3a1a1c2ed586586ae0d4c55f585789a6615a13fc67704fd618e30888a4b0c31a4c7c4585f82965ccac2ec3e50a6d4e2e35886952715616ea35881ab0b30d4c5a758578d2a4c82c2ac1691f41614e36686cb2da61d22c28c4d30dd5613e26985c2a98b1624a62549585125252c24c35d043a0a24ba253fb86b660840a293fab07b027ca67583782da5662c18c22106ae023c14483330f4e5c1a7dcc08f1f715fc62159830af6b03d41754ca5843a0a241224acf959e3292ba8c0fd06a60b4aafac6b12d65529600a94a49027204c19942ab8d5a0aaa1f1c3e30c0d566638f9750aa071974ab0846b081e1392a52c051020951d602f82a2a4fb1724a529472a0eb03f487043af87c20eba6dcc2391fa9322e09d81aa98d7540c4654baf81fa60ea4c4c60d0d1260ea1eac82707a91ff6349873524f912a6a3a88b685571a44bda42a984425e92111d605020e0b0c1a34071975e01c41b9837b195d078630885f480e32ebc83a84ed03c201c4c248db9047a5a74645934b0f2232a429e8ca70d3e1aec308959918d501c65d781e1307a60dc07e80712b7e08f415d8367045e08b45298a5516464f04bf895f51bf101c60f08baf307a60dc07e907509da1d9c38f8985131232bcb4e92a12cc24d2c3c88ca916ba31ac653865d0cd61a7c21193db013e051c2e5873d10d2219c436886b0ffa20ec446884b05520aac23c847b2f2a141c285849d095a128c25483a703b615341d88c590f3a119c3cc8087044601c2c1bcbdb047a30d2c04c737063e0dacb1455f5868e57d4b02982a9b9f0a6c4904bafb06e41d45d7837b1b9d2ebec1b90751b9e41d40a59837066213b43a1969d25422ebc9a585d502ae19042b9886d268e602430c9162b01330bc1a998089b9f052c2768c3506a6373c2b94bafa0ea052cc1b84ed03c24a842b9886d268e2ebc94c834f1b9e2cdc5a44dcf829613b43b380fd1b9d2ebe5d78c2d06e2522ac26c53d22ad612e09a81aab0930784c1ec36b05661cdc18f9628b06f078439b82b3307a1754c1b5501898a5402ba3c357043e1a0cba358478b9e19047ac58458a460c2ac21d0c32c0a44f2c20c67d05124f549c993b6a1770a9c16a4db98e8615940f08c35195e2c8c6dc80fd06ba53ec1b3853d2c0a42eac1fc373267960f60f082b30e6e0c7c1b582ef05da39f4c1e92bb061e0dec6fc583d83c260a61b59298a0eb) (q (ReplayFast.packedGroup 6 0x4cf61f2985d28d2543c089930ca51b096c8a386850e663ee46cf87190eea23344198b9507762cf4c17808f25194cae1dd97caa5070884aea514da83e4a9a19dc33b0aed451e39987371c663ee6b4e8b949c37191c3754e1789da0eec2854d9187763ee26b3c3bb2efe53526a7c70b063e0de49954d258c82493a65ec6b70e721ccc38485892b8a0f942ab944a977b23349d14b958e662e546928bbd197a096c342871925422e146a7836f06ee51446384d4f8e662e546928cbd25422e1469f8d5504b61ce43c8934b0cda19046a794670c1631c40a8837102ae451a692cd25177a32f412d87330e16359c6c88d8109da51cc462931706f615cc0a181510c2a32aa6c8d3e91979359e6928cbd0e664fa46e94d25972a096c5de8685197a1ccc3858d671a4a51cc46293171b22385c63886150286536469f4e1784b61ccc6929473118a4c5cc008d3e9b231c641b7837706fa31c4a288b849acf2ef465e825b0e661c2c6c8837b2cc235d46b384f328e6231498b85730286054430a8c829b232ef46c88bbd04b651cc46787a3197a1ccc70b9661199236aa70bc37b19792e565ca825b177a1ccc38c983f19061a14bf48c9e9c2b21f48214b9584b62ef4709825b177a1a1465e87330e322e54bf492a117552e563998b949c271a14708c719197d33260d094f0977b32f439987371c5a37bc12d867d0e661cdc6ce85c90ece567c6ad86a308464a845e68bbd06ee33241109806977b19f42e48bbc9c1b1d040da4bbd8d462ef26ecc60b24413236646896e972b4a845ca4dbba8e6096a6c8c25b1b1b5ef4a6d4d8789564d3a65ec733197a3536c1f8cca997b1ccc39b8e3306b632f2696d81b2b0d32f6399825b1c5e19f439b8e330e3232f45e78cbf86e2514265ec7330e32096c39b8e330cfa09747148775119a2314446928706f25f8c0ec92fd0df632ec10f8b3c9977051419c4cb1a6a64dec3ba4c7d8eca1724aea88cd28e52ef63b38423254e21a4448821b28ce332410f8b3a97230a8c1d14b7fa9ea051499f425b84b61ccc39c8ddd177a096c39c87331c3a5a7470a867f1b161c6465092d684b7096c39c8b7f307e31f25bfc14504b61ce46588b9104422dfc5de871906b61dd44629287066f0dc419b4b7f84b61ce45bf8bbc996f232c43788cd111a1cf438c870b0bee5d543a54cb184b61ce49508d8e96ff1a345804b0b8e321c24a2c43d586fe17ac16f86dc84bb0c7c1bc86dc84b7097412d946304ba0f54038858b04b61ad45de87390e322c2c6d2945d11962dfa585c3d500e209742c6858b04b61ad45de87390e3213b46588d2d1616574a658c719285a51743268bbb91964b5a28dc67f2b0d0f565de873907aa146c64c854924be21cc5dcc79f313d2e7623385868a3713b42a48bbd0e32146c5ce88cb118a212c98b850702be53625cec739177a097438c969d30152dfea5e8b1487ab15245de825d03422dfa12ec3d506de2ef439c871906e60de465c825d177d29ceb9a92d128811b76385976a87ab1ce41ea983f19710f5639c825b177a1c6419883d52fc64fec0f68221177d0f561ea8cb88c2f1b7433c45fd90d220eca6743d586e25f8c0f68bbe83b71aa439e85cb09da1d9433f861110a6329c96b92f1095200f40ed854d119a232c127888d10fe5754448884b10de17d436584272f1e0f54c294385805600bc286425b84b60dcc99e825b84b61ce465c8bbd0e320e1429fc22106e24fea12ed4510d1a2cb212dd59d0cda5a7c3c6946704b601c435793e9070a2ef439c87192fc6076412e8cb31bb608841b8835b1b6d097633f92d710a6231429f8d4d1bb24c5cbc4425b94e615245de825b28ee627a12dc3850e7229cc12d8b9d0d521cf41108549177a0b1438c837b2fc65a740ec8a6114ba09a4ac388cd11961fbc446886f0bfa17dc3a683f90c2e049c18b880f112a02dc061825c973b5a74706425b870a29cc1108549177a1ce438c867f0d4a329cac388cd06f65f8c3f781d9173a0dc412d4b9d85122c92539c549177a1c640d08a73194e2dfc29f4a738a922ef439c8a7316ff1ce438c8377244a51dcc054a73ad3a32ca30ac365068d0e1639c838500e218545dc8bbf0e724fa45bf837b2d3a1e4c5dd858b28722e7230ad2a106f20e140388bbd0e721c6470997e303b218544298e188c2b52b465c831f30ae0a6c6868b2d074651041ac819b028a233c047946a8a2f0764bf143858e720e145df83850a922ef439c82c50e32145c39e8a7314de52b465c989f1196233c43787a30c29326e2d181a5824e0c5c40781a51129145e39c8e12870b15245de87390e32326c5dc940f070a5a74b498e0d021619fc96b88cb119e215c3d185170b3e36ec255858f1a99329e39e867f0c22573264dc7392d3a1c645de870b06f60c7c18481d910a62974530873d0a920b1464d8873116e18562d1859f27a61d3409380c50c2a185cb1f4c9b8e321e7cc0548538cfe5e5442992d691570d944554c8da7ee11e25dec7390e661cdc70d8e1f06f6489470b92a126961e445de8e110c8219b43089467242e0dc465b4c7f8d461a945c44c6d9b0e364262ecd991b3a18646c64bdf8c22182c70d4b618c661baa11ac235088d2b4e29f8cc08ee715644b3453f99361dcc6468c7f0a7e329c29d84eb2819218e4b795af29a914fe29f8cbf19361dcc6468c7f02ae) (ReplayFast.packedGroup 6 0x1b043858709055a1d243a585390a9a1404a2c88ab1a86291c6d7880b1bce223c3538533196e044c18381bf260122ae38c825b172a0524342834f274623349c085d90e0e1c14b5a82ad119621bc3a484ff0836572a447c3cf0b520fa42fd85f500c6103401e86a7277a3f9c7be90d7016a4dfa438c71904b6052434a8685069e4e8c46693810bb20ec418b84d30b361c1c38296b50d824e24231825b0d0a052438c834f274623349c085d907621194aa088cb10de0b9c21b8b95055a1a142ec83b92df200b43a4874b0a9a1404a2c90d51fc600e405d935a855b19ac5ca814904b60d3c9d188cb10de294446293170d0a0b9c17282df0e161be439e85a92f3e0ab420d8d371a86523c2bb930102865f0a156c66b2f3e1c6438582ad1017523c98097c301d2055c19e95f68b53354c9538de6862f05245ca871904b60d3c9d188cb10de50e43a8807110964f4c37c850702461cf434288cd270217641dc87070e0a5ad440587050d2a1c1c3568679085e096c5ca834f274623349c081490e32232c437875128b21a142ec83b12df200b446787a30e661cdc162858110e216a42329579062e025440880b32ca21eac01c90588b531c1434a87070cf200b4360849d08964efc2d482e91faa477411c93a490e34f4423286e12499202e6a995a31bcd1b9e336869500ee4f44b6d42af8e0e1c14b5a97d7124201dc9e84247aa2a4d4a0a4cb9504b6186412382af0292345c6cd94831bd9091e38c825b172a0abc1238149101614fc20f9473118a4c5c373480b8c1a34546ca86852eb25102123c25b172a18346f3814904b60abc5ca860d0c12172438c93850a7e091cc1f8ca32f76202c4478d4290171824a14975f1b5d091e40581490a7e096c15786850c121c644388d2909961bac584808f06c60a1c14d8775048e2e62438c1490a7e107412d82af0d0a1d9430485c90e322c2404783630eea233441992bd088a4cfc5cc480b82921ce435686090c06179c9c2825b0e6e161c91485d7257646da373c1470ae9187eaf68f368293096c15786850eca2e5430686190c12172440581491c4a366c6f68e051a9a233446588c510ae4c5c953942d1ab26264a1483cf2a6e37120a4c25b055e1a145ca860d0c1205246f38d952b0e231498b92a72716354a0a4c6951016096c1578685172a187c306861d0c121ccc16287070e0a1ab49c286e7148a35e45208dd72872561cbdd9555063e233c0a487a31b5e50a46a18595013e326c8f4902b2ca201fa373c7390c121ab430185e7079e4e1412d82af0d0a2e5438c870b0e0a21c4a1c84ed2b0e232c462884b262e4a1c28392a701ea1b9caaa831f171222ac45d8c7490e33614aaa947317322334465883b10ae54dc6b59429307a34a2405c60910e2451c5ca825b0c322ce45ca825b0c3218244389555179608744054c7d88465f7a405cb9504b618643048d9b2aaa2f2c6f682af0d0a052463e880b1b8950b635b86b91ab22f2c21192bd16714fc69538d589e6f1c1c38284671b63592c04a4871855e096c5ca860d1bce3654bde8871254e354a438c25b172a183430c942d1c49202ea148d588dcf1a5426286e72fad0abe5ca87371b420abca1c807104b61864718860d1c561ab43048df31016357c95393d9262e14fc43886950dc612749f8480ba8524e2c6e5944f1a350abe39b8b9504b6186471886091b42202c3758287167e1ce415785e70e320a6c5e886191c62183471586ad0c12576c68d86871b62220c41a94b9265936c610e86191c62183471586ad0c12576c68d83bb0d0e53546d8884d10661f9c79b94b9269e111aa5cc41f1be53cde1a797449b630eec6d88f371abe50a4a5c8dca9e6f087434385c9083a5e94417932c9017096c39b8b950c3238c42698d1b0d0e132c6af849d0e720abc2f386090c1a38ac6d085c910165ec44178db12aaa2f4410e97a49b630eec79b480b8e6e2cfa157c60d0c3238c471586ad31350ab6bf48dae829305245ca825b307e1cfc29e9473119621bcae1982d198d05265ca825b30365c8c16286850eca13ac39f853d0e3251cc93e88cd11960abc15693811096215c28195992f1e14641da81232b5e202c3cc81491b61606e12d980bb18622da29fd5bd307e318c39b8d1b0e32097429f8b76b00f1864352828925e15dfeaaa8ad2aed7067c0468176aebf14f4a3d57558e1232f4265933ca8f70eeca20945328f550de3069436ac7b1a1cae6c08f315956bea2c8316aa2b4deca2054cf8c325d7aa3bc6b1092151ae12480bf0485516630f945183fa5be23e0d63d0f8150e62a48070a51b0c7c1cf5211a7024d4a158c689257900261588008a28f1ab4aed4b0b8b122c2a82ed211030e41723a6c74d0c3a3ee630f8c9a9abb06840bd4d4d8d0a561a5cad1470e663ee46cf825b0d0a561c5ca8fb90e664a3468c86951b3e35342cd8737118a4c5ca1c83b11be24a9c6ae84c5085662f2a1dc53b2a2950e63998fb90e32367c8a388cd2702096c34285d90c12231498b8b95251a34649c58d5d254e37c2946c7331f72367c8a394831be135367dc8733167a451c3998fb91a9a34641b1928c9a9b1ccc7dc8d4d0e663ee47048b9530ae2f3c12d8e13228d50b6c2b84d30d2a1ce438387050d625ad449082a12876179cb9397d68b7f16142df534f847e47ea99fc49d05361baa11ac6590469))))) (q (q (q (ReplayFast.packedGroup 6 0x1a140df8149172a0b1438c88cd11962314467938110de4c5c3d196f90bb2294401683b90012001454786e71c0a50e43a89459193500165ca80050df61be4004861f04b61a140a48719119a4e042ec83b92df200b4465886f14a2231498b884b037e1ce439981970ca21a7c35186a5084a078c0389439111e1d440d8834f05be51641da83d907aa36bc123857687b349646f343d587ca50a4303820d0c96130420c923d246612dc1ec43b58d46194c12d86850e3231fc6a983d50dba31d41b7881283c71a94351865103c615dc12386510aee050c35281510f6253145e293351981091e6df8ba302a20f5464a41e3876a36ba0cbcb95119a21fc0a4825b0d0a065c36686cb018e4e04b7c81fb000a1be400487190bb20ee401688cb10de231498b884b0fde1d942e482c5084a1e64b3e879d0f56203c3ee87db0466224c21195af172a05240df87390e661c6438587510a0211bc0f185a8846707ec11981af0399078e36681fb058a078c5d6809f05120734a95983f035e328c1b8826083c70934b82976703da078c73e90a4832f2e5400286f900120524465886f14a2212c466887f270206fc12d82c50e3210940cb8a811456277c0d88cbd2871065e34286cd0d96031cb7c81fb0bb20ee401682470f5a210425c8549032e1d42212c54d2f561d421dacde7197a350a0d8c7390e6600fc5408a2b13be0f94a1486b7286a512a0cbc6850d9a1b2c06396f903f6202c2ec40058012187c12d868502921c6446693810bb20ed41dc96f9005a2e54465886f14a221fc46282470eca172416287490e964f4ca1c854d09fe516493e81b1032e1f3497886cb018e001421284b90fbe210451587ac800b1a143659459000a202eb3e880f2b5d1f7e25c87df1082531454087ac884b1d242a693170eca10943ccd2a71489109636580c7005a614c3d587990fb610940e6823311251f7e25c89df26b1065e5ca88cb10de1c640a487492872002452888c5262e06fc6e28e251616065a3e6c1bf119a4e0412d868502921c642ec8009172a232c437874909fe50e429c861f2df2070452888c5262e1b9c35281bf0f9a36fc12e8ba28f9b1a9434f87b10e1232f4215858909862a0c53f8bc50922125c29896ff07c2029cc0b47b18d46194463f8d430b520f542bb815118e91b9e6e28e25197a065e9f88dec8013096c34281490e3223349c085d9076a5be40168b95119621bc46293170eca06fc162873d0e9213fc93e81b1032e19443508a8f1bda15dc0a78151029a00220cbc71904b62e54465886f029223349c086850e7a17643a4854d0a720c1c03883b914a2231498b887f111a06fc38485f5079e065c3658dc50a5e37b42c493f0832f2e5439e8149119a22342fa83cf0bee232c43787190e9214e412d938110b65164b7c88c50f9a0b1438496410176031c06292f11b8a14cc65b810b06de065a30fc25b0d0a052438c88cd270217641dc96f9119621bc43f888d048e06fc5ca82c51a2e14fc68a873d0d424bf442d87490d9a1b2c0f9854d018e5902183c73d268106fe1838765037e05245ca825b058a1c643849473119a232c4629381111a21bc98b93532df2294429f8d0119f2345427692a70e7a216ca748cd926821d24a2c81b100e214e42c4852f079e17d42fd86510d52077c2bb87df02a205343d84307837e052412d87371a364d4c43d931712de37ca157d5ad26a506fe0a4825b0e6e1c641578df30d0a0c1c39b82af1be606fc33b866d0d2a05245ca825b0e320ec4373888f09a6187c37446e787720ec46f982c5069e4e8c46688cb119e4e0443787a30dce01c4a1c875128b229145208c9a8dcf19dc34a84d30dcd0abe0df86770d2a052412d87370e320abc5c484d3101621c41d886e788c61b9c233480b8e6e202c6af4b898b2a160492542af837e19dc3368b89098a1a5439c87070e0a0abc37485e72fc12e2634a87390e6e5fc4c2b858085cf13b41738b9490171cdc12d880b0d2a134c33687370dd24ed433b821b171221a49534b8989a61a540a4825b0b921cdc38c93812baa17645e883b1053a3cda523c6852fd106fe12d870b0e0e1c14b5a81bf148e2e246a19473118a4c5ca6c814302a20d2c63a4b8984b6291c0df870b17120d2ca3988c5262e4a9c651835b028a44f25c4d83f02ad291e39b87070e0a5ad46af831710d237cc211871904b62e540a481bf148e4ed42e4985717a20ac459f4a4780e250e44478df3115713b4a06488fa87201c43429587119a232c9c0884b10de5be49e9875103821be418997b50a0d21c63428307b14e1762173c07105cb50e4a0641bf8e6e06fc38387052d6a357c18b886710de0b9c0a4825b0e320b94183880b8d122cfa18bd2a71be50b960df8149172a1cdc38c8a510e920b946e543079be64a9c43493810bb2140418342e58e6e2a6454e82e705ca0b7c34a8b950e161c1c382873d1c561ab44058678860f37cc0a39081055b0d940ab41bf85ce0d3c38387052d6a1a540a48b9504b61c6434293a3119a232c46288cf270221bc98b87c90bb20ec418b84d3055a06fc33c84670d5a1acc04395410b521cf43a485012ba2350c5d6809f1fd10ab6521914d13b906fe4388451085a0c5c38c825b172a0524342834f274623349c085d909a6166c1dc96f9005a232c4378a51118a4c5c44682e705ca0b7c38387052d6a) (ReplayFast.packedGroup 6 0x1a142e48d6d18f601245c742b1856261e2173c37b00090ac6c61889e84bb0014b4e800527d24a8412d81a30d0a2e5439c87330e3209745c98b790c322e34158858b2bba2e2a12ec00527d2096c0d18685307e1c6412e8cbf18c90b7e1ac92a5112d09763558005307e2e5412d825d06de0dc43c9934b1902162c569861918ee31e439e81b484bb60fc12e8c7903462e54c1f825d1902096c30c80050d0a1ce439987190562162caee8c768563518c692425d800a5a7c04f800504b6068c3428765172a172439c87330b160aa46b9861904b90aa60a884232506206443496f1114509769f492a12b7a0decb4986411c29068ec1f80050e721ccc39b8c85034609745cb83712b7a4fa41bd969d2d2619043c98d2718ba162c04f8e1483c71634a0741a383c6001439b81a325aa349a0d1c1e30e6e60fc642800504b6068ca078b968347360c5008a05034635da0f1c7371aee1cdc6c1983f190a28045028005172a096c39c87330e16054412e8b9706e2068c693858f0aca35a42a0837b2d3a5a4c8a08c5d01d2538c9068d4500ce192a0d1c37102a2108c11981a3103221a40f141a38346027c355842306e208843b485c90fde20ec94181bf2952098423c867d03ea129c9d2425da5420012119c15108464a7c3e7886524d6078e2bb87012665071639f83d30d4e50da0d6d473119e1e8c465886f0d0a1cfcae785410e9905365c5858f16f10526aaf858f15d9012635584230ef500160028049173260fc643825b0e6e384c6d04049800a096c39b8da10d0a052438c8b95009233ac0a681ad274623349c085d9119621bc446985706f209746c297e31b2a053c0ec873d196e17ec35383bc829b001439b8da1029a06b61b18b08829b001412d87371b421a140a493a3119a21fc4468d9b035a2e640a68b08835b00145ca837904ba5f8cbe98d94829b5bccc1140498e6e00146d0871900920ac445b4049838a233400280491ad62e5438c81490e7e1d242a1874b05ce1cdc6d0825b270251cc46787c90e6e00146d0825b172a51645058a07058a56bcc1f880f190e22540a2835b2ed501260a6859b04b61cdc0028da10d0a05245ca82c50e32143c0248d950e7a216c3a4812b28e623349c085d9076e153c43088112b5d01260a6800500920aa4694841d04661ab412d8737000a368434287650b9260fc12e8c871732027c1b886ab04421e943d981d9107a11dc30340498a1e05342cd82330d8200140a48b9504b61c6438482df1a5216241548d950e7a216c3a48539080204ac297854f079e218442f87e1105612f402481c5119a4e0444698670bf6078c0d642df800a143c0a6859b04b61cdc6d086851416281c0a48b950b921c6424f84a505be1d243a5812b0aa2516443d8825307e232c643925b034a0d3c6a78b9885bf10740028b950e7a365439b8da10eca096cc1f825d1612321c5cc8359037e2ef20e2c737000a368438c9402829b096c39b80051b4205245ca87191b0a0b7c258814d1af1053e39f9350829b1a14a0188cd270217641d983b730ce232c4378a0b140e4fac26a87490e9605340a7812b28b21ea458481c50f350b7e12d87190e6e00146d09403119a20cc34282df2f3635e216fc737029208cc21b82df0b0e477492686e1247d0b7e5ca814904b61c6439b80051b42500c466938105be619a119c25b0e6e00146d0868502922e5438c8d9b04663614a0184af119a4e04419887f30ce1b4cbc982df84722c22119c737000a36846cd825b0d0a0524a3988cd106621fc11984b30da602fcbc9423384b61cdc0028da10d0a052438c8b951b3651cc46693810bb20edc50588cb10de21fc16f8d2904661a846ca82a91ad61cfc3a59459140e0b9c3d5881104b62e5439b80051b4251cc4669381119621bc0a487190e7e1d2ca2c82e72ce908ce002825b172a1cdc6d0868510fe0b7c69481490e324e042ec83b730ce22343b28a0b140e172416286cd0d96031c0fd8439112208cc3ea87d7104e1ea41738d6b2cfe0aa4bc08d9485cf1cfc2a2874885bf1a8ca6742b18f3e500a154c005141a28242c49754848f027c2fe92a683c71aa42fa41bf8b920ac20d8c1a10b4106963b482a882e708740a28357066d00160a48b9504b6172439b82c50e3206fc0028e3115362a5c33e93b51be605cc2a5854d034a1a8c211831710d24e0443f88910bb61b34365823303f6078a0d2c737000a2e540b9853d1b9615342a58539034a166c12d81bf1c6219f454b8a9b02921c643848d5f0b1257142978e2b079e1cf435085f511124b944468879114222f4bb785db0d9a1b2c42d81fd018e5c920b9c1a50b36001439b8df309da4ed454b8a9b037e38c40a48b9504b60b1438c81472812346c0d88d5f048e05cc45e8a512b86372c39e94c51c5505ce33e85c9270217642ed83b902e5091e27686510d4215dc7158867298a21bc5288dca82e721fc0a384ed0d9a1b2c0fd80c70972210441f87d90f5a1edc119819d01f62244283842910a202443e58172836337cc27693b50cfa2a5c54d85c9058a1a8c21192a7036221a44338751270221fc448884b0bb2176c36686cb046610941dc81fd03c712b4a9941b1916e219418b41a5800a1cdc1738df2832f19f4c3c84ab1142229c412886f0f4617642ed87510b4e0ee40fe81a48013068452888bf29e1001612d947304b6)) (q (ReplayFast.packedGroup 6 0x5354a2a850d03fe10140e384ef09e204a48d146d38776433a329c2bd0e2d194632c82488c3f092c03f4427884e15da30ec0472cf5185615a86148bfb027c81f454ba3e63f040b890c68a270d5c047985b0bf513066f48e2f0a2608f4661814b0c3a130443693470bfa0dc42a545139c5a187c43588cf0a26306a30fce2f0c3e330c1bb814709831304717461f9c5e052cc528d550c3a59849e28dc08c3b0dec71745fd82962cd42fdc35728fd16a607495088b4f04c4a71454da3ee42f428091fe8a974a845e345458856130c24a445f829238bc1bd845e8a872cbca21453f842a0a8a23dc3672975117e22f8869107614646e0974f1aaa4a843c8934b178e1a7c7108de907a6027c211847a8a33162c3c9451386c62cd227fc42327b64fdc23d44d5815250c4a5844bd82fe410222fc45f198612f40a88de8897b12f4717445f9c5e117c0a184bd897a1e4a22fc45f097a051c6f444c18ae615d427984231b8259846aa44bd8b165d3c6e08de91aaa12de2799736896710acbd644b1854e03f4253d607067105260a48dd2894b0a9c3938812893f13b4a2f444986a6052ca404197844252a49c792548293065c655814910d660046c0433784420cda220c4490c9a110223bc5cf0b9a191a1ded34b03dd052670483bd1036065c6558b1f043e0d5c1998197029232aa1dec19719560a941538c311c120ef470383d986f660221dec19719560d6c1de84770dea233c1ec87751c0d0f660cb8cab07b20dbc1538c31054a602223bce010d062c7a1ecce09032e32ac40d92a107b25e8a21cc67f0ee90f660cb8cab0296374a1eac3590d1a087c40d88cf02961dd437a8338877b5a7470443b7842607421dac2c1045a0d321d9c72706ba53d407e88cb10060b5a1c2d46d24dd065e0cb8dd284b7440c0c19034832f382458f823d1c0e096c1b28c3124de231498b8377032d096e11e8e07163e0d8c1bb825b0b0247ca18bd6f503a9096e1b78a4d1496096c6188005056a519c1b2831f27865a4c096948884b7382412d8e0706de2c7c93788c5262e065c6e9425d841a0c3a12dc23d1c11076e39680fd05a9071608396052a2d068e3459442832f051c2ba8573084613cc6a496611b6905261b892a117650126002803500660bc2004c005056a0bcca68400584b601240048d8d00122e5402481490a7a1cfc38c80050e9222d442181972649001612d8b950c1a182400480490292143c002944f03b6068c357938b2bb616443c741a3972a096c30c80050e721cdcade8e22801300245ca80490292001435a81a328ba232a0d1cdbb172a01240a4853d0e7e001412d87370346210c45a95c304b9068e0a48737172a012400281a31a824fa4038873f0ad2065e085831680132e54024814904b61cdc38c82c5038a01c400481971bc900260a481c5172a0124038825b0c1a002218bc00505cf0decb4941c58346001439b81c505ce4fa46a042e7972a052439f8719009214f412d860d0e9222dc3cf8bc0838b4fa469d41a3972a01240a4853d09d61cfc002825b0e320b14173819700e20714a3d831710ae21bc28987492b860f3c30497cf034662246f0431784b60b9c38c868517750b9e38c825b172a01240a4853d038a001439b95bd1bc9076e39b853f1a2506b66ab97951aa1065e275873f0a7a1a146a688cd1196233c9c0884b10ae21bc3d18197070a14645288fb92e45068e00295bd19f90526002837b0291053e3b482a8829300145ca8049029201c4912974f04b61ce439992a10f264d2c2c58641029e34ac5cd8da7013e1834831921728460dc46008c88829f096c0a78005172a01240a480710f26162c9a592a1244a5d3c38c8a4716f634c40ed8d2e829f00145ca8049029201c43c9858b25424894ba7825b0b921cdc5d08dad1b8634d43b3867d055260fc649414982920b9c0a78b950092152412d81a30e6e36b20a7c1ad000a59845ca804904b61cdc1628719147e28f46a0814f04bb5a746f541ad972a01242a4825b03473534a7e88ce832f0ee430e85d8829f152430c819682932e540248549115501260a7804904ba068cc1f8005172a096c1628719029235fc64089f513f251cc4629317250e06b499d88bb1aca108c5c983b31a45053e02480052d3a35ca0a4d69d000901260a483170092068c5ca825b0c321a14c1f80050e32573ca398c77119a0ecc43f987918c905260d18b95062e096c30c8685029e51cc466887f30f223149439317119621bc00280490e66054499d85730cb21be4158940f2b860d640a4414f876a053c18b81a3172a096c30c868528e6233443f98791a39053e18b81a3172a096c30c8719076e602c0a743b7800a01241d98afa876b0c5c02481a3172a096c30c8685000a1c641ac93a3119a232c43f886f30f2053c68e8d610767163ca0743178346096c12e983f18f651cc4629317250e2bfc10f83591ada0ac60a894df029b1c042b9404983462e5412e825b0e3201245c7980715fd012638c825b172a60fc0d1825d009218643428005029a3194ae7827318ed05360d1825b28e61c6412d8b95307e068c12e80490c32001416288cd119623144379287029e0ac45bc8b8d154a053435d821f06b21e5c1b7925485631a9430c93812df24bc40fd958d005e1a143b285c90442601c4488afd11f2109c21495b91145012630c86850562) (q (ReplayFast.packedGroup 6 0xd7c1ac8be6990b0fbc1658f391dde3c843388e57047e2cfc562927326e931fe18f82ca98fb3ce4a948c4e98d717342e782190826191a62ec6851961306e71e8ecd04723b2a5e2ce8f1cbe060c7514a27841a07ba461d2671ce90fde104930485bf4c8c5e242cba646074c38982df07ee0b2c1c58a268597074c16f83f70596230c33887130b9a1c1c1769273189e2f1e6358ccc87ef1c4c5db839106110b2e16f88c32646074c33387130cbe1c1c5e3838b06f20dcc37486e505da03645e09291025e0b2c1fb8ac5189a2f9c346871b18b92f1e16f932303a62f163898a2786160c2409786670b9a197c2e786e90dca105c06c820d07ee191a16fc1d305be292c51382c52bc60db2525c71307122edc1844a2785be230c0e987130e0e292c17896270712289c5e34a4b85be4c8c1f781d30cce19c4389897306da0dcc97c830b061203a497d807b176e0a045a89305041a292a5dbc5cf0ba62eda421c29b10852ede14f829b03dd0e6e1bc829b07450b7e46187130e0e0bb416f80c9073631f4562439b8e26074c16f829b053e4c14184836f0ce249cc4618bc50e0e230c38982ed189e2f9c1ac8f2285bf19c4939870711861c4c17685cd07360dbc1bc8bb7178a313c61e8be7028a0b7a5e2c5cd183633346188bc498371734937835f118a3b9c94381cb2b0632e25dbcb2d167e2b145578adb0d0a226a513ce7d1781230e0e986670b9a197c2e98b89076e1b921f7c7070c12426c1f748bd9d9a3b2c76782391589225e77185d71df10fbe30481d30cce197c37285cd07de387453888bd0c12225c0e943ef917a18240e985cf176e230c1f78e29112f306cafd43ef917a230c1f7860d03a61c4c2e685cf0ba61c1c14f829b03a24c145ca830906e60e2466582ed06b2289c44b4c1b819204cc99186670cbe4d5420a86e2978f199c32f86e4976f29fc3068a92972b2cf43068b32965f49bcac48ada917b22f4461c6090cbe074c33386e4917b0c4c1f781d30b9a173c14388c3063e0e4c44b88bd165e2cb41af8f22965f2e543068ad3165e2cca5cacb3d19962cbe1af8b2e961736543068d9e9187182460d43ef8e0e18242e68e1f0b9e38ac306909b1c65032638985cf0ba60c2c064953e83a71c1c1f781d30c12426c5ca4733ae36387a0e9cf590e660b145e388c307de1c4c2e685cf0c822f040e98b0b061222641bc8bb718fb4a441654c6b98622cfc5e2c3511dcd2ede5d08e710b9e17343208707069e0e2c1c4875f083219140f887070ebe0b140e985cf0ba24a447678bb70ab259b408a882900362f14666888f028a39ca5e2c65f0e0e1e0c04a85ab17892ede2e681a11bf22edc45f8b2296172f1c585473398d61ccc5e38bc10e2617342e98707076e31f2399cbc71782173c2e6864111860fbc33887130cbe1c1c62795bf158a2f9c3998b0b0f0a087c184834f1cfa0de41c58b5102e60a2440c8e791d9a1f9c0b5970698fb39f41784c6b8e0e426cc234c4385122f42618ce1f03962cfa5e2cf311d0e3c447768f031dfa395409182cd017e5902461cc43178e30c45e08609178a0fbc33f87130b9a173c383875f1616106418488990c8a0de410987230e261c1c78a8ef11cfa230c74582cd17ce317665f8b50988717346188bc5178e0fbc33f87131616363c18488990e4a0de465c8cbf177d30c65e28c1b8e0e426a5e2cbc507dd2f1e1f78327178b2e54c234bc18e260c2ca9f837917652ef67788f07047239625ddcef11e2a0b347454bb3841a4c125d0c5cd0b9e2e5e03180610c892e562e78b950c32182c7144b958b9a173cb8a8e1c97171b247834b898b9a174ca9a4b2f854e1cac10f81cb276e4e7c1684a518ebe10649ee43ef8b9e3894333866f0e2617342e8870714a219041938b2f06f20dcc5e58cc716161d7c18684190c8a01845c48b8b02263714b3683ef1ab21254b23849a9717199c33795772c86126c6ac809f1cd52e2605494310036590c6f681511d812cbe2e785cd14a21904193871316160c22528ca51165d2cd60749622965f173470c85cf1c4a1c1c3ae84c10c1a3d6258fc20907452c2e2e685cf0e0e19041068a9b8ebe2a0e20c864494a3173470c85cf1c4a0c9c18f864109823ce4624860d1dde29360e58b38949739b479582551e090fbe2e785d108de027c1e983ef1ccd291e1bc83a2947f5944515c41509c92816420814893f30e0428c49dfae22366a45fc21d308122f619183270cbe19c4333927307261b9437488bb882e11da45acc4d01fa367a44bcc4d187a183462148938ab25392447cc4f01fa3682430c6650cda1b9242dcd9b1b3e18646c748438d664eea420c0711b0920fe2e586a718f920ae20a9356902346e48ef82391fad202e8b3916d04723e723efd199248e167491f47db81fa072c85147d9a3aa46cc11c8fce8fab016402b8033006a01744b98a7524f628223e6c031006a46dc6dc91dc8f6731ac3ba47b181421c5a3d6c63d0c7e01aa3d2d05f221e060c8cc47998e36329a3cbd241246e11cc830477b895649023a6c6b1008e010421593288e973f3c8a9816521b11ce635a979e8e6f014402a856a8e670c9ca178f468df318a430146e786c210e2278c0352cb113be02180470a6d071e9b08762811b1a143988e18811703f40d188cf0f9205e4045808d02ea232c42588cd27021c9434583bb1962) (ReplayFast.packedGroup 6 0x1c1c6c041f98b9a174c7799535270d04de09b83c703f215546aa83cb026e0f1c0ff855503e20bfc17d8d5509723ba40c28e92897317342e981d0879712e47798e9502fa3a9c0c181851cc60f2c77b44b983e217342e982ff03a24e1a1e3c13703e215542e685d303a20f1a1e5c0cd17650f1e6aa938705f60bfc79581851d3904de2aa8d55078e0f2c09b954d1d7205f473e8e9887970f1c79a8f4f0b9a174474183cb08ba388c72743c789723cd42e685d10c460f2c79a8f4f078e35542ce845d02d63932311cd55097216742aa8f351e9e0f1c2e685d12c26587409b8e2d02c2393225ccf350b9a17446e98f351e9e0f1c6aa86c71e9e3cd41e38c7f0aaa188c6da84b90ec23554094831314422f7c4228e59009620b40b08d4f1cfe5cec7584d4f878e353c09b954d1d8d353e2378e811ce612fc23986c91cb6505c73c4bdf9b763cd2510cf4f1e6a17342e88e232c3a396225cc7611aaa04a41898f35078e17342e893630796019c22e961f108a012c41684b91c9a05840b58e2c908b00ac01680291c2a38da3b0ce0105fe3a5a363c0b31bca587c039966a8c47188c3638e568c473cd46dd8f4e8aab3cd47a785cd0ba2211431185552c3a395a2aacf351e9e211431187070ec235546f483c718fe17342e883cb0bce10dc22e8e4b1c9e3934721803f0e8e167406281490af6288473e8e37005658542aa4a219c9600fc72787110a6638e42888a212d0121162e685d303e2211410281ff03a23b92422cf13040207f47828b891ddd188e31186c79aaa3cd40b581611d12353c76246239aaa3cd4311816b02c239ec6a78eaa8c4738846aa87070ec237a479a8f4f078e31fc71186231d064d8c033954d02c23ae2311cd55017a00a479a85cd0e8e05840b785e702920f1c2e685d126c60f2c03384370af638b42aa803f1d2e39f473f45558b9a173c0258555105a211425f84b90d8e2f7c3118de31c4e5bdcbf44bdf97be182c392914d1bb938b6740954d1d69388e0b58d549c43355479a8f4f078e38840b596129b6b36d479a4e219aaa3cd47a783c726c6019caa681611e15385671f96171c85384e75d815f1d09382675d81631e39381e395983a9c0300fc01e8efa9bd304a40938f0e9bcb03147344c4580e2303261fcf492c6a3cea61bc5cf186e31146898619187d374e21b83ca988b173c6228c369a7734ec0a44dc5983628626e0c5cd0b9e1b849ee4dbf89d6142a6ddc5cd0ba258726dcd5fb09822e2e7ac8b8b1e8536363338d8c9b6b17342f34d8d87161e426c0c75f0597199c2e6865f0b9e190416586e89aab35547aa48718e4621c26b2c12f29c5358609e81aa9aab3cd4770936300c6019cb228f4e9aa303440d54d4f81c64d8c03381029a9b1c4402180470a65352602094be863307dc18c4d41978e1e1269dc5cd0b9e5802698c65f1a6134de22b96d09a6b006cab84d318e0e1e0a697c0cb0355153e2a794390aa53496104826b26092ede091963a976709bca1842df8cce197c5db82df17661b9216fc2df0cbe4e0c990820d11750b7e14d86670ce21c4c32f8707064e4c841bc830b05020e8c9d580cf05be58340d54d138c1a182c2604cbd997a05f40bf8e5c99871b34977843894a317342e7870714a21d72660c04912e532f674881891cc1326e64d8ccd3116313a63fcc7f080a100c79f4c7f9e823d221e3c5cd0ba20f1a60dcc1b1eb1317634287232d3651ca618ce491c9e140471b4c1b9e0217cc79e4bc785ba4aca5e0cf591e6a175c7784a4d8e52317245ece19149a31220f9c35706c633320e9c70703a607cc9988c7f117a086419388bb186122f60e981f30e0e4cc463f865f0f06199c5e08a4b0dd222f445d8967275612645e38cbd27de0e8a5e3c1d30cbe07cc38387830cce4cc45258c7f0dd222f445d896709322f049d584172646174c2e6989d03aa2b144b98c3526be1eb406a81a1183522f60e981f3313a1c1c9988c7f17824a44525834f0ba617340ea86712b7e1c4c106830907160de465e8ac516a22f9c0b9814510361f245e38c35034222f40bb4bc783e6074c3839331313a1c4c63f820d061232f456280610cce197c52586e90f0619c4adf941930c216b404d8bc71ca932f60e981f30e0e4cc41c5989d18fe2f0494885d30b9a075433895bf1d9e330c65e8cc11971330e0e981f3313a1c1c9988c7f17824a442e985cd03aa19c4adf8adb198305140ab8ea4997b0de41b781d303e61c1c9988c7f0c120d3c2e985cd313a075433895bf0d1232ac0e593d516d239dc442821d02d632c63f5824898ff199c32f86e518fe292a655d3d53006560a642c0d318fb595404a491b922e246c3d648c3918631ae0b581611ce52f1e2e685cf011e34346758c631a2a336468086890ed2087c0a5883e87df086445d42cb842e11da0f9c2cb07de08640e986c10cce19c42e6865f0b9e0c9c18f8647117631ac79c8063081a10647758c3124e62f1c64d8ee71e323c6c78b803f26421ba45d983991dea3b440f9953b08de11cc0578e649863199c32f83930dd12f1e165831f189e3ce433885cd24e62f1a1f7c2cb07de074c6188c85063e31fc63e8f20990b0b2c1f781d30ce20c7c63f8f2124e6326a618c2cb03a630c463fc6670cbe0e4c3724c3185960fbc33887130b9a3c8463f8f391dde3214b01834b193630c46274c9ba6ee)))) (q (q (ReplayFast.packedGroup 6 0x1a4cc3a97fb0b5a2854484824707a62962129cbb30ee2016402b800d0022016c02e825314ea299c21d8e8930ea26c44f78a1509fa15ac29e87cd011e244a3e6cbb313de016c02c805700ba29d40198031006e30c47bb80fd12ba117e002959688772ecc129805b00b2015c02e8a75087626c43258a5f14ce2624497803108be0a8c4818e970512023c52c86111f59117e5d9898900ae016c15187cd120510ee1298bb314be016c02b8989125e00cc2bd988713de2574151890301fa0a2485442539766262402b803300b6017412989370876192c22f89230af6621c493891d0546236c07e8d2d2151117e4c4843b126a24b449386190cfa00cc01b9729315a0eec0b290d08877262449f892d0e3a3a2449195a5124d094e1298a93147610ec74489bb13fa1ca4ad2443b84a6166c22f89fd00b601745d9864b1312015c01a80370546243c1448257137615ec8ed91d10bae469212bc031006e3302129c25304ae23ac21d8a0891d74bdcc4389f7069e253430c88bf11ed10ee12989a504a623dc343823d04ae094c2e4821d13ee279c4bf86a506ae196a12bc2532d3a2822129c25304ae6274744897317be270212bcbb3006600c401b805b00ba192c546861904ae3a4c8688fc92f5e05c41b591f884af00ccac9857b2f5e438a129cbb31312015c019803100b6017412b9887313a192c15182531d220eec30c88eb05120dac8558fad02e24722129c05704ae262402d989d054601745d9864b310e016401b82530ad610ec71089791421094e4c480570016003c01b805b04e6162c056946303de29dc8e091d304a6412a21dc05d00b215ac02b898900b60a8c21d853d143a26a447d867d0c32573221dc05b00ba2ecc3258037244e488c74b8a7684af1c745d989470776095cad28ea484af0eec34384371312015c01980310016003c01b805b00ba192c71c82730b1602b4270946303de29dc9a990d11e663f248259221238221ec7258e630876095cb514a778c32183453b4e3980b6017432583bb00b200cc01b856b1c7218647258e9d143938e61dd909292f314f491349479766016402d805d12f2192c72e856b1d4e38e44a389510af6491272ec05b00ba2ecc325898900ae00cc00582730b1602b43c78eab136e39744d08619013e3f9a755c66b0cba00c401b857b08d53a9e02d805d176625e432580331d4e28744d4861901fa15ec8714ea780ba01642b5805b176625e4325853d1d4e1a6c01b80310af611ac335959c9d4f00cc4db8e5d0c3243724bcce8930ea251c4d689a9047a1d9c39f865512f13a964f38059006600dc02e987512aa15ac50880fd1d3b14f4866465b8ece196a74cc6e50d5e245a74bcbb300220174ad886b528c6162c2d683e728963a5634986e89d2727041dd8a089d2327dc1dd89b69d1f108c96f92a69d170d5c0e5987d2b053a262bd93889cbb39744d24e8392ca0a244704e7b82ca44ba73bc6931ce71cbc3c24e6f806a00dcbc54e6da4de5654c244e6b81fa566237cc6ad0df139a6392914c9ccf1a4401a803730fd399619387629cc703f44b14e5d81fa251a72bc3bb1c8d39363988e4c975f1cb43448bae9c9f0014195875c9227244c5d989029c9b00d401b86990bdd392e07e89649c931a4cc5a4e47a4de4dec9314e438d1e4cb2720c36b05e538fe04780fd1ef138e64ae861912c91eee01d87ba9c6b00c401b8fd9245a10f49214e2f839662a2716d33505764c4ca834e2387ca191a710ca370c3228ba70ac5c926d537a68448f9b02ca446a6f2c67f0ef10ac699d86590561376634594269ba7062487e4dc1a22e541487b4989a542262219ac3350ae536ee50497af176629c44b9872d00b61f545218d5506ce267a6aac35d029657fa696c033006200d47bc8239213d262648b8d2d141226244b980fd00b2015c0198031001e00d401b805b00ba1f6c7bf8a75011e5ecc34c89c09a5b22cc4c44cc18776023c7d44989a5422624162831f198126269508a0915263554696899f12e60a9c1b68973069e1c7c5d98a712f5e245c344898930765e8453f4d2da5423554179899f1a5a282401997af218536d67b8908502c241ca6c0c127216133064b982b3198134b61a782f312e60d4448b499b8cfe34b24c6c98d1766266a6aad307141217ac1a79335028608a4adf8a99122e5074462931729b2290a6a7c52b26413526394940a9a4b55540f68759061d329e2518dd898ff50e46534bdfa536245a5d9c7352f910126159831f00910bce00282b305e52cd6066980c8c03083420686010c89288636484030521211605d967c8ec3548400296528d8f0dec28c4623a43e11cc90c45f38062174c2e88d488aab1c4429984092bf912e609a9644850702f405b85552c3e38d41418e39097205f471d44b9ad963952141c0bd0aaa12e4b0f86231cae02dc71a8d251c820a0c72585f30ec2010459a86c68ec304dc2e685cf006a29642eb8e3e8d8f02f42aa84b9016e38d4b0f8e3b0302391c137965b1ca9155625c80c5016615546f280732d8a3ad436381811e4d155605b85551cdd0a0e24082828aab1554b5f96cb1e99155603984b90aaa4cda141c5cf0ba20a0a2aac073090a1552363c26f0151155625c80b30aaa3b02311c4171b8115560c080a904de3ca225cc0c31e0d0f2e1fa8894826f3cd4b738f350b9a1744b378136878f) (ReplayFast.packedGroup 6 0x3602b805d009a095c21b84e1131200c401a805b001a24d425182a30fb2236a006c05904a6013400683e7150e1c9c26184a11492175c1b7809f0022162c50e93ed146d004602b805d009a095c21b84e100b2002c4c480ad0062004401b956907d2188c21e8f648baf0f9c02684c3001a2a1c34582531136264404f80590016015c4c48257015a0ddc0188037206e10f47af44c3809a015c02e8257086e13840058989015a5a2a1f3c05700ba013412b843709c2002c4c480ad006a128c1f3809f202d0f9e01990d904a60b348f38253059e47f401883951f9e05ac8c942f38cee119a02cc253009a2a3412b89dd09862334504887f001a2a6433f805900ae00cc01a805b00ba0f9c2f88a9305e627047268a7514865ebc27694550bae428a179c98905e624fa2f8c989127e182430c8a711cde2704179c2f326390f9e0068a990e4e262449f86a507ce4bc2261c04d151a003454c8253094b1c9c3734257809a567c546825307ce095c5298917001a2a6433f8989127e1a9493796ed119a29c443f86d10d9a12bc3048e6f13810f9e4c4893f05e70a2448b4257801a567c54c8989127e094c02c8057006200dc02d805d04ae2704261842b08ce245c34c835f043a49bcb758a7484af0134acf8a8d04a6003454c8989127e39b448b425384a625ccacf800b1312015c0548959009a259448e805d09ca5a444a4425392e61b1c4a88989123a25cc02b800b002201749f480ad129256f41f393c912c506d6ac181cb250e234a026c00d00b2015c01b805b00ba06d4129888b009a1a54b4e8a99122e29d44e08e571411094eb4e8a0904ae094c179969d122e08740068a9906e60aec0da834f1312016402b8033001600d402d805d2f5e53d446688cb118a4e043f3886f262e02a42528a7f1cce29d40e593b7212e09547ee44a5ad3a2a4c4c4800f006a00dc02d85f10e7a3d140f78a7106121a442f683930c1212947c489dd254e290a179c1b5001a0bccb4e8a99152629c44cf87651cce282453f873d0caa290a252ca9327a6294a179d69d04ae06d4129899f0442003454c8685069e0dc4252425793125a7449f425384a606d4006804d0d2a00dc4458031006a5a7448b8a711382072cb77425384a65a745494253836a5a741298035006e016c48b825724e619942f787d484af245c0068a9906be1c844cf82a7131224fc10e800d15321a341b8881284a75a74129899f122e003454c868d1312384449f4253806a06d4b4e8917001a2a644c4893f00b2015c01b805b00ba49cc1b9866504a629d473385ed141229fc30486a9196e53d2129c035122e003454c835f1f2d06d6b4e8972801b00340198035036a220402b800d036a39dc4c4805b0546095c48e88e11d06224a0dac257036a0164019805d04a639044ac896b0ade181c4a64253801a0bcc1298257036a0164018805d12b225ac2b7894d0a9205c47e84253801a0bcc006803723f600d48d6825704a62ecc02d805d12ba175cb4e864b240d095e00682531766262402b800b001e00d401b805b00ba095c45991ad23f65a741bd864b269647d43c8920703de1aec2eb91bd015a24bc12c9034916722cc0188035059e05c47d348b384ae00341298bb3006600c401a803700b6017486990a31efe430c11f969d0c9643a42eb890284af095c1294893801a00c401a843ba3963ebc11f91a6801b0dac129800d04af0dec129872f1766016c02e92252696191484d400d836a016402e856f04a608f43b88033006a00344c6898712fe265c4a1909d11cd003612b895504a608f4006800b028a054c21d47cd8c3222fa303c54921bd10ee0198031006a10ea12bc253047a00cc018800d001600d40a5815b04ae10ee89590811f2a0b340b59135072a448a12bc1b500b201742b7896b12b225342a4915884a7094c12b8a93036a2ecc538805700b60174c4e95930c96139c54689c10c3238d212bc8b304a736ec48b4247b0f64b4c95341b58ed62624005801104a61cbcb5482470b92095c34998b5036a10ec0e9893f13823a4c52186870ece1f3453e89dd086a1aac303849d2f96086c10e95e91d31181e48486068f9b091c12996a9087627043438257148606d402c80570c1262b4047891a8c0f262402b800b002200dc02e80ad13ba0fa430386238c464122303c5ab12de1d6c4348609242110ee12982570d2662d43979225263e1abc2d685ab0dd20e343af41b584a6095c34998b50e5e26244938a0913ce4c7c357987527d2181c2d686e313c627144f986090e821aac0da4257848e094cb54872f1766015c008805b00ba095c50489a513ee4fa430389c509c227cc1f486450946182c449922f07a6278a12bc24704a65aa44c4805700b610ec49f89c1151a245c151828904ad10ee12382532d521cbc5d9898900b601749f486070c8a1d6c29c87cd0876248c9ec892c8f9b26849ec89ca8877016c5d9805d04a61cbc303864500ae5aa49f484e1048e00dc355843b135a28dc51983bb194d181e9f4800d0022017435a94632696162c27e83e725520c04303443b89da094c12396a90e5e2ecc02d805d0c8a1d6c449853927b226dc4d496851365091e12996a91766262402c805700b6017453a892f13de26c451793e9139e091c52f84a31919091e5d9805b00b2015c02e8a7504a64fa44e789ef145e2624497872f263e)) (q (ReplayFast.packedGroup 6 0x4a1c10f88b0888f107c014802f0e5a24c4426884710664c5c223867b0d1e1e141b3976911c91e86b54802d005626ac4d7929930520d3c1b38945134625dc15389048bbf5aa42ef86870d1223a22efc029005a26d42ef88fd12ba23d22efc9b5005a29241a7836b06ce1e844f2802d005e4a3c412882b0bbe292c4a04a49936a39dc0168a4913ca1e8494d835712a624b44c14a49805200b401794ef12ba20c44fa882513e126d6b5489ab11d2292473b89b5134627c4394940712612926015836b06ce25144cf8976946300b401588df1202239439582a7272a20aa4f8c02d005e182c2ee436986d228c24b0c4af08812416276872d2f1e5e1416a482b805a00bc39585de86d320ac53d836913e22b4c482835d125a25824f8c35712091f163e284ed10965e3a1b4c82b14f629244f8872914ae1a5c5258ad30e5a0da44b04a4b8dea1bcc014802b029605e4a4887c2949300a4015814702f21f1442589f1126313b4bc7482b920a1a341b18029005a20ac3ba88cd0fce092410e8931043e2b4c46787c900565e640bc4a439096200cbc7870105a928ce34293a326f628ca51dc02900560514b038336946f0cbc3b14a33805a00bc39185de945f00a40168ca490571c944f8400b801620aa3d6c00b0f591876005861c8f63002c3d84a1d80164cf2376c00b0dd9285600594c887c7002c1f140a180160282508c00b2785134600584d09413002c9b74a0380164d7a4fec00b2d6d1efe00587be93ef002cb2649f380164a524f7c00b2bbd279e005952c93c7002c9e049dd801650424ebc00b275d2756005937893a3002c9b249cf80164d9a4e5c00b2699271600593549383002c98649bb80164ab2013c00b004d01ae005806a936f002c94b49b38ede055a4d8cfbf047246b24d6c6bd0d6a07ba1ded2a1077926a60058415269126969f2818f030e43fa1c2c3610709268639293fa926b001449a492f8d4a24ba496d82912590f2e01f83ca893f1d9c24f499f8e5635524cbc21f1d15065e1b8819684670dc411949918e36601a11ac64f046926363928cbe93131a2470349178d62245a4c3c70f04ad25fe3b7947c908b00e442249798726292a4b9c12f035525ae09796448ca7174c32949658e52385a4b1c6a71c1925763438d6690a71c6c42948f78e5a23da473c35111cd2566343972e8be3033c2f84059886601624aac26b166913e61bf8e2c884f13d421343d985660f621d7c4f9075d254615f97c2929b0014a444949800a51e2176c00505d90bbe00282ee8e77001439d494786f20a540f2827a92871ca4b56493f8e5260ba49bc7692e8d24d61599628925f1a0cad9492d86d649fa493d6bd02a9248e34a988c923b19aca81491788565f02489c6952fe1243e3928db692071d9cba148fba6c64ad247bc2a72ea123ae39694fe91cf1cacaff46558ece1952470c7672ba91b0e3b386c28003047c00048db8016106410b936691a703b4aa443cb818a0f2a45ac35d17b922ce8cd9215030e418244dcc4d116a2cf484a8e1c866f051419b4893a21e062482f488182fe3fc241cc17d221d204e52a8051009e010402181ab1f8e06848a547eb8e1214ca3ecc187030a3fca3ead06125c64442298d38b098a10ac35885d10b9e04dcb3683b1092a55e4beb440d80164e2c4908217098a1ac421593a109225acc066840d255a1c1c38884770abe4eac2984761891e122433c42f1800a0bc2098c13101da552a373d2cf091e5aba368c00b25924c62354c62d140518ae005965e8c473ed47ec87471fa1181e01480b50f3917c624080aa8baf4a4c2c9450d8d1e052c10f97428a0b165429744e180c6018432444758e7e1a8c1e986110bea20e423a44c3861e3fe418544a18e361c946ba43e78e361c9c984425782721d82129c683043a0a2412141599b1e072c3958689054e087c1a8815927aa60ec0aec87b110a4a1c3f5833902ca09220acc1591b1e1a246d08331165e0d4410f82a703961cac34488cd119623143f38803250e092416a8165067105663048351043e0a9c6c781cb0e560b140e9876b02b2216c58586930d5a1b94143829f276e075c3f287e310064a1cb9382d5067205947d341598c1202b6397909a814f430c0b58fbe80bb007c0ae405b817202fc7b140598456029c04240578e5e18243ad404d8a1a1bcc282404990364d1c43588d10aee19343bc403786fe1acc01ac22904f900ce005806b02b2085c3ae40318d2218ccb6640118e4a507cb89400f88f24fdcb9c400d8c561b8a005c049001a01644c483e7009a003c018800b0022248a007c035006e525c2f6400b809a003c02d898900b20f9c9a581ef0066002a026c05907ce4d2c026800f006e016c02e86450c921e4432e97b28067485c12c91c2806301641f3934b00620034019801187ce016412b804d002100ce4d9860b1361002e1f3800b00ae262412b80ad2086003c02d898900b20f9c9a581ef0016015c12b80ad04a600cc01a901f20323f9c12882cf059a4094819839320590f9e1bd8058806301641bd804d00b200344db82570023015c018803700ba1e4c3c8865d0cd611b423585ad09c9003612b800d009a275402b805d086e138402c805b2b7a274400883e713ae19243088e3487cf0164007803726865eca008c257001a274402689d500ae017421b84e100b619144e7860b1c69) (q (ReplayFast.packedGroup 6 0x11ea480c2c5047a0d9c2fb8ceb2b7e0dcc1ae808f045a57040ea8fa2913723f41b3823d06e653ecadf822d058a07540a1890d0e5a088c480889a85c70b8c423490d858a08f41b385f7044649ec686835d01fa023ca7548fd847a2cb459e8b1b11fa2c8c2fb8aeb161203f44b28847262e5cd40a194fa91fb08f4596872b163653ec0a188fd0b362c24480d4390ae603f4ab148fd89da2c2247ac7672e3d23c61b388e58e5e53343c248dfab52110235cc69b1f7e5b448fe42858d7208a41bf81ed266a13e4b86807b0509236e912934b15361d7246cc0672919235e109821905e121de16d81ce9043032c4104475894611d242cc5cd0e621c5a428c365001120d6102945090570acc1764809840628823f4c6270f8b1cc43ae47a1829617ea36dc72f27be1d7c46d839e8dab39dc349862914da0e4c9ef4639908e200439680fd11ee566c28345f786ce4bda2eec12b2c7d142634986e2894f081cbcb44338d6e5e7c98583e5285207ac10684430e1e278c21994690936105c067807d00d601fc36a939b0d321b6a221d429261608340f583e50d6e5e7c50e852f30ba044c09989c10016126a1e1c08f10661f9cc36844086d32c4461082a7043e0d446b58daf02965f6c19c42d78512499213fc767314505ee04c809b0036527a0bcc029005a00bc015909f1eda117484c40e786d2039c0bc817b06ca00bc014802d00560c9c15d889906e657e41859291213e3db484c845d0b0d09160a192f882f70da40bc834f005200b4015836d000a05ec52789991222087c1228a850d0609243f487c91ab9091610f909b005200b401786090c6629ac34485dd272609220bdc17b11ca24549508a3b11b105ee0bd821f043a247c950899c82f71a34014802d07861de20bcc34f005200b4015836b06ce09fc0bd82d71c9262d4a1e867b1462091410f82490fd21f240a28178848b25dc4c2898f048a262a16bc34f0f0200a4016802f13d2268c47a894b12fa4a3c347821f104a20ac93489ed0fd220d42fb8441265e27d424e8509138505ee016802f02f625dc4a088e50e5a110c947417b805a00bc015817b0e5a0a9c16a8807109e0134154c53912cd05ee014802d005e00ac4a288df12ae4a3c10f884b24d201343f487c9106a05ec2ce844084ff1cbc3b582a912a6252c13f8940855300a4016802b05520b5c25389f511ea25f4341821f02960924bad8178894f1cb4221886729b50b5e014802d11fa260c4f28a350d06087c396824908861f92154c2d705521d9c253897d13c2052c52582a709e65d5c93044a7805200b4017802b09da1cb4285844310a21f944338809254e0b54153897b11ca62bc49042d785ae0aa6016802f005623f44c189e5054e1cb416a8805100e4e044279263009a0aa451642d7805200ac16b88f512fa087c0a582a7094d0b5e0178137005a00ac276872d0886142c4338851254e202416a82d7054a0a9c189871712f61d7c28e96df2a01091612295a90bef00a401789608a1318cc43b44598ab24ee2223c7251262514c96c4443805a00ac52143c3ab2a0922154c539277109fe014802b0296292c3e28178848b19f44f840e786d2111c22c87a101ce29ac3988a9727d227649b486a70a7215645008a2509d60f4c442885881cf1e8422c80e7048a5b74537424586d25b749f486c7139a27b450987250e820f4c4808e6481cf09141b4860901ce29bc3638a1327d2110c4e640e78c120da4350873101ce09fc4ed8a07064e1d7c29c855914520f4c275885884ff039c1b498c511ae18ec31c86090d4200bc01585390ac615644ea89f7140e28a439284eb0a121d0442687e7111a17dc2fa81d9079e0aa449e86bf13ba029413f96c8855319fc517891481cf19fc1b486a127d24a84363969f01ce24944e489c30e4a24c442687e7145e23c2073c7310eca4da495093e90eda18ec31c87310c1200bc09b8029005614e42b187590b660f0c154809f25ce0ddc33683a328ce4b3c64280e71eb50aa62e583c305520f4c4b1885909d62792154c9810552283a1e1c92912c624aa073c0e72e4109161b485cb048a4fa41e18609121a18cc36393e913a60da450d8963146924364e68a5d30ea284c221c96314590f0eb6e969d14b909163b28029005a00bc53788d7151618cc348890527060f0c48a89db127a26fc346821d083a5e943f1882f048a5bec22143c38e6218ccc2883c3138a158c51b49058c66099a480c02f005614e42ac8a1309d64b6ca60850891d30a1c9e548858c12426a3d0c36913f6111c5488a390e4a24c442588cb297a243222cc369088e11643d092a1152d1e8651e87a1152e4fa42c589d9144a258c305969d15091e8649c8a3d0ece172c54b93e90f264c7c4ec8377150a266433e82a88bbf0d6c19b450d86de0c9c1ce4459805a00bc62e4447805200b4017850d088e29942ef89b90af6116497b8969069e0d9c4869263132a1a24442821f1961177e2868a39088e2994014802d12ba27ea223c735305250644b489b913f6111c51c450d805a00bc01585df0f42143447e8a2d253260a41a7836712a6279494789830e5a200c85d450d8bbe1e8439785cb0ece23a4482989d305224b44808a5d13da262c350850c920b00a4015895b12964a641a7836729d6052c4a048e9888e00a401788f513da1a3c1ae929929de0d9c417897d262e) (ReplayFast.packedGroup 6 0x45c441406f815a1e84c4e86090daa0ca402e888300de045e0d281c9022d0c7643593c68393087c29c8e77069e07245fe893f1a922064bfb41c9883a072460893532b52390a0e4c41d0d12087c2e487690d4e5dec86d925d103221a443d882f11120ccc9a988a50e023024c2f932f0ab2308a0d2c0ad0c121a4cc4e87a1004a01742e4888315662ad43438ab726a6250c43d81a5153d01be03783c710361f2440b88031096206436a8e770652220c3d0802500ba02b4304831d19560a9c29c874301ce0d3c1fb8adf01fa01340ed88f7077207249b9814502e90fde9c087690d0e4d4c5768aa516061074110977a878f0ca4a458882863b32ac01f803d11e6241c47686a70bf2222443c935311f10a4e2db84de846300943d085c911061da419486d50e5e045c1538cab0e5623bc573806b0abe2b7c57084eb0e821ed431c4117804a6274b4e8bfa80bb392402e85b7004a15fa02ed89d0d2639dc01286b12ffa548419486e9072e0e2497440258f42175419487431cee1b540738367313a1a4c360876b086e017423784c90e9a2484262938b2a02373c1c9839707122714ad38117004a04dc7868ee91da60fdc1e38f2705064c9c70081fd07f612ea012c6b12d6a5c9cbeb966f003e0094118405d864e0174b54809082b75954b2b815a81235a742ca406f920602b202ec7a10baa627405695a70c7a392421b83290e8639dc36a80e706ce1a4c360876b08fa59bc2f3845308ba11349b1801f0046009402e93210462041c33c892d0dae1fe403791af1f4a449c1c5816122d101be03791cd1f5644b41c5816122dd01be0fe806f1ef63f347e582cd018e00fc1fa92ca80df07f411c80bf05261fdc3fa880d0f6e0c7404882cd00de41f23fcd0b51f660594899447da3e239dc194989d0e5e24ac3af9521125a157c3d085d5015a569c31e863f0d821d0c498884507160e5c8d791cd03fa0b3418e880f0ff2238c11c8fc308fa004cb324845815a1cbc495875f1cee0ca4724989d2a4224b4498855f0f421754ad3863d0c7e1b043a1893d231646848b4918703fa0e2418e916f101e1fe447182391f3e115cabc9191108a403a471c8e3052602cc035493d9cee0d9c0af893982ae4582498d89d2a42439a496c92d0246049c864838b211924b68f190b5071604848bb492b92ce02b431e96a92516159c099813d120602bc73b836702ae220c0a28929a23e43cc0c19000924b01a403285668f435b7c1348883065239dc492814b0f42206c4358929244a0e24a6c8575083e108c67089211a4124a61348883065224943d0881b10d6052ca6c8d8e924b5a746ef465b843e1a3c32d491f811e051ca754883815a18cc73b836711065a7465c48839cee0d9cc4e88832d3a2f9a48ad41917a658f45ec4883815a182473b8367123e4f54441884f122a1ca41a789670a7203f4be88988923f5a7456d49038c7e1a4c4818966922b39dcb4e8367190d244613b93bf0cf1240e1bc8910865339dc1b3834f313a1a4c36a872f0ed60dbc9128967064e426c19496df0832182448884c300864eac3d689c50746036474a86672592240c08a93a72afe0a946438cb915b62ebc5f349038e5e0ca436a836f064e1a4c4b3909b1222130c0218419275627143d683a301b23a5433382f50c125b7c9128e77069e62743b5891525164e9cabf82a5123e240c1b88aae923f0dc45a8490386e2240a48ac36f2dbe4894c4e8c1702b22c22488c419064e4c849cc80d9140604f418780450f59243607e899e92072ebc5df449f8296127cc3b4901ab262ada432d26b10ca0ac247ec36f0741103620685312be909a61348b2c91cb0c3c692820d0c89226e39698c090b739f43f6d557257611ea2fbc2b703a10bd60d481a705ea1eb42b085bd0dd90bd60d481a713de1eb426c95e084d34a84554837b2d3a4d2c3c88b27164a19b434f86bb15e217dc568819125ba519c60082bb16560d3c55e82690e4e10e4466888d10fe1fb459483272d2e226473e92bb2846027c81782f520351fb63a186112f2a190490b82510d9917de1bd934b164a5a7459392a10bee2ca4320861115520dc490b45f786f61e44333969f0eda0c9c2fb81d906120c3c385964f0ebd17de1bd87910d762bc434f92a1155208841b8809f04c21fb44328b152f122c0223dc2b306420bc20aecdf90c1206446578b23043e0a9c1a8868903964f540ae8988879b182c9ea4191b07e064411e8367182e0f3494c8c3c879b08f40c895bf06ce199461587850e5e0f345fd85f7189a11ec61a43cd832208f41b395bf0cca30ac56286890baa17ac5a894fb02864b7421b97350776256442d8869189220cc1e6934f29dd216e35286870b9208f40c88c2b1206087456246db86ce138e2bf981288f7090c60b42d1a872138a121c4ed05c906461b3929906ce23940c8422d8db60e72111c4ed15d6107c07e814712ca4f5c2bb4191847a23f40c88ddf1af203f416283672b7e0dcc11682233055064647e823d06ce090c37986fd0e0213cc2768d8f039635acadf837329f60aec2f5821b173211ec402954306ba044c0c882d088f71a249c088e127aa34a430494291615090e11e889b1b1e226c47e81cb120223f434481cb0b9208f41b395bf29f617ac10d814308f62e641ae885b0ae621a43f388e104865fbc694485b9b36216c45f447b8afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c06c912f01660ba48a984b50bc50ee6950827317aa05cc5a242e3984e2f84a6d886d268e05cc62492a116950b3ea908bc70ebd045e07e81c4815b03f402b834f022e02b40e282a500ae0d9c6518967064e0decc228792815b045c07e872d0e5e021402b8367069e00940d081c5193a328c34192a104e62d6c63486a5051212ac05686090d9e228445388030f460b4cacd85a0838b0684a6d81472eca21b208bc0fd010a015c1a782a7043e028e0d081452c1232ea042c11701fa1cbc012805706ce02143b989670a720daca9080a3064e0d3c1548b1716262c6c950827306f62a9c57788db09560dc4aad90c481471cb407e80a30a0e13b456640a3908e4c5ca6d8acc810b045c02b8367010a03f43968acd0146015c34b836b0e5e1dacbd985ef036e06ec0e2885884571c0c0ed41c592ce0c9c28f830c814713b41d882e30a150216a1e86970bd2173408b805706d60d9c397876b038a5dd44b38327213614e42af863b059e194cbd983b108ba11341a780fd0552013447f88470f6201ac9438085066e2a9a042c22b0146055c04242cf8a721cb427487150a3e0c3418595f906de17bc1d88503108e0ade943948a85530a9c276814b292218e20e2d43d0ee615fa08bc05706d6045c3b98aba822f015c1b5836715620d3c56292a104e62a7c55a81a12fcd015e39792990f0a00941dc82a900ae17e408b850d1b9a376c257835d011e1ae208bc7730e5e17e402b82a907720b3c15b81170f0a199494c93f5004a14346d28d6f1bb60d7404784eb01fa071464c9583250e18e20e2d31b038a2e9c14490a68a1b1cbc2fc805705520ee416782b7022e1e14332929927ea265c94d8c792ae607140ea850c8bf3015c39787850cba567458d422389d65df46df405791e20ee416782b72532009411180570bf232e465992a116be107c3b388b5011e051c756892e8bf3088c1dc841f0552045cac1881b10d64cea02bc2230552045c39787850cf606d411182a907720b3c15b802500ae4a6c640405786ba072c94c8057240e569c8d640578e5e1e1432e929927ea182402b860b2a422b4c28692bb0c09088e154929904d217e439793f504462c222fcc72f26861e12154c2b70e5e1e1432e82a92b3a2b12154c2b705521cbc3c2865d2b3a30aa154c8f107720adc08b80250552304c5f0821f30ca5de2154c3b9056e045c94c85f90cb6087c1548c0f034a5de2154c21f083e0adc39787850cba4a64154814b06ae528418b42a9843e13b439483bb0d86213415485028cb7107c15b872f25322f6c5ee8bd709da1ca41dd89151c86015c41885392f890ee61dc89668a1b0d740e59095224a57c40af951322c90ee615b872f27ea14345f78cdd2a4203f41dc90c28a1b143415b81170e5e4fd40c8865b00ba05445e9465b83221cbc3c2865d27ea49c42d5878f0296318a286c2b70e5e1e1432e929927ea49c40c8850d0b561e3c5fd8d0d15d6318c0ac80fd11cd143615b81170e5e1e1432e93f500ba56745fd42cf856e1cbc3c2867b0cba49c494c93f5028654f44b397cd059e14342d5878f032230ac0ac8ac5187a2fecb9a83331b210c5e0c88158859f1cbc93889672c724fd4a9e83170a1a16e42d582ce862f0adc94c83168c4f06ec0ea41b5854e0d440da45f98e5e4fd42cd857f24e11436397927109bf4fd42bf44cd819a0e82167c3c709923e941678f7a899305c40b7908c88fb1334263806a87ef1ca43968c3c876f559c92042b786561cbc3c2865f25321dac23e82b707ee0bba15bc2b7076e4f7a23ec32b05d60fde12b94b4878f3ef485f816b22f90ee6571835d17dd0cce1dd886910ce20cc42594ef02e2259208bc72f022e426a0d2c35704d1045e286872f0f0a19741b79299004a085c0d286452f3e045a0d2c50d06de00940d2832980c601a41514293a25e454c3649162845b0d5c32d4159982e2c240ac8c868393064466341a5a53200943978967064e426ca17822d0086239208bc327045901beafc81d7052a09f202ec05d00de06440d281172b7a318a08bc2c50d6e072439782a706a2560c94381172b7a34320d2c06f05260a9c0d242938322567c63141a580ba009439783512b064a1c0d28d0f0d065094c198d08834b01bc01281a52b3e345a0d2c05d00de567c1499583102e200c42583510e5e343434b81a512cd0a4e3058caa834b14e467580fd03b62c3402641178d125092037c05d00de334c0128d030322341c62c92a1043e560c5b9881905121fbca54406f804a0174397876b022e0a9c1a8958310324a1c3f7806f19ae1a0c66c92a116d650944438cd503b217344b3832706f60c3c3c992c92c8501be02e81172b06206c3e88025034a345c950806f16e90696ac188171006212c9438351054e1cbc3419425034a343434b8ceb01fa23dc0ed8231862607043af85ef0a720ec402641a5ab0612ac351881b10d64a840d298a516e1072631398a0834b1a0cac1881910fe1fca08bc1170322318c9508b53004a317c25594950fe220f423c8c56822f0644628405d95ca01740c88ac680bb0a9c1a9805d15ba2bac9508aa330e6206c3e8806f828a264a02ed59f15d500964b380ad0c1218fc31e806f016608c405686090f420ca4441811719561a4c724802500ba01bc059829326421b541e383f71031045e02e80ad0c121b54c4e83290f42) (ReplayFast.packedGroup 6 0xd3c56d8c63123e328a111c1dd02ba098c07e805706ce0d3cb548caf038a328a0e4c4a311810576397815d2832098c15381dd01fa1cb40e4832700ba088c5888aeb09d61a0419682690776142c42693df27024df2196c4eb0e5e506457587690fd22ccc58d975710ce5da2111c72f02ba506413182a703ba07241938057069e087c196836907721a5c3f482231a0234542e58741093d088e153876901fa1cb416786051bce076c2e587410382088a1dcc72f283234341678dde86d30a9c07e89890c124f7a196c05d00ae0dac1b4415d80ba015c1b5836904c607741938057069e0ee4196815d1bfe1d04213415d8fd205749ef4427843e0a9c2e5849f1bad0cb619683b983ba098c07e872d164650ec423931730022c6a111c5ef0762088a196c21f04c60a9c0ee80fd00ae0d3c051426383ba072402b836b06ce0d3c3978263158a2f9c61a941917f60b3c615426392ce0c9ca17805d0b36159c03280252516098c151805706d607241b381570b262b145f3814516a20a24896426392ce0c9ca17805d0ace04cc09e872f2136009473880510ed60de447283a3061e1a5ca1e826303d209b4368857e83bb015c1b58c1700ae0d9c6438b09054e017402b834f043e35ac6bc9531029607720e4c0251b36015c1b580251892009459c81c9043e1cbc01282a700ba015c1a782a91b5213ac31c92871975072601281c883bb0ce4a2d881a838703f40e5909e836b042c8a5817d03063ffa0c9c2a72c1d02b6066806a811305140a38c96810b3f4c8ad816521c1017602e808500ae0d9c0448ac9011e1a3c0128c810ee631ec0d084af0b4a21d4419979b18f10226044821f00ba023c347808500ae0dac1b3834f028a02b492987c70f8620cc943928506720a9c1dc8c16815b0174044808500ae0dac0128773181a35fc6c282a725422e3c1b898308113022402e8085004a02b43b98afe815b2c1421b859b095e2c249508273154a13742bf83712411022602e808500ae0dac1b380250e5e0dbc1c4838707161d7c2ac80ad01122adc57f8b0929164a841398819154a49e45764089804a015c1b3808500ba0e241c5872f070e1d7c2ac80ad06de02240a281a10a250226012805706ce021402e838907161cbc1c3875f0ab202b41b58089181902b621b8ac918f6320464384af03424a841398b5709ba0a248b5408980ae01741b782a70e5e0e1c3af8559010a00946bf983106f22e3a02ec773015a0224042805d00ae0d9c629837119d64a845b6417388561adc24a40f7808601141874089836a0a9c042872f011209cc6bc814b00ae0d3c584821f0672206c3e887c910d620643f7836b06ce0564bba80251b36281cb548d85141a282c287876b02ae0684051933b02ee109c2b980f701f210a404384e910b20cb46ca817317320164050417386e2221c0c981dd0bc502260da96a9010a015c1a78025011235b457f8d1f1afe361495084b5171d02260da82a7010a015c1a7802502e64a840448d731726348c0d0823282e72c246bc8d29043e052cb7098a4811306d40428057069e022468e8d790342051495088151719022602b836702ae06d4b548085029602249508b091a52165435198a508463afcc358868811306d402b834f10ca1f3c0a582a7010a143c2d08aed1386271c5bc821f0d060a241b881a102e6028cbae83350326206407b80f9011213d43f382530386178e3cd87bd021916860a586a3314a108c434886d268e24dc19c8221154906d6b54808500ae0d9c0128c7b190231e464392a104e62d5c63284ab0846051c23c93f70ae902b6042805706d60d9c5eb80ad010a015c1b58c16815b021402b836b254209cc5f5805706d60d3c01289011816304c5a384b517f902160da8025015a178c02b836b010a2fdc2d08be90956166c26e857f247d168602b836b015a178c042827317f502162f1808500ae0dac012872f0d1e16843298729077619ec047865b29de309a33dc085036a1cbc2d0865307761ca4257808f0882196e4188825110a5e0a329c5e3010a015c1b58367069e009461c8bdd059e3092302c21f100a200440387e7250e1f24ba295832a3a0a1c1b797768bc702142f181b500ae0d3c2fcc2a7043e17a607e80a28bc703f40da85a1015a021402b836b06ce0094397896721365484ad385e32536023c65984af1efe5b4486c45e38fb6316a2d0c1b50b3602b4c1941b5815a015c1b58367036a1dcc5ed9833159d06d63b981b4859f023c341821f083e5da40a5823190d221b441987e7268e1114ba286c5126d06d6042821f015a015c1b581b504622fc42bf8c23287a5da461686c310d108c6056808500ae0d3c397857f287a0aa4b318cfa836b015c1b5834f004a1cbc61782a91ba102b602b836b06ce0d3c012872f2d5202b40da8dd1185e0aa465441b580ae0d9c39796a9015a06d464b836b17b603f41678157028e42020dac0850d0602b434d872f2d52015c1b5834f0b42308c0da83711bae4a845d241b5854e03f43969583036a205c6e6884b100623dc11882d48b4302b4b54808500ae0dac1a7872f055230d49508273169212d45ff450d808a083403544b58512065a056c32701590b8e873815f233502b6056872f00ae0dac16796a9010a0d9c012875f0a72157c1718157096a22ac5ec44b5834205148409135224600ac07d83970356)) (q (ReplayFast.packedGroup 6 0x4f343c8425da69609744b3462b82d63eba160c2c1004d12d649295bd015659244be40ab8c5612d44c9858d0b6616c42d580ab11c6236caa0837b0b4a590c09996570822265a315c4b5132602acb54858d0b661b0431585630b660c9c1bd8a89074629444ab462baa8224b2055c4b5132616c42d584650822163431588f311c602ac4cc499d88ca1a6ca1e8469085a0f224ccc56b0266264c2d9892c8c5712d44c985b10b5611941d8813708222664b21862b00461cc41e44999932612d42d885ab08ca10442c685b311e64a84058892c932f5cac3c849938aca0c9c4c9499582be05b489e4993924a4a8494586c10546547c0ae498f88565b2248fc581125d24564808293122a057c48f498b8b025caa4c4ccbd178926160b281671f7d260e9a58966930341fc0b88f928fe305ac7ca46c9a2264404364910a8f6b1fc43da497d864e0dec4b344b5896a25f4c6585ab114a16c4b9683a52cd224ba4bec5b32a3d229e1bd83a09127224c8af48a5914e22948bd495381a600ca46cc901052605f43db88310d92444a39cc16302be430225ac4b50e7204e446c85650b1a16cc096810300364cdc4a9497792c2448c87f818b2311236639c81390d8212d446c89770b56599c497497b9f5e3f643648fce92ef12d42b24967a542130a4b0c9612292061487a4961830251224aec05500a215b239cc739096a16ac2b2494b929642b239cc4b50aca16cc39c895bae5a194a4abc0ed1802117c1b649538712169230fc4890c3d1ce636084b511b215942d988e311b61b0449784190e7204cc41c48d9882a16c446c856c929743a436490d8928b05fc822494399ba333c66d896319c5250600282dd0eb924be91f91dd0d92493225ac0253196158c2b085ab0b66163436089410eda24bc0da964301da03ac600885906da393c25a93dc925f02b414a92ce925b1fcc496892e9283632c2d585b30b1a250441c92a110f92506c6585b10b660dec3c883a30cce59a43ab8901052618ac496493dafe64662498c41509cd24be801818321e924b60bf817d1fe924ae0668032907320e48cc491fa15a1b248744831906244ba41cc83922bd230eb088e809103464c86c815f22a506d646181b51102452a329c65323312456149890102be4362483c371229118c6318806a920742b40af912e92034aac8b848ffa2b605f488648a1a30a228447f42d985b2515a450d185030a228247fd0fb031e40321d4c4652ade10ac20888fb07521242179c66505e5116eb73845a91f35b9c2fb48f388ca007c2179484914f229c7dd81612271229e0b188a691e3057c0b58f8a8bef197c337846285d70bbc2fb82ea91df0acc17748edabf2515c18448e582ce447246dc06911b5238e031805f0ad5236e032856a918706d48784887836e26b2329d3ad20f605847bc462b8266221a302c6530c0a18ac7c2906e916b230c71e8c6b1c6e057c71d48a782de3e3a452cf9d02d24472450cf8102d641a244ece451db52226993832c910f1db4b2e4885910e22148454887ae8205bc0b68f78910b5cf47ce440b8c32184468443ed88160fb23a8c1a10fb51d3e0b28f988ddf1d3c37787508da30acc17842bd857a1b420dcc1b903a9220e4e0849490eb00fc01e8039203900a6015802f00523dca303c1cf2a9e181a310c6c12ffe12acc34461b93821242016c02b005a00a47b64613830a43222f1c61b0c42184c70741fd90ea07f410291b48b4b178c2d247f181861fc22d2cdc10b4a3fdc0c790ea90f3014c05047b58f6a1fc23dcc17d030a45123dac0c70f69181e2e9871680db181c3dc806c90eb46a40ff91ec90cb0114104806a908b409c8978189220120f68b8902703064402418d17102fa4402417c9a5208a46240c19108901b048c09291ea816b030405a9056900b0da46c04801a1de06148a047db8fb605223fcd2a10f261e4432e86e6815b010405645e38b4a178c0c381851fd51fde3c885928feb1fd492183f924611fd620183f5247102f605e87f5018202ec7ae47f59f3202d480440bd817a031405b8f608fe7448c808818921fd1fc6a6e900520451f6e3088da28f9f083c10a82f08f7b19fc38d8cc28f6f454c8c9817d22151dce09087728f6b02e480447398c921ce403547a1808e101c035410d8c32182c59840df81be04323cdc18320d51dce092811921f104a608d812920cd1d062e9865f0e26530c17847298a222862381c76b0b011b563b685928d9f197c33784668d730384ab8467b8cf647140fd91a88cf707f410091a48cb70aec50846538c0a05bc44e4639811e53ba315c16702d23daa302c9bd1b69178e876911703063fea2d2c5a5031a06040c58fec8b4b37040bf817d1fdd0c0e28f83028b4305840af8f7e80bb168402e817d1fe509de13b94708b43447c02e900e887b48fc7ea843d245110ee0fe8201234d08de21d8237136114fe73d8fae8a27034c29f450b8ab24e3227ac72d29d912d600285cf2aa1127e09d80d90c5510a600297f8884f038ca85400b8082002a1dcc1b9039d0da609281290256420a196c66f0cce1252040c07b01020a02131d57b2bad088e09e856683bb0eec134405d82fe374a02bc06528e9009602b837b064e015ca17872f0ebe4a8402e80250f221e4c32e98b50b564a2c2b38065027a2e420aec37b0745015e11181dd02ba098c07e805706ce) (q (ReplayFast.packedGroup 6 0xefe2c097ea84e300a41c483971165099613282710cf10c0e33f96ab1bc90756397856e80670754019830186ce055a019c03300521b041c483970b02492c4fa882e806700a4099841501b615bc099886500860e241c9803304ef1c2c18441d583aa00a41c483970d82268c4fa85a483ab13943608029082a27fc1c483972aca10ac22a85810ed600942b780570266092c2d2402980520c0436082771716105418187fb0b9a173c2e9802506d607547ac8bbd02190e9e2f9898884ef1b0418180292dce1c1c32f85cf074e255a128d1bf04a209548104029805209dc09e83bf2db1116e8658fc502ca4522226c53f21590c062c0830285f30be4180818b031a3fd2180d003031e43d217cd045221206248a442798cc219cc233427784ee00a41df8a1282e70f940b94277805209dc1df96d902660fca13bc3030afe00a420c8303077e58bc360849b2ec21784b6c813f0746019432481332ca2467c496844d13460be495f830104ee02bc13c845a8937126c01483bf2db21b0409997612ca20c0c2bf869908ce0f5c496449b80520efcb6c86c10832019432497612ca20c0c51f893126161a6422985810efe0dacb8744878c5642b21fcc21305b1017602e892887e755e449643d788564ef2180c30126150cd60a88334877f0c0c1d3c0250b01080e291820285f33b240be8ea084071d843c940298606080c3608415005259442b78133027e28fcb3c82f9074e521c41743a78d82080c20a8303005259e4b288a3f0ade04fc09982f909ce114ca14858128361b043f9875113f50be620a84e7090e11542c0876b0f8a0e8a149c1650525080e4e183030a3a00a4b288d6111b216043bf89cc8053157c01493ef123e00a41018a1112f5080e014820305f20c0c4a0894b02ca276c14942f98a6e1c241ca875c840714844e1402987e6148c014919a824300fc3d4804b0ffe208c1d340298d820c0c2f883f30a4a148c014893109ba033c24d82f927be161a014c6c10aba0c0c2f887fb07e6149429189410a1e10dc22992370242493c8ef83f90406030c01f80290f3a1ea441387ff24560e9e1d383bf07ad048628f812111e23a343ab954a8be3247c1f9c99706061b0450d857f13b61f544d9845513b2121c03d83f30be20d0429b87092e91286e4cb830313b6270a4cbc6c1132e24043f9c9a313ea1fca4cbc3030aba1b0446c899702fa060c80189d9019e27d424384e70f723b0c22a87c4932f1b0487a817f132e27d47fa4941928254824edc51d0b021cbc4e643039e9e0c0a41cc5211e790c0e18189db10721064b3b483993b60c0c41c8a13adb204fc50948398606276c41c96d90266268a509d487074520e65098303107259449e74a1393b60c0cb6c81392fd520e62918838942303446b04a0f9cfa5faa500cf951f06062c7e249fba226418c0c4916293ef432c840818b20d927d624289d893b724bc18184150ade04f409f83a302661b0451f9487134612140da499d81d2542a240c99d08c90c0e181851f09021d4c0128f5124ea276cabf4303860612043ac83a30abe06ac06589d3a426443c0c7905e91b3236448fc52313851206240892e86070e2c0128481123e1d4c7a88303290e20e2050c0a106151d863b6830284eb1d8413a830e90f30acc43c48058242201202ec14300b9039e3a180e685af1a0c16b4889825e34ba13ac07d04e9221e44489d281bf046406f442d826a3542094c12102510f0621683c090ef084443b4431840e221a1d7c431075d022e519808a884b1c7c21249ef82724b0247fc71f18fd20260638808907f1d9c41f47b38e4e1eca240cf4f09021396291924a890313942af93ef13de1214240853709f623fa4f7c55f27de06d44f781570eae27c619e83a293df06d40ab89cd067a14744f648ffaa1223fa4edc2b306d9139636084e513b227a44f789db0f2527be29187a493b70ddc4ed49eda0ba465a17cc2f9232927a62ca924a939b27340ab49db82ae276a4f2c03f0072414224dc6690ce6126a4f0c7790e4a546231dc7310c761d724edd15f233205fc82f44e5882a036427249c9a1ce27248f849d9819e28aa4e9c66f0cce125a4e6c76f29950ea6ba595610cc20ea24e4c2cd2371271e88792130316457a4e1d2412aba477a4ced43d08222674be6497d8d7e6064b64427584ea4ae243cc87928ad102e205897c937f1974332827c91cb26fc472908b02c641ea472c9bf02da23924dfd0bd22f6057c89c49bda2b643840af919693733f4c8ad8161232d26d6a37834c93633c7c0b18ebc935f5b1444249ad824242ca4d5c2eb03ad26967f18f6302ca3ffa1a4d46f069123fe47f91969347265c8cd4999819e50c24cbd16102fa44424c9d1991faa05848af497d9a22342a4abc4192be61902481c90322e12446385830c91b702ec06390268fe30db41d240ab81565a7a086c10d04d11f16488807e814f029c8c045a191b62402214d19f0b421fc484043ab864211ec21483ab0f890cd627683348f8b58acaa387c491e705bc0b68f7e87f30ffc1fc921a91e3048409390b68e9f457c87281651fa912d625a907711e2446225ac4b511e205847ba44b58e9e421a12dc25b230102ae25a81570155236e4bd816b129512d61c084b5015616cc2c69649105e4a84a1144b58aca02acb2484b50b66163446d86bd28461e3441748db8156) (ReplayFast.packedGroup 6 0x140e031989689cb07b418744d7800a5542259c7250e461c9c607449b863e24d2240c68d0a411106192832300d510861b18ab0875761645b343a98a764f6218ec2b3064260d457942d9a01e063c87e42d58cc619ac37440e78d62131407389208597439c7eb816b233509e613c846d2e910ade8b08fd702ca439a152c37b2696259c58f830e852f0a5c8468f9f02ca447a14ec6b11d290a5e14b907d02c23dea14bc16b02be3e420edc6ad03b509c634c962c83b7076c70d425d8cce197c16586e28407184c83541db8832105437541b183ca0c3a090c69503610136012804d01f316047a740e7ad621252066c4ed0ae10136012804c815b5b0c459404d809a039c2af855d072e0e2405680f9019a126ca1880a90e1608bc1a640f981ce03e40268397071216044f640e781ce0484026855f0aba0e4c1c480f71389056e14b829d00d504860128120815b0a544ee80ad008620ba090c0290aba157c02683970712048414c829513ba056c05680430b4904866638ded0496054409041c38d0a39a20d8c46d0dd103e62919698809b0134073c0e7064e0dec84d87930e166112073c7530eb2080c1bd825c81170a9c2f4404d809a3d5c12b80250aba0d3c29c827106ca0adc073858701f21bac24e96d103625f340458b09182e33ac6c7868d24de023c0e588cd10661f9c32884448117070c5758ac5123209a404581431275070e39294f5119a232c419884b1006070c61e8bfb0776023c22041c39c7e076c68641b19eae1cc434882d92c6e18ea07cc0250b0e03e45848c1724de4dec15240f98c66569c30484b30a061204a7a88cf0f9203f40e181a12a3a3432073c34f004a01341388365056e1d947ab82570abe157421b8695124229b407381b11612283460b8d9514163614694868d24de172c46693810fce0a94375938309ae2e6403589b7043a4af40f8863b0842363c0e58e4727aa51ac30793ef27f2207c0d0809f01f23f6a152c6090c664f546c741b1809a248434a802504e20d9415b8f5704ae157415286eb2706135c0d880310e621d744db801710ed06c624e83650abe0d3c29c93ef27f206c45918ac515f203f40d08fdb013e2aba0d8c72529ea232c467884b10061e8c16a81db036230d20edc0fd0396141c38081da85ab06c46fc42a584e21d4c15242b79eae095c6d08c4f111e2cfc16a85871a360adc71f96d116c10b566d085391242357c44d8df284e301347ab8257069e0b54046800506561d7431982710752321c6758d8f2746233c18e8d7887530014195875d0c6618241a783a9075613941bc87ec87571fb40a2836f0a7d0ea66318a4d197109c60268f5704ae0b54046800506561d743198609124209c46438d8f1a5250ccc528d7884e30134490834f0abe0b54046800506561d7413883ab09ae4fbc48d83a916fd0eae026808d1eae009434a86e904ae0eac4c5453f8e4a58949fe85218d0a09a2281cbfb149a30f2272cb77149a2efa259cd07149a37e216ac04d004a157c1a78da11c16333454e808d000a0cac3ae8b3f0c661eb410f8e1f0342051416a8d1b127e1f1c92942d58d2a248426b8d5f264220545e842b79a363684be686d31c3d0a96b4c851f24e905d6a898fd4809b01340128029069e14e47188d9b1a2e1c9434587751196231442593171bda5da42768cc70a0e0d944ef408d804a0db2026c02500520d3c29c8e311b361c94046836513be312459c926f1196212c401804d0a0e0ec438082d5038222f434c890a811b00940148e311b361c942ae834f0a72331c0a2808d000a0cac3ae8b390242087ca0e836f1196231446783a310964a1c3e4819b067205dc0ba8701054a021c07a85030616235c1d8858114061192046cd9b004a38c41a789df189202340cd80a3854e05d43e187cb250e23442a1408d854e0094718834f0a72028c04683a306261d5c47587b3100e1a144278e19009a0ec4bc8408d804a38c41c382b7011a1d72051c2a7004a38c4702875907460adc32780a2856f0dbca2182b7118912065758a4d04d10b66018873111160b64a3243a986de4e5a138cca318ea321c56d868d1cd1092e6638371179504867188cc71b36589459c40339836296a014c02900662e242e685cf0d820e4c1cb8a51308e178c1258137005e17342e786c10a1e3bc478a8ee1308e3d0c0ff812705061f6c257812110723d52125c6c114a210542b78133019100ce13883a9006600a43608397004a0dac1b384e52ca2548435f824b02ae256c3b5869b1b621202125c6bf004a59443b587810496148430f898f0afd092e2bf842b049612ca138c3a904e200a4360802525421392138c59524960ea401296510d8200a4272876b0f0209c49de824a89370104495445587c2009a1d4c02907120e5c1d485872332484c22a8523030a443a22ac58724950ea60148455072e00cc29f858123323d44abc83a9093655bc2328523082223ec88792ff02fa457a29fc02907120e5c2c0905f2332061c90944e58652015c2b7445580520e2422a853f09ca161c4f4453f80521154b968389072e22cc29185950b0e1db412b88a088ab00cc22a853f082255042c084648a7f00a41cb838908aa0104a0b92cf2a82277409c813312c227dc8098a008a6f39f449e451d83024852272c76d0ff1126e335865d0b0211a222ac2710a4600a41c48397105d)))) (q (q (ReplayFast.packedGroup 6 0x6ee2ca82fb06da24543d88157037615fc49e41bb8f62164c2ca8157127a0db43d895790efe34dc22e836d0376148c49641bb92062804100888105d205cc3da869b086e1dac2378369037605e4bf68641097506ee0dd892d0a5214b41968716922b0a7449096d0897724541ff84ba85f7164c2ca8157074a0e8451892990f62239469b829d14660bec9854a338c82245429f87fe94630e940ab842125661ffa1dcc3b925da075a517ce791d9a057c7544a298b02201a075c115004203acadd4805aca235823e2c8050f891dce2468772929f50a44a7864a926750a451484c28ee71dcc18547db8a7e1f6a148c933052128b62c1842102c928ae1f28532945301640504a2588fe14ca510c52d065a04c2245c48b0a65217600d80a08aa7100442e8552943b0e542144a1b88421ffa509c0fd12630d74a754499985235d44988b1882b71acc0ad84989423043c214416f8e5e39cc026875e82c7058cc2a912282c7058c0b78f94941b62c43904a01a76245e24fdd6a513761d8a4fbd847177630da4f6c9ed284213024cac99502ce448a479c8f3014d27b68c68c6d233923ce4798fa102e242424f3c1632101277e2c089ada1ca457c0b392028c6318c46f449818b3a609c8ac495f8e121c3c388978684b309448e791bb04b2409a4a0c42113b123ee128844c904719949c847b381a61eca402c80502d205c483848059ede059c7c347bb9302059c0b48f7c8f671c8cb9847b18212041c02f96708247048c09389ac824745d4091908a8ee71c5429946a98aaa1ec2094c76f2fc9047e094811e8c5f0954148452191f614844ef44038a6a011c4f341659f76059489c411b82361eea08fc7730f66047c83243ff880618bc91d83ff243900fe01f803913da413c80a904712be414a318c6311eee058483c463182d6057c7c644038802100a1b4c80506d218c2210c6a912821082318d1730246049c844440387f6100c913462f87fa101491044338b9e10ca313c62f0c6109c67228ed08377189c0dd82708e73208c39c489b89822e4c5d4889b170527d6622814893db00fc01c902893d310042a8410f8212041ca90810e8aa710042a946218c425ffa4efc8fb180918862cd862129a51c8e069872282cb059485e49dba16e44d40b28fb493b344f44c290c28493072c3448248913750e444d49cd82ca45624cbd2d31c850c0e14483029317023c1c2495b87ea12ea210c35b0841255e257808f247a5b447e843ab87560d841ad8b408d5325043548be492830d741a9836115b124a64948b1a90ef21dc1b18361158924feb05874e927727141ce49319bba4a6c67f492b8132026cb68972d2ffa007c00e806300c21bac35683c50c8d2216b0288849253023c680491f8ad6171230dc47d0c35246eaaa8d5291eb1bc447a422b8e5a0d7411548b189a61a542344877989e0d7459f47e3980a0d7457b4577843e5d143f19317250e22c2118c683043e052c43b841f011e08c2116c41f045a0d5c2bb4911afd657bc4c9490b89e60722445c5070fc31d1447b465786a60a9c39686568f7b172c25644b786a612da115c5c9039608aa167c357059d1eae2e4932a896f1cfc25b45778de215da3a4d1811f7e058489e47219faa480c0b890e48d530d4c1ab8ac28beb1c9438d8c828aef1bf437b86ff0cae15da256c2a7121510e603589c50d510f4629e8798844b172c3b2867f0e36184439e84390f7a2334465888d10fe21bcbca85f50d965e343a481f507a212b4238812b0f5622443f08221044a077a25bc4f30296222c25b42c790de1c8433e8619058e3852485c0fd26b923ee1b0835b17a923c61b0835b17b1216e42d958a91d705240388b8e91b30a243de479d88620bc2018c63300621e743b148d1876213d245ec20b0621228630c93d491170a9c39086578ed2195a25bc14b096d21de279985e909f18443de48399cfa0bc2227c09b012a0354aba844f0d2a01e42314827ace60c3a0edc1db0dd1208e411816302ce423a411d07f02da448239cd13b0e7245fa40fc08f1f29205617f827a900f384c76d4801ac423b423ffd0c32302057c89e47fb827258c23bec35b0cfe1df2264cedf1d0e05ac72a42e385c645821e3c4c9078d150e2a19202899313247cf816d1ef51fce33486730921198e331866b0dc51f6e89b90b902ca3eda3e2cfb1215e059489847c382921f6c6fb472388c236c2149c94b052625ea2f9c5f30e46461a3dcc0f701411ece094877321111b3e09b83b10d9d1e7610881ce8eaf1d5c66d854919e91b4e369911b2306062c87c43b7876e466a31bc6370c6a01aa0bfc17f0f3a460a28ec51d23351e760bf911b031a402a2f9c7230be5124e3148a268007124400184928f3724443af47618826143205cc0bf01723d7a25ec761030212f23b0d145030e4002391c7230ec11e0614d96c28ec31ee487947578a8214ec6734727a24640440c691888e4706040be91068e0357a426e46d3a20a20020bfc6d3228205fc81e46d38302061c7fe4651a42a0614888463b8f363f92315d041220e060c8c346138c260d841b18aba8c3f0c7cc08882a8c272c841ae8c3288970194a7140d581aa5b44a37844a8c1f491c8878511246917ce88f818b21f917c6aa192728bd3164c92545e3a40615c68cc816f1fa9150e8cc816d21c914fec328ad506ba2f82290c35318e5) (ReplayFast.packedGroup 6 0xe8c950805683e300fcb028367077d07563ff899513ce42420b1c163054905ce8c490cb02be45220b1c37b044d03969598428816304bc07540af816262ac05740c58dd655ac37440a1aaf6098caa483e281231ba437586ad0c8d02263ef8a0480f3151c9f140598a1e165a01fc157012200fc1cc839302ba024401f838d00b24894950851280ef5ad418840598122034c01f83930732055c2ca809528de026c00e8013003650ac472846100b21dac9fa87070f66285435f851280b3055c50d403f8122039401f949901ae25cc4c18077007e024406b8d6112e60e5c98a949900b2058c0ab85950b26250494c8a010c965ae44a78941253227643a5853f0f76102c25787c280ef00fc04880d712e6526403b80e5130501de01f809101ae25cc1cb949902c6055c2ca809528de026c15180790d7e0cb43b593f50d361c1c33c4073805202aa01fc05902ae10a4072839f00b2058c04893d12e5a007c03c836d0ed61a6c01f8073287a34c4b9386bd0d760ca44ff952680e702440b180d301ca0e7c1b68059007e0284b96869b27a20074b6b80730036055c3bf8d3708ba05e4b16817325424d2c194805705462194b41811503e221d4287864107fe0da40ab888113da01dc0628149011201c42a8915882e74f4403985a48143528c95082a280ef1904440898113d900fe0ab85950b2624f4b96836d0ed61a6c9e88077256e11bc00e96d7086e01cc00980d30efe34dc22e81792c5a190405085230a5a263c01f82a303e219041ff8369110227b406289812e49028618780c906160af4104826d03dd0166048805901ae612a02cd291054a165407287b102ae05cc02c9291020e529401180a082e74a44072809102c6015c0828023002a2172072c1630122055c1c8838901ca0a4447280d3012a026cabc8d3700f2117423081730eda1e343d98707046e20020b9c1570b2a164c0b98a1b0ed64a649fa86410e0e1ffc39c82650a7e0ca402b875103aa27b2072c09107120e4407242378f0a10820b1c09102ae0a840b1828105220bec1cb89731ac208dc34a83112fba131436783150b261b549a581ba862b28042c04311a44a165217dc15702c60a04214429187220e24302428182c6043404882a102ae025404d869505020a441cb82fb0ed61ed499842fb872e108479283970542025404d86951e46592a148c2a101361a5404a810d073e0db43b589792c950a06150946f021a0e441c488e505021c0c22742818e0e4cc4514416381220a6c14f929102c60e24b4e85d70b2a257c2619521145506eebeb842b24ee039a0b1c0910542612c072c7b102c502460ab80e501220a0450e82910502024407281570c0a322c1c780d90bae06ec9a584e1077106ee02781570c0a032c06c859505f64a64281829303761f6a148c281012203940ab8429075e322a140d2b30121089e19183bd0621058e0ab815d82c61d22086c6af0d621652048c0e502ae0434030805f01660574048845306da089c21480d901960e2c6c6934b09c2055c14984c126964a843b5844d13b61d2c17482012526259c139852d0fea0a04310874f062a1dfc14888d311f50a063b588a70efe234c47d889b1695089e072810d02ba0244229836d06fa0364065838b0b261654027815708b606ec270850302e660ca0ddc2930376092c02c828112fa089c4a8845486fb03940ae837c88a7055c1d280d90772140c94c894087730a4c29f89d8812304341dc836d0d26133c048415d82ba04321dcc10d074a0ebeb4e827581b21bac16a80cb00c2018c2ca8593099e61c43488e22846f138c0ab8a2c821b0ebc4ef8973262a526413a86a901ca055c48a89d9084214fc94c89ab0c9608dc14987bb255e513408643afad3a09d214ec35d06a62b5a13ac6a901ca16542c989df29324c544b98d610356014414e827509ce0ebc1c585950b261dcc51043af93ee055c4a786490526130429f91e084eb03942ca89f70ed64c54a4c859302ae1a6c2158a01071609d4241847f0aaa0ee43f587830d361dfc22983af0bde192c499427593ee1a6c3b586cf0b2a09d4510c15705f1280634d878525321c24299847f0bce5f5214ec0e50d5216544ef8d6113ee25cc2c98693053a248423f85330e1250124fbc15706da25024efc6a901ca0df2354d84b0d524a4415246a9b09603940ab899301ca612c1d289df0afe164c948895f0b2a0db4a908a2b0ed61a6c21581070212529401180210036019c0328649039e4bac1e4846b08ce1dfc35449df8b264a444af859530960e941b69521144a0a7248ac38b1305229eab0879086fb055c21441bb8d7e120c149824a82bb017c08440e586fa05741c380e503761e441ca876d02ae199c49e836d2af2055c3bf848b826216920aec37d0376122c0ae81ba8f6b1c1cb25448ba93203441c5897313050df61be848b09770344645437d83760dec1ce40e5a52206ec25d837d070e50ac9a5802101ca4a8445e437d837610b41d1837d1d5e055c2169291125912ee216848b914e06ee0ab85950b2606eca4c842d01a2322c6b089732a265994a378921085600740e7832d0ed61a6c95b848b071627dc33c86bf0985122e34d876b08564fd43838709091619e2196d57906da108481a913d0312440a17dc15713bd06ee17d81bb070e164c2ca815706da1dac3d89579127a1dfc69b8a210b49)) (q (ReplayFast.packedGroup 6 0x426a02cc32d00b203b409880ed00b2025c1968d372c720d12076c32d00b204e404b8415062201342b34059812e016408083152d7e3c7476d816d1d0901660b7805901da201a0b7c16f099205bc45a9487065a0c4402686670fed05be69b8096826358e413840978262025c727837c82633d5419683110cbe04c40268e730b02150a098c3110cce04c40808369116904c638380970eba0cb41888131065a0c440ab85910b264c1c757888682630c54abc88870cce165c1c38790812f3d5404b832d0eb20c4409b83b10cde197c1098467071a05bc0268587026222721c6c32d012e04e420c83110acd084e196813908321d6418886670e26173432f85cf0e0e0df415a856712a6013437482ed04262a0a1bed5210659025e19683110cce025c08088b5009a0da6a4387f6812f0cb4993875906221c4432f83690a4605bc9d480970b0223e204bc32d0832199c32f87072c324b844a986e91742551404b801b2c8626221b4c32d0622199c2e6865f0b9e249454186e92e5a14c42c8434b84260bb21a2ce091db50d0e72f8e6102be396a1a0c65f0e0e3502188c3111ea90cb63839368862b2004b108ea302ce39d2188c7071e9e16ac9b442719c8a09c471e81691d4504c638396392e761d7a086c3570aed01de03b806500020014086876f1cfa04c44a6410d80ee01941888315021a019403b8001000a39f409888ee862b03a4bb6431182ae39f43024077ad3a01da15ac01500a2040a03bc2b500ca01dc086c76b0b020c4203bc06500020014998858100ee17a403282b511ca00040bd869502190c464d88edc856b01dc0ab84270ede55e400082b5000a0c44b5f85930b2a15fc293845130e10c460328542818b055caa192c480ef0004b49806500ee0572044c31f105501de03b80650bc501de03b815680cb02242e985cf0b9a199c032831112e604bc98a949927de034406b80c503a20cb2188c0650716000418a8310865b17342e78641026e0ec41cb8bc1177a09a2188c0890b9a173c188864100ca0004a4c813707620e543a0431585ba4b0a16fc05500a611da032c08900ca3b84c2381a11a750196044806512f20b7a188c0652d26000216fc6670cbe1b941d183ef0dd1019600080890e26197c33383890dca1ba445d88d7082e019416f8e7d0ade155216fc08905be0e1c389865f0cce0e2437280010dd222ec46b812d2a7d022604482bd0cd219cc3b6838b13663b24797818b1d4225cc36a859501960364296849485f73f444e690de857b0224000838b072a0af4161c4d70a524b0a15ec0890716164c9a583950002526495080b105cd08e67e291b10472473a156c0210205043600288130b2a0434156964b0a4e0f844fe42ad8b2a043448b97be850359b431689ba84eb11cc4ad426589121ac424296b10dd103562948948811300041b5858104ca03540448e7d07e5099606a899284ab1b5c30b40d5855a0002044c255000202243b6826504ea5cb4069872301aa1af415182b30f9d09d6000836502ae0954044876d2af2001413a848b074509d61bd808884cb24f4044825500020d94bb680e905cd022612a800106d6160449e93cf2e3a59440444255afd600041b5858082e739f417340ed826e0ec4a9e971d0bed00fe90090df02ce4562000c03f000203b40b980d1046f51bc97c417380021ec411b80012af203b40b981f18e4e061c0c0900281ab1abc34a80d52e4e1ba20b0c7b1127903b6000968d007e0dcc000957901432674417400181421c4c000803f0ce20d2c1a6838b1cb23b840b08ec6814302849488001007e03b4c2580cb06e60be2076c0a12522000411b89768143000401f80a129ed039606b82a28143000401f81f107160ed41ca839706ce526498a80e50ede4be4afb86650cda19dc1178a0312e604bc076874f013a0a4c2818649014217845ce41f1800210a2072c03f000253dc000803f046e039498a9499072e0e5497c95f71406208a072c00101ca00fc11b800108524a44afb4101ac3638f476881711ce903e645e830a80db020c0aa4001807e00043898671046e0d141b380f880b3394c76d4001807e000402c8101262a526411b806d04aa500411e864b0b2a164ca1485eb24e622e4aa140b58fc60d841b18ab480db4c5497f806d244a1654beb80b50b0101de03b806c820300fc000805903e209942f58057020223ca132c23700020e8212ac58100b108de1b9803e83e35bd497f8fc70ede043403686952d7a009c1618077068a19dc1d08781244a165426297d730e2160420380b5a8020f2203bc76f06ee0d0cb5a859480db1b6c2be4059800228344428001807e0d9c2c081f1072e00fc19e80592d2a123caf5834104fa57e423780cb1ac2222441096cb072a47bc923843b1faa443c91f92350182000202cc07703e20e541cb9499262a00fc19e80592696192403680b5125e13048f792470e8e493205ac03f067a0992036c03f067a0cfc13a405983e20e541cb9499262a62c401f833d067e484c8f78275248e08dc09582e921ca3f548ee905f247e00ac05a820104aa100444a806d0c5e217c23784ab00b2153a13ad649061501de01f833d06820d9c3b7827500ee15f213ad69d03e20e5ca4c931504ea5b2c41095eb2d2a123c92880c484eb07c41cb803f067a09d44b989d284cb526498a82379406274a113c5a7022a) (q (ReplayFast.packedGroup 6 0x1a5448440a3814606ec04b85c50b1204c46bc819f1bda4b644629287037e30ac1b080fd0302055c65181452916610c840836f020d06061b982272122432c0c08185030e420483685a91fd106fe6a186a31be22914520983f19460d6c2ef8225175a5eec1bc97e2833f00cc2e285850262025c2c48d43014637c46bc93b50d2a615c5d6809f033e30ac07e81f1119a23149c092870bbe328c1b9876f2e162c6c34681bf08360b7cadb86ad0e76196c33c42df96360dcc15d8de701f23d1473e852d0a52044c6ef83c1004e08bc97c95091fc211c47ef41f1837652f458d419fb0ae2eb46bc8b1b0d1a2634c1f8ca28263025c2e285890146051c09894d91a7221ac46794ab313e2b14c1f8ada8263051c0dd8d2914d221ac46794bd1611028e0518096824f01b4a8584668147531c28580a3028e049c22c81f129b221ac4679473295630f2093c147024e1c94a6c886b119e4b64a558c48824f366c33f81308147531c051867f0d0a37b422c8dde814735e461580fd06c21c945228a410e86510c46688cb2702200c19387632d4e03cc3af860905be1cc46518ddf028a23dc05185d9024e20d40cf937085bf30ac3b78859065907c609886851b1d04c60a38d29182e039e534809da5a2510a04bc585012e02740988e331be6372c6d0871f2a721cfc0a393c510ce21b44258857268e141c99280f5111e042cc1f813702ae33341a786d3166e0de45e8409d806617142cc842b037602746bc8daf1be214f439f81f11bda1a54c2b8b1b175a53d4346898d1196328c42b876f25b60f3c07341f19be214f43cc92d91bce232c35b945c813b171418881bb05be219c436886b10964d1c46794bd03e202746cd989f198d07c6c2b8b3d155e07c42ef949b15b50c4633f81bb27fe0b7a0ddc71b0e4a367a04bc0330b0a17142cc80970d2a3d5c49086b112121c8c0dd42df828e53649e28d6a812f161418882df1be652d404b431586da2a2204bd3b51936051c6e58da1189e3334a6c95390e5a0c9c1538867012e0cd4bab836f06e238ac36e8bd086230c4418a94b51bda23c433f83270ec61d7c30487190e621dd4466938118560cb66ef93d516350c5618a8d9b063334e459c43158cfe52d4193875f0e320c5464d8147192a30846b592a30892196400843158cfe13cc64d81472b421dd2188c58505bf17142cc82df0e620c9c44c83730ec60e8c300970b12aa4b1c2a242dfad120402132c0330d62199433b826485b7389c1e98dc682c70ddcb85969d02c508b60a5822c84cb099424a42d187460e8418f836c837f08740df977b311d041e73e8bc7020e16941d1801b266d0aa644c832706e64cd43b183b509250a0e39e81e084e3051c9e28a690aea107c668425d828e4f145348575083e33642c48cf882c70ddc15d8163180108c668084a31a85089e73e8230815f39f4057892c82c7058c0748226846320bc4bb821381c65422108c63b2119078635081e083a737940e992d884070db40ea41f9979e0dc4665403d807a214c54041f196122c447358ac483a70d6c2fa417b99d634a497a8b0882df080c846415f98ea128c631413d827a12f488f818d201d04f625e9186826f0c7c47741319c665cfc6d04101806649d2079c70b0ebd03b601997be81930dbc0f8409b86ae08c204cc11d0631025e1a982a880df06e403740598b360b42025c9af11c900e6343833280673d3c01c80510066013c02c85b9035500ce01c8033012e013c00980950095016601c8d4d00b20b7c02380450086173c7a58e9f18361ca479e409780b20b7c02380430e2217342e784ef12ba3a6c5118a17143218347a9404b806600e402c80651f8e09c2019c05900720b7c023804500861c442e7803309de012c2db8e9b1b89012e01c80330e2213bc028805500b2247a019c5ad00b200e416f85ab00aa09740258b8b008e01145c480328097353402c82df008e010c2e685cf143e298c53c8d13187d00e601c8f54801704fc00540398cbe1c1c025878500721602025c03900b2019201cc0390b5a3d5201cc13d009600e432f870702621e1201cc04b00720d0406440398096197c383878500720c0445a40398af605eca9e972d00b2026c030806308ee040404b957901da166c09b802f0b9e17440798b8b118628bc1a1803901320bfc779937f119211bc1f48ed51cfe057c75840998cbe1c1c3c2809901365cb433387130b9e174c1c3944501f1012e02586670b5e1e3c0e94131872a0e5c079404b8262012c73e804b24ae55e44c4404b809605bc338927302ad05be18a804b809604c636785848097012c5e380c99cfa0324079c0590cce173432f85cf0dd219046dc404b8b8a016433385cd0cbe173c2c2804b2d8a1ba43208b8b013a055a025c6710e26012c5c4839305e205ba025c437012e03b42cd8059026e0ec433385cd0cbe173c374864117161304afd813101e60bfc0fc804b007a298444b8efe809701642e785cd0cce197c37486411716040409b802f009620b425f8f4281e71c4438980f3074d00ce09b83b10b9a173c5e08032809b1564026416f86da0e241a6413d8b563d52098c7110e1a1734383821105b6181a080c2831dae031c76640ed826e0fec1fe8f3e812f58cc76c405986220cb402c813d27de0cb402c813d06225384333865f0dd2016419683110b9a173c38394991506) (ReplayFast.packedGroup 6 0x242c632423187b20b3c01281570af6051c9f492a106f61b1c0bf8271077208c45f58ce7199e12dc66d43b998a6318429e8c54859f0f6495093e902ae15ec1bd86c7004a051c0bf827110ce212c16783b9046313b4436934710ce200c1de865711ee08c422443bd958214f455c43b9804a2b5c5588e6b15950b3e0a3802502be2adc5838aed096e2bea118c7450c85057e20f8c8116ae3194352809f27ce29a204dc163013609742bd815f0d26328c6bc8145163624a41ab821f09622aac615415f859e15ec0af8c6315d6087c2768767313a0094a978bfb1a3203f422482a7133e205ca748d0d0ffa34520afc2cf028e15ecb9a8867109613b4c4e80252a5e08c407e850702be219c4018adb167a1f8432b4231804a6274b9a88691066107c562808f0d1e390c31c823118790b3e2bd8c8719d61a4c584989d045a0d5c10f810d02b2305c34f8449050e1cd440c86e9093a0f0a12ec19102c508c634992990e6a05ec1a7892b1f1a1404a75417ba5fe5bd41e2415f811e24c204dc1630af6026c2d6819102be055c0128d191a0233ac0a3984d19f25b440ae836b1421057e0af81571b3637b466381472e6a21b49a3817b06d6312459c821f089107e61ab8b1882f75b440ae415f82ae00940af8df11af2328c0a283e102f60dac615810f1a6e24a407e8f6882f737c424e929902ba377c043976f0776237a0afc68102ae12740128147083e057cb68815d06d654bc0bd84ed2e6a21a443388331096200c222808f15b62b1432a80fd111505ee40f8b0882bf00941de409b8af60ee40ab809a819b0c7c161409b83f2171404d8d0118c60de412e886d15d64d1c10f844917f60dac946409b83f209342e2809b1b3637b46638a8f151609740a384ed10d220cc3f38b3906ae087cc59808f021a2304a759269018e03eca23409b8b8a0efc340809b1af2328c3b4814507c2162458d82311a86087c75992f30d461074944409b877e051c20f857510d2219c419884b1006026c38f972902be0b3c1349829158a195447b80fd0199057e27683d1192a2b6c2c4815f1181026e643817b1612162404d8d6a877f00942608df1077b367c66582cf167907e62e281f91a02318c5bb8ceb028e0dc4a6c886d268e17ec57541f983f20ef45e58d9b1bda331c125825d09da0884ba6834f00724a6470c43bd8d020efc35283c11af2328c3b4814504420f842c48231077a350a1f0c7691b5e620429e94091d6e377c25698828783051c20f857510d2219c436884b268e1a9434083c1190e0f4464a858902be323463a43d1a89e39ac65c982917cd0f0611088a30dfe09fa1dfcbad17322da41678aae83f300940fc84c0877b027c20e8eb3106d07e66f88d191b3e2f3c6658147083e07e434084ed0d4a088447a975287730d9c2bd94fb06e64c0ca9e954d11e50ec6a1887d4874f26dc3b14163812e16b42c28457059639f44d196bf074e39f4074816311e50e9e3ea807b074e05521d7c9a31cfa0b8a1d3c0e3059503564f883a4806700cc06a42c380660b0a15ec033057909560198254871b00ccbe34077806601da094c03302510e1e019870084f300cc13c437d8066135a1b4c03330490d16019965c868700cc3fc42638066098a1a0c0330dcd0cde01989ee866b00cc4bf43338066261a12bc03304ad0cb60199726862b00cc50a431180665e1a17bc0332d790b7e01996ae85b700ccb5a428380662522078c03301e1097e0199652844f00cc17b422580664b02105c0332af9080e019845e83e300ccac041d98066561203fc03300fd074e01992c8837f00cc95f41bb8066249a0d6c0330cf1067e01987168303051c534416382aa521c03d88b281470aec1b9844107460c24185811110c9025e0c080a3012e17140ab858b0b1a067c6bb8dad02c637bc29e92a106f605fa0cfc5c502ae162c2c6819f02c64a84b4e837b037605fc29e81ac82ff05fc43e86d283772eac64f81bb098106b66d48b9b037632220cfcc79028a058c25092a12d3a2e346fa8d728303025c098c3810261058e1bd94b5062904c6b8582bb070227e49508c01269622bc07c844b03dd02be95092e718020e0415d86b52dea22bc10581308147051c04b85c50b1a162c0c080a310d2219c436883b111a212c9a380af02c64a84b4e95bd06f6067c0d6983d05b606fc6e18d691b7a324cbca84ed0e7a195c0ec97e3183d06fe1e98ad31b260cdcc1b8232835b2f345e48bc3312a0a0a0cfcd5b033e145c0d6419f98e62e1c29083368303025c2e28181033e5a742c5858d028e4a84ade837b0f22074c534886910d620ec46781bf294e60845698b63191e0f4cc1e41bf828e06fa0e9c14703a631bc5c1835b3039074e0a381d306b64a8c2ef8b81170a2dec1e88b7883a731c45698c6507a2319a0dfca6910d6233c0e941bb8cfe26320cfc5c502c7162c0b14181812e02be2e2858d296a4a842c5816302ae02bc1014131944e1d8a051ca6929b2349a04bc585014636840988e331be6025c2e285891abe051c21192a710d221b43f79347030233340cf831f037638c4c2b8bd1013e1aac19b8371044223a412f41bb8d4624dc59f419f90ce200c6d0871f09da313c447865711ee03363a280cc8303526c44781808263028c6f980971b42531c2858c4f1abe4a9c4349381064e1d8c3af86090e62387c9ea8b3e820f))))) (q (q (q (ReplayFast.packedGroup 6 0xd142d5815b09860a5ca4383c6817b0c9c05e8225006218cc10785b9124502f602880450032010c11280310c66134c34a80bd041e0c34491966f0ea60aec15981090b5609e414b40bd8082089426980bd0e9a005400c8043006218cc34a84371eae1b042cd87430eb21d5419085c5062259bc093811f044e143c3188553096908961128325065d089e3aa8015003213f411392250b310c961128045002a0064020804301ee00c43198f570ab259a4b15830d05765db419285ab00b90c9626986952e560cb4456422580625aa426980f70c7e0f2404b85592cd2017c7ab82250ea6034c3198345074a5a6419292bb07f20c3204bc0970b8d0f26b5489d713aa025a07bc2f501ee22b4018863309a6006419785b92cde5caa197c327041d03de018863d0c7e0cbc4e883c90ab259a41c880f6879356ac197c0310ea61d5417a820f808601143cd403189a66144331803111620cbc17a820e865f014402980551909083ec2884d30cc600c445885c70ac6158410780531909083ec2884d30062171c2b0866311621a5423180d313aa083cb6683c9003e4f4210acc07185639a460b4031842a1d8c269832f0061085626986950dc661442b185610dda0a7c00c8c8508da5b7c1e44031b0a21a5437183d52d521d8c04b821500aa006400b8c85065611b401883c887ab0e64a0943d18d7a1e421e2cd971c050f0604d85c080e3052403883b0877f4eac1a241638b5e16ac0b143bd80864eca1d8cd85076231ec11e83ad95fe36141d88c7b075a57646bf43ad877a2e3c1448d8306c60efc60683b118f636141bb821d094a5bb44668d7b0fce21fcba2825305ae337c0e086090d325b3400095c707590efe1d8983f18f50ef69508d8487630ec46c243b9809a52d21d8d6e325422e3cace86bb0d6a347c6be85cb029e35b21d6c14900e2347c466888d02920dccc1f80011082052403883ad2ad2358cc318d7c875b0524038823d1b060ddc4f5966110a2347c4fa86a315fe0d7c000956929ae35f447583538512213a168d29904d107d667c80c385a233dc11e8c5503ea33b44d383d925424fa45f68b6f19a20d4c06142d199f20b44173c2e706f65674bf182b3063e04b43ce42d1875a33cc33f82d118aa2fb467c981525422dba1d6cbed19f20b4462a82a7244a0dbca4e8cec85a333e416895d919e50b460fa8cf906ee4d2c67882d119ea1844ba78cd10d465b94950834f16de236457042d1815e33e20a6c35b2546087c1ea833910d605320faccef03ea33dc0d08ced0b06051c1d68c5502ae0b448ad911d0716175a1d6c3ad06ee45521d6c1f50b0617a2130c2a7043e32ea0b9c173026d07d667c8199804a0f640cbc0012d3d046e0e08088815f02ac05740c388461aac04f8b3704420dc40a881970466206440d857901861fbc41d87d109ee0984c1e8479033207d41fa811a874f50642bd84d3115a1cd4491972b0dd61ab4b378413003e191c0308094866f1a4c3b594190af622b439a832d12450c0e50489c50dd10bf62ae804d0abe24ea171d2c306d90b461ad814b2271028e002832b296a1d742af87ac8047000c011809b0127155c2ad89c48047026c3b8800300460b8c2db88230aae16ac18188ad0d5a0b4415d837301465c2c97c80f925fe508c0748093004d0b4645686690ee2055c16889a30a3e0bf41be87f0864b0e94368836c86071dc42c242e392421612011c39b05360c8c1928a092642008c375956d01350b3e0ab916104e305140a38ca284cf04cc1d6856b28ee1064331425d8b56026a125c51d22c1008e14d932106f207b44df40038136008c47185b70b561dc42c2824b04ba20a497f87d507ae50c4a0a8285000509761b992f9266a04f411780a8849716ac0ab89a3025a0b8a0ecc3b11345008e0ec809b0ac2158c193825d0b565a7c2ac85b70ee2008c12582671af2321c5cc835b303d099e1338ca31a722b6a133c67f064e09743be8145118a4c5c4c68ba3131a4f145d6424b998e092c6cd8bcb06b608844878dec80470c9c3b783732d3222641d1834529c60454432873125f2008c069962b05e6161212ec9dd148d07e6abc92e880070fac00141d98136158c0ec862903f2158437641f98b6e136c26c83a683b3026c2db85610ac62714376875907460e947ab833727320dcc0ec81f9056611ec118c4a7061907e63b8836c83c71a4413386251f1218d43df41c98d561eaa0c9c6b728d257141f2950d09f627020bfc1510e4a0a9c1aa87750022231432c94b682bf1a94181409b82c6026c12e969d02be15ec0bf8c5719ba1da40128cff07b256f43638bef19fa1ef4676417f82be055c0e4814503c64a849f48145004a0f64ade837b0d8e05fc0fc853d18322e6c6d48d2b1b4e0d4c0c941f9898207e469f8bab1852378c0c9c681083a064a0f1d2a127d235cc68e8b8d2d3e0dec25183710b5a44fa0e4cc9d004a327c9f495bd0d8e31a45698c89083a11d20afc1570af608c40af83d90392051c01281e3043e09c45fb868327d256f45f4883f17e909c610f81472fb611220f1d3e925420dec36383b902fd07260a38c5317d6087c224881b10d64f145348cdb04e6333a0afc23107b2057c116869f2b39057e0a3808f0d1e107c0af84ed2e6a21a44198445093a17142c68a1317c207245ea415f828e32040f193e902bd078eb8081e318ee) (ReplayFast.packedGroup 6 0x4b32069c899064e5a6473e8067004e04bc1b982bb301e0e740698069041a39940268d650ace26d42dc85b30109034eb4c8027025e226419383730576034c1a683b50cda07bc12882251cc9034e0978973018a1d8c12894b280cf0c9c1b99699004e0aec0338d65056a5a8444c820512e6526415080cb1a9e52ca033c34d068e0e5c4114027ad3222641938373073e0e8c1048067004e399402680d307360a8430e86f901d5034e0138373064e0e7c732804d00ce5a64a4d929111320e8c10481df018a034ca71842883bf0dcc193839f004e3994026889907460824b4c928b054620a499a402780ce0c9c1b9839f2d321dbc013804d03e20452013c32706e60e8c44c806703be5a64104802505761dbcb53809710b20aa43b082a3266a09b40f480e9279e1604232869d05ee4bfc01342a98ede0aec19396a710b222641b983a300ce077c30089552d32526c9488025172e034c9a581eb0bfe10a40748265012e5a9c28294e283bf0a840ef406791320c9c1b983a304125a64033805f02664eac3b1873105920aa41cd96a129650b2610482a303da191207dc13303c102f67328327082a02f41cf40f7839e52d2077c2db098a03dc07d82f28027004c077411d8026047212ec01304b90b1600983c0812f004c04b411f8026047a029c01300a50b06009885082c7004c0b140238026008a15ac01305f9028e00980a283c7004c0f140938026024a14bc0130605000e00980028137004c04d42798026127a132c013110509460098626849f004c21c423f802618da11ec01308f9081600982f483c3004c4d441df80261eb2004c013001106ce00984d08327004c504414d802627ca078c0132501037e00989e2818b004c4ea40bd8026273a035c0131395014600989c4804f004c013404f802601aa021c0f10189010638d867f25ae232c43788cd10fe22342e586a10c22214c3cc873d261e5e3402080df0d9604ac20d96d311221f7412781b303bd0106350861103c257243654017afc6129c41c401582960532009cfc700a2013c00981ab0179004e0c98017002a004c2d782b502aa010402182f9071626b200bc013002a055400b41f78b6616e492541cf84ae0bba0c9cfc70179005e0208043002e44440c49160817b010405e41538d4661ba077c0ef0582054a0b5c7150e1e0c7c12b82f082cf50a4985820d0d6e5e7ca878443003213ec2ad861a822350a4985820d077a044423e819282531cb4bdb40fb8bce099203cc12917c6051460a8c292fb630a49a2816b189601e43c4834f0252059c5f1407982522f8c0a28079187605ac6258c2901f605242bd8c1517f25cd401c886d268e059e59b8167189903ee094815717c605142cd80ed8002458203cc16b189604a45f1896912da1cd494c834f028a03b45fc94191852055c60a814900020714a6d80fb034221b488f87cb072e0e544028177225a44cc8ab80bf00f103b6560812917c605140b58c4b268a30a404784370ed608b40ab869f01da3e520b5cc29189a059c626812917c60dc4ace837b2d3a1aec6018f2d098219fc0a7412982520004b4f8c4c825331340948167a5422d32094c3772e9e300c04f8519183a4d2c62083d30d4e13fc614411d8b5e0972082c6bf2775037e10082050d9902668c4894522910156094836880a71dac3498314808f0efc18e4045af521d8a017c47b296a3d5c12b4019a62610ca00bc05100aa014c0278c7d003240447b38051002a005c082816b1fd1005e00b831f205d00667b38017205e011400a80191fd250ac17082dd203640d411f8399071e038413d825111b9006600b902f072a05c481a4017808a40840218ff5023a07dc00c8017056a3fa43e080de802f005c02982c5005e073c80d402f858a08f200cc0431fea011c82a851120b6143c39b816701320b140218313008a00643a1830d294a1c2c7f4875d059a00bc80d9547209902660b380431fea011c82a851120b6143c82b8737008e41541fa8043008a0c4c1878ff5204207dc08e82e90e860264186880f0566235414b8894805f415c021804506260c3c7fa804720aa40840fb811d05d200bc13c8099101e59f414bc3cb11b60e44808427980860c4c022830d0566004c00c8279059221e480d4279a06a08f41fc901a847b014400a830482cf011c82a80431fea144482d805500a2143c83085b10acd056eb28804d25150386070917102ce08f442280cb02b6612cabc844c847b477c8ee827901c245c40b3815b02ae16042bf8367047a00949fa8593100a1faa13cc0e122e2059c8808821204e063c11391ce844b1874301416782b604bc0b393ef23a9088e026822282cf04bc0ad81ab02ce0e2c8e78225225e032c0c6902682cf089489791cb0d72059c85642258d7242b4097815b1aa23ebc11291c7072a05c48e54225825e056c6a88faf12e6032ca4c80c11aca1ae48568225044f0dcc0ab422586260ba40158f0923be592411291d9234e10ec093c401024d089616188ec841f105c286415b82b645c4070c19b01c220c441e95790426121a070c19b01c239f4481950b090d0386074819b01c2240a0add1df0b5e4772093c2cd0bb9047e0d481a700d5041e259877481ef1a54358832d124102f6021892c806302f411280310c7a18fc31984d3020e1a54b548f5701ee0f2404b805f0ab21d4c3ac82571246)) (q (ReplayFast.packedGroup 6 0x203c1b086fb00de14043a282d280df27845db86ee8083071402c81590182175407e8191198e332c13881570c3201042bd907b22ba5d8c0844041999613b41728cae807b00f40c8827100b2331c060803d0d361dac0e285d515b6072c0208c7508561afc0d681b9004a332c30c837900de19040ab912880df5554b8284e526265d8c36e81d30229010602c8159038a00f46638adb008221a4b9c4041a70222840128cca807b071402c803d198e333456d8e2f0c12182cbbf403d80821a1401e81c502b24cd40a1809d00de2be204ec1430d0a0d7c9378e2f002223343048423270235641e6891a80df0274b9c4041807a07140ac8e311abe2cfc99a8143050a5ce4715886927020f3201ec0270d7e07142ea8159039207ac99a837f09f219040d78619007a2cfc0e5806f111e5814850403d8c321d9c223803d095238bc5998b110b1201020d7cb3d1c6606bc71741eb967238c42608e2f0c1a07aa0e4ca05039238c4260830703d713e471241c98baa13e43208581249a18640d741c59892071433e805917ce17540ac83f701820724603819109da574c62741c988560cd4562869b1a72313a0e2c05917ce31245a88191189e2b144c8802700f10166198815702a2056406098930392016407e890d038a07a4591405983920564198815702a203040f48c3503420164012807883d315ec8af41c9b1260cc40ab815106da44f20ced317250e5dc40ce41598baa07240ac41cd918a4c5c94382b08393305c06081911b422c243429443028e38bc4628609262e4f145348d6b1a5250a46ca860b2716366a0d7cd131c51068e27684f4833b13b4ada4125b0be207422440c1818217540ce8159024a2bac4868c62824b17540ce8159018207342ea819d02b20eec34384ed0182068c0ce8adb018204942ea8159035e1d9c0e480251679072634386090c32183459c8b330d261ab4aaa8a7d0a122abc57c849d044207220d7c609039a2c8c0d7824715f207aca1481e9172907ae1d48b1083d31cbc30494291666182c59c8e77009a1d6a0e6c1cb10c506be5849483167d067609280c1032221dc0ce8ceb15d634e468d419d8d0e067427683bb2536068ea2a8b3e833b282c5038b091b42023c0e5814703460e14466819d10661f9cbce82490482087440441258182049467580fd15d6267c7178c630322346a092c2af0182175409283171b4104963958361028e3762060cbfb0d0e305c1dd841f12e225d42e4896f055e4f64431886910ce21ac30481ff080a20cc42588cf087e53bc4b2849d018204943d487d7035e09fc361869f18921424a398c4e835f06bc11a81cc83bf10ac19a40ef81de16520b3c693004a1dacc3086b1099629f4221829f05be0f74323414d829a53cc6138bf7157e30e4276841f028e265cb99414d960a304c6c4835d039646aa089d5212c16026a062cb690226059c5ae80c503be2d9cc4e8b63029a2d642a080ab2b262a844ab8b5283bf077c0b38b5d022605345ac85410b46059c0d08b5c83bf044c38d88730f3e52f455040c582ce2d740a68b5902261d0c062416796d2053417381539682054c0b38b550b1a2da20b3cb5b029a2d640898423028e579c433884b1cd62d5a0a9d8b916b505365b4814d16ba2d6c2c598b8829b166c5b4814d03322d9a0a6cb69022605345b18b5702a62d7447f8ad30a921c6c0b388c716a9059e2c7801882a71b1c5b4414dad3a2da2089cb6516d2044cacf8b5482272d6c5ab92a710d6233cb4e8b630a3600945b341118e120f6c29740fb800a0d12061c0fb0d8233ac0888b6d0226030c1398ccf013e05341d884dd0956415c96791d505122b7a0a6cceb02261b1c061411381f6044c1d88ceb0a1e04445b6814d2b3e333a0a6c6c108de027c25584dd0299044e08993e919d5044e675811319d203ec28780ab02222db4667809f02a6059ca88906102c6417a0b3c0030b8d054e667811116da027c9fc90610b5a417a0a6d0572a2221f4a1187b68227143c675837b0322314c0888b6d06e2009467580fb01564d2c089974f07621d5c907411399ce03ec6718611128504469508cea81f73394b4e8cea81a70034356824f00c20a5a006c6ad09b20032062c56500024fca05ec6c705cd01fe6bc807f18f2055c0a292a106f6241c5c640af904609e4430407f9af25b946bc80af06ce0d946bb95d900fe35ca057c0bd2bb227e40578d72817b0d3c05e8b8d1aea0d9c1bb974f1aee2bf49a58d1d1ae21aacb4e83531ae502f69838d7880ff35e460583b10cfe4a845c68afd051249bc3cf837b0f221aec44f81531a39019e1f2858900ce044429a40678b120f940b3405b8cda1994067807e804f5a6444c832706e60aec3b7802700b6019c1d1820901f61d8cb5396bb029a1b8442c81ed1529019e06c812f041e399420a85bd0445016e0138899064e0dcc2f5839d2d76082405e4027864e0dcc013805b0352035c1ce815b064e1d8c44c806700b61dbc15d96a710b22e5c2ff81eb06e64d2c0138601004a06a4b4c8e7d01a2032c2c080c52d4a359404240c58b2a175c089826480b7019cb4c8027025e2264193874305761dbcc1f8e7d2bf2034ca30933503ca0e5cb4689731aca013c01680c50a1e4e9c1f8876313f621643008761023a1624a0a867b13ca07a402d81de83d356448e2831b23ad077e8f790e5101a) (q (ReplayFast.packedGroup 6 0x3dc002909b07720934314802f865600147ab82b3005e0efc11840f7856603da0bec14b0339059e4d98368811b0dec04641658e12097a0a7c35104c1048e48281e280b719d402d411186f65f8a018c5b70061042615f914281cb0e74006839e811b1db41a14047854202341c4804701a7009c051c02502f1011eb6f8f57000a028c023408dadbe216c193800d073e009c04640979c3e00446f940858d2a118a01fcdeb198a08cc6ab400d81ae0034c258d61262a02141cb80a707320e44b47830f11de57dc9b480d327ea4cc401f972d12aa025c311814f02e23fa40c7906c81a7003406b8399010a0e441cb984b11de57dc0bc4085825e0034a70403f872e4a6401296d4801b00fc042800d007e048c1cb972d25ee05e2042c08507320e4410280e5301e085c9ce8308807f02141cc8391057605f41cb92730cca0e4415d81a707320a7c06994af061100360d3812302120e5c0b28051035a055c006839702460e44042811d0b720e64053842126621c2c3849299053e069c02884c301d604440b3830903de00740de839707321f142dc81230842025c3b592f7086a095401f400d801a1a4c0bc41ad82ca048c1cb981302f310840534165824602141cb8399072205940bc92710e1605f6c07830882f3048c0d38109023a055c15b403f8f761d1c01f4165834e04240b9969f023a10840ab816482e7326c053414f9f8a05c48654123872e0e641c88934817b051c0a28c9e810b0e5c04280a6813b039c89c818d206102160428397013a0e44b8180bd03e62b6c1ad8b3e813b021414a81a7072e0e6494c809c810b0a6c14a81a7072e035c1cc814f25324bdc0129513024602140c8815702121f1404b82fb0e8e1eec4dd92510c810566c498cb90182328a04bc29d00f102160d38397029e042497b951301ae0e4404b85b30f0e055c042414f872e048c2f5842082470e5c053409d85d6040c0109535013904561b680a681cf55e44c980e70e9e032c1bc8d35015103be0a381451939039e3a78e7d138d02de026875e802701ecaf5815725fe004ca3040a7816e029c90192050b5e03ba053c25b01ce55e405340ef822a1604002872f0001039e07380b7220603bc89e81230196062481a4123a406039c25c9204824316ec9f740efadd2039e0739205016e03bc090825d0b8e5b2c12d412181de58140029203022b137c2c040efa27a460405b817d2205039e8c080b7220658e40be913c816f481405b80e90be2055a05bc0b71cfa430c89e89ad130a03444b540b79cfa07544ce88f2813b0ae417640978b723582037c54b134a05940c68f8f02e241ea007c0712d3a009400781471baa02746e8400f80de025c6ea83b10b0213b41398d4b14d2003c433849d1a0a212cc638dfd25ce30cc468972a812f025c1d8899b013b19fc03783b1131a009c64b409780de374404b879326220dbc654822106b608ea04bcdd100de163c6a38a6910da4d1c2ef8027195101be950806f2d3a2ec2037c06f013a025c0cc8bb5195a503ca568000813b19fc03792a1174a0314139814706ee0b045be80e7169101be037809703322ed4a07806b8eda01aa04bc02525422ed2037c7710cfe0d6cb4f858f25422e945be8e69075901ae15e81730001016612988a905ad011608e969e80831a640ef403d86e2108c0a8814f0dfa1bc437b86ff067500c62dd809a802317540608011007a051c0188041000224e2020c5d50182004401e81470062055c360843709a60114020857b066e4bdc1d3892322a25cac00393e107261b5c1cb87b10bce3ffc0bc812303fa44744f2914f016e09d2022d501023a244a020c0c10022134c022803d1936051c0ab804120f6047483e403182ae00c401285811eae03bc8ad404182b203f444781c3180d00f60208191002203042ea803d09a601640d481a700d601bc336882305e6576c209805080df01bc1c8839724d901be26981a900d61bac090966f25fe4be2035d68d046d016600880c10322010401e985709a6175439d81590ede13b41fb85c9012e14e402c802302c62cfc5e8888f081a1a2410e85071abe2384426405989a61dbc34a89131246613c2cc81bf012601ac37581db08c60184a92966e808b5484b058096807b21dc00880c10baa16040008913007901060c8876f002203042ea803101de1604a808877007b00f4b0596050f6226e201ec15921c241d44478685042900460378041007a00940088045188638c2022c041038a01bc0ac84ed0baa0fdc0224011838a01bc344803d00b2056404e835f24de23343f393b70436196410e8011048a031204ec041004a07140378689007a01642ea8159199a38c45e886a5013a382c08a8e2b0e66563c1e64115804a17243448e310d4a087408a8d5f035a1f9443393b7069e5f64a7b41ad804a13b4412885727aa1824b4c97b92852042c1e78dcb0a76145208ac7671d1d027602080c12d5201bc0e2805902b213b42ea83f7008a009c666404581fa072c717926f07661824465831310960112037c04100b2009c56d4041808207140ac806f1c621a14650944280df05640e2803d008201bc7198bcf2dda2cf2037c61900de2f447178aae80df18640378b3f10ee22fa037c6a50c321d9c276867d0baa0fdc4c8947325e262a443888cd11960a34145938110fe212c401886f058e1b2c21289192cfa) (ReplayFast.packedGroup 6 0x1da4275865504562b8a042d89d004a6244000931e80b3064401c80250ed60164c4e80850022021c000814502ae01fc615943901fa455c12b907c810f009400e83a6810b0164c4e814517f6030c07e88e715d5016601c80591a2e021c5fd8145010a2baa043c0591a020dac02c8d170cfa00e430c871d01862bac18f882b06ae03940e0836f0bb65dcc43d40598072009402c8087000a0dac3c58ded1b36090c5024087802237b202cc5d500b260e40084059807218642ea8b1b06ae021c1b58137063e20ac73e81c100b2187c1bc8bac810f30ac0a28085854e228410f8351300900e601c8191004a564c05e8157010a15ec076408580720644ac98157004a02f403c80d301fa41ec07392912c1606d201cc191010e00e40128c61004a327c20f8c83017a5cd44348833010a60a456b8e43196902160128c8300c602f40ab811d00f2044c0424087807200940c8857f00c6318201cc039010e009458c4087812600e4012808f010e60a403f807906ae087c19880bd0961021e01c802509320d5c04340938072009467f4039804a00e4c1486970e6a50f42bf8079023a044c04a80990126030a04cc025305201e494c834f043e1cd434b8025089208b408688190d3e0a1c1e1849d0d8a3a542604095807260a4a1e857f0226047401280790e6a1a5c5838093829605ec042c0fd20f900e601280850126052c01c836b05a22ba408d89588073021401c8093004a01e4153817d108e068c0ee8ae88127087c04284ed004a024c03c890d024a342a049c039010d021601c80251b165bf45838085010f0dac0534085810e01e201cc025034a00e41ab8b0680730d5c0128ae900725da203ec32701c901de0db8207094e0aac0e8401b80365992037c147028a3262036c00d01c101861ab80a680bb08641a5405581920262029d7f508ca0582009c13b0025014623385bb08d5011e20089e901fa58fa009c0532d1a004c00680af071e014c1ca926d02ad004e193805331620e540098001023a1c82009c05302ae011c009805331620e540c892732d82029c05a872102421e5a023c05101b2014cc588395001a015402e80a3014e011c210405d80aa0e5429f80a680ab0e5402a80a70322524a02ac39500aa014406c81a90026014cc58800d064e4b749398677092e029c02e8047a532140c023405d8c261dec05a405580a206a4193800080a30c8c02998b102860e5400681ab009e18743d089bb08120144b22892f00aa034c0c8853f0a990146c58839500a2011ca49929925ee075c0a64055872a066c232892f292615346cc8c13160a262c061401380a60e54009405380a655e41c7805505fe0be202ac05301a201741ca838f069205cc006838f04f6014c068805d072a0d2402a838f00a612ec02e83952d3e058c04e91f2800f09ec003827c80bb014c25d839500a64bdca89405584b20eaa029c395014e0e54a7b832700a65a7421092990d26018402a81aa80a74acc1ca8053071e0174090806e80bb0e54a7b8421253214fc193800d0526140c32081ab2b7a0172029c38f019606ac0298051072a53dc64d805da532015697b815880a74a84ba7951080a30e54053404ba53a270c260404792f605c44a5401f9cfa24b200ec29b053e011c006805300aa012c1c4839300fa01dc049801d02720ccc09681032a4200147a88826803b0074029800d2fd50076150805300aa0144b62800d137a0a84b968095085e1a54025838900a6003414f80550036007400f83930536011c03b85b12c86118cb1595b72e11014609c96c680970154029829f001a012c09c805103c2104420c866300ba0214b96405d80aa0034029805d00950156029829f008e003403e80770b8e1b7c26996d10db2064c02a813d01fe05d414f800d008e01f403b80530b8e064c36f84d32da21b6402a813d01fe0d940b3899280ab00340258653072626cc0a080e900da01520bac8a5136606ea09ec00d008e01f403b80530b8e134cb689605132501f6029924a80bb58e44524053801a011c0ba829b0542014c73e81d880a7014c006829b008e05d4b6296c300ba0e24479405d801a22ca029c00d008e05d4029805d1cfa0034023817500a604f41c481d480a7067414d82a101524b3c00e801b00fa014c2c0419d801a011c0ba829b0542026c049819d071206b40d7805d1d5e02a43fd8604835f0a8473e97172ce20a420d6c19d0712003404d804702ea5b14b1c83c6833b003404d8093000616dc023817505361e540ce96c510525b0cb1c83c707260c041718365111e08420cec13d0be6099c9674175823a01da060c0c11a19058621e80c2822b026c2e340bf818e02fc7e740f78006170a06fc0df0a65035e0d381a9001a08fc37540d38322632403f40c5828e457a031c437310a018c0cd80c500c6066cbf580630336264cc429604818b54f40b04087843e053c3d3824880c7018c8cc80c5010e621449f40c5a3326214c588063010e055c1b3872081235a544e94063886e05d48cc406180c6018406c80d7012100be0178f572dbe009c193802506f203941b694b504ae1fb2017c025004e00bc07b836d01a500beb4e8027004a00bc3148e4f033a2f440628355022900be013802f004a05e61b68178833b009c0628025169e2a7c1ac8114805f3d5c19394b50566073c1dc802e81a7034c07bcf570656)))) (q (q (ReplayFast.packedGroup 6 0xe1a075c38926960e4c00680ff009a0a949a58133124a03aa04fc82f2c920152046c38926960e4c0a487910d760234090804d00e60fb46d98bb11bf6351c1e9809f2072009c1b88ca882434d2c07fc75f0ec61cc410b8b97054503e6006838904960e2400680f90b5222ca07cc389001a021a073c0ab03ee013440240e183164442055c1f72a3d029690a9061031e4442050c01d034e0a043754095849625dc08e85368127039400983a080d70a64052810480670dec19380330745015e035878e802f0dec3b6831f0586005a023c045249500a64c9853707e500860108b07004203fc33f8aad131a2b5c014814901262cf2014c0ff0cfe263456b9587119e1e8c6648b3d008e0ddcb308d8715e9008601086c1012a0a24073836300520284015811d014e03840068057071202ac41796c312ed02aea718536814300840738363012a0a2405380e1001a0e24056824a805300840738363012a0a243608149014e0384032815f001a0ca402b849d076e00a42b6409580422f3a00bd569002d00861bd934b012a0dec01080010f2502561bd8017863e0acc00b9692808f372404a814901160e0402384c1014202540a480a70156022c1c5809b319236aa050c0f906c62c3a023cdc9012a052404592a1263e163408e8d330242011c6d54095812a02845cf409581f2025446292870bbe324446787a31b9204a4141837729ce1852094c59b0002579426083772b8e361c6994095812a03e2079d83f0001028609480a101e63724a6b80652e060002094c37f014103ce0508dc90706022a050cc91161e03e400a8daa81330dec0454095aa462c3a045d2a10043489404c802126961464ba780a1025236a45d48de107a6027c3c980952a22022c079409582560fb404a412ba0aa463c43e942312c1028604c80212e9e34f204cc5192e9e1e4c08e81470132274c8af8d65014103ce64e8ba91a7a0dc42fe40b187461d8c3af841726d900ce1938e6526d203cc1858277041a02c2010c51901565d3c019812901421464055812901161e4c2da974f00664d2c3b68157001a0be473e82632bae1c2c01089ad072a0c24513892e81174d2c28c970b0576022c6004129823a1e4a019c0332a22026a092c065249104865cf809f1a650286050805482374584888818920c1019e73e874e8033019c00c404f883204fc0274119a00e40ec2ce903c804b00940bc4097804a025a01fc025007d044e01283c4821b009443b4109804a16fa081c025292503fe0128b3a81f300946e340ef804a380a076c025188d039e0128e3281b300946e140d3804a2f22068c0251c61032e0128b3e819300946f540c5804a0db2061c025158502fe0128d9c817b00946cc40bb804a160a05ac0250e750246012858480eb411405d920a808f0dbc00e8181028e02644368fff0fa6055ca4381952062066c0b680d529364ac47f14033a7f254442e3402b804a16240b1859b005602842da85b30066011c4ce96e90e41011e050969502ae0dcc4e9403381424bfca43803300ea26741ca87b88067521c0ab833f01425a5417489b30a1e024429496e90066067c009800d04ee47bc07095f9248e02fc100802d025648fc02390e48123521c04840a1816a029ca4380a1141e5fac109882e8143550405040b5869e15c4213854280570094015816301ce224a015c02502c614dc2da800d01c2148c294850f0b3602d49488013247e031c92391ef01ce4394100812b05d200ac02340b59ea20df2051d6f502aa03a4201409d80024852049c9f906ee024a04cd42301cd0256b67811480730c7c01c4093a6960aec60088af02125bd46a281ee8117359407c40878ca2466a024c7770ef21bcc37a864f00920ce2042c1d1055a26aa037c12d026d018e0158119051d018628f837c80b3492c2cd8045804a160201ec001287d00e61bc80e4802309a40088b1a804b00f40128191059d0096022803d00720094502811d00c5011601c859b086e15fc031403d807201140314039832200f401c80590332055c2bd943d00de07a202cc059010a316a02cc05901860184042d43d008b01140cc40618ed22fcc13482a7029e0664ade86c7102e342409481f480b30dacc14959305a2018462d40398072021468380c3007a343434b805915564a645fd834f0bf22baa042c039018600f468687350d2e016494c8aab0f062fec08980fd060205148404039807a016404281910072052c0ab81e8807300f402c8085010e00e40c88157028a009407640398e6a00940c8876b06d600e4584814b06ae281409b81570342082c88a403986d600e4a1c84ed0e3e051409b80f50a0e211c98b8572810f009450280850072090c6c74085810a1cd46ef408580fe0094a0c8a052b26624c58d821f011630aa02cc03d032232e46318735283260a40c8815704e200e40128caf0002068488f8805190e50e48ab403d832200f402c8c6319460214c438010810b06446518039195e090c643405980b200e40cc8c572d3a4fa4ade86c718be314456981f50c32258a02cc1992b26021401c92f70af60d3c0ab92a102a6031464e8bd90f9a2b3201ec1910072009402c969d007a06642bd8157010e03bc8af408782ae175430c95bd0c8205148b1403dad3a0f640cc808717ee19f45f792a127d22d0c01e8be8810f066401c969f0b1607d4061873f054e) (ReplayFast.packedGroup 6 0x35940d8810301e2014a003d335001e000c01a801f0bd60dbc05e803d021a0412001c01f050a17ac99a8007295a0dbc001810f001600f40478015004600c404d80db01a9002e001801f045252b408780270bd60d3c1429335000e0dbc00681f70352028cb8c807b01020794afc80eb0a561a7c08f867f01f2233443f800b093a00c420b840f0d965fd42f68c6c8017007c99a8003045207dc051807b01d600341b781a92e325a3404181a702120dbc29580510ec2270a001c01f004e4cd497f8285000e52b41b7800b000600340fb81a9002635940d880a5023e5054263804b013201040844003803e001c99a94ad00060054b62804c802b4cd4a56808f0099002e99a801d01d600dc0f280b1002a0b1406a800b01ed00560d381a92d2a08f400a80ec803f4cd42f5836f004e5c2c02c94ad001e000401a801f0b25016602c8070809b581499c401f8d7e01540268105010216a424680de800f52b41b7800f266a001c006801331625a3400f85a9128e0414476803510222724061401fa95a0382003d4ad266a581499a8079003e001c3a194ad00f200041b793350bd600f405f4079a66a0dbc2f5803d011e01e404580bf810e16a440a408faaf22674047407986de4cd42f580d5007b01541c996c501ea5fac2d4811d1165001e1b794ad2e1600f405e80072dae01e205ed4ad266a0dbcaf7842701c6026c0aa807b01fd01e6a56803d004e01e42f59335000e0e4cb6297eb023a2722003c02704520a1499a836f017e00dc13d80072e32033c05e40bfa95a0dbc01e802700f24cd4085808f021a05bc07e80be821b55e4045408f801e041401a808e82170bfc06a403d807a52b42f5933502920434085403da95a17ac99a859b007a043602a80a8807b166ca56803d021717ac02a9335001e5a644ce85a9020a00d4165403d807a052204fc09f0229040e4978056820316d408e81012e3a5faa080d6cb023a39f42da87a481ff5fac73e882e81f30f9c3ba40ef803a0e8a070c0132bed036e06485a081b3055c02140a7869a199433682290719010e02183730086029c73e83af01b20092021c0a71cfa010cabc82b68087010c8b040a7a2c2038490a83af0716029c08d916102d255e47eb40d9871604da030c133000a01841a240bb81763d42058d3bf01b5007e058801f01a902d601394b50049016e75781332862538ca1180e9133257acb61852500b6633409994e30a4a1fcc030851f24da4a440ad926d009a040400c80b501de02f606c85a080b719b433b947100b6124205bc08f0c5502a695898b101a9023e3ec82d880bf01eca1180bd0151010e90a818d20c100d62ca802b0b3100be3458765028604340478e511f760cf40178035070a05dc6038b512a361f1a017cfc1030e06147b18fd31f02505402f94e3005600bc0214035803a02dc0758375006a5a54afc880a81eb0c3c135882e8143009c000401581420052057c0af002901de03b8014805f00bc00a40d781ae005201fc03f0029008e011801481df048c00a401d803a0052076d477002903ae421801481b70b5400a4037806e005206cc6c109c1034e360895481a3554c00a40cd83260052065c6c10bc903263609558817b133c00a40b78d66005204cc6c10c8101fe265801480af1bac00a404f96122c6c0658a7315d5010e3b7806500020014021400f809e0e04007404f9bfa04c405b40498e1e059201fc01d30a1005e10c804e802b00546cd8057007e012401384c129f2231498b83770262005c00a8147030215cc27482830002571c6914049802a320400b815100ae00fc0e6804880af00fc1b180151609005e03f801580ae005c01f8b39002a37b202bc017007e015cc1f8c49167249bc462931729b637b202bccc7002f005c02b84c0802f1db43a180d106f6005c06680990b36000200bc0d1019200fca078017017a0dc411089a0817b00fcbd380bd1695032606480990b3650e44558c9c81a30dec04c859b28720344069887324bd034e5dc803e81a303243a180990b36159401f8725191e0344424879f287653e407a834f026e14fa068c73f0b3650e442a8873116e15a42cf85a32e46042c0c1849d0336061418986d302320c2c03d87ae819302642cd8743307e02de00093108133032404c80b6819300fc18c8dec817b05440bf8355054e193c3268339103a5c4a055c0ab074902de05b8bb12542381205bc03f163a1a344c68ca9004e01c202bc37b001d00fe05b80ef00ae03640689661034202f401f92a101a502f605b80ef019260fc08180ed022e02f206cc37b01a102de04c80d081170474bf5405781a20dec04580d9001e044c06d8057086202dc24d812502d6080a05bc37b011602da06dc0d106f6022c08880b7801e065a055c01f01c900ce1db8070803f0e24006822703aa057400f826f1d5d003e019800f011602ac19380b181ca01541d140338162003c1e8934b006502c6045805500f9003e007968700fa0c9c38580b6801f1e4c04580450a4601f4045800f244a4d2c06d87df064e02c206dc04d072a4c54a4c81c7016d012e37587630095023638280b70da9015602a80f900e7009c032405581f2019407c8055018a0ee42c9405581f201543a1806480ab0e241e8969d0712023407584c100e61e4407c876d0712003432e866d0cd61aec1a080552d8a01143ef80db123a)) (q (ReplayFast.packedGroup 5 0x40ab4005800a000408e81570051001602a8065004e0c9c01283a3011a001415994b500c20de40cf830d02d6129c3f492ba800f0004012400383ee06a408e802b125e13c40658465087a183c0fa4001b07e000402180a100024be4117837305760254021811d0ede029cb32800a8003000cb4c983f06e6000404e8003307e0dcc0038013256200040fc882e800f000c1b9830f000e03bc41780d30745001e1b98001000e16ec9094007b07e62c4b46800d00060dcc18795f90002001caf5824d03ca01b408f9109236208e4865920b018e0fc401d81fb00c5001e01680e500ea0022001d83f06e60aec00080032d1a62c400983092bf200b4003800f0b5201b490980b900620022007d83f2bf2004c0978373000222240d593ef01660026073806d2362483c17490cb23ca482c0fd8126800f03a42f84003933a39f41b992e90003009c001836f001222ccc1f80070001000e00792730cca4b74001876f05be002447e400f8012001c1b7802700ca021c003802700ca00241b788b30012001c007802700ca000c1b7899900b600ca007c00706ca002405083ae8013001c1b78009001e0e5403e80f2801f0024003836f00e60392004c047000f000c1b780070012003c00881f700865c2c00a833f072a009c1848a27253a008200ac00d307e024a008c007058a0dbc0038043001e002400180110192007a008c36f11660dbc4cc805b2d8624040c286c8801f0024003800306de0074021801506ca02a400783a3058a004402b803f2e3a0062008c13f0086086400b956d019a017c05b899d01b9003e1b780070086000c0d395eb001e538c052400f801e0dbc00a8365002607dc00e800700860cfc97f970b0012000c184807703de289c034805700fe0fa4297870901a2025c001836f002a0074003804306ca004c19f830900ee0024b858a2703ee4bfc0f7806900ae01fc1f4852f0e12034401f80312d1a066c1a781430902041c46787c902ee003c008802f018224a200ac01d01ca0e8404980af28cd00260118015000e000c1b7800909aa06a4266400991661dbc0d38013001203ec0524023802a001c1b78395008622cc1ca85a9010d00660489338802b001c021800306de007caf580a5002a001c1b2804306de000c00f968d2bd6069c006833f0286003c6b283090032079cafc811f07be204457c804f03661e5a00fc0ad074500561b780e4800f001c001836f023a526c01481010b8e027c7578910800f00ac2d781a906de1dbc15d983f0026001c4da80a70017019c17c40079aca57da001c36f001e52b499a801f000600d408e8101005601ac9e78007001a069c0fb80133162) (q (ReplayFast.packedGroup 2 0xe4015806f023a055c0018eaf1125000e003983f000a07dc06c80b5063e0004015806f0b6a04740068137026a0224159810300ba000c06b8084800716d40068002800b000418f80aa800300041b2800501b1000600080c4800b00140738009016a0192004c009000a0e2c08e802b138e575c00d80668013) (ReplayFast.packedGroup 1 0x1c0028001026e04d4001842d27de01241be86610ce602ec02284688007001cc1f80d90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35016 : (runProg 6 (evenMask 217) (s35016,get4 s35016 0) p35016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h63 h64 h78 h79 h86 h91 h96 h106 h109 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35016 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R Z6929 u47 47),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z4581 u106 106),(R (R Z7762 u64 64) u128 128),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),Z5369,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z5847,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),Z3780,(R (R Z7067 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1179,(R Z4707 u63 63),Z1179,Z1179⟩,⟨Z2010,(R Z5547 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2756 53),Z6146,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4165 u86 86),(R (R Z7237 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u91 Z1378 91),(R (R Z5151 u86 86) u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2151,(R (R Z5686 u63 63) u109 109),Z2151,Z2151⟩,⟨(R u57 Z2928 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4385,(R (R Z7452 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R u91 Z1592 91),Z5263,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5771 u106 106),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3204,(R Z6760 u46 46),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R (R Z6970 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z4609,Z7806,(R u53 Z1038 53)⟩,⟨(R u53 Z1883 53),(R Z5389 u63 63),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2683,Z5863,Z2683,Z2683⟩⟩,⟨⟨Z304,Z3828,Z7093,Z304⟩,⟨(R u96 Z1228 96),(R Z5059 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2032,(R Z5564 u109 109),Z2032,Z2032⟩,⟨(R u53 Z2807 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4198,Z7305,(R u4 Z557 4)⟩,⟨(R u91 Z1424 91),(R Z5176 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2220,(R Z5711 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2950 57),Z6562,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4470,(R (R Z7500 u64 64) u128 128),(R u15 (R u14 Z762 14) 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5283,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z5788 u63 63) u106 106),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3333,(R (R Z6792 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R Z7006 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1097,(R (R Z4645 u63 63) u109 109),(R (R (R Z7841 u47 47) u64 64) u128 128),Z1097⟩,⟨(R Z1946 u46 46),Z5409,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2713,Z5978,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z347 4),Z3866,Z7135,(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R Z5085 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,(R Z5580 u63 63),Z2057,Z2057⟩,⟨Z2859,(R Z6282 u47 47),Z2859,Z2859⟩⟩,⟨⟨Z595,Z4257,Z7365,Z595⟩,⟨Z1481,Z5194,Z1481,Z1481⟩,⟨Z2248,(R Z5730 u109 109),Z2248,Z2248⟩,⟨(R u57 Z3013 57),Z6666,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z864,(R Z4510 u63 63),Z7610,Z864⟩,⟨Z1744,Z5303,Z1744,Z1744⟩,⟨(R Z2503 u128 128),Z5811,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3428,(R Z6852 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3730,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1155,Z4679,Z1155,Z1155⟩,⟨Z1970,Z5529,Z1970,Z1970⟩,⟨(R u117 Z2739 117),Z6042,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4126 u86 86),(R (R Z7167 u46 46) u47 47),(R u65 Z415 65)⟩,⟨Z1328,(R Z5129 u86 86),Z1328,Z1328⟩,⟨Z2079,(R Z5666 u106 106),Z2079,Z2079⟩,⟨Z2904,(R (R Z6346 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u14 Z654 14),Z4293,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u14 Z654 14)⟩,⟨(R u14 Z1519 14),Z5230,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2285,(R (R Z5753 u106 106) u109 109),Z2285,Z2285⟩,⟨(R Z3102 u123 123),Z6725,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4553 u106 106),(R (R Z7696 u64 64) u128 128),(R Z941 u27 27)⟩,⟨Z1802,Z5336,Z1802,Z1802⟩,⟨Z2600,(R Z5828 u109 109),Z2600,Z2600⟩,⟨Z3505,Z6895,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z6940,(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R Z4586 u63 63) u106 106),(R Z7783 u46 46),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),(R Z5373 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,(R Z5851 u63 63),Z2666,Z2666⟩⟩,⟨⟨(R u14 Z236 14),Z3786,Z7077,(R u14 Z236 14)⟩,⟨Z1186,Z4715,Z1186,Z1186⟩,⟨Z2018,(R Z5551 u109 109),Z2018,Z2018⟩,⟨(R u53 Z2760 53),Z6162,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4173 u86 86),(R (R Z7264 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R Z5156 u63 63) u86 86) u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2160,Z5693,Z2160,Z2160⟩,⟨(R u121 Z2933 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4395,(R (R Z7460 u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R u96 Z1634 96),(R Z5267 u63 63),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2432,(R Z5775 u106 106),Z2432,Z2432⟩,⟨(R Z3208 u128 128),Z6769,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,Z6985,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4617 u63 63),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u117 Z1064 117)⟩,⟨(R u53 Z1891 53),(R Z5394 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2697,(R Z5867 u63 63),Z2697,Z2697⟩⟩,⟨⟨(R Z328 u79 79),Z3832,(R Z7114 u46 46),(R Z328 u79 79)⟩,⟨(R u57 Z1244 57),(R Z5067 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2036,Z5568,Z2036,Z2036⟩,⟨(R u53 Z2819 53),Z6246,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4217,Z7318,(R u4 Z564 4)⟩,⟨(R u91 Z1429 91),(R Z5180 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2228,(R (R Z5716 u63 63) u106 106),Z2228,Z2228⟩,⟨(R u57 Z2954 57),(R Z6590 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4478,(R Z7518 u46 46),(R u96 Z804 96)⟩,⟨(R u65 Z1689 65),(R Z5288 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5792 u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3351,Z6821,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3708,(R Z7013 u47 47),(R u4 Z153 4)⟩,⟨Z1101,Z4658,(R (R (R Z7847 u47 47) u64 64) u128 128),Z1101⟩,⟨(R Z1950 u46 46),(R Z5414 u63 63),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2717,Z5998,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R Z7142 u47 47),(R u68 Z361 68)⟩,⟨Z1299,(R (R Z5105 u86 86) u106 106),Z1299,Z1299⟩,⟨Z2062,Z5584,Z2062,Z2062⟩,⟨Z2878,(R (R Z6292 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z607 14),Z4270,(R (R Z7369 u64 64) u128 128),(R u14 Z607 14)⟩,⟨Z1497,Z5201,Z1497,Z1497⟩,⟨Z2254,Z5735,Z2254,Z2254⟩,⟨(R Z3073 u64 64),Z6682,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z879,(R Z4521 u109 109),Z7650,Z879⟩,⟨(R Z1762 u106 106),Z5308,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5815 u63 63),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3456,Z6861,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3738,(R Z7049 u46 46),(R u68 Z173 68)⟩,⟨Z1160,Z4683,Z1160,Z1160⟩,⟨Z1974,(R Z5534 u109 109),Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z6078,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4141 u86 86),(R (R Z7172 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1334,(R Z5135 u86 86),Z1334,Z1334⟩,⟨Z2083,(R Z5670 u106 106),Z2083,Z2083⟩,⟨(R Z2909 u128 128),Z6366,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z660 14),Z4301,(R Z7408 u47 47),(R u14 Z660 14)⟩,⟨Z1533,(R Z5234 u63 63),Z1533,Z1533⟩,⟨(R Z2291 u106 106),(R Z5759 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6732,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4561 u106 106),(R Z7724 u47 47),(R u91 Z954 91)⟩,⟨Z1814,Z5352,Z1814,Z1814⟩,⟨Z2607,(R Z5832 u109 109),Z2607,Z2607⟩,⟨Z3533,(R (R Z6900 u64 64) u128 128),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,(R (R Z6945 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R Z4590 u109 109),(R (R Z7791 u46 46) u47 47),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R Z5377 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,Z5855,Z2671,Z2671⟩⟩,⟨⟨Z251,Z3800,(R (R Z7081 u64 64) u128 128),Z251⟩,⟨(R Z1207 u32 32),Z4721,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2024,Z5556,Z2024,Z2024⟩,⟨(R u117 Z2780 117),Z6174,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4181 u86 86),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u91 Z529 91)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5164 u63 63) u86 86),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2198,Z5699,Z2198,Z2198⟩,⟨(R u121 Z2942 121),(R Z6522 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z4406,(R Z7476 u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R u96 Z1640 96),(R Z5271 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5780 u106 106),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z6776 u47 47),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3674,(R Z6997 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4629 u109 109),(R (R Z7822 u64 64) u128 128),(R Z1070 u86 86)⟩,⟨(R u117 Z1909 117),Z5400,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2701,(R Z5871 u63 63),Z2701,Z2701⟩⟩,⟨⟨(R Z333 u79 79),Z3841,Z7123,(R Z333 u79 79)⟩,⟨(R Z1256 u27 27),(R Z5074 u86 86),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2045,Z5572,Z2045,Z2045⟩,⟨(R u117 Z2835 117),Z6266,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4233,Z7343,(R u68 Z580 68)⟩,⟨Z1447,(R Z5184 u86 86),Z1447,Z1447⟩,⟨(R Z2238 u123 123),Z5721,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 Z2974 121),(R Z6618 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4490,(R (R Z7538 u64 64) u128 128),(R u1 Z819 1)⟩,⟨Z1712,Z5294,Z1712,Z1712⟩,⟨Z2485,Z5797,Z2485,Z2485⟩,⟨Z3357,Z6829,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3715,(R Z7018 u46 46),(R u68 Z161 68)⟩,⟨Z1134,Z4666,Z1134,Z1134⟩,⟨Z1959,Z5521,Z1959,Z1959⟩,⟨(R u53 Z2728 53),(R Z6013 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3879,Z7150,(R u68 Z371 68)⟩,⟨Z1310,(R Z5109 u86 86),Z1310,Z1310⟩,⟨Z2067,Z5654,Z2067,Z2067⟩,⟨(R Z2883 u64 64),Z6310,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4278,(R Z7384 u46 46),(R u15 Z615 15)⟩,⟨Z1505,(R Z5207 u63 63),Z1505,Z1505⟩,⟨Z2266,Z5745,Z2266,Z2266⟩,⟨(R Z3078 u64 64),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z913 u86 86),Z4534,(R Z7663 u46 46),(R Z913 u86 86)⟩,⟨Z1771,(R Z5312 u63 63),Z1771,Z1771⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5819 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3465,(R (R Z6877 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z199,Z3758,Z7057,Z199⟩,⟨Z1164,(R Z4690 u63 63),Z1164,Z1164⟩,⟨Z1978,Z5539,Z1978,Z1978⟩,⟨(R u117 Z2748 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4145 u86 86),(R Z7184 u46 46),(R u65 Z431 65)⟩,⟨Z1338,(R Z5142 u86 86),Z1338,Z1338⟩,⟨(R u57 Z2093 57),Z5675,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2916 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4309 u63 63),(R (R Z7433 u64 64) u128 128),(R u14 Z669 14)⟩,⟨(R u15 Z1567 15),(R Z5250 u109 109),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5763 u106 106) u109 109),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3158,Z6738,Z3158,Z3158⟩⟩,⟨⟨Z970,(R Z4569 u106 106),(R (R (R Z7731 u47 47) u64 64) u128 128),Z970⟩,⟨Z1818,Z5356,Z1818,Z1818⟩,⟨Z2613,(R (R Z5836 u63 63) u109 109),Z2613,Z2613⟩,⟨Z3542,(R Z6913 u46 46),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,Z6957,(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z4604,(R Z7800 u47 47),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R Z5382 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2677,(R Z5859 u63 63),Z2677,Z2677⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3808,Z7087,(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R Z4730 u63 63),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2028,(R Z5560 u109 109),Z2028,Z2028⟩,⟨(R u117 Z2785 117),Z6214,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4187 u63 63) u86 86),Z7301,(R u4 Z548 4)⟩,⟨(R Z1418 u27 27),(R (R Z5169 u86 86) u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2213,(R Z5706 u63 63),Z2213,Z2213⟩,⟨Z2946,Z6546,Z2946,Z2946⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4413,(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 Z1649 96),(R (R Z5276 u63 63) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5784 u106 106),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3317,Z6787,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3683,Z7002,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R Z4637 u109 109),(R (R Z7832 u64 64) u128 128),Z1088⟩,⟨Z1925,Z5404,Z1925,Z1925⟩,⟨Z2706,Z5962,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z340 4),Z3860,Z7128,(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R Z5079 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2052,(R Z5576 u63 63),Z2052,Z2052⟩,⟨(R u117 Z2845 117),Z6274,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4245,(R Z7358 u46 46),(R u68 Z587 68)⟩,⟨Z1472,(R (R Z5189 u63 63) u86 86),Z1472,Z1472⟩,⟨Z2242,(R Z5725 u109 109),Z2242,Z2242⟩,⟨(R u121 Z2981 121),(R Z6642 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4501,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1726,Z5298,Z1726,Z1726⟩,⟨Z2493,(R Z5801 u63 63),Z2493,Z2493⟩,⟨Z3382,Z6840,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3721,(R Z7027 u46 46),(R u68 Z165 68)⟩,⟨Z1146,Z4674,Z1146,Z1146⟩,⟨Z1966,Z5525,Z1966,Z1966⟩,⟨(R u53 Z2735 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4121 u86 86),(R (R Z7162 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1319,(R Z5113 u86 86),Z1319,Z1319⟩,⟨Z2073,(R Z5662 u63 63),Z2073,Z2073⟩,⟨Z2895,Z6330,Z2895,Z2895⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4286,(R (R Z7391 u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1509,Z5226,Z1509,Z1509⟩,⟨Z2274,(R Z5749 u63 63),Z2274,Z2274⟩,⟨Z3098,(R (R Z6710 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z917,Z4545,(R (R Z7681 u64 64) u128 128),Z917⟩,⟨Z1790,(R Z5332 u109 109),Z1790,Z1790⟩,⟨Z2581,(R Z5823 u109 109),Z2581,Z2581⟩,⟨Z3491,(R (R Z6883 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3763,Z7063,(R u65 Z208 65)⟩,⟨Z1175,Z4696,Z1175,Z1175⟩,⟨(R Z2001 u47 47),(R (R Z5543 u106 106) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2752 117),Z6122,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4151 u86 86) u106 106),Z7197,(R u14 Z452 14)⟩,⟨(R u91 Z1370 91),(R (R Z5147 u63 63) u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2123 121),(R Z5679 u63 63),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z6418,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4374,(R (R Z7443 u64 64) u128 128),(R (R u14 Z677 14) u46 46)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5258 u106 106),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2321 u47 47),(R (R (R Z5767 u63 63) u106 106) u109 109),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6744 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4575 u106 106),Z7746,(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z5360,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2636,(R Z5842 u63 63),Z2636,Z2636⟩,⟨Z3548,Z6922,Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R (R Z6931 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),(R Z4582 u106 106),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z5370,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2660 u123 123),Z5848,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3782,Z7071,(R u65 Z219 65)⟩,⟨Z1180,(R Z4708 u63 63),Z1180,Z1180⟩,⟨Z2011,(R Z5548 u106 106),Z2011,Z2011⟩,⟨(R u53 Z2757 53),Z6150,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4166 u86 86),(R (R Z7256 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1379 91),(R (R Z5152 u86 86) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2157 u46 46),Z5689,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2929 57),(R Z6482 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4389 u109 109),Z7456,(R u15 Z710 15)⟩,⟨Z1594,Z5264,Z1594,Z1594⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5772 u106 106),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3205 u128 128),(R (R Z6763 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z6976,(R u65 Z32 65)⟩,⟨(R u53 Z1039 53),Z4612,(R Z7808 u46 46),(R u53 Z1039 53)⟩,⟨(R u53 Z1885 53),(R Z5390 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2690,Z5864,Z2690,Z2690⟩⟩,⟨⟨Z310,Z3829,(R (R Z7094 u64 64) u128 128),Z310⟩,⟨(R Z1231 u86 86),(R Z5061 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2033,(R (R Z5565 u63 63) u109 109),Z2033,Z2033⟩,⟨(R u53 Z2809 53),Z6234,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4206,(R (R Z7306 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5177 u63 63) u86 86),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2222,(R Z5713 u106 106),Z2222,Z2222⟩,⟨(R u57 Z2951 57),(R (R Z6566 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4473 u106 106),Z7502,(R u15 Z765 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5284 u63 63),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5789 u109 109),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3337,Z6796,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,Z7007,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R (R Z4646 u63 63) u109 109),(R (R Z7842 u64 64) u128 128),Z1098⟩,⟨Z1947,(R Z5411 u63 63),Z1947,Z1947⟩,⟨Z2714,Z5986,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z351 4),Z3868,(R (R Z7136 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R Z5086 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2058,Z5581,Z2058,Z2058⟩,⟨Z2865,(R Z6284 u47 47),Z2865,Z2865⟩⟩,⟨⟨Z599,Z4258,(R Z7366 u46 46),Z599⟩,⟨Z1487,Z5196,Z1487,Z1487⟩,⟨Z2250,(R (R Z5731 u63 63) u109 109),Z2250,Z2250⟩,⟨Z3052,(R (R Z6670 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z869,(R Z4513 u106 106),(R (R Z7632 u64 64) u128 128),Z869⟩,⟨Z1750,Z5305,Z1750,Z1750⟩,⟨(R Z2504 u128 128),Z5812,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3451,(R Z6853 u47 47),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3733,(R (R Z7036 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1156,Z4680,Z1156,Z1156⟩,⟨Z1971,(R Z5531 u63 63),Z1971,Z1971⟩,⟨(R u117 Z2740 117),Z6050,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4128 u86 86),(R Z7168 u46 46),(R u65 Z418 65)⟩,⟨Z1330,(R (R Z5130 u86 86) u109 109),Z1330,Z1330⟩,⟨Z2080,(R Z5667 u106 106),Z2080,Z2080⟩,⟨(R Z2906 u128 128),Z6350,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u14 Z655 14),Z4294,(R (R Z7397 u64 64) u128 128),(R u14 Z655 14)⟩,⟨(R u14 Z1520 14),Z5231,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2287,(R Z5754 u106 106),Z2287,Z2287⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z6727 u46 46),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4554 u106 106),(R Z7702 u47 47),(R Z942 u27 27)⟩,⟨Z1805,Z5337,Z1805,Z1805⟩,⟨Z2601,(R Z5829 u109 109),Z2601,Z2601⟩,⟨Z3527,(R Z6897 u46 46),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z6941,(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R (R Z4587 u63 63) u106 106),(R (R Z7786 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R (R Z5374 u106 106) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,(R Z5852 u63 63),Z2667,Z2667⟩⟩,⟨⟨(R u14 Z237 14),Z3787,(R Z7078 u46 46),(R u14 Z237 14)⟩,⟨Z1189,(R Z4717 u63 63),Z1189,Z1189⟩,⟨Z2020,Z5552,Z2020,Z2020⟩,⟨(R u53 Z2761 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z493,(R Z4175 u86 86),(R (R Z7282 u64 64) u128 128),Z493⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5159 u86 86),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2161 u46 46),Z5695,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2934 121),Z6494,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4397,(R Z7465 u47 47),(R u15 Z717 15)⟩,⟨(R u96 Z1635 96),(R Z5268 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2433,(R Z5776 u106 106),Z2433,Z2433⟩,⟨Z3209,Z6773,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,(R Z6989 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4619 u63 63),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),(R (R Z5396 u63 63) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2698,(R Z5868 u63 63),Z2698,Z2698⟩⟩,⟨⟨(R Z329 u79 79),Z3833,Z7116,(R Z329 u79 79)⟩,⟨(R u57 Z1245 57),(R Z5069 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2038,Z5569,Z2038,Z2038⟩,⟨(R u53 Z2822 53),Z6250,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4221 u109 109),(R (R Z7319 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u96 Z1433 96),(R Z5181 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2230,(R Z5717 u109 109),Z2230,Z2230⟩,⟨(R u57 Z2955 57),Z6594,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4481 u109 109),(R Z7528 u47 47),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5289 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,(R Z5793 u109 109),Z2481,Z2481⟩,⟨Z3352,(R Z6826 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3710,Z7014,(R u4 Z158 4)⟩,⟨Z1102,Z4662,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z1102⟩,⟨Z1954,Z5415,Z1954,Z1954⟩,⟨Z2718,Z6002,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z365 68),Z3876,(R (R Z7144 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1300,(R Z5106 u86 86),Z1300,Z1300⟩,⟨Z2064,(R Z5585 u63 63),Z2064,Z2064⟩,⟨(R Z2880 u64 64),Z6294,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4273 u106 106),(R Z7373 u46 46),(R u14 Z609 14)⟩,⟨Z1498,Z5204,Z1498,Z1498⟩,⟨Z2256,Z5736,Z2256,Z2256⟩,⟨(R Z3074 u64 64),(R (R Z6686 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z882,(R Z4522 u109 109),(R (R Z7651 u64 64) u128 128),Z882⟩,⟨(R Z1763 u106 106),(R Z5309 u63 63),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5816 u63 63),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3458,(R Z6866 u47 47),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3739,(R Z7050 u47 47),(R u68 Z174 68)⟩,⟨Z1161,Z4685,Z1161,Z1161⟩,⟨Z1975,Z5535,Z1975,Z1975⟩,⟨(R u117 Z2744 117),(R Z6090 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4142 u86 86),Z7173,(R u65 Z427 65)⟩,⟨Z1335,(R (R Z5137 u63 63) u86 86),Z1335,Z1335⟩,⟨(R u57 Z2086 57),(R (R Z5671 u63 63) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2910 u128 128),Z6370,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4302,Z7428,(R u14 Z663 14)⟩,⟨(R u96 Z1539 96),Z5247,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2292 u106 106),(R (R Z5760 u63 63) u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6733,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z958 91),(R Z4564 u106 106),(R (R Z7726 u64 64) u128 128),(R u91 Z958 91)⟩,⟨Z1815,(R Z5353 u106 106),Z1815,Z1815⟩,⟨Z2608,(R Z5833 u109 109),Z2608,Z2608⟩,⟨Z3534,Z6901,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z6949,(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z4597,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R Z5378 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2672,(R Z5856 u63 63),Z2672,Z2672⟩⟩,⟨⟨Z258,Z3801,Z7082,Z258⟩,⟨(R Z1208 u32 32),(R Z4726 u63 63),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2025,Z5557,Z2025,Z2025⟩,⟨(R u117 Z2781 117),Z6178,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4182 u86 86),(R (R Z7292 u64 64) u128 128),(R u91 Z535 91)⟩,⟨Z1394,(R (R Z5165 u86 86) u109 109),Z1394,Z1394⟩,⟨(R Z2210 u47 47),Z5700,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2943 121),Z6526,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4407,(R (R Z7478 u64 64) u128 128),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 Z1643 96),(R Z5273 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5781 u106 106),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R (R Z3260 u123 123) u128 128),Z6777,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,Z6999,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1077,(R Z4630 u109 109),(R (R Z7826 u64 64) u128 128),Z1077⟩,⟨(R u117 Z1913 117),Z5401,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2703,(R Z5872 u63 63),Z2703,Z2703⟩⟩,⟨⟨Z334,Z3854,(R Z7124 u46 46),Z334⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5076 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2046,Z5573,Z2046,Z2046⟩,⟨(R u117 Z2836 117),Z6269,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4237,(R Z7350 u47 47),(R u68 Z581 68)⟩,⟨Z1469,(R (R Z5186 u63 63) u86 86),Z1469,Z1469⟩,⟨(R Z2239 u123 123),Z5722,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2976 121),Z6623,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4494,(R (R Z7556 u64 64) u128 128),(R u1 Z823 1)⟩,⟨Z1718,Z5295,Z1718,Z1718⟩,⟨Z2487,Z5798,Z2487,Z2487⟩,⟨Z3359,(R Z6836 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3716,Z7020,(R u68 Z162 68)⟩,⟨Z1135,(R Z4670 u63 63),Z1135,Z1135⟩,⟨Z1961,(R Z5522 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2729 53),(R Z6014 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,(R (R Z7151 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1311,(R Z5110 u86 86),Z1311,Z1311⟩,⟨Z2070,Z5656,Z2070,Z2070⟩,⟨(R Z2885 u64 64),Z6314,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4281 u109 109),(R (R Z7387 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨(R u14 Z1506 14),Z5223,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2267,(R Z5746 u63 63),Z2267,Z2267⟩,⟨Z3092,(R Z6702 u47 47),Z3092,Z3092⟩⟩,⟨⟨Z914,Z4537,Z7665,Z914⟩,⟨Z1782,Z5328,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5820 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3467,(R (R Z6878 u46 46) u47 47),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3759,Z7058,(R u65 Z202 65)⟩,⟨Z1165,(R Z4691 u63 63),Z1165,Z1165⟩,⟨Z1984,Z5540,Z1984,Z1984⟩,⟨(R u117 Z2749 117),Z6106,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z436,(R Z4147 u86 86),(R Z7185 u47 47),Z436⟩,⟨Z1339,(R Z5144 u86 86),Z1339,Z1339⟩,⟨(R u57 Z2095 57),Z5676,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z6402,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z4310 u63 63),Z7439,(R (R u14 Z674 14) u46 46)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5251,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5764 u106 106) u109 109),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6740,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4570 u106 106),(R Z7737 u46 46),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z5357,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,(R (R Z5837 u63 63) u109 109),Z2623,Z2623⟩,⟨Z3543,(R Z6914 u47 47),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R (R Z6958 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1023,Z4605,(R (R Z7802 u64 64) u128 128),Z1023⟩,⟨Z1871,Z5386,Z1871,Z1871⟩,⟨Z2678,Z5860,Z2678,Z2678⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3809,Z7088,(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1217 96),(R Z4731 u63 63),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2029,(R Z5561 u109 109),Z2029,Z2029⟩,⟨(R u117 Z2787 117),(R Z6222 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4188 u63 63) u86 86),Z7302,(R u4 Z551 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z5171 u63 63) u86 86) u109 109),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2215 u47 47),(R Z5707 u63 63),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2947 57),Z6550,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z758,Z4414,(R (R (R Z7487 u47 47) u64 64) u128 128),Z758⟩,⟨(R u96 Z1653 96),(R Z5277 u109 109),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2454,(R (R Z5785 u63 63) u106 106),Z2454,Z2454⟩,⟨Z3319,Z6788,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,Z7003,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,(R Z4638 u109 109),Z7835,Z1090⟩,⟨Z1928,Z5405,Z1928,Z1928⟩,⟨Z2707,Z5966,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z341 4),Z3861,Z7132,(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5081 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2053,Z5577,Z2053,Z2053⟩,⟨(R u117 Z2846 117),(R Z6278 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4246,Z7360,(R u68 Z589 68)⟩,⟨Z1473,(R Z5190 u86 86),Z1473,Z1473⟩,⟨Z2243,(R Z5727 u109 109),Z2243,Z2243⟩,⟨(R Z2998 u106 106),Z6646,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u65 Z845 65),Z4502,(R (R Z7577 u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1729,Z5299,Z1729,Z1729⟩,⟨Z2495,Z5802,Z2495,Z2495⟩,⟨Z3422,(R Z6844 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3722,(R (R Z7030 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1151,Z4676,Z1151,Z1151⟩,⟨Z1967,Z5526,Z1967,Z1967⟩,⟨(R u53 Z2736 53),Z6030,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4122 u86 86),(R Z7163 u46 46),(R u68 Z379 68)⟩,⟨Z1325,(R (R Z5114 u63 63) u86 86),Z1325,Z1325⟩,⟨Z2076,(R Z5663 u106 106),Z2076,Z2076⟩,⟨Z2897,(R Z6334 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4289,(R (R Z7392 u46 46) u47 47),(R (R Z650 u78 78) u109 109)⟩,⟨(R u14 Z1510 14),(R Z5227 u109 109),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2275,Z5750,Z2275,Z2275⟩,⟨(R (R Z3099 u123 123) u128 128),Z6713,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z924,(R Z4549 u63 63),(R Z7683 u46 46),Z924⟩,⟨Z1793,Z5333,Z1793,Z1793⟩,⟨Z2582,(R Z5824 u109 109),Z2582,Z2582⟩,⟨Z3495,Z6886,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3775,(R Z7064 u46 46),(R u65 Z212 65)⟩,⟨Z1176,Z4701,Z1176,Z1176⟩,⟨(R Z2003 u47 47),(R Z5544 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2753,Z6126,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z453 14),(R Z4154 u86 86),(R Z7198 u46 46),(R u14 Z453 14)⟩,⟨(R u91 Z1372 91),(R (R Z5148 u86 86) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2125 121),(R Z5680 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z6422,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4377,(R Z7449 u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5259,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2388,(R Z5768 u106 106),Z2388,Z2388⟩,⟨(R Z3183 u46 46),(R Z6745 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4577 u106 106),(R (R Z7747 u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z5362 u63 63),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2637,Z5843,Z2637,Z2637⟩,⟨Z3550,Z6923,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3568,Z6934,(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R Z4583 u106 106),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z5371,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2661 u123 123),(R Z5849 u63 63),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z225,Z3783,Z7072,Z225⟩,⟨Z1181,Z4713,Z1181,Z1181⟩,⟨Z2012,(R Z5549 u106 106),Z2012,Z2012⟩,⟨(R u53 Z2758 53),(R Z6154 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4169 u86 86),Z7260,(R Z490 u106 106)⟩,⟨(R u91 Z1381 91),(R (R Z5153 u86 86) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2158 u46 46),Z5691,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2931 121),Z6486,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4393,(R Z7457 u46 46),(R u15 Z711 15)⟩,⟨(R u91 Z1597 91),Z5265,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z5773 u63 63) u106 106),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3206 u128 128),Z6764,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,Z6980,(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),Z4613,(R Z7809 u47 47),(R u53 Z1041 53)⟩,⟨(R u53 Z1887 53),(R Z5391 u109 109),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2693,(R Z5865 u63 63),Z2693,Z2693⟩⟩,⟨⟨Z317,Z3830,Z7096,Z317⟩,⟨Z1235,(R (R Z5063 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2034,Z5566,Z2034,Z2034⟩,⟨(R u53 Z2810 53),Z6238,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4209,Z7310,(R u4 Z561 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5178 u86 86),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2224,(R Z5714 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2952 57),(R (R Z6568 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4474 u106 106),(R Z7508 u46 46),(R u14 Z773 14)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5285 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5790 u109 109),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3339,(R Z6803 u47 47),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,(R (R Z7008 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1099,(R (R Z4647 u63 63) u109 109),(R Z7844 u46 46),Z1099⟩,⟨(R Z1948 u46 46),Z5412,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2715,Z5990,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z352 4),Z3873,Z7139,(R u4 Z352 4)⟩,⟨Z1288,(R (R Z5087 u63 63) u86 86),Z1288,Z1288⟩,⟨Z2059,Z5582,Z2059,Z2059⟩,⟨Z2869,Z6286,Z2869,Z2869⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4265,(R Z7367 u47 47),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1495,Z5197,Z1495,Z1495⟩,⟨Z2252,Z5733,Z2252,Z2252⟩,⟨Z3062,(R Z6674 u46 46),Z3062,Z3062⟩⟩,⟨⟨Z871,(R Z4514 u106 106),(R Z7639 u46 46),Z871⟩,⟨(R Z1760 u106 106),(R Z5306 u63 63),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2505 u128 128),(R Z5813 u63 63),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3454,(R (R Z6855 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3735,Z7038,(R u68 Z171 68)⟩,⟨Z1157,Z4681,Z1157,Z1157⟩,⟨Z1972,(R Z5532 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2741 117),Z6062,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4133 u86 86),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1332,(R Z5131 u86 86),Z1332,Z1332⟩,⟨Z2081,(R Z5668 u106 106),Z2081,Z2081⟩,⟨(R Z2907 u128 128),Z6358,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u14 Z657 14),Z4298,Z7401,(R u14 Z657 14)⟩,⟨(R u96 Z1527 96),Z5232,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2289 u106 106),(R Z5757 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6728 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4557 u106 106) u109 109),(R (R Z7704 u64 64) u128 128),(R u91 Z948 91)⟩,⟨Z1808,Z5338,Z1808,Z1808⟩,⟨Z2602,(R Z5830 u109 109),Z2602,Z2602⟩,⟨Z3530,(R Z6898 u47 47),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,(R Z6942 u46 46),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R Z4588 u63 63) u106 106),Z7789,(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R Z5375 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,Z5853,Z2668,Z2668⟩⟩,⟨⟨(R u14 Z243 14),Z3789,(R Z7079 u47 47),(R u14 Z243 14)⟩,⟨Z1192,(R Z4718 u63 63),Z1192,Z1192⟩,⟨Z2021,Z5554,Z2021,Z2021⟩,⟨(R u53 Z2762 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4177 u86 86),(R (R Z7287 u46 46) u47 47),(R Z517 u27 27)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5161 u86 86),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2162 u46 46),(R Z5697 u63 63),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2939 121),Z6498,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4398,(R (R Z7467 u64 64) u128 128),(R u15 Z719 15)⟩,⟨(R u96 Z1637 96),(R (R Z5269 u106 106) u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2435,(R Z5777 u106 106),Z2435,Z2435⟩,⟨Z3257,Z6774,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,Z6990,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4625 u109 109),(R (R Z7817 u64 64) u128 128),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z5397,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2699,Z5869,Z2699,Z2699⟩⟩,⟨⟨Z330,Z3837,(R (R Z7117 u64 64) u128 128),Z330⟩,⟨(R u57 Z1253 57),(R Z5070 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2040,Z5570,Z2040,Z2040⟩,⟨(R u117 Z2833 117),Z6253,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4222 u109 109),(R Z7340 u47 47),(R u68 Z574 68)⟩,⟨(R u96 Z1438 96),(R (R Z5182 u63 63) u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2233,Z5719,Z2233,Z2233⟩,⟨(R u57 Z2956 57),(R (R Z6597 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4482 u109 109),(R (R Z7530 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R Z5291 u63 63) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,(R Z5794 u109 109),Z2482,Z2482⟩,⟨Z3353,Z6827,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3712,(R (R Z7015 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1129,Z4664,(R (R (R Z7851 u46 46) u64 64) u128 128),Z1129⟩,⟨Z1955,(R Z5416 u63 63),Z1955,Z1955⟩,⟨(R u53 Z2724 53),Z6006,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,Z7147,(R u68 Z366 68)⟩,⟨Z1302,(R (R Z5107 u86 86) u109 109),Z1302,Z1302⟩,⟨Z2065,(R Z5586 u63 63),Z2065,Z2065⟩,⟨(R Z2881 u64 64),Z6302,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4274 u106 106),(R (R Z7376 u64 64) u128 128),(R u15 Z612 15)⟩,⟨Z1499,Z5205,Z1499,Z1499⟩,⟨Z2258,Z5738,Z2258,Z2258⟩,⟨(R Z3075 u64 64),(R (R Z6690 u46 46) u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z885,Z4529,(R Z7657 u47 47),Z885⟩,⟨(R Z1764 u106 106),Z5310,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5817 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3460,(R Z6871 u47 47),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3741,(R (R Z7052 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1162,Z4686,Z1162,Z1162⟩,⟨Z1976,Z5537,Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z6094,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4143 u86 86),Z7179,(R u65 Z428 65)⟩,⟨Z1336,(R (R Z5138 u86 86) u106 106),Z1336,Z1336⟩,⟨(R u57 Z2089 57),(R Z5672 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2911 u128 128),(R Z6390 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u14 Z664 14),Z4303,(R Z7430 u46 46),(R u14 Z664 14)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5248 u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2293,(R (R Z5761 u106 106) u109 109),Z2293,Z2293⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6734,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4565 u106 106),(R Z7728 u46 46),(R u91 Z961 91)⟩,⟨Z1816,Z5354,Z1816,Z1816⟩,⟨Z2609,(R (R Z5834 u63 63) u109 109),Z2609,Z2609⟩,⟨Z3538,Z6902,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z6952,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z4598,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R Z5379 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2674,Z5857,Z2674,Z2674⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3803,Z7085,(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1213 96),(R Z4727 u63 63),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2026,(R Z5558 u63 63),Z2026,Z2026⟩,⟨(R u117 Z2782 117),Z6182,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4185 u63 63) u86 86),Z7297,(R Z541 u79 79)⟩,⟨Z1410,(R (R Z5166 u86 86) u109 109),Z1410,Z1410⟩,⟨(R Z2211 u47 47),(R Z5701 u63 63),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u121 Z2944 121),(R (R Z6530 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4409,(R (R Z7482 u64 64) u128 128),(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 Z1644 96),(R Z5274 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z5782 u63 63) u106 106),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R Z3261 u128 128),(R (R Z6778 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,(R (R Z7000 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,(R Z4633 u109 109),(R (R (R Z7829 u46 46) u64 64) u128 128),Z1082⟩,⟨(R Z1919 u109 109),(R Z5402 u63 63),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2704,Z5954,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z335 4),Z3858,(R Z7125 u47 47),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R Z5077 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2047,Z5574,Z2047,Z2047⟩,⟨(R u117 Z2843 117),Z6270,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4238,(R (R Z7352 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1470,(R Z5187 u86 86),Z1470,Z1470⟩,⟨(R Z2240 u123 123),Z5723,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 Z2977 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4497,(R Z7562 u46 46),(R u1 Z825 1)⟩,⟨Z1720,Z5296,Z1720,Z1720⟩,⟨Z2489,Z5799,Z2489,Z2489⟩,⟨Z3370,(R (R Z6838 u64 64) u128 128),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3718,(R (R Z7021 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1137,(R Z4672 u63 63),Z1137,Z1137⟩,⟨Z1964,Z5523,Z1964,Z1964⟩,⟨(R u53 Z2731 53),(R Z6018 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3910,(R Z7159 u46 46),(R u68 Z373 68)⟩,⟨Z1313,(R Z5111 u86 86),Z1313,Z1313⟩,⟨Z2071,Z5657,Z2071,Z2071⟩,⟨Z2891,Z6322,Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4282 u109 109),(R Z7388 u46 46),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1507,Z5224,Z1507,Z1507⟩,⟨Z2268,Z5747,Z2268,Z2268⟩,⟨Z3093,(R (R (R Z6706 u47 47) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z915 u86 86),Z4538,(R (R Z7677 u64 64) u128 128),(R Z915 u86 86)⟩,⟨Z1787,Z5329,Z1787,Z1787⟩,⟨Z2560,(R Z5821 u109 109),Z2560,Z2560⟩,⟨Z3488,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3761,Z7059,(R u65 Z206 65)⟩,⟨Z1167,(R Z4692 u63 63),Z1167,Z1167⟩,⟨(R Z1998 u47 47),(R Z5541 u63 63),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2750 117),Z6110,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z440,(R (R Z4149 u86 86) u106 106),(R (R Z7187 u64 64) u128 128),Z440⟩,⟨Z1340,(R Z5145 u86 86),Z1340,Z1340⟩,⟨(R u57 Z2100 57),Z5677,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2918 57),Z6410,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4311 u63 63),(R Z7440 u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u96 Z1581 96),Z5254,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5765 u106 106) u109 109),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3180 u64 64),Z6742,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4573 u106 106),(R (R Z7740 u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z5358,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,Z5838,Z2634,Z2634⟩,⟨Z3546,(R (R Z6916 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3596,Z6964,(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),Z4606,Z7803,(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),Z5387,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2680,(R Z5861 u63 63),Z2680,Z2680⟩⟩,⟨⟨(R u15 Z290 15),Z3823,Z7090,(R u15 Z290 15)⟩,⟨Z1218,(R Z4732 u63 63),Z1218,Z1218⟩,⟨Z2030,(R Z5562 u109 109),Z2030,Z2030⟩,⟨(R Z2805 u86 86),Z6226,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u4 Z554 4),Z4190,(R Z7303 u46 46),(R u4 Z554 4)⟩,⟨(R Z1420 u32 32),(R Z5174 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2216,(R (R Z5709 u106 106) u109 109),Z2216,Z2216⟩,⟨(R u57 Z2948 57),(R Z6554 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4417 u63 63),(R (R Z7488 u64 64) u128 128),(R u15 (R u14 Z759 14) 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5279,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2472,(R Z5786 u106 106),Z2472,Z2472⟩,⟨Z3325,(R Z6789 u46 46),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3686,Z7004,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1091,(R Z4641 u109 109),(R (R Z7836 u64 64) u128 128),Z1091⟩,⟨Z1937,(R Z5407 u63 63),Z1937,Z1937⟩,⟨Z2709,Z5970,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z345 4),Z3862,(R Z7133 u46 46),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5082 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2055,Z5578,Z2055,Z2055⟩,⟨(R u117 Z2847 117),(R Z6280 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4249 u63 63),(R (R Z7361 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1476,(R (R Z5191 u63 63) u86 86),Z1476,Z1476⟩,⟨Z2245,(R Z5728 u109 109),Z2245,Z2245⟩,⟨(R u57 Z3001 57),(R (R Z6650 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4506,(R (R Z7596 u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1734,Z5301,Z1734,Z1734⟩,⟨Z2498,Z5809,Z2498,Z2498⟩,⟨Z3424,(R Z6845 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3727,(R (R Z7031 u46 46) u47 47),(R u68 Z167 68)⟩,⟨Z1152,Z4677,Z1152,Z1152⟩,⟨Z1968,Z5527,Z1968,Z1968⟩,⟨(R u117 Z2737 117),Z6034,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z384,(R Z4124 u86 86),Z7165,Z384⟩,⟨Z1326,(R Z5127 u86 86),Z1326,Z1326⟩,⟨Z2077,(R (R Z5664 u106 106) u109 109),Z2077,Z2077⟩,⟨Z2898,(R Z6336 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4290,(R Z7393 u46 46),(R (R Z651 u79 79) u109 109)⟩,⟨(R u14 Z1517 14),Z5228,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2276,(R Z5751 u63 63),Z2276,Z2276⟩,⟨(R (R Z3100 u123 123) u128 128),Z6716,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z930,(R Z4550 u63 63),(R (R (R Z7684 u46 46) u64 64) u128 128),Z930⟩,⟨Z1796,Z5334,Z1796,Z1796⟩,⟨Z2583,(R Z5825 u109 109),Z2583,Z2583⟩,⟨Z3498,Z6887,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3776,(R Z7065 u47 47),(R u65 Z213 65)⟩,⟨Z1177,Z4702,Z1177,Z1177⟩,⟨Z2007,(R Z5545 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2754 53),Z6130,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4157 u86 86) u109 109),(R Z7199 u47 47),(R u14 Z459 14)⟩,⟨(R u91 Z1373 91),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5682 u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2926 57),(R Z6438 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4381 u106 106),(R Z7450 u47 47),(R u15 Z706 15)⟩,⟨(R u96 Z1588 96),Z5261,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5769 u106 106),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6746,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4578 u106 106),(R (R Z7758 u64 64) u128 128),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R Z5363 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z5845,Z2639,Z2639⟩,⟨Z3555,Z6927,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3569,Z6937,(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z4585 u63 63) u106 106),(R (R Z7768 u64 64) u128 128),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z5372 u63 63),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2665 u123 123),Z5850,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z228,Z3784,Z7076,Z228⟩,⟨Z1182,Z4714,Z1182,Z1182⟩,⟨Z2013,(R (R Z5550 u63 63) u106 106),Z2013,Z2013⟩,⟨(R u53 Z2759 53),(R Z6158 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4171 u86 86),(R Z7262 u47 47),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1384 91),(R (R Z5154 u86 86) u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2159 u46 46),(R Z5692 u63 63),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2932 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4394,(R Z7458 u47 47),(R u15 Z713 15)⟩,⟨(R u96 Z1633 96),Z5266,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5774 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3207 u128 128),Z6768,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R (R Z6981 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z4614,Z7810,(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),(R Z5393 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2694,Z5866,Z2694,Z2694⟩⟩,⟨⟨Z323,Z3831,Z7108,Z323⟩,⟨(R u57 Z1242 57),(R (R Z5065 u86 86) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,Z5567,Z2035,Z2035⟩,⟨(R u53 Z2818 53),Z6242,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4214 u106 106),(R Z7317 u47 47),(R u4 Z563 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5179 u86 86),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2226,(R Z5715 u106 106),Z2226,Z2226⟩,⟨(R u57 Z2953 57),Z6578,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4477,(R (R Z7511 u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R u1 Z1663 1),(R Z5286 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5791 u109 109),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3341,(R (R Z6805 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3707,Z7009,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R (R Z4648 u63 63) u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),Z1100⟩,⟨(R Z1949 u46 46),Z5413,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2716,Z5994,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z353 4),Z3874,(R Z7141 u46 46),(R u4 Z353 4)⟩,⟨Z1290,(R Z5103 u86 86),Z1290,Z1290⟩,⟨Z2061,(R Z5583 u63 63),Z2061,Z2061⟩,⟨Z2871,(R (R Z6290 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4266,Z7368,(R u15 (R u14 Z603 14) 15)⟩,⟨Z1496,(R Z5198 u106 106),Z1496,Z1496⟩,⟨Z2253,Z5734,Z2253,Z2253⟩,⟨Z3072,(R Z6678 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z873,(R Z4515 u106 106),(R (R Z7642 u64 64) u128 128),Z873⟩,⟨Z1761,Z5307,Z1761,Z1761⟩,⟨(R Z2506 u128 128),Z5814,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3455,(R Z6859 u46 46),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3737,Z7048,(R u68 Z172 68)⟩,⟨Z1158,Z4682,Z1158,Z1158⟩,⟨Z1973,Z5533,Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z6074,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4134 u86 86),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1333,(R Z5133 u86 86),Z1333,Z1333⟩,⟨Z2082,(R Z5669 u106 106),Z2082,Z2082⟩,⟨Z2908,Z6362,Z2908,Z2908⟩⟩,⟨⟨(R u14 Z658 14),Z4299,(R Z7407 u46 46),(R u14 Z658 14)⟩,⟨(R u96 Z1530 96),Z5233,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2290 u106 106),(R Z5758 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6730 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4558 u106 106) u109 109),(R (R Z7722 u64 64) u128 128),(R u91 Z952 91)⟩,⟨Z1813,(R Z5339 u63 63),Z1813,Z1813⟩,⟨Z2606,(R (R Z5831 u63 63) u109 109),Z2606,Z2606⟩,⟨Z3531,Z6899,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R Z6943 u47 47),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z4589 u109 109),(R (R Z7790 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),(R Z5376 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2669,Z5854,Z2669,Z2669⟩⟩,⟨⟨(R u14 Z248 14),Z3791,Z7080,(R u14 Z248 14)⟩,⟨(R Z1203 u32 32),(R Z4719 u63 63),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2023,Z5555,Z2023,Z2023⟩,⟨(R u53 Z2763 53),Z6170,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z523,(R Z4178 u86 86),(R (R (R Z7289 u46 46) u64 64) u128 128),Z523⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5162 u86 86),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2189,Z5698,Z2189,Z2189⟩,⟨(R u121 Z2940 121),Z6514,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4405,(R (R Z7473 u64 64) u128 128),(R u15 Z722 15)⟩,⟨(R u96 Z1638 96),(R Z5270 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2444,(R (R Z5778 u63 63) u106 106),Z2444,Z2444⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z6775 u46 46),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3671,(R (R Z6991 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4626 u109 109),Z7821,(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z5399,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2700,(R Z5870 u63 63),Z2700,Z2700⟩⟩,⟨⟨(R Z332 u79 79),Z3840,Z7118,(R Z332 u79 79)⟩,⟨(R u57 Z1254 57),(R (R Z5072 u63 63) u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2044,(R Z5571 u63 63),Z2044,Z2044⟩,⟨(R u117 Z2834 117),Z6254,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4230,(R (R Z7342 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u96 Z1439 96),(R Z5183 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2236 u123 123),Z5720,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 Z2973 121),(R (R Z6600 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4489,(R Z7536 u47 47),(R u1 Z817 1)⟩,⟨Z1706,Z5292,Z1706,Z1706⟩,⟨Z2484,(R (R Z5795 u63 63) u109 109),Z2484,Z2484⟩,⟨Z3355,(R (R Z6828 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3713,Z7017,(R u68 Z160 68)⟩,⟨Z1130,Z4665,(R (R (R Z7852 u47 47) u64 64) u128 128),Z1130⟩,⟨Z1957,(R Z5417 u63 63),Z1957,Z1957⟩,⟨(R u53 Z2725 53),Z6010,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3878,(R Z7148 u46 46),(R u68 Z367 68)⟩,⟨Z1305,(R Z5108 u86 86),Z1305,Z1305⟩,⟨Z2066,(R Z5653 u106 106),Z2066,Z2066⟩,⟨Z2882,Z6306,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z614 15),(R Z4275 u106 106),(R Z7379 u46 46),(R u15 Z614 15)⟩,⟨Z1500,Z5206,Z1500,Z1500⟩,⟨Z2264,Z5744,Z2264,Z2264⟩,⟨(R Z3077 u64 64),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z911 u86 86),Z4530,(R (R Z7659 u64 64) u128 128),(R Z911 u86 86)⟩,⟨Z1765,(R Z5311 u63 63),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5818 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3462,(R (R Z6873 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3756,Z7053,(R u1 Z180 1)⟩,⟨Z1163,(R Z4689 u63 63),Z1163,Z1163⟩,⟨Z1977,Z5538,Z1977,Z1977⟩,⟨(R u117 Z2747 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4144 u86 86),Z7183,(R u65 Z430 65)⟩,⟨Z1337,(R (R Z5140 u86 86) u109 109),Z1337,Z1337⟩,⟨(R u57 Z2091 57),Z5673,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2914 57),Z6394,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4306,(R Z7431 u47 47),(R u14 Z666 14)⟩,⟨Z1553,Z5249,Z1553,Z1553⟩,⟨(R Z2294 u106 106),(R (R Z5762 u106 106) u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6737,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z966,(R Z4566 u106 106),(R (R (R Z7729 u46 46) u64 64) u128 128),Z966⟩,⟨Z1817,(R Z5355 u109 109),Z1817,Z1817⟩,⟨Z2611,(R Z5835 u109 109),Z2611,Z2611⟩,⟨Z3540,Z6908,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,Z6953,(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z4600,(R (R Z7796 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),(R (R Z5381 u63 63) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2675,Z5858,Z2675,Z2675⟩⟩,⟨⟨(R Z277 u86 86),Z3806,Z7086,(R Z277 u86 86)⟩,⟨Z1215,(R Z4729 u63 63),Z1215,Z1215⟩,⟨Z2027,(R Z5559 u109 109),Z2027,Z2027⟩,⟨(R u117 Z2784 117),Z6206,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z546,(R (R Z4186 u63 63) u86 86),Z7298,Z546⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5168 u86 86) u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2212 u47 47),(R Z5704 u63 63),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6542,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4410,(R (R Z7483 u46 46) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u96 Z1646 96),(R Z5275 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2452 u79 79),(R Z5783 u106 106),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R Z3263 u123 123),Z6783,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,Z7001,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R Z4634 u109 109),(R (R (R Z7831 u47 47) u64 64) u128 128),Z1087⟩,⟨Z1924,Z5403,Z1924,Z1924⟩,⟨Z2705,Z5958,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z339 4),Z3859,(R (R Z7127 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R (R Z5078 u86 86) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2050,Z5575,Z2050,Z2050⟩,⟨(R u117 Z2844 117),Z6273,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4242,Z7353,(R u68 Z586 68)⟩,⟨Z1471,(R Z5188 u86 86),Z1471,Z1471⟩,⟨(R Z2241 u123 123),(R Z5724 u63 63),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 Z2979 121),(R (R Z6627 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4498,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1724,(R Z5297 u63 63),Z1724,Z1724⟩,⟨Z2491,Z5800,Z2491,Z2491⟩,⟨Z3373,Z6839,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3719,(R (R Z7026 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1141,Z4673,Z1141,Z1141⟩,⟨Z1965,(R Z5524 u109 109),Z1965,Z1965⟩,⟨(R u53 Z2732 53),Z6022,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3970 u63 63),Z7161,(R u68 Z377 68)⟩,⟨Z1314,(R Z5112 u86 86),Z1314,Z1314⟩,⟨Z2072,Z5659,Z2072,Z2072⟩,⟨Z2892,Z6326,Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4285,(R Z7389 u47 47),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u14 Z1508 14),(R Z5225 u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2273,Z5748,Z2273,Z2273⟩,⟨Z3094,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z916 u86 86),Z4542,(R Z7678 u46 46),(R Z916 u86 86)⟩,⟨Z1789,(R Z5330 u106 106),Z1789,Z1789⟩,⟨Z2576,(R (R Z5822 u63 63) u109 109),Z2576,Z2576⟩,⟨Z3489,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3762,Z7062,(R u65 Z207 65)⟩,⟨Z1169,Z4694,Z1169,Z1169⟩,⟨Z2000,(R Z5542 u106 106),Z2000,Z2000⟩,⟨(R u117 Z2751 117),Z6114,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4150 u86 86) u106 106),Z7193,(R u14 Z446 14)⟩,⟨(R u91 Z1368 91),(R Z5146 u86 86),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2102 57),Z5678,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),Z6414,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4373,(R Z7441 u47 47),(R (R u14 Z676 14) u46 46)⟩,⟨(R u96 Z1583 96),(R Z5257 u63 63),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2320 u46 46),(R (R Z5766 u106 106) u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6743,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4574 u106 106),(R Z7744 u46 46),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z5359,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,Z5839,Z2635,Z2635⟩,⟨Z3547,Z6917,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,Z6969,(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),Z4608,(R Z7805 u47 47),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),Z5388,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2681,(R Z5862 u63 63),Z2681,Z2681⟩⟩,⟨⟨(R u15 Z301 15),Z3827,(R Z7091 u46 46),(R u15 Z301 15)⟩,⟨(R u96 Z1226 96),(R Z5057 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2031,(R Z5563 u109 109),Z2031,Z2031⟩,⟨Z2806,(R (R Z6230 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z555 4),Z4197,(R Z7304 u47 47),(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5175 u86 86),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2219,(R Z5710 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2949 57),(R Z6556 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4418 u63 63),Z7491,(R u15 (R u14 Z760 14) 15)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5282,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5787 u63 63) u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3331,(R Z6790 u47 47),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,(R Z7005 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R Z4643 u109 109),(R (R (R Z7839 u46 46) u64 64) u128 128),Z1093⟩,⟨(R Z1945 u46 46),Z5408,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2710,Z5974,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z346 4),Z3863,(R Z7134 u47 47),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5084 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2056,Z5579,Z2056,Z2056⟩,⟨(R u117 Z2848 117),(R Z6281 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4250 u63 63),Z7364,(R u68 Z592 68)⟩,⟨Z1479,(R (R Z5192 u63 63) u86 86),Z1479,Z1479⟩,⟨Z2246,(R Z5729 u109 109),Z2246,Z2246⟩,⟨(R u57 Z3002 57),Z6654,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z859,(R Z4509 u63 63),(R (R Z7604 u64 64) u128 128),Z859⟩,⟨Z1735,(R Z5302 u63 63),Z1735,Z1735⟩,⟨(R Z2501 u128 128),(R Z5810 u63 63),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3427,(R (R Z6847 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3729,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1153,Z4678,Z1153,Z1153⟩,⟨Z1969,Z5528,Z1969,Z1969⟩,⟨(R u117 Z2738 117),Z6038,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4125 u86 86),(R (R Z7166 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1327,(R (R Z5128 u86 86) u106 106),Z1327,Z1327⟩,⟨Z2078,(R Z5665 u106 106),Z2078,Z2078⟩,⟨Z2901,(R Z6338 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u14 Z653 14),Z4291,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u14 Z653 14)⟩,⟨Z1518,Z5229,Z1518,Z1518⟩,⟨Z2278,(R Z5752 u63 63),Z2278,Z2278⟩,⟨(R (R Z3101 u123 123) u128 128),Z6722,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4551 u63 63),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z938 u27 27)⟩,⟨Z1799,Z5335,Z1799,Z1799⟩,⟨Z2585,(R (R Z5827 u63 63) u109 109),Z2585,Z2585⟩,⟨Z3500,Z6894,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3778,Z7066,(R u65 Z214 65)⟩,⟨Z1178,(R Z4706 u63 63),Z1178,Z1178⟩,⟨Z2008,(R Z5546 u106 106),Z2008,Z2008⟩,⟨(R u53 Z2755 53),Z6142,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z469,(R (R Z4160 u86 86) u109 109),(R (R Z7201 u64 64) u128 128),Z469⟩,⟨(R u91 Z1375 91),(R (R Z5150 u86 86) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2138,(R Z5684 u109 109),Z2138,Z2138⟩,⟨(R u57 Z2927 57),Z6442,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4382 u106 106),Z7451,(R u15 Z707 15)⟩,⟨(R u91 Z1590 91),Z5262,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5770 u106 106),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3203,(R (R Z6747 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z986 4),(R Z4579 u106 106),(R Z7759 u46 46),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z5366,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,(R Z5846 u63 63),Z2646,Z2646⟩,⟨Z3560,(R Z6928 u46 46),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35016 ok35016)
