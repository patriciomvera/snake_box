import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s21335 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412724198492798189612) (lf 155653) (lf 155653)) (node (lf 90673421184014633310388236) (lf 1144046255204139120) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 2072797) (lf 8117288050842128351254) (lf 2072797) (lf 2072797)) (lf 3244321)) (node (node (lf 1646761) (lf 963872586918969402) (lf 1646761) (lf 1646761)) (node (lf 1098979476296319140) (lf 124807321747488) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 62129454227529) (lf 104464342548512) (lf 62129454227529) (lf 62129454227529)) (lf 3408241)) (node (node (lf 963853893275631750) (lf 1135026961187029046) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14430036163) (lf 1044912086343385100) (lf 14430036163) (lf 14430036163)) (lf 16175194287) (lf 117659824857174)) (node (node (lf 99517413499043) (lf 981902374564741206) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794259) (lf 990896381156360206) (lf 1794259) (lf 1794259)) (lf 7986798647) (lf 123154228772960))) (node (node (node (lf 1335431) (lf 1144013273076580398) (lf 1335431) (lf 1335431)) (node (lf 11142328842871013457934) (lf 1022435872064864268) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 53332555800657) (lf 8117360108436166410262) (lf 53332555800657) (lf 53332555800657)) (lf 3424567)) (node (node (lf 9887797105876965343236) (lf 1008923976355545174) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716906541208) (lf 1022418281623388198) (lf 101716906541208) (lf 101716906541208)) (node (lf 893003) (lf 6789194542823244169252) (lf 893003) (lf 893003)) (lf 3416479)) (node (node (lf 14563942553) (lf 1080966172667117626) (lf 14563942553) (lf 14563942553)) (node (lf 13490512069) (lf 8560036924712169029644) (lf 13490512069) (lf 13490512069)) (lf 16175177905) (lf 102263507337270)) (node (node (lf 88859811120682653817520134) (lf 1135024762164019286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 134154915823812) (lf 1044917583901540372) (lf 134154915823812) (lf 134154915823812)) (lf 2072827) (lf 1144040758250029158))) (node (node (node (lf 1613957) (lf 8486466139891008454702) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 124805575901204) (lf 1450033) (lf 1450033)) (node (lf 1892579) (lf 8560226081394077073430) (lf 1892579) (lf 1892579)) (lf 3178821)) (node (node (lf 5435957263) (lf 1144037462735044704) (lf 5435957263) (lf 5435957263)) (node (lf 12819325103) (lf 1022425979412856888) (lf 12819325103) (lf 12819325103)) (node (lf 1958059) (lf 828759092486406192) (lf 1958059) (lf 1958059)) (lf 837764097616855084)) (node (node (lf 14765260954) (lf 1008908579166224442) (lf 14765260954) (lf 14765260954)) (node (lf 44535388921925) (lf 5903633721598635327502) (lf 44535388921925) (lf 44535388921925)) (lf 2007267) (lf 1080966174076698682)) (node (node (lf 7046897705) (lf 9372026973210245202010) (lf 7046897705) (lf 7046897705)) (node (lf 1108003719927611542) (lf 1044926379994693652) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114718399) (lf 98967589847084))) (node (node (node (lf 598041) (lf 9371972905825460846638) (lf 598041) (lf 598041)) (node (lf 11879686289) (lf 1130517865746268182) (lf 11879686289) (lf 11879686289)) (node (lf 57731273252903) (lf 7231862355198526914592) (lf 57731273252903) (lf 57731273252903)) (lf 3277149)) (node (node (lf 7674638256168252850316) (lf 102259682132022) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 13624729795) (lf 1044959921408114758) (lf 13624729795) (lf 13624729795)) (node (lf 8389500973) (lf 8560262128882793775160) (lf 8389500973) (lf 8389500973)) (lf 95666437537838)) (node (node (lf 6509830161) (lf 119854821228620) (lf 6509830161) (lf 6509830161)) (node (lf 1712209) (lf 7674566188674247294990) (lf 1712209) (lf 1712209)) (lf 8121131109) (lf 1080981567239487574)) (node (node (lf 3959775243) (lf 9372081019704308629600) (lf 3959775243) (lf 3959775243)) (node (lf 1126020867820175514) (lf 1044953867785797652) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3227913) (lf 1144008871808253996)))) (node (node (node (node (lf 548871) (lf 8486529189186280128556) (lf 548871) (lf 548871)) (node (lf 130304007577765) (lf 1022399588180606988) (lf 130304007577765) (lf 130304007577765)) (node (lf 8523620439) (lf 747680005542428694) (lf 8523620439) (lf 8523620439)) (lf 3309863)) (node (node (lf 1812045835) (lf 1080966177230815290) (lf 1812045835) (lf 1812045835)) (node (lf 134152768102564) (lf 1022435873407041568) (lf 134152768102564) (lf 134152768102564)) (node (lf 132506789404901) (lf 990896382364319776) (lf 132506789404901) (lf 132506789404901)) (lf 3391859)) (node (node (lf 2214797335) (lf 123153356161078) (lf 2214797335) (lf 2214797335)) (node (lf 8486466154191170060422) (lf 855766401967898636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2089199) (lf 119858848129114)) (node (node (lf 125905692598437) (lf 8486511197877514797142) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430134419) (lf 7969930266636251168782) (lf 14430134419) (lf 14430134419)) (lf 16577781975) (lf 1144037459715145824))) (node (node (node (lf 1597579) (lf 837765193303277614) (lf 1597579) (lf 1597579)) (node (lf 97318524510351) (lf 1022405085873045518) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709890961617) (lf 8560117995003019984918) (lf 123709890961617) (lf 123709890961617)) (lf 3277113)) (node (node (lf 11611021453) (lf 1008926175378800730) (lf 11611021453) (lf 11611021453)) (node (lf 11585104750433446215706) (lf 1022425978204897318) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 811083) (lf 936853187104210980) (lf 811083) (lf 811083)) (lf 3539325)) (node (node (lf 12550627475) (lf 8855401027962940342330) (lf 12550627475) (lf 12550627475)) (node (lf 14027399365) (lf 7674674273965792755724) (lf 14027399365) (lf 14027399365)) (lf 132506789224625) (lf 125353251864630)) (node (node (lf 1035923583082487942) (lf 8855446081551400173658) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48934106587207) (lf 1044919782924828692) (lf 48934106587207) (lf 48934106587207)) (lf 2072701) (lf 1144046255673950320))) (node (node (node (lf 581639) (lf 8855419035764380090414) (lf 581639) (lf 581639)) (node (lf 62125695672361) (lf 15234203668) (lf 62125695672361) (lf 62125695672361)) (node (lf 57731139018789) (lf 8560009910810986151962) (lf 57731139018789) (lf 57731139018789)) (lf 3342661)) (node (node (lf 3288604689) (lf 1135032462503542884) (lf 3288604689) (lf 3288604689)) (node (lf 139650796044462) (lf 15235268668) (lf 139650796044462) (lf 139650796044462)) (node (lf 2056363) (lf 936853187909517360) (lf 2056363) (lf 2056363)) (lf 1008900883457245228)) (node (node (lf 2214813719) (lf 9371981919621785370682) (lf 2214813719) (lf 2214813719)) (node (lf 51132727140365) (lf 855766402102116366) (lf 51132727140365) (lf 51132727140365)) (lf 2023651) (lf 117656670355532)) (node (node (lf 15637749927) (lf 8486529217773582450784) (lf 15637749927) (lf 15637749927)) (node (lf 12691900407449987383320) (lf 891809487940616212) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2089185) (lf 1035926881885274156))) (node (node (node (lf 1253511) (lf 1080959576134516782) (lf 1253511) (lf 1253511)) (node (lf 8855234388183685070992) (lf 1022418280818081818) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076870068535266394310) (lf 7305658338692754096160) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457381)) (node (node (lf 10403111059) (lf 123151745384502) (lf 10403111059) (lf 10403111059)) (node (lf 11953832472922519257092) (lf 5534662810227242549260) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16980484325) (lf 972891881472720976) (lf 16980484325) (lf 16980484325)) (lf 1026916381478387758)) (node (node (lf 1319057) (lf 123153356161100) (lf 1319057) (lf 1319057)) (node (lf 62128917192777) (lf 8560027918612425900046) (lf 62128917192777) (lf 62128917192777)) (lf 16980549813) (lf 1144031962022789206)) (node (node (lf 11611234443) (lf 9298240002412830916708) (lf 11611234443) (lf 11611234443)) (node (lf 53332555817037) (lf 6493947550754970746902) (lf 53332555817037) (lf 53332555817037)) (lf 3195149) (lf 1026915279751970860)))) (node (node (node (node (lf 286739) (lf 9371972904725949218860) (lf 286739) (lf 286739)) (node (lf 1062946280693907620) (lf 1022408384273760268) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 745559) (lf 7674593214670058078230) (lf 745559) (lf 745559)) (lf 3440943)) (node (node (lf 13624254603) (lf 119858847760460) (lf 13624254603) (lf 13624254603)) (node (lf 11437512780695877238806) (lf 1022418281489170468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1080992019110461640) (lf 8560172043696106668064) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408249)) (node (node (lf 3825410069) (lf 1144039658134208566) (lf 3825410069) (lf 3825410069)) (node (lf 5973286983) (lf 855768600991186956) (lf 5973286983) (lf 5973286983)) (lf 62129454063665) (lf 125356406251620)) (node (node (lf 8412490009117514285188) (lf 9371954913417183887446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564352197) (lf 738672804676943892) (lf 14564352197) (lf 14564352197)) (lf 13872496543863466164312) (lf 125353252028516))) (node (node (node (lf 7158066364012550996100) (lf 8855274920576303972398) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 1022418280012775438) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101272273) (lf 882809990636142614) (lf 15101272273) (lf 15101272273)) (lf 3440955)) (node (node (lf 9961448974183116652550) (lf 119858848006234) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015911211163) (lf 1022418282294476848) (lf 105015911211163) (lf 105015911211163)) (node (lf 1958125) (lf 8560118003799113007142) (lf 1958125) (lf 1958125)) (lf 3441023)) (node (node (lf 14698373275) (lf 8486484160886587736122) (lf 14698373275) (lf 14698373275)) (node (lf 15638077641) (lf 8560226075896518934540) (lf 15638077641) (lf 15638077641)) (lf 958547) (lf 139646903238710)) (node (node (lf 3288670247) (lf 8855464095949909688410) (lf 3288670247) (lf 3288670247)) (node (lf 135804250415303) (lf 104464342319124) (lf 135804250415303) (lf 135804250415303)) (lf 14020088513050138345532) (lf 1144052852743716988))) (node (node (node (lf 1630343) (lf 8855446057362144362542) (lf 1630343) (lf 1630343)) (node (lf 11216124826914795094032) (lf 124809065988116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 130307766132933) (lf 7674638252865355120666) (lf 130307766132933) (lf 130307766132933)) (lf 3342673)) (node (node (lf 10805715087) (lf 1135033562015170662) (lf 10805715087) (lf 10805715087)) (node (lf 1564833) (lf 124807724646468) (lf 1564833) (lf 1564833)) (node (lf 7584194661) (lf 8560262124484747264048) (lf 7584194661) (lf 7584194661)) (lf 1026915282100977708)) (node (node (lf 270359) (lf 1144016568390189114) (lf 270359) (lf 270359)) (node (lf 13624729743) (lf 8559964868217642598414) (lf 13624729743) (lf 13624729743)) (lf 2056403) (lf 131950321729612)) (node (node (lf 12416589993) (lf 8855473106447699329120) (lf 12416589993) (lf 12416589993)) (node (lf 15101272265) (lf 1044931877552914452) (lf 15101272265) (lf 15101272265)) (lf 1974497) (lf 94563100704812))) (node (node (node (lf 1253509) (lf 102266661453878) (lf 1253509) (lf 1253509)) (node (lf 12148170915) (lf 1022435873004388378) (lf 12148170915) (lf 12148170915)) (node (lf 1908841) (lf 6789194540624220913696) (lf 1908841) (lf 1908841)) (lf 3424615)) (node (node (lf 14161240211) (lf 1035945568885194806) (lf 14161240211) (lf 14161240211)) (node (lf 15369543875) (lf 855762003921321996) (lf 15369543875) (lf 15369543875)) (node (lf 7584211047) (lf 8560181070686570725444) (lf 7584211047) (lf 7584211047)) (lf 1135002772535476270)) (node (node (lf 11208532131) (lf 1135039055815114828) (lf 11208532131) (lf 11208532131)) (node (lf 16174948553) (lf 7674638246268285353998) (lf 16174948553) (lf 16174948553)) (lf 2023543) (lf 119855693889626)) (node (node (lf 12550758563) (lf 9372081021903331885156) (lf 12550758563) (lf 12550758563)) (node (lf 1567305453124927564) (lf 8559982887014198624278) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 3162383) (lf 8855401020266358947884)))) (node (node (node (node (lf 1204357) (lf 9372026947921477763116) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 124807321583628) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510321697) (lf 855780696290361366) (lf 6510321697) (lf 6510321697)) (lf 3244337)) (node (node (lf 11476885643) (lf 12080578636) (lf 11476885643) (lf 11476885643)) (node (lf 1405154423445192728) (lf 1022425978070679588) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1080992019110232232) (lf 8560181050895361425440) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3187075)) (node (node (lf 5973155865) (lf 139646433427510) (lf 5973155865) (lf 5973155865)) (node (lf 7047028805) (lf 7674566187574735667212) (lf 7047028805) (lf 7047028805)) (lf 13577312604388730732592) (lf 139650057355269)) (node (node (lf 1368103) (lf 9298194958719975735382) (lf 1368103) (lf 1368103)) (node (lf 16443449541) (lf 82467398795284) (lf 16443449541) (lf 16443449541)) (lf 1024123) (lf 1080990363332509798))) (node (node (node (lf 303109) (lf 981880382318805038) (lf 303109) (lf 303109)) (node (lf 8781442908838841073806) (lf 1022431474152505358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1013430876934635680) (lf 7674737329858134196246) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3244349)) (node (node (lf 1187857) (lf 1035951071677956192) (lf 1187857) (lf 1187857)) (node (lf 1126002723126591642) (lf 1022431476434206768) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1941675) (lf 990896382766972966) (lf 1941675) (lf 1941675)) (lf 783720902088310828)) (node (node (lf 14832328845) (lf 9371927876426256826426) (lf 14832328845) (lf 14832328845)) (node (lf 1794251) (lf 720654007852498958) (lf 1794251) (lf 1794251)) (lf 679987) (lf 981886982274367546)) (node (node (lf 3825541157) (lf 9298194960918998990938) (lf 3825541157) (lf 3825541157)) (node (lf 972895731106496662) (lf 1044923081459761172) (lf 972895731106496662) (lf 972895731106496662)) (lf 2089087) (lf 7895990184446622285868))) (node (node (node (lf 204817) (lf 8486529190285791756334) (lf 204817) (lf 204817)) (node (lf 11879702697) (lf 1022413882503069718) (lf 11879702697) (lf 11879702697)) (node (lf 9003074085041039229124) (lf 936853186433122330) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359067)) (node (node (lf 11879456909) (lf 1144046258828066928) (lf 11879456909) (lf 11879456909)) (node (lf 104465954111648) (lf 1022435875822960708) (lf 104465954111648) (lf 104465954111648)) (node (lf 8389501029) (lf 990896383974932536) (lf 8389501029) (lf 8389501029)) (lf 94566926450732)) (node (node (lf 221199) (lf 1144031961552699468) (lf 221199) (lf 221199)) (node (lf 1071971074081079438) (lf 7231817309306648477710) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1728691) (lf 139647037456460)) (node (node (lf 3154485291) (lf 9298240000213807661152) (lf 3154485291) (lf 3154485291)) (node (lf 6107586587) (lf 127550328635412) (lf 6107586587) (lf 6107586587)) (lf 3416479) (lf 1026915279751790636))) (node (node (node (lf 1384593) (lf 125356405981238) (lf 1384593) (lf 1384593)) (node (lf 837768498751226002) (lf 792721501991600160) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66528037642343) (lf 8117360113933724549152) (lf 66528037642343) (lf 66528037642343)) (lf 3391851)) (node (node (lf 151734215417860) (lf 1008926169741606966) (lf 151734215417860) (lf 151734215417860)) (node (lf 12027664485213765386246) (lf 720652908340871180) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927727) (lf 8560280156475442823248) (lf 7449927727) (lf 7449927727)) (lf 12080685110)) (node (node (lf 8338730055520019054755) (lf 1144052852273938508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107619411) (lf 855785093800067086) (lf 6107619411) (lf 6107619411)) (lf 8121147447) (lf 1026943867054456837)) (node (node (lf 33538393350181) (lf 1135033558257041510) (lf 33538393350181) (lf 33538393350181)) (node (lf 1810651) (lf 855771900197208086) (lf 1810651) (lf 1810651)) (lf 3277077) (lf 8412697176895033917484))))) (node (node (node (node (node (lf 90119) (lf 8855446056262632734764) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 9372081028500401651824) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510305367) (lf 8560009908611962896406) (lf 6510305367) (lf 6510305367)) (lf 3195173)) (node (node (lf 7379454317793767374980) (lf 981886985428484154) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134152768102578) (lf 1022424878290599968) (lf 134152768102578) (lf 134152768102578)) (node (lf 62129454227497) (lf 936836688792485920) (lf 62129454227497) (lf 62129454227497)) (lf 3441009)) (node (node (lf 117657945956486) (lf 1144034160575987766) (lf 117657945956486) (lf 117657945956486)) (node (lf 15503777987) (lf 5903633720499123699724) (lf 15503777987) (lf 15503777987)) (lf 17114718439) (lf 119858847760389)) (node (node (lf 125905692565667) (lf 9298140915524447191126) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 1044939576684904462) (lf 1728707) (lf 1728707)) (lf 7986667575) (lf 123154362990688))) (node (node (node (lf 1597575) (lf 963865983540707374) (lf 1597575) (lf 1597575)) (node (lf 11142328842871013425166) (lf 1044959917515800588) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 53332555800609) (lf 8560081966206000955414) (lf 53332555800609) (lf 53332555800609)) (lf 3473719)) (node (node (lf 9887797121270329483268) (lf 1080981570393604182) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1531963) (lf 124805710315558) (lf 1531963) (lf 1531963)) (node (lf 892971) (lf 8560081973902582349860) (lf 892971) (lf 892971)) (lf 3441021)) (node (node (lf 14564139161) (lf 102262635069498) (lf 14564139161) (lf 14564139161)) (node (lf 14027399367) (lf 855780695619272716) (lf 14027399367) (lf 14027399367)) (lf 132507057660081) (lf 8926101558)) (node (node (lf 783718705347707014) (lf 9372081014206750490710) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 134155184259268) (lf 720660604922314772) (lf 134155184259268) (lf 134155184259268)) (lf 2089211) (lf 131950321795184))) (node (node (node (lf 122887) (lf 9298122879135705120814) (lf 122887) (lf 122887)) (node (lf 62125695688749) (lf 124805710135316) (lf 62125695688749) (lf 62125695688749)) (node (lf 1859779) (lf 8560262110191096102934) (lf 1859779) (lf 1859779)) (lf 3195205)) (node (node (lf 2214731789) (lf 1035953270701211748) (lf 2214731789) (lf 2214731789)) (node (lf 17114325179) (lf 1022431476971077688) (lf 17114325179) (lf 17114325179)) (node (lf 1859787) (lf 7674674293757002055728) (lf 1859787) (lf 1859787)) (lf 94566926090284)) (node (node (lf 120957017735308) (lf 9298167921729048674362) (lf 120957017735308) (lf 120957017735308)) (node (lf 51132727140427) (lf 6124994650483552600078) (lf 51132727140427) (lf 51132727140427)) (lf 2007251) (lf 102263507845178)) (node (node (lf 11342766245) (lf 1135026961187274842) (lf 11342766245) (lf 11342766245)) (node (lf 1777753) (lf 828759092217905172) (lf 1777753) (lf 1777753)) (lf 1148555360443678910) (lf 981883686356729900))) (node (node (node (lf 598057) (lf 8855473078959908634670) (lf 598057) (lf 598057)) (node (lf 16174686381) (lf 1044959918186889238) (lf 16174686381) (lf 16174686381)) (node (lf 108203214782563847118798918) (lf 8560027928508030550048) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)) (node (node (lf 1204243) (lf 981886979388424246) (lf 1204243) (lf 1204243)) (node (lf 14161600707) (lf 1022435876628267088) (lf 14161600707) (lf 14161600707)) (node (lf 7315497005) (lf 1044953867785797692) (lf 7315497005) (lf 7315497005)) (lf 837765197128482862)) (node (node (lf 1297089471455625232) (lf 1144034160575987788) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 62127843418185) (lf 7969714093854136991758) (lf 62127843418185) (lf 62127843418185)) (lf 8389566565) (lf 117656670634070)) (node (node (lf 11745468587) (lf 1035953266674679908) (lf 11745468587) (lf 11745468587)) (node (lf 9224362949183415074970) (lf 1044956066809085972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260681) (lf 8264979109117012951084)))) (node (node (node (node (lf 155659) (lf 8855464070661142249516) (lf 155659) (lf 155659)) (node (lf 130304007577741) (lf 1022401787203895308) (lf 130304007577741) (lf 130304007577741)) (node (lf 794711) (lf 855775198732140566) (lf 794711) (lf 794711)) (lf 3457325)) (node (node (lf 9597722763) (lf 1135009372759359546) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1044959918857977888) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506789404873) (lf 1044939577892864032) (lf 132506789404873) (lf 132506789404873)) (lf 3424627)) (node (node (lf 3825410071) (lf 1135030259721961526) (lf 3825410071) (lf 3825410071)) (node (lf 1646665) (lf 7674521151578461880332) (lf 1646665) (lf 1646665)) (lf 17114718383) (lf 123157382692869)) (node (node (lf 125906229469349) (lf 8855446079352376918102) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698569923) (lf 8560226076996030562318) (lf 14698569923) (lf 14698569923)) (lf 139654554501334) (lf 1035953267547095140))) (node (node (node (lf 1335443) (lf 7896044228741662457902) (lf 1335443) (lf 1335443)) (node (lf 105015240155303) (lf 1022407284896333838) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101305049) (lf 104463671459862) (lf 15101305049) (lf 15101305049)) (lf 3309881)) (node (node (lf 774698310208405636) (lf 1026940573888315482) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 94905178115550791936065562) (lf 1022431475763118118) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 811051) (lf 6789194543922755797030) (lf 811051) (lf 811051)) (lf 3359103)) (node (node (lf 14698111123) (lf 963872582892437562) (lf 14698111123) (lf 14698111123)) (node (lf 14564270277) (lf 936825693676208140) (lf 14564270277) (lf 14564270277)) (lf 16174948529) (lf 131950321729590)) (node (node (lf 1035923583015338118) (lf 1008926171352268890) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973401623) (lf 792721498568917012) (lf 5973401623) (lf 5973401623)) (lf 14020088513050675347548) (lf 1144046255808168048))) (node (node (node (lf 1171591) (lf 9298140893534214635566) (lf 1171591) (lf 1171591)) (node (lf 62125695672337) (lf 124807723646996) (lf 62125695672337) (lf 62125695672337)) (node (lf 107598678076773038304280644) (lf 6494001596149522546714) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162439)) (node (node (lf 5436088337) (lf 1144039661758300260) (lf 5436088337) (lf 5436088337)) (node (lf 12819308721) (lf 124807723647036) (lf 12819308721) (lf 12819308721)) (node (lf 1663147) (lf 7674737344151785357360) (lf 1663147) (lf 1663147)) (lf 1026915279751708677)) (node (node (lf 2214813711) (lf 1080966173204283450) (lf 2214813711) (lf 2214813711)) (node (lf 14027415695) (lf 7674521152677973508110) (lf 14027415695) (lf 14027415695)) (lf 2023635) (lf 119855693643852)) (node (node (lf 11879653541) (lf 8855464099248444571744) (lf 11879653541) (lf 11879653541)) (node (lf 15101272279) (lf 936845484885409812) (lf 15101272279) (lf 15101272279)) (lf 16980517089) (lf 1080962878159061036))) (node (node (node (lf 1384583) (lf 9372026949020989390894) (lf 1384583) (lf 1384583)) (node (lf 1466419) (lf 124804905009178) (lf 1466419) (lf 1466419)) (node (lf 9076870068535266394278) (lf 7674593220167616217120) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506533)) (node (node (lf 12013723795) (lf 139646433067062) (lf 12013723795) (lf 12013723795)) (node (lf 11953940559313576148996) (lf 5903597691702104670220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676909) (lf 1044949475510779984) (lf 15906676909) (lf 15906676909)) (lf 1035923580733145134)) (node (node (lf 15100813457) (lf 1144037459110920268) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192721) (lf 8560036925811680657422) (lf 62128917192721) (lf 62128917192721)) (lf 2007269) (lf 1008926172358901850)) (node (node (lf 11745452195) (lf 9372026978707803340900) (lf 11745452195) (lf 11745452195)) (node (lf 68725987057755) (lf 855768601662275606) (lf 68725987057755) (lf 68725987057755)) (lf 3244301) (lf 1144008871808434220)))) (node (node (node (node (lf 548899) (lf 8855473077860397006892) (lf 548899) (lf 548899)) (node (lf 8707655931444491223180) (lf 1022413881831981068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1040475) (lf 7969741119849947774998) (lf 1040475) (lf 1040475)) (lf 3457327)) (node (node (lf 10403045515) (lf 123157382692940) (lf 10403045515) (lf 10403045515)) (node (lf 1515577) (lf 124805576097828) (lf 1515577) (lf 1515577)) (node (lf 1080992019110461608) (lf 7674737335355692335136) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424633)) (node (node (lf 5972893717) (lf 1144040757645852726) (lf 5972893717) (lf 5972893717)) (node (lf 7047028807) (lf 6051252709085342334988) (lf 7047028807) (lf 7047028807)) (lf 13577312605488510992464) (lf 131953476018288)) (node (node (lf 8412526037914533249156) (lf 8486529212276024311894) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832787653) (lf 747680004065902612) (lf 14832787653) (lf 14832787653)) (lf 13872496543863466164280) (lf 1135032459349426276))) (node (node (node (lf 1089541) (lf 837765196256067630) (lf 1089541) (lf 1089541)) (node (lf 105015105872015) (lf 124804099702798) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709622460577) (lf 936853186164686870) (lf 123709622460577) (lf 123709622460577)) (lf 3473723)) (node (node (lf 96216999387275) (lf 1135026964945403994) (lf 96216999387275) (lf 96216999387275)) (node (lf 1126004372998078634) (lf 124806381404208) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1941731) (lf 104464745201702) (lf 1941731) (lf 1941731)) (lf 3473791)) (node (node (lf 981886983751221386) (lf 8855419042361449857082) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15638143177) (lf 8560262104693537964044) (lf 15638143177) (lf 15638143177)) (lf 958515) (lf 139647037456438)) (node (node (lf 3825541159) (lf 9298185953719744233562) (lf 3825541159) (lf 3825541159)) (node (lf 119311441649815) (lf 882793492458504212) (lf 119311441649815) (lf 119311441649815)) (lf 114852565098911132447113276) (lf 1144052852877934716))) (node (node (node (lf 57349) (lf 1008901982096457774) (lf 57349) (lf 57349)) (node (lf 11216124826914660876304) (lf 127558583386132) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 130307766132901) (lf 7969786158045244817434) (lf 130307766132901) (lf 130307766132901)) (lf 3211609)) (node (node (lf 11879456911) (lf 1144040761269928038) (lf 11879456911) (lf 11879456911)) (node (lf 1515697) (lf 127558584090728) (lf 1515697) (lf 1515697)) (node (lf 8389533805) (lf 104465953161272) (lf 8389533805) (lf 8389533805)) (lf 1035922481221517356)) (node (node (lf 270351) (lf 9372080998813587701818) (lf 270351) (lf 270351)) (node (lf 16040648847) (lf 5903651735997144842254) (lf 16040648847) (lf 16040648847)) (lf 2056371) (lf 8926462028)) (node (node (lf 15637815465) (lf 1035951067651424352) (lf 15637815465) (lf 15637815465)) (node (lf 15101272217) (lf 936849882931986452) (lf 15101272217) (lf 15101272217)) (lf 139654890127584) (lf 963864884029079596))) (node (node (node (lf 1384581) (lf 12080218166) (lf 1384581) (lf 1384581)) (node (lf 12148170899) (lf 1044959918455324698) (lf 12148170899) (lf 12148170899)) (node (lf 62129454243941) (lf 855780696961450016) (lf 62129454243941) (lf 62129454243941)) (lf 3457383)) (node (node (lf 945853788618670227) (lf 1080981565829988406) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 15369576645) (lf 7674485122781442850828) (lf 15369576645) (lf 15369576645)) (node (lf 8523751535) (lf 7969930297422576746566) (lf 8523751535) (lf 8523751535)) (lf 1144009971790233646)) (node (node (lf 12013838499) (lf 1144046255204073548) (lf 12013838499) (lf 12013838499)) (node (lf 16174948497) (lf 7969786151448175050766) (lf 16174948497) (lf 16174948497)) (lf 8523817079) (lf 1135026961791287386)) (node (node (lf 12550758539) (lf 1080990362460094566) (lf 12550758539) (lf 12550758539)) (node (lf 15101305051) (lf 6125039690877872898070) (lf 15101305051) (lf 15101305051)) (lf 3178773) (lf 963864886311043116)))) (node (node (node (node (lf 1335429) (lf 9372080991117006307372) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 1022424876948422668) (lf 1433647) (lf 1433647)) (node (lf 6510288977) (lf 7231916392896497319958) (lf 6510288977) (lf 6510288977)) (lf 3260721)) (node (node (lf 13624369291) (lf 138550545711180) (lf 13624369291) (lf 13624369291)) (node (lf 1405189058262794264) (lf 1022431475628900388) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1080992018976014504) (lf 7969930276531855818784) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3219847)) (node (node (lf 10805780631) (lf 1144052852273938486) (lf 10805780631) (lf 10805780631)) (node (lf 5973352521) (lf 8560009903114404757516) (lf 5973352521) (lf 5973352521)) (lf 16175194345) (lf 139650057412734)) (node (node (lf 30239724216359) (lf 1080981566367072342) (lf 30239724216359) (lf 30239724216359)) (node (lf 1098999269854691524) (lf 104463671148564) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1040507) (lf 1135033558861054054))) (node (node (node (lf 565253) (lf 1144009971320061998) (lf 565253) (lf 565253)) (node (lf 8781505959783715651726) (lf 1022435872199081998) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 827491) (lf 8117459187627968741398) (lf 827491) (lf 827491)) (lf 3309885)) (node (node (lf 1140973581) (lf 1080987067951743072) (lf 1140973581) (lf 1140973581)) (node (lf 68723570860077) (lf 1044959919931719728) (lf 68723570860077) (lf 68723570860077)) (node (lf 1958115) (lf 1044939578295517222) (lf 1958115) (lf 1958115)) (lf 98967590314028)) (node (node (lf 14832377997) (lf 8412724206189379584058) (lf 14832377997) (lf 14832377997)) (node (lf 1663115) (lf 792711602964168718) (lf 1663115) (lf 1663115)) (lf 111830139851395718072385586) (lf 981886979388424199)) (node (node (lf 7046766629) (lf 9371981937213971415130) (lf 7046766629) (lf 7046766629)) (node (lf 1108004270019068054) (lf 828752495148040212) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1720444884832141422) (lf 8412499018511429255212))) (node (node (node (lf 335889) (lf 8855464071760653877294) (lf 335889) (lf 335889)) (node (lf 11879702673) (lf 1022418280549646358) (lf 11879702673) (lf 11879702673)) (node (lf 9003074085041039229092) (lf 7969930273233320935450) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440987)) (node (node (lf 14026940557) (lf 138550545711224) (lf 14026940557) (lf 14026940557)) (node (lf 4765294659) (lf 1044959921273897028) (lf 4765294659) (lf 4765294659)) (node (lf 7315693645) (lf 1044939579503476792) (lf 7315693645) (lf 7315693645)) (lf 1135001673023848492)) (node (node (lf 188431) (lf 1008926169741606988) (lf 188431) (lf 188431)) (node (lf 130855844003982) (lf 6493974567954688507918) (lf 130855844003982) (lf 130855844003982)) (lf 9224480056518695862450) (lf 981902375437156438)) (node (node (lf 3959791659) (lf 9372026976508780085344) (lf 3959791659) (lf 3959791659)) (node (lf 104576584816600607743361050) (lf 114361960628244) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3514795) (lf 1080958476085542956))) (node (node (node (lf 1646737) (lf 138550545711158) (lf 1646737) (lf 1646737)) (node (lf 101716973740197) (lf 1022413883174158368) (lf 101716973740197) (lf 101716973740197)) (node (lf 62129454243913) (lf 8560081971703559094304) (lf 62129454243913) (lf 62129454243913)) (lf 3457387)) (node (node (lf 5838921751) (lf 1026940568519524406) (lf 5838921751) (lf 5838921751)) (node (lf 12027736542807803314182) (lf 738667307118788620) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 8523735087) (lf 102266662068282)) (node (node (lf 1351717) (lf 8265123247394833252438) (lf 1351717) (lf 1351717)) (node (lf 5839151171) (lf 7231952417295469838350) (lf 5839151171) (lf 5839151171)) (lf 8523800679) (lf 1035951066443415557)) (node (node (lf 26941055082509) (lf 1144040757646000230) (lf 26941055082509) (lf 26941055082509)) (node (lf 16980353243) (lf 7231844335302459260950) (lf 16980353243) (lf 16980353243)) (lf 3293461) (lf 8855419034664868462636))))) (node (node (node (node (node (lf 155655) (lf 1008900882584829996) (lf 155655) (lf 155655)) (node (lf 95119232770189) (lf 1144052852273938552) (lf 95119232770189) (lf 95119232770189)) (node (lf 8523620443) (lf 8560027923010472411158) (lf 8523620443) (lf 8523620443)) (lf 3260709)) (node (node (lf 1138699) (lf 1008908583192756282) (lf 1138699) (lf 1138699)) (node (lf 1098979476296319140) (lf 1022425977802244128) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66528037642313) (lf 1044923081459990560) (lf 66528037642313) (lf 66528037642313)) (lf 3457393)) (node (node (lf 117657878806662) (lf 1026943867054456886) (lf 117657878806662) (lf 117657878806662)) (node (lf 127008023044291) (lf 6124994649384040972300) (lf 127008023044291) (lf 127008023044291)) (lf 1958119) (lf 119858848112730)) (node (node (lf 125906229436579) (lf 9371927891819419615318) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728659) (lf 7674728318260832927758) (lf 1728659) (lf 1728659)) (lf 17114783975) (lf 1135030260326170720))) (node (node (node (lf 1204363) (lf 1008901980485500974) (lf 1204363) (lf 1204363)) (node (lf 11142328842320922066958) (lf 1022399588314824718) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53332555735073) (lf 855785094336938006) (lf 53332555735073) (lf 53332555735073)) (lf 3522871)) (node (node (lf 9731940491) (lf 1135024765922148438) (lf 9731940491) (lf 9731940491)) (node (lf 11585104750433446281258) (lf 124807321796646) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 909411) (lf 8560118002699601379364) (lf 909411) (lf 909411)) (lf 3473789)) (node (node (lf 1269787) (lf 1135009369000869946) (lf 1269787) (lf 1269787)) (node (lf 14564270279) (lf 7674638245168773726220) (lf 14564270279) (lf 14564270279)) (lf 16175145169) (lf 119855693643830)) (node (node (lf 8486285992611741450374) (lf 8412724223781565628506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134155184308420) (lf 792718200033984532) (lf 134155184308420) (lf 134155184308420)) (lf 2056411) (lf 131950456012912))) (node (node (node (lf 188423) (lf 8265123225404600696878) (lf 188423) (lf 188423)) (node (lf 62125695688745) (lf 124806381305876) (lf 62125695688745) (lf 62125695688745)) (node (lf 1859747) (lf 6493974574551758274586) (lf 1859747) (lf 1859747)) (lf 3227973)) (node (node (lf 3288473613) (lf 1080989266974998628) (lf 3288473613) (lf 3288473613)) (node (lf 17114325167) (lf 1022435875017654328) (lf 17114325167) (lf 17114325167)) (node (lf 1859755) (lf 7969822198936891752496) (lf 1859755) (lf 1859755)) (lf 963864887183458348)) (node (node (lf 14765211788) (lf 9371954898024021098554) (lf 14765211788) (lf 14765211788)) (node (lf 51132727140421) (lf 6493929531958414721038) (lf 51132727140421) (lf 51132727140421)) (lf 2007219) (lf 1135009369605242938)) (node (node (lf 11879653543) (lf 1144034160576233562) (lf 11879653543) (lf 11879653543)) (node (lf 66526963769431) (lf 104465416192020) (lf 66526963769431) (lf 66526963769431)) (lf 2089213) (lf 1008905284121002028))) (node (node (node (lf 79791760605869320014184452) (lf 1035923579860729902) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686377) (lf 1022405086678351898) (lf 16174686377) (lf 16174686377)) (node (lf 108203214782563847118798886) (lf 6494001599448057430048) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391845)) (node (node (lf 1543675923) (lf 1008908577555300406) (lf 1543675923) (lf 1543675923)) (node (lf 8338874188302428700867) (lf 1044959922079203408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 936856487383924804) (lf 16175177957) (lf 16175177957)) (lf 95666437718062)) (node (node (lf 1319065) (lf 1026943867054456908) (lf 1319065) (lf 1319065)) (node (lf 62128917192781) (lf 8117288046444081840142) (lf 62128917192781) (lf 62128917192781)) (lf 16980549861) (lf 1135024762768031830)) (node (node (lf 11611234467) (lf 9298194966416557129828) (lf 11611234467) (lf 11611234467)) (node (lf 1126020317460381850) (lf 5903651740395191353366) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293449) (lf 8412553061706957799468)))) (node (node (node (node (lf 286731) (lf 1026915281094344748) (lf 286731) (lf 286731)) (node (lf 130303739076749) (lf 1022405085738827788) (lf 130303739076749) (lf 130303739076749)) (node (lf 1040481) (lf 7231871356900223533078) (lf 1040481) (lf 1040481)) (lf 3359023)) (node (node (lf 10403029131) (lf 1144016572014116922) (lf 10403029131) (lf 10403029131)) (node (lf 31339772698647) (lf 1022408385884373028) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506789388489) (lf 7305793446681575456800) (lf 132506789388489) (lf 132506789388489)) (lf 3252619)) (node (node (lf 5972893719) (lf 1144037459110920246) (lf 5972893719) (lf 5972893719)) (node (lf 4899528773) (lf 8559964867118130970636) (lf 4899528773) (lf 4899528773)) (lf 1958063) (lf 123157382996064)) (node (node (lf 125906229502117) (lf 1008923972329013334) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698569875) (lf 693636807732150292) (lf 14698569875) (lf 14698569875)) (lf 66528306077753) (lf 1035953267681312868))) (node (node (node (lf 1597587) (lf 8043618181331607306286) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 1022408384407977998) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101305041) (lf 936831191234347030) (lf 15101305041) (lf 15101305041)) (lf 3359035)) (node (node (lf 1171471) (lf 1035947773143072858) (lf 1171471) (lf 1171471)) (node (lf 11585104749883086422042) (lf 1022435873809694758) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 614443) (lf 792724797909237798) (lf 614443) (lf 614443)) (lf 3383707)) (node (node (lf 12550627467) (lf 9298122885732774887482) (lf 12550627467) (lf 12550627467)) (node (lf 15638012101) (lf 1044939576550686732) (lf 15638012101) (lf 15638012101)) (lf 8892402629997261095088) (lf 8926462006)) (node (node (lf 1384489) (lf 9298167939321234718810) (lf 1384489) (lf 1384489)) (node (lf 48934106488855) (lf 828750296124751892) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347516) (lf 138547391594616))) (node (node (node (lf 1237127) (lf 9371927869829187059758) (lf 1237127) (lf 1237127)) (node (lf 11215841098488869093392) (lf 124807857881108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 107598678076773038304280612) (lf 8560036932408750424090) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211591)) (node (node (lf 5436219409) (lf 1080990366486626406) (lf 5436219409) (lf 5436219409)) (node (lf 1564857) (lf 124808529051708) (lf 1564857) (lf 1564857)) (node (lf 9224444023323630321834) (lf 7969930285327948841008) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 1026915281966759980)) (node (node (lf 270363) (lf 9298239979323086733370) (lf 270363) (lf 270363)) (node (lf 14027382927) (lf 7969669057857863204878) (lf 14027382927) (lf 14027382927)) (lf 2023603) (lf 125353251864652)) (node (node (lf 12416524453) (lf 1026943868396666976) (lf 12416524453) (lf 12416524453)) (node (lf 14564384969) (lf 972874282441244692) (lf 14564384969) (lf 14564384969)) (lf 2072817) (lf 1135006073687605292))) (node (node (node (lf 1646727) (lf 1144009971320422446) (lf 1646727) (lf 1646727)) (node (lf 3959873587) (lf 124807321698330) (lf 3959873587) (lf 3959873587)) (node (lf 9076843046387410583718) (lf 7969741125347505913888) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359079)) (node (node (lf 14161207443) (lf 981902372551442486) (lf 14161207443) (lf 14161207443)) (node (lf 11953940561512800755716) (lf 6493893502061884063756) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16980484269) (lf 1044953873557291096) (lf 16980484269) (lf 16980484269)) (lf 1080959577141149742)) (node (node (lf 1843361) (lf 1080989262411497548) (lf 1843361) (lf 1843361)) (node (lf 12396644407632368042000) (lf 855780695753490446) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16443547829) (lf 1026940570734198874)) (node (node (lf 12550791339) (lf 1135032458745413732) (lf 12550791339) (lf 12550791339)) (node (lf 68725718605901) (lf 7231817313704694988822) (lf 68725718605901) (lf 68725718605901)) (lf 3260685) (lf 8412679162496524402732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922480349102124) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907596) (lf 1022418279878557708) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1040471) (lf 6789194535126662774806) (lf 1040471) (lf 1040471)) (lf 3522863)) (node (node (lf 11476787339) (lf 125356405981260) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136297) (lf 124807321780260) (lf 66524279136297) (lf 66524279136297)) (node (lf 8855486620552901755048) (lf 7969885240535582031904) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3449251)) (node (node (lf 3825475609) (lf 131949449314358) (lf 3825475609) (lf 3825475609)) (node (lf 5436416069) (lf 6493974566855176880140) (lf 5436416069) (lf 5436416069)) (lf 13577312605488510992432) (lf 12080685176)) (node (node (lf 8412526040113556504708) (lf 8855464093750886432854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832836805) (lf 792716001010696212) (lf 14832836805) (lf 14832836805)) (lf 13872496543863466033208) (lf 1144039658604183652))) (node (node (node (lf 106501) (lf 9297996778346138517550) (lf 106501) (lf 106501)) (node (lf 7010555477762724118670) (lf 1022424877082640398) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101272225) (lf 990896381693231126) (lf 15101272225) (lf 15101272225)) (lf 3506491)) (node (node (lf 11745239183) (lf 1144034164200161370) (lf 11745239183) (lf 11745239183)) (node (lf 1126004372998078618) (lf 1022424879364341808) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056429) (lf 1044926379994873894) (lf 2056429) (lf 2056429)) (lf 3506559)) (node (node (lf 10805797005) (lf 981886981401952314) (lf 10805797005) (lf 10805797005)) (node (lf 6107537483) (lf 675618010907705358) (lf 6107537483) (lf 6107537483)) (lf 974899) (lf 102263507484730)) (node (node (lf 7046766631) (lf 9371972930014716657754) (lf 7046766631) (lf 7046766631)) (node (lf 135804250415255) (lf 936836688792256532) (lf 135804250415255) (lf 135804250415255)) (lf 16980484317) (lf 810743601981407276))) (node (node (node (lf 139271) (lf 9298167915131978907694) (lf 139271) (lf 139271)) (node (lf 11879702701) (lf 1022401787874983958) (lf 11879702701) (lf 11879702701)) (node (lf 128108474179749) (lf 7674674281662374150170) (lf 128108474179749) (lf 128108474179749)) (lf 3227993)) (node (node (lf 14026940559) (lf 131953475911792) (lf 14026940559) (lf 14026940559)) (node (lf 1515681) (lf 1022425980218163268) (lf 1515681) (lf 1515681)) (node (lf 7584194637) (lf 936849882932019256) (lf 7584194637) (lf 7584194637)) (lf 1080958477495304236)) (node (node (lf 1812127759) (lf 1008923970718318668) (lf 1812127759) (lf 1812127759)) (node (lf 130855844004038) (lf 6493947546356924235790) (lf 130855844004038) (lf 130855844004038)) (lf 1859795) (lf 138547391594572)) (node (node (lf 15637881001) (lf 9371981940512506298464) (lf 15637881001) (lf 15637881001)) (node (lf 1008925627905540248) (lf 1044936275599491092) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227907) (lf 981879282806997036))) (node (node (node (lf 1646725) (lf 119858847760438) (lf 1646725) (lf 1646725)) (node (lf 12550824099) (lf 1022407286104293408) (lf 12550824099) (lf 12550824099)) (node (lf 66527500755045) (lf 7231916398394055458848) (lf 66527500755045) (lf 66527500755045)) (lf 3539303)) (node (node (lf 1243006692703223812) (lf 1135024762163740726) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1026930679425286276) (lf 8559928838321111941132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584210991) (lf 8117504250012521594950) (lf 7584210991) (lf 7584210991)) (lf 1144009971924451374)) (node (node (lf 11476983971) (lf 138546787582028) (lf 11476983971) (lf 11476983971)) (node (lf 1080987069898621072) (lf 8117360104038119899150) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 8121147495) (lf 1144034161046044762)) (node (node (lf 1417261) (lf 9298240003512342544486) (lf 1417261) (lf 1417261)) (node (lf 15101305051) (lf 6493974572352735019030) (lf 15101305051) (lf 15101305051)) (lf 3195157) (lf 9298122878036193493036)))) (node (node (node (node (lf 1138823) (lf 98967723884590) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 1022425976460066828) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510288929) (lf 7674638250666331865110) (lf 6510288929) (lf 6510288929)) (lf 3309873)) (node (node (lf 42334217707533) (lf 139650057355340) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 1044959919126413348) (lf 12416622761) (lf 12416622761)) (node (lf 909421) (lf 8560226086891635212320) (lf 909421) (lf 909421)) (lf 3375485)) (node (node (lf 12416393367) (lf 981886979388571706) (lf 12416393367) (lf 12416393367)) (node (lf 7047094345) (lf 7674584201973245181964) (lf 7047094345) (lf 7047094345)) (lf 16175194289) (lf 139650057355271)) (node (node (lf 56628540203047) (lf 9298239994716249522262) (lf 56628540203047) (lf 56628540203047)) (node (lf 120960776290500) (lf 936831191234035732) (lf 120960776290500) (lf 120960776290500)) (lf 1007707) (lf 1135033558256893959))) (node (node (node (lf 1155205) (lf 8043744282121173909550) (lf 1155205) (lf 1155205)) (node (lf 8781505959783715618958) (lf 1044959917650018318) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 843875) (lf 8560181045397803286550) (lf 843875) (lf 843875)) (lf 3350935)) (node (node (lf 2214731791) (lf 123157382889568) (lf 2214731791) (lf 2214731791)) (node (lf 173726931304492) (lf 124806918275128) (lf 173726931304492) (lf 173726931304492)) (node (lf 2056431) (lf 8560181054193896308774) (lf 2056431) (lf 2056431)) (lf 98967589584903)) (node (node (lf 10738679948) (lf 8486511182484352008250) (lf 10738679948) (lf 10738679948)) (node (lf 14698504387) (lf 104463134261262) (lf 14698504387) (lf 14698504387)) (lf 2023669) (lf 1008908580038639674)) (node (node (lf 3825606697) (lf 1080983765390327898) (lf 3825606697) (lf 3825606697)) (node (lf 9076770979996205891734) (lf 882795691481792532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783983) (lf 98967589666860))) (node (node (node (lf 598033) (lf 1026916380605972526) (lf 598033) (lf 598033)) (node (lf 16174686383) (lf 124804636573718) (lf 16174686383) (lf 16174686383)) (node (lf 9003056068993060733092) (lf 6493992592248802672672) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490139)) (node (node (lf 14027071633) (lf 139650057355384) (lf 14027071633) (lf 14027071633)) (node (lf 13356277955) (lf 1022431477910601798) (lf 13356277955) (lf 13356277955)) (node (lf 7315693613) (lf 7674737348549831868472) (lf 7315693613) (lf 7315693613)) (lf 1144008872278605868)) (node (node (lf 1318945) (lf 1035947767908483148) (lf 1318945) (lf 1318945)) (node (lf 130855843971214) (lf 6789122473134578204686) (lf 130855843971214) (lf 130855843971214)) (lf 2007157) (lf 981902375571374166)) (node (node (lf 3959808043) (lf 1135030259722158176) (lf 3959808043) (lf 3959808043)) (node (lf 1126020867820241098) (lf 127556100358164) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3547567) (lf 94566053494828))) (node (node (node (lf 1384601) (lf 139650057355318) (lf 1384601) (lf 1384601)) (node (lf 134702591025317) (lf 1022418281220735008) (lf 134702591025317) (lf 134702591025317)) (node (lf 62129454243881) (lf 7674674284960909033504) (lf 62129454243881) (lf 62129454243881)) (lf 3285391)) (node (node (lf 84023517546404981246148614) (lf 1080983764853276726) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14430052551) (lf 792710503452540940) (lf 14430052551) (lf 14430052551)) (lf 16175194343) (lf 12080685132)) (node (node (lf 10773096719422698307588) (lf 8486484176279750525014) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5839151123) (lf 7674674275065304383502) (lf 5839151123) (lf 5839151123)) (lf 8523800631) (lf 1080987064797626464)) (node (node (lf 33538393350157) (lf 9372081023002843512934) (lf 33538393350157) (lf 33538393350157)) (node (lf 16980386013) (lf 7674566193072293806102) (lf 16980386013) (lf 16980386013)) (lf 3162391) (lf 9298140892434703007788))))) (node (node (node (node (node (lf 286727) (lf 9371954890327439704108) (lf 286727) (lf 286727)) (node (lf 97318390243469) (lf 1022395190134030348) (lf 97318390243469) (lf 97318390243469)) (node (lf 794715) (lf 6494001593950499291158) (lf 794715) (lf 794715)) (lf 3309861)) (node (node (lf 1006739467) (lf 1026922981702271034) (lf 1006739467) (lf 1006739467)) (node (lf 134152566751396) (lf 1022431475360464928) (lf 134152566751396) (lf 134152566751396)) (node (lf 66528037642281) (lf 936853186835775520) (lf 66528037642281) (lf 66528037642281)) (lf 3482023)) (node (node (lf 1677910037) (lf 1080987063388209206) (lf 1677910037) (lf 1677910037)) (node (lf 15503909063) (lf 6493929530858903093260) (lf 15503909063) (lf 15503909063)) (lf 16040911023) (lf 119858847760391)) (node (node (lf 99517413531813) (lf 8412724221582542372950) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698602707) (lf 8560172033800502018062) (lf 14698602707) (lf 14698602707)) (lf 17114783959) (lf 1144037459580928096))) (node (node (node (lf 1335435) (lf 1144009971319881774) (lf 1335435) (lf 1335435)) (node (lf 97318524510375) (lf 1022401787338113038) (lf 97318524510375) (lf 97318524510375)) (node (lf 53332287299617) (lf 7674674279463350894614) (lf 53332287299617) (lf 53332287299617)) (lf 3227961)) (node (node (lf 11610988683) (lf 1144031965176905814) (lf 11610988683) (lf 11610988683)) (node (lf 11585104750433446281242) (lf 1022424878693253158) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 909355) (lf 936838887815741476) (lf 909355) (lf 909355)) (lf 3506557)) (node (node (lf 6107389979) (lf 1144016568389828666) (lf 6107389979) (lf 6107389979)) (node (lf 15638012103) (lf 8560081960708442816524) (lf 15638012103) (lf 15638012103)) (lf 16175145137) (lf 123154228576310)) (node (node (lf 1035920284480454790) (lf 8486511200076538052698) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1761367) (lf 936833390257324052) (lf 1761367) (lf 1761367)) (lf 2056379) (lf 1135039056419192944))) (node (node (node (lf 319495) (lf 8486484154289517969454) (lf 319495) (lf 319495)) (node (lf 62125695688721) (lf 124806918242324) (lf 62125695688721) (lf 62125695688721)) (node (lf 1876069) (lf 855771900465643546) (lf 1876069) (lf 1876069)) (lf 3260741)) (node (node (lf 5435957261) (lf 125356406145124) (lf 5435957261) (lf 5435957261)) (node (lf 140200551866543) (lf 1044959920468590648) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056395) (lf 8560118009296671146032) (lf 2056395) (lf 2056395)) (lf 981879285692973100)) (node (node (lf 14765260940) (lf 9371972912422530613306) (lf 14765260940) (lf 14765260940)) (node (lf 44535388872717) (lf 6789077437138304417806) (lf 44535388872717) (lf 44535388872717)) (lf 2056439) (lf 1144016568860000314)) (node (node (lf 12416524455) (lf 9372081016405773746266) (lf 12416524455) (lf 12416524455)) (node (lf 12691792317210438467608) (lf 882802288551657492) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089201) (lf 1026919682630516780))) (node (node (node (lf 1187975) (lf 9371981913024715604014) (lf 1187975) (lf 1187975)) (node (lf 16174686353) (lf 1022413882771505178) (lf 16174686353) (lf 16174686353)) (node (lf 108203214782563297027211302) (lf 6789149504627947126816) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424613)) (node (node (lf 1812111379) (lf 1135009369000722486) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 1044959922616074328) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 972886383914582086) (lf 16175177901) (lf 16175177901)) (lf 981880385204600878)) (node (node (lf 15100813465) (lf 1080987063388209228) (lf 15100813465) (lf 15100813465)) (node (lf 62127843418129) (lf 8560009904213916385294) (lf 62127843418129) (lf 62127843418129)) (lf 2072821) (lf 1135024762163740679)) (node (node (lf 12550774955) (lf 9371981942711529554020) (lf 12550774955) (lf 12550774955)) (node (lf 1810525) (lf 6051225692985136201750) (lf 1810525) (lf 1810525)) (lf 3326217) (lf 981879282807177260)))) (node (node (node (node (lf 548875) (lf 9298185928430976794668) (lf 548875) (lf 548875)) (node (lf 792728653582860428) (lf 1022407284762116108) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8523571287) (lf 7305658333195195957270) (lf 8523571287) (lf 8523571287)) (lf 3408175)) (node (node (lf 11476770955) (lf 117659824472140) (lf 11476770955) (lf 11476770955)) (node (lf 11437512781245968695334) (lf 1022413883442593828) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 132506789388457) (lf 7674728328156437577760) (lf 132506789388457) (lf 132506789388457)) (lf 3375481)) (node (node (lf 2214797333) (lf 1080989262411497526) (lf 2214797333) (lf 2214797333)) (node (lf 5436416071) (lf 6493947545257412608012) (lf 5436416071) (lf 5436416071)) (lf 1974385) (lf 123157382692871)) (node (node (lf 6641602578041397330052) (lf 9298167937122211463254) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14832836819) (lf 720658405899026452) (lf 14832836819) (lf 14832836819)) (lf 66527500640313) (lf 1080989263820882020))) (node (node (node (lf 1597603) (lf 8264979110216524578862) (lf 1597603) (lf 1597603)) (node (lf 105015240155279) (lf 1022413881966198798) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101304993) (lf 1044917583901851670) (lf 15101304993) (lf 15101304993)) (lf 3391803)) (node (node (lf 3154255887) (lf 1080983769416859738) (lf 3154255887) (lf 3154255887)) (node (lf 105015911276699) (lf 1044959919260631078) (lf 105015911276699) (lf 105015911276699)) (node (lf 109412288176133264657432618) (lf 8560081975002093977638) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408255)) (node (node (lf 14698111115) (lf 8265123232001670463546) (lf 14698111115) (lf 14698111115)) (node (lf 14564335817) (lf 7674728317161321299980) (lf 14564335817) (lf 14564335817)) (lf 974965) (lf 138547391594550)) (node (node (lf 2751782949) (lf 9371954915616207143002) (lf 2751782949) (lf 2751782949)) (node (lf 5839052823) (lf 87964957016084) (lf 5839052823) (lf 5839052823)) (lf 14020088513050675216444) (lf 139646903238776))) (node (node (node (lf 1368199) (lf 8486511175887282241582) (lf 1368199) (lf 1368199)) (node (lf 91882494582086001678942224) (lf 124808529051668) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 107598678076771388835266596) (lf 6789194537325686030362) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293511)) (node (node (lf 9731956877) (lf 126455917772902) (lf 9731956877) (lf 9731956877)) (node (lf 1564849) (lf 127558583386172) (lf 1564849) (lf 1564849)) (node (lf 1941613) (lf 8560226095687728234544) (lf 1941613) (lf 1941613)) (lf 1026915279751708679)) (node (node (lf 2214780943) (lf 9372026955618059157562) (lf 2214780943) (lf 2214780943)) (node (lf 16040730767) (lf 8117243010447808053262) (lf 16040730767) (lf 16040730767)) (lf 2056419) (lf 126452763508812)) (node (node (lf 15637749925) (lf 9371972933313251541088) (lf 15637749925) (lf 15637749925)) (node (lf 14564384921) (lf 990888681219162132) (lf 14564384921) (lf 14564384921)) (lf 2072801) (lf 1144013272942362668))) (node (node (node (lf 1187973) (lf 9372080992216517935150) (lf 1187973) (lf 1187973)) (node (lf 12550840499) (lf 1022424877887946778) (lf 12550840499) (lf 12550840499)) (node (lf 9076870067985174806694) (lf 8560036935707285307424) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408231)) (node (node (lf 12013756563) (lf 1008923970718318646) (lf 12013756563) (lf 12013756563)) (node (lf 13490495683) (lf 6789041407241773760524) (lf 13490495683) (lf 13490495683)) (node (lf 1135039063399366828) (lf 1044956072580546652) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 95666438078510)) (node (node (lf 2617548835) (lf 1144039658134208588) (lf 2617548835) (lf 2617548835)) (node (lf 15101206729) (lf 7231916388498450808846) (lf 15101206729) (lf 15101206729)) (lf 2007221) (lf 1080983766262743130)) (node (node (lf 11745452171) (lf 1144039658134372452) (lf 11745452171) (lf 11745452171)) (node (lf 68725987057741) (lf 7674539171474529533974) (lf 68725987057741) (lf 68725987057741)) (lf 3293453) (lf 8486466138791496826924)))) (node (node (node (node (lf 1138821) (lf 9371981911925203976236) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 124803965485068) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843297) (lf 792716001816215574) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 13624270987) (lf 131953475846220) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136281) (lf 1022424878559035428) (lf 66524279136281) (lf 66524279136281)) (node (lf 1049465172316979368) (lf 8117459193125526880288) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473785)) (node (node (lf 5972959257) (lf 1144046255204073526) (lf 5972959257) (lf 5972959257)) (node (lf 5973286981) (lf 7231844329804901122060) (lf 5973286981) (lf 5973286981)) (lf 13577312605488510795824) (lf 138550545784956)) (node (node (lf 8412526040113757855876) (lf 8855473100950141190230) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16443482329) (lf 828744798566531092) (lf 16443482329) (lf 16443482329)) (lf 113643491687329514818043960) (lf 1144039658738401380))) (node (node (node (lf 172037) (lf 9371783754641110941742) (lf 172037) (lf 172037)) (node (lf 8781505959783715651750) (lf 1022425976594284558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206689) (lf 1044939577221775382) (lf 15101206689) (lf 15101206689)) (lf 3522875)) (node (node (lf 783705509597364358) (lf 1026943872423198816) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1126004372998013082) (lf 1022425978875985968) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1941707) (lf 936853187238428710) (lf 1941707) (lf 1941707)) (lf 119855693643783)) (node (node (lf 14832378011) (lf 9298140900131284402234) (lf 14832378011) (lf 14832378011)) (node (lf 1663171) (lf 693632409685622798) (lf 1663171) (lf 1663171)) (lf 811091) (lf 981886979388424197)) (node (node (lf 3288670245) (lf 8855473103149164445786) (lf 3288670245) (lf 3288670245)) (node (lf 1108004270019068102) (lf 972865486348091412) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1139548161054703836) (lf 783720896786710572))) (node (node (node (lf 204807) (lf 9371954891426951331886) (lf 204807) (lf 204807)) (node (lf 132503030849709) (lf 1022405086409916438) (lf 132503030849709) (lf 132503030849709)) (node (lf 130307497435301) (lf 882809990904578074) (lf 130307497435301) (lf 130307497435301)) (lf 3277145)) (node (node (lf 10805715085) (lf 1135039059573309552) (lf 10805715085) (lf 10805715085)) (node (lf 1450145) (lf 1022431477776384068) (lf 1450145) (lf 1450145)) (node (lf 7584194605) (lf 936853188446388280) (lf 7584194605) (lf 7584194605)) (lf 1080958476085460999)) (node (node (lf 221207) (lf 1080981565829988428) (lf 221207) (lf 221207)) (node (lf 114362766901390) (lf 855768601125404686) (lf 114362766901390) (lf 114362766901390)) (lf 1859763) (lf 139646903238732)) (node (node (lf 1400875) (lf 1080987063925211232) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 12751175700) (lf 1794139) (lf 1794139)) (lf 3293443) (lf 1008900880973873196))) (node (node (node (lf 1253521) (lf 123157382692918) (lf 1253521) (lf 1253521)) (node (lf 12550824083) (lf 1022408385615937568) (lf 12550824083) (lf 12550824083)) (node (lf 57731273498697) (lf 7674638256163890004000) (lf 57731273498697) (lf 57731273498697)) (lf 3359083)) (node (node (lf 151734014066692) (lf 1144031961552699446) (lf 151734014066692) (lf 151734014066692)) (node (lf 1630279) (lf 675616911396077580) (lf 1630279) (lf 1630279)) (node (lf 8523735143) (lf 8560262142076933308496) (lf 8523735143) (lf 8523735143)) (lf 12080037893)) (node (node (lf 12013854883) (lf 139646433427532) (lf 12013854883) (lf 12013854883)) (node (lf 1728595) (lf 8560081961807954444302) (lf 1728595) (lf 1728595)) (lf 8121147479) (lf 1144034161180262490)) (node (node (lf 33538124898317) (lf 9372026979807314968678) (lf 33538124898317) (lf 33538124898317)) (node (lf 16980353243) (lf 6789122477532624715798) (lf 16980353243) (lf 16980353243)) (lf 3227925) (lf 8265123224305089069100)))) (node (node (node (node (lf 1204359) (lf 981883686490947630) (lf 1204359) (lf 1204359)) (node (lf 11142328842871013457958) (lf 1022431474018287628) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 6510223393) (lf 7969786155846221561878) (lf 6510223393) (lf 6510223393)) (lf 3408183)) (node (node (lf 9887652990688889487364) (lf 981902378591273046) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416622745) (lf 1022413883576811558) (lf 12416622745) (lf 12416622745)) (node (lf 893027) (lf 8560262115688654241824) (lf 893027) (lf 893027)) (lf 3391869)) (node (node (lf 14563877015) (lf 1008908577555447866) (lf 14563877015) (lf 14563877015)) (node (lf 7047159881) (lf 855775198061051916) (lf 7047159881) (lf 7047159881)) (lf 16175177961) (lf 139650057429118)) (node (node (lf 88859811084653856798556166) (lf 9372026971011221946454) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 134155184308434) (lf 972859988789870612) (lf 134155184308434) (lf 134155184308434)) (lf 1007675) (lf 1144040758115811430))) (node (node (node (lf 1351813) (lf 8265105211006091182126) (lf 1351813) (lf 1351813)) (node (lf 8781505959233624260750) (lf 124805307432980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1876195) (lf 7969930271034297679894) (lf 1876195) (lf 1876195)) (lf 3547567)) (node (node (lf 3288473615) (lf 1135030263480287328) (lf 3288473615) (lf 3288473615)) (node (lf 173731159187500) (lf 1022424879901212728) (lf 173731159187500) (lf 173731159187500)) (node (lf 1958091) (lf 8560226090190170095654) (lf 1958091) (lf 1958091)) (lf 94566925910060)) (node (node (lf 120957017735308) (lf 8855446063959214129210) (lf 120957017735308) (lf 120957017735308)) (node (lf 14698504331) (lf 1044913185855012878) (lf 14698504331) (lf 14698504331)) (lf 2056437) (lf 1026922978548154426)) (node (node (lf 7046832169) (lf 9298239996915272777818) (lf 7046832169) (lf 7046832169)) (node (lf 1108004270018969750) (lf 1044925280483049492) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17114783935) (lf 837768498280611884))) (node (node (node (lf 335897) (lf 9298185929530488422446) (lf 335897) (lf 335897)) (node (lf 11879686313) (lf 1022424877619511318) (lf 11879686313) (lf 11879686313)) (node (lf 9003074083391570215076) (lf 6789140497428692369440) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539291)) (node (node (lf 14027202705) (lf 1144052855897833596) (lf 14027202705) (lf 14027202705)) (node (lf 13624713411) (lf 1022435875957178438) (lf 13624713411) (lf 13624713411)) (node (lf 8389501005) (lf 8560226100085774745656) (lf 8389501005) (lf 8389501005)) (lf 98967724531758)) (node (node (lf 6509830169) (lf 1080983764853276748) (lf 6509830169) (lf 6509830169)) (node (lf 130855441318030) (lf 855771899660337166) (lf 130855441318030) (lf 130855441318030)) (lf 8389599349) (lf 1026938371710943318)) (node (node (lf 3959775267) (lf 1144037459111116896) (lf 3959775267) (lf 3959775267)) (node (lf 1126020867820241050) (lf 1044949469739221012) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3211529) (lf 1135001672419295276))) (node (node (node (lf 1646745) (lf 102266661601338) (lf 1646745) (lf 1646745)) (node (lf 101167217918116) (lf 124805307662368) (lf 101167217918116) (lf 101167217918116)) (node (lf 66528037642341) (lf 8560118000500578123808) (lf 66528037642341) (lf 66528037642341)) (lf 3375473)) (node (node (lf 83573018345606) (lf 119854821228598) (lf 83573018345606) (lf 83573018345606)) (node (lf 127008023060679) (lf 936825693675880460) (lf 127008023060679) (lf 127008023060679)) (lf 1974511) (lf 12080218119)) (node (node (lf 10773348921001831055364) (lf 8855419057754612645974) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1761491) (lf 891817189354029070) (lf 1761491) (lf 1761491)) (lf 7986798679) (lf 1080987064931844192)) (node (node (lf 33538124849165) (lf 1135039055815180400) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843421) (lf 7969714098252183502870) (lf 1843421) (lf 1843421)) (lf 3211553) (lf 9371927868729675431980))))))
set_option maxRecDepth 524288 in
private def p21335 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x119621e84648ccb1a8433246478d5a19b2322c67d0c8d181633e86048bdb19f42f6461b8cfa186a2eac68d0ba918fe34686448bef1a342fb46258c7e1892331c6870cf5194634386848c931a5434946438d2a199a31ec63d0c9118ee31e86508c3b198c31d46098cc61872303c6630c11179e33186068bcb1a6c32140658bce01922efc5e500c9175e2ef8064802b175c00a45d58baa00526b6c4f1087a35b2152c59f05490ab62cf82ac854f167c15342ab8b3e0aaa2d5c5990b5516ce2cc85b28b6316642d84d018b3234021edc59d07b5113621d844c889f10ec2274db5888637226d4c04d1b51362e2208db49a9b070c6a64d4f809e353a67ec5a119f919e621f86789adf079c6b74d47809a362a69ec5a71a8d34e60e18d3c8347013c0d141a5809e06920d3c04f034d06ae02781aa8613014418445c38b46170a0d4c04f0351064601f819087c316941f043df8b4a0f7a1f2c5a507c90f762d283dc892716942494179888a05e2172c44305c911be220846e820301340804105809a0412081c04d020502de02580b6815700f405540ff809a03fa22dc43f08b5117621f845c88db1104236446b888211aa234c44108d1063e01f818e832f00fc0cb4193807e064a0cac03f03290bd602082f4856b169c15a42b78b4e0ada15cc5a70571117e21f845e8b6f16842db425789ce095a32ec04f0cb933060208d38995b03240668c7c812b02dc04a80970999305e6568cc1051a305a6e8c147028202340554dcf8096013c11c4dcd882626b26e5c0510771369e22284c50326084a19dc0290676369a6e4c32506560b926e2c43d09f216046e24dc78ac607746e14dc5833a11926e1c4fb0a6b166429a46118c22087a6e0c56309b216b62cc85ac8c171a1c3054d51852609fa2d7c5990b5d14d62d68d510a6936fe2cf81dd054936f613182189b770e041d14db9807e347a12bc03d007e095c0f182128d171a541bb868a9b6f06bc5574db589fa11aa6d9c38107f20e8a334c6870cd113de27b84628bc31a342f080648d33199c34a86a28d13047404145fd8d3217f229dc6a10d1214ea2f1c5e300c936c632985f58d3617d26d7c3ed12d536b6032809f0bd2177a32ac6550d1a36ae30081629b53047c07f4da786120d7a310c6950c41369634a868b8d1614ea2f8c6990be1368e2dd86328bd31a6c2f44da1809601441ac4d9f85761aea6a5c0a90429178e2f180f50cfa17e232bc0651a96195a3cbc7950f2e020a6cec0d50105358e09180829aaf099c13280828d57140411d43a58b42100467e439d873a150c1d246778b4a142419c85c30a960f7207dc58301f512be25785131ac619da31bc63f0c6d19ce12a82368c5b188c2ddc6870ce512d62cf8d56877f0efc46e84b5082622c2249c381092514d6355862d0b3616ec29a82a4877f0efc45884b5896e12d41c083f907b9366e691869c877f101c1df4d998672133207dc0fb0521365e28684cc9b2b0cb40414d7187f233ee2d38cfb05720f8c13a82771ae1364e6a5806499f7169c26581f103e633ea313c6010d1a189a34fc1cf093118ae331862a8cf719ec25745d98bb21a7a6c8c5a703da0b0415b4d8f8a8a15641cf42b38b4e07b4163850b056615342e14d8d87860e7a32cc6ad0cb1362e07481049b13159c1cf4d8787060e140184c0b81f606746054d858b0e169c28482c30b850efe2e488bc87730efc2a583b89b0713ec6c0c59b0afa16ea6bfc4ff099935f619d8337006135ee2cd85ab0c2a35e62cd857b09ee16ea233c43d08cd35de2208505060e16242374d75879610e233cc1c90386116a32ec441088a0692307c4af043e19e4350860e8bb7176c32e4d7387a6020a6b8c33f067a00c26b7c4ed042135b623984649ad719c43584d69888611140184d678a2a1a7c35086809acb33fc33f460d89ae357428a860d1ac71ab433f4d6189e6357e2cd85ba8c2b354435545dd8bba1852308c6110ce31a543384d5d83b2090c10f4d5b898212f41594d039a0612ba6acc2630421355e13682a49aab077413682ac9aa719646a8c6ad0d39184e34386129a9f068c28381a69a9b013c0d185071a55352e33e85e2851300fc0e18171032509fe13f8545051108ae02781c50456068a6a4c5f50d3617fa6a3c26f056535162a68559076d350e6a18c71038231ea6a1c1bd037e31fa6a0cd41193e0c7464d4d41863e0c6c64e4d3f82e206440c7856d050534f60b881909a7715bc1414d39887e110c17a4c91838a070c1084c8f991e324418a8c9c991b323464c830d1921323618983191919323e18e8319191d34de2d381e7099934d60d881bf18dd34ce0df81bb18b934c60de82989a5f11042d185850ab534b616682d318e5180e34d86029a57070c0278171034d34a61158d27809e07140d4464b8d32192a692c38107e634562d28d149a471ab43164d218b3609b42be82ad1a2216ea684c5a71a11347e137828688b310fc22c4d1d824a050268dc1270559346613782829a2f16941c38d1586720f72689c5a5070e0ce41f24d118d5e18be350862e9a1f168420085b69a1b169c1594d0b865a1262684c1e7056d341e4e8840d13ed34162cd84fb03b216ec25786af1a071a8433c4d018abe137c2d64cff8d5a1aaa67ec5670b6d0f8e1f18559057133ee1f1838b071a00c2249c3f707b9124624880810925) (ReplayFast.packedGroup 6 0x2b926dbcf251b6e2a72798c52709213cbe08b810f14a1324664881a69e5b033c04580b69e5700fc01e82169e53364c2c78629053539b6044809e91ab10fc2228e6c919f23544674f27885a3c1a792c1bb036a2a32791c31d06322b5a32ac6550bad287e06180cb143d3c862f085d70bd639f62fa8e7c9e3f12ec26183549e3b2b942138ae69e37011c0218a2c849f14441274f199e322aec0d88aae9e3306fc0da8a9e9e2f107c20e8ae29e2b29442138a4e9d6b134475a48d588e62352789c0bb1b253c462248a829e1f03243504f0d895a0f6a343c43f088a073c0c940df80de01e406d80df0d0d093e10e824e9e170ca417a4f0986523c1e06d83749e0b15942db4f03825e04ac0184f0189e615cc6af4e278ada389a32bc657078d3bfe1448ef71dfb13ac22c4efb86720d6a77cc1c7034d3bde0b8818e9c1f09d47074de188de37842344ef588be073c22c4ec38ac23b0a779c52b05b13bc60688ddc9ddf0f9c2d54eed88821624725c37f1c95354e6a983da9bb716ac6ed85909dd7118c2c882f707860eda774c3071c923b741e0846f1b520724773c02b03453b9608e81029dc7191c34e4ee18d4a19442894edf870e0eda76ec3070b120eda6d5c5e11b553b6e23f859087ef0fdc67e4ed98d6219242c84ed7818a093404f85e90c2d3b5676085909da709cc1434ed18b2619243414ecf865a0bd2766c1db05493b2e23882410a293b260b881a29d6b13cc2b9847f1d6a357a75bceb70d653b1e0c684eb0421399e73386b09d8b0dfc1ea4ec388fe112a760c6650d213afe67f8d5e9d7b09cc1414ebb843208540c081e900613ae61c083f91c313ade32885149c4f13ac7134eb59aca144a312cdc5033a19d4312829081db0dd406a835e81d703b4075855a9d6709d40f882b89d6303d414c8eaf8c5617ea756c027005e0bd4055856b1d57060c754c4eb08b53a9e0618035008a03942f14ea582c617fc32ac5f501f1018e031805f00b619541e3435d8ada117a1abc35706b9182628185c2849f177c304824e9d471264750c07d07a93a7e1c7855a9d3b037c1ba4e9b80ee0f5274cc53d0a960e7a74bc12107a9359e2698d669d2b0c4c2f04e93896e132c1084e91853a0b62747c4ed1d1b15a42db4e8b83aa391a744c3910732156a743c43106e93a160fa8e69819e39a2058c08501613a0e22a82f481df03bc2ad4e8181ca03d273fc173032517be22a849a80c3018402e806302fa179c2fd85ef1cfb03d4005809e9cef018402e800d002239da73dc5f701f139e62f5809e9cef027c72780f49ceb039c07a4e7381da0412244c48906e939c62f385fa8913122417a41a1851a05bc0d04e6f9abe344668882a49cdb072c0c94d679ace16aa729cd7d1ca539ae2b78283050e07340c84d9580823652734c08b0155399e32485929ccb15bc6c383a09cc712746af4e61817e02f463b4e5f819603045ad4bbd806e00ec01c8bbc9cbb0c6c5724e5b95be2ab42308ae69ad715ec6bc8d6b09ed1a36190868c9cb305bc0be4e57840e064272ac11b0205394e28284cc9ca305545af4e4f8bda17e2726c0e90201392e2b7855a9c9314142c4830708d1391e199849a9c8b15d46d2467d83ba19f2721c1e304753906120815d05b138fe06180a29c7b1364270880a9c7706341434e39826e2ec271bc50308dd38d66be84cc9c670ffc2e94de98a0a37a2718c56d08b138be04580309c03142c7004e2d89c216aa715c5810af227ca714c6370d5216aa711c2c11c45389e0c6845a8c5b18b41474e258ade0e82711c1ed1a7938860ed82bb0969387e0828d4701d60ad229bc5370cc538762af8d3e9c37047c0814e198ade0e7a70bc32105e938562b582f49c170dfc1cf46939c16172434989169c1f07c46864e0b9c1e382c709c3811a29384628485c29c1f0fe47054e0d80ee0dd2705c907080e23f2704c5870b85381e284835a9c0b0b3c2e14e03823603fa700c2c50b8537fe2fa85d69bfb0634275845e9bf70e8c090832b07a937e60f38d0c9bef09bc2ad4df58d5e17642d54df389b2158c2d54df183ce34f26f7c181042137b62c4830706fe0f2c1db4de9860e0d5233cc2c11b7911b6234846d0962141c33c8de90345185630a85ac9bd705cc0c74cfb826233ea6f4c17108b5379e2d68d9b054d37962818585064a0ccc2344de38392126a0f7c37f073502ce0f780b3047537860e481a29bbf0ba431e80648d1f1644323868e9bbb024c05b4ddb8bb21a426ecc0e9023a03fa6ebc56108ea164a6eac1e70571374e0ea84989b9318242ef469388261a4a128c5df0c1209426dec1ed1a19369e19c838107f20f726aec56b08b134fe1f78d2d89be16aa68dc1d30929097e130825f01051ab607480fe8d43177c304825287130ee41db838901fd1a6e1e285908d2b074c24c4357897e0d5a349cd2511f91a3616e8308812b012c04a4687887e369a19dc01d06751836121860c8d0b00fc69f43e38b4e0f8a33ec59f1a3513de21e84f68cf7139c6de466d89ea3572333c2d51a590aa62cf82a8889710ec2254463887a118a0bfc03902fd05f601c817c85d300ec17442eb80760baa04fc035013d028601a80a0814700d405140fd808a03f2058c0430161067e023819e8343011c0d040f9806e03e2176c03b05d903de01b80f681eb00dc07a42fb80920bea17cc04905f1)) (q (ReplayFast.packedGroup 6 0x129e34e84a71a4612d2306c479033a1832100c1d904860802710cf01203e404c80b467d84da0ab232dc5891fd112a6136859d024e196c2548f0c8a7714ec15245b38576388429dcd9b0b651296714867c893f14ec24f84a51d7e16aa80fc41513153ee623f8fb8860b0c14237501d89a616aa80dc07704d1406612a9010a02f3c046bc89d0a02b11e46d1cd551b4637126fac4f31be9404e1c3900d1a2540460f18ec69e1b3c34156500f89be256a76ac47f1daa3b0a806c589060e3b74805cf450781398e0ce8fc68a77166429d8da50d5e1a8c731465b84da049c32d500984862aea803c2431d6d116627284589cc7398c2d5500589ce08526e1c2bb03b613846e149c988fe2722801c4d10cc540060a08147011a04ca7ffc1c504d115ee2bd85aa9ffb140c2664ffb826237527fcc0d51bb93fde265833d067e3cac0184ff58b0e156a7f9c1db1f593fc60988d129fdf00fc1434fed87f6345a7f5c50b1c11378618385890a0a37827f4c3071bc12db660c814f16d93f9e17b835e8c1f10f427c819d0c1d3f9620a897a9fc713ec6af4fe199fe3c027efc4f309a6185275fcebf0d393e962808fa49fbb09bc7ec4fdb8b5637cc26f89649fb30b1c6de4fd78a0611a27eac6970b213f4e020803f08bd3f46734813c9c8b10f47224d6d8986156a2bfc57f1ad93f3e1fa8f609f9b39bc2ad4fcb863a1782111c0470086088a7e4c04f00a211ba4fac4f113e915b62b68df69f8f13c423c857508c93b7e2c38ede9b3311e42ba8592895b0cfc19e8e6f0062060414042a987b612b4154450d8a1a366232fc50d06a912a631883db095236920bcc27102f111ae281858508d5196e2cf865b0cbe369431b84ab05593f16053814282f307940bc4fc3896e132c10b4fc1807e00f41074fbf805a04ca71dc0ef0265362e2b68e3a980316246c54b6581b202aa5b1cbff02b62d8a5a3cb6502b630024ffc9ff17ee056c5ae49ff82a2054c5a349f588f214524f4c9ff13d211d44fa49f988fe27e27dec4f50a290db60a380d91ba101961b68064860b014418280308c8f191c33f4fbb8a1a08da4f3c11f0201188e23c89e6851f35146d483c0843f0774136819d051e087c30986229bdf07946f74fb98cd2194422681f90a293ede238851487bf129c6af438d89b2158c226438b87163c0c1ef83e1071a0cfc018438b87160cf41ee4fb5806201447c44179830205e27d9c26f1ba93ec6268847f0cd2194476183450a253ebe19e8f0302813eb62d68fab9b3612d27d0c47f1ccf399c7804611833a18447d04fa983aa126a75bc4f309a23c0423f8eb68c5b06743168fa788ea37127d2c1e309ce1332768ced10a293e8e26884730cca3e8230ac6151abd3e862398dc49e97043c7a54e538882394a04dc4c7013537d62698df49d630444758448986521222753c1091d4d3a8e1998ea28c4b1604312460d89ea1832342c1c30d093e7e1368ecc9f13140c7c44d8189e636027cec11101f13e4e1948f929cb3044473a42fb86320bea0d7c1af1cb13dbe08780f49baf15d46eb4f5f82423d7a2f7c1cf0bdd3cee0ea8f6e81bf12cc06f4ec389a23b0a730c4b31e75395e0e58e569cbf03047304e3d819a397a2bdc4d31c7913de2bd84f69aab167c6aa4ec983863b22304c5850c1137f62b68dfc9a9b05c46a64d39807e34e27c4c5851bc1026e077809b026537d66fa8d809cdf09cc7c4449d893a128c7374d6383a2358a7cdc2f5005202aa7ccc1cb031d38c62b5845c8c7f063c718819085d300ec31f85e100120ba27cbc0d31bb939de73b80609f2b12c426082109f27010406d80831f23008c17a4f8f81b602aa7c6c09b013213327bdc56b1ef53e2e06e83749f1309c40184f8788ae0bd27c2c02f032137de2d38df69f0709c41398d7c9f03375469b8e9b825a04a46b4423d80f63a6a11ac23d098208d2110c4f504413c162748f048ad334f42b484b90b6d3dfe1688e109efb07746904f7b89ca116a078cd930bf239d2077c0f101dd3de61a48f77810e02ec0504f75840a1332732c325010518ee0248daa86db18ec1b642198c560a6a107c20f0972086200fc025003e00640158e649d070cb47414f7385d6190432582f88c7b019431e82ea9d03041c7404f7184e634ea7b7c12305413db62b581929ed7063c77e81929ed3031c1a380a09ecf03ac07f4f658b0e38427b1c5ff02c53d861c083de9ebf0cbc21983d49d2b012474a4f5d8032007c0414f5b82e609e200ec017003a020a13ec27d04f6156a73ec5e91cf93abe75780f89eb301dc03d8ec49eaf0b7c17a4f5583aa125a7a9c68d1ea314142354f4f821e39d27a6c08f012213327a5c03702c617fc30085f50bc2001407a4ef783863bda2f1c0370bc50d3e01b81130636178a17dc2db08c20bea1a5c34b069e1332743c32f1d0d179618682db05f20ba42f2864c9e93157c2d6435386a20d4c2664f47845208c426645ef865a17ba6d8c5df0c560a621e3c11301ea36c41e34f4581d236a27a1c027016d3d060d7816f02fd0c5e01d83171b252936521846114993cfe1d68a628ccb1134332866e9e7b024c6b44f3b898a3cea51cc0bd14713cee10b88d504293ce62888a869e6f044c5444d0f89da15046874f35868e031c0514f33827204ec5324f25865e3a72463c43f0882230c463847911893c8e7918adb062a) (q (ReplayFast.packedGroup 6 0xc27ebc78309ce1e047d9856f03ce169c09681291ad207840c08d1e8bab15bc01f828480af17dc2ea805701e9366e6cd8dc08d3715dc34d4eeb8aea3baa2a1c5430a7a3b2a27bc2f708ea13da7e7d0170d653efe18083548c4f04540b1862705311d9e7248766893b0aec24e4faf82620f927d6c407082226327d0c24706ce145a786c2c3058a25044298f0d121108860ec824304413d860ed82bb1f593c360938d549dd30c9c771c1cf09353b2e2828ee89d8314b4727c4b706a938ee2ba84d308f2376a71ac4d31f8e3b8c2d54e2981a202da6b5c2f708f235aa710c16d05b127b623c847313d9375e2848354927b0c941844931927a24c41fc893d1c2624c24a4c263200924f64a484071279373e7c68e3a9b9b393c7404dbf81d240026cbc093026525262e489490826349449842fd8242020c192832f06ad089e17e835682eb07140ba8227034535ee19580410096034c6b140f1822603c26b9c56f050d0d3e063834e9aa315bc68c4d4583da365a34cc38d0d3237ca68ec39d07060bd22dbc0e50bc515b621f856c87f70ccc6e943e387f604c415c85450b6e0f8a3fec29d0ff933f612a8f0c936701e424d44ad88ea12b46eb48c5880213b467e4897821e178a435c47513d5217e2c28fd68ffb073c13f47cb824a04f22d9c4e10b651dfe0ba81aa8e1311e423a88c489d313a47e945b7896e16da37fcd5510d51bb60c18e928d9f348c6aa46cb89e2144a345cdf31dc63e9a330c4b708bd18861628f648bbb1774112450d8b46161c2ad83c11a8a047c7b344bf84da36fa253c589094d12b67608f7c89571a642d5449383ca068a1f8c2dd05e90f7e2b58efc87b313cc289437d824a077a12fce27031a37f413f832d053a0a7c12f8fce86f700a47df43179a2e0f52156c6690c92113c2ca817b1aa1078627f8e34802b103400a41df87f23d8207dc5a50a19005624985b907b2143c2e9841302da0ffc68e80fb07b205b41ef801509a63c04357855f0c5e1ac42bc826d0b3e373c15681d7095636941bb84f31e021acc32883f10ad613ac7e983ff1a4a1c2440f8255042208540c480a9033f15ac1d1839f05e635ca07dc16d07fe34741ec816d07be005478086af0abe0ffc31786b10c9215e4136859f055a12ac6d2837701f615bc70c81471dde0f0c1e883d3007a02a4011859501060a4c0c3827e81f7157c6fa8f010d6613cc07d83171f621bfa07dcd2511550056714855f07fe005468e856b07fe3c04357862f0d6219242bc826d0b3e0ab42558da506ee03ec70c8141028e0e8c1e1803d011a0bc42ca80ab0526019c737828281f734943e140159e0238a42af83ff0d62188435986690af209b42cf84ad0ade3afc34587ed02821b2c36780fb024a3c04357862f0d6219242bc826d0b3e373c15684ab03c2077c6d283771c320f0c1be837b0b2a164400a829508f2181c0cf44ad8f8e1af418b43df87fe05b468e83d9095a12fc2498f010d5e18bc359865109e609b415681d709460fc41ef44bf87fe05b468e84ad07fe3c0435986690d62124c2bc826d0b3e373c1ef856f0d1626cc25f885e895b0ffc0b684931a3a3c04357862f04da0ab40ed8d250ff90fc67138ecb1d8d0c5e2af8df51e021ac432486b30cd213cc2bc8eb71f423ad47618edb1f62033414b8295062e19841f843d98af209b46e6855f1af61bb425689a907b2259a256cdcd1af61bb445d856f1c52200c3be877f0abe15e41c083f91d720f0c71086b10c9216541498ebd095a0f72376cd7b1b9a157c2bc826d0f961bb41ec88971d7e103c4ab46ed87fe05b42dc82a31f5e15bc0a081251b9e1bb40f182551d8e12fc800802d070a3bba376c3ff02da051c054803d10921bb475c83d107a60b2412f8e9101053ebe69288ae8f9737346bd8e290f963afc3f88d25081e1fea777c39f07460f4417a4d7b882637342af857905461744812826309ce3f046d388a90ed6403c77781e32022256c1088215134a05ec0c381810152029c6c3902707ce35ec7ed8415134e1a944bd86691f5e3922813c56f1c320e8c195808305ea059401690009ddf403c2b7876b04c63f044228fe31b9e3bbc357812502d205942ec85ab07ce05140539027030e06040418d871fd23862813c2d504fd3bbe7f18dcf0d5e04942ec8eef028140966e68e291b4e1fda810c271071537362498dcd13b2349420989be897f05b41f98381097e0f726e6c4930ba240841eb8dcca047156c0778278a043124c2e88da71359127e1ff814087bf349445943d987da34b424f83d90d3a33fc69183de9c530aec714468b8c921a2a249c4130925405e2cf84fb03ba198a345c43b0ac21a2c80b4fb989d20e92249c40d092640842798f010d661abc3178401074a173c78284cf09da408c7dc87f6a047173c4d250218926173c2e689a8a03f0cd46824493874a12dc2494fb98ac23ee47cf50179d863b6c17383c307353b6e2b08eda9fd30cac1d14d4b84be352a7e7c083054202a40c6820e9f5f11c47bec56109b61132786c1e304213afe1ff837f07963862714c5790abe12726c6c89f180222b227ecd8d0b2912d61b28eb4894f0c1c1e0449d84da12742d684a70969122e03c807705410f7e1ef82ac85ff122c2c484fd05fe11a26e7c4fb1ef912fe25b84cb1e5612fc12a8e931b9e06047d7461582623f3a25ac49d0c29) (ReplayFast.packedGroup 6 0x8441408d7090c3086c329855708821504430819d0506234a430c2a3088211140d582c915491bd64de88d28ca710fc2208daf059a21b45528653053e21a2329c2cd159221b431182cd088212ec16984c51b5e08dc2ab8d0d0ca621840ce89fb0dea357c259852d0b9a27f415d881711a635641b88a9890c321b421f84411222244c23a89188ca721b425d82d3098a36bc1668237087e1104433886108ea194a4fdc931033a20da436c2cd1abe2b4a329c9fb1232067443643c99cb60f2432985f501ea2934529486b9bce2a12311c623087e110435a886b13ed38ee71d831f063a2b8a71dce5d15cd38ae21f84431e15379e53b8461151536be22084451df11bd639987a1033a1bd24eec9dd1515277e262855713bd368625d84c31b41357e22081d5087e125c6af807f06660a842aa8e249b3b0ccc0e9c1d30a6935e653d81f914fd35c646f8d710f9d356626284b31ab135c615d888c9abf10fc22081d51abd35b625d84c30aae12cc446871f1f021f3a566ca1715960d1c5664d5f865a125a696c9ab13c1344637986f51d35095e12b86dc9913283453d81fb14e9295610a8190944f2954513814f14c932060e2865c963f12cc2628211163e2aea5ebc1b9037a2a3a58fc5410aae0a0454e8acf03f21f3a54cc03f098a12cc10a818701b6020a500c44108860ecc18449f389be0fbc2d849ef87860e824efce9b057127767888a7493af0fa44e349d38aae1754262843f096611142a082811d7a26346b480a70429273625983a485333abc14c44ab887e110425549bd8aae150414149ab93560fac6d749ab935e0fbc4b144ab919611cc469444b8956112a4cdc0c90c4d25a608b8daa8c471104311847f08e627ea311c43f0882188c4f7494b95163ce453d494186560e7a45eca9915c2112456a468f81d23cf2232c5750ac211d4347846490d32374465847511a51eae1978d9c8cdf137c2af84791dc234b2233c55f1c750fd628185851f910e1e192832f06a90bde1c38ff105ee0e1c1fa8467082a10344c544678c2a0e1a1fac7ab0f5222f2147c54d051d0e1e17b894f070e103449f438787ea0bdc4a78d17082a24a217bc9411296172449f840b12520e1c689900d126221a417b85c5058a253434988310d6a38ac2af84f9033a119c33785d91a7e2482434c8691a25252e16189419282384419c854b1f5d25064a08f651251250620585c9127d24567a380949213014473247a581a21e8e24582d88f07101c20689c48d6b1ad44a58783137a1e943d188bd826235c235ac783137a1ad4429c3f91a2d1ad64298a010d6a10244cd485390a6049448448698b0e0e1c8058ede90a7242445e88690a12214c48a8783137a0ce40ee8d550c66184c2dd896913e638ac4a04969870e40324a0c4f9033a089458f846690a7214c35a49098f06077c4de48bd8a161ad41628e0910a7102c4cd4805823a39323c1c4070d6b027469289bd082602742e48a008d4f0744134466b87da34b20fbc3230611027604e89ab03ee0fe468a433f8ade1694261833f1f990f962d28d6d07c907de04e8381135503ee2708f60813b03ec4ee866b13be02744a0859f0b9a25a44eb833509e6231420088051e0a076c4e681f70d662f5a335c0fb0b8a27720fbc43b200503ee4b480fb0826277a07dc09d128203ec15d880503ee22f207dc3ed09be0cd407d85db013a250409383db0a6214e46f341f78f061e04462825f13ba273426f83ed0ac607dc2d5869d1a463c3229ac441087e125a143c535050e14cc68842879abe14bc29a40fb81f626ac4b486b513ba02744a088530576201445e86a70f061e041f68df304be273207dc0fb117a1e0c3c083f90ade408414340fb813a250435a89dd10a622f42b782bb100a03ec4eb84d30d4e19ac0bd818d139a158c6f9844f07ce0b9c4b483ed1b7626aa429c90910a6274c40286b513ba1a9c6e089cd203222f2484c635013a250425f890893a718d44e9809d1d9a250235ac5c513be03ec4eb86b517af35842be890893a702744a0826d121119ce26985ac81f71ad42e389df01f6214c6c1890881f7171c4ef86b50ce6201427381e31af2274c22080fb082626aa339c5cd13ba18d404e894105763e7c48442cb83c619ca04ec09d0596277c1618fb305692c7e0568fe6931b073c0c842cb813a1054209898d1a2626aa04ec09d026226aa0fbce110b0e3eb204ec9690826277c2e289dd05860b2c1f68129025a027458f8135027202ac7348c8900ee2e040a780ff1869027620989df0586383c3c08783025204b4165809d117a09bc7eb409d8596201404e841313be0b0c2e289dd1c1e1e043c1812d066a167409b8d8717ae07dc2b788bc97af32045eb8ffb821e3a920fbc2cb100a13840fb81fd117a09bc7ee8d2f10a6242430789d2963f0b0c70787830f02361c45e856f04de3f746978853035624244e9819d163d3f5e2b780311b0e37c47354fb384de22f26fac56b1be30bc41d14d4b859a3542165c2cb117919ce2858672859725a413782cb1ff626aa165cfd713ae3ecc092856f066a0b2c25984ed09d627744e683ed0ac637cc34e865907b60ddc1bc8df7131a161c4848df513bd0b2e3c1878105963ecc096812904de15bc0f38d51050e06040c380311b0e0e8c70c82ef0246352c04142cb9be23ecc0f38d5102720b2c10a4fdb811a)))) (q (q (ReplayFast.packedGroup 6 0x28a421f84431d9e03c20b7c4c50aae10fc259854102f60a1410987cd06121f1a078ce2b15162a1c18e8a3f02de2834063817d01e204440898a7d1af62a22078c0f114ea11cc53b8047151606ec01c85d70bea106c73a8a648837034c38f8a8082fb2a1c0b78a0d018e28fc545831d01e229d40dd80390096010425d84c50966252c2968c8904261b5c0be868f0b6e295a0bec6d7141a28fc5328e6d0bd604fc2f083951e6d05be51f843f088605bc0898733151105be0258443088a0104045803101c628fc5438a8b01e229d40dd841b019a29ec2398a7702de03d42fc86051d0a05f220dca8b01e229d40dd8a87063a106c0258443088a0104045803101c6178c51f441b887e110c024861881e3112c54580f114fa38ac1ca8a890b1e0e3425d84b3129614b435a40f1951638ac543831d087e111422181cd032228fc01b86bd1512044c225841b1cae0bd453d83211e6603340df8a85009203c220dc03703ea0c7426284b3141a08540638e7d08ee106c53b473386560bd2387c5550a820e7a35ec39508951a1e22088cf118d194e26e82bb1b8d186670b8a84815b003421f84431e16003405684bb09860d64301c43f0886385a2fec11b0d5916de08385b68a5310fc22085291a35149621f84431d9d112e2aa843f088615044a082f48613158c26c844a8507046c726424f809a03a41414239898612ec1ad41f7864a2802006c00d149503f60258e2e81bf14ac74e40898a4a1242008c441088607da006c00d0f3e2afc0de81b9156a0e3454b400d801a2b5c3cf8abf0222004452f80e501ea17e404486050c310226072804515ae1e7c55f8111006e110422185f30bf217f46c9830b1e460c3c56a8309074e03f41468239154d00460068ad70f3e2afc0888037009a022406f85f90ca61af451a80430bae180c1278a971cb203d453780e3002205f41418a1b03fe2b2a141c445088600f47ed424f801a2b5c32980890f3e1af451a85570a820a0c3cf838d156a010c55f8111006e10fc22282890d0e06545538adb03ea093a35ec0df0bf201343cf8abf0222396407a8a6f01c61a3c03880fe8ca703340658ab505ae2a0a06fc00d15ae181406f8619819a03043298ab5146a2a9c239c1c5083708b432e40df801a2b5c044879f157e044401b84bb0966364c024804700862b545538a3501be020419283270cba2b6456d822d0b1e2ad429685110d69037e01b800d15ae02243cf8abf0222364c0248ad514022b6420d8047154e1e7c55f811101be1e84387816302da2a0a06fc55708821504695828481130c2c18d830f08e62b62006c00d14de02240a68a8281130b4456840618112031404f400d801a1ccc541400d801a030c05e8a1b146a00f4025868f02a2297a006c79f157e003421f8441035a07040de8adb156a14a41988494801b2b4440b85eb0c32037c167879f0aae15041428a97157e04442aa8ab5104200344308a1a801b00dc0fd809f1cfa1af400680610bad208626284b30421037e3cf843f088a0e3455a8821032a0a240fa80df154e093410d821d1bba28d2410c79f1379205e3cf8abf022239ea3d0c5ff0bea3e723cfc2cd15a11cce2aa85410c4d1c7e1178ddc8e3b04ec1d1465395ae10fc22280cd0182031c55a8a351436395c7348a9703ea06ba313c137074511de02381b50bad11ce5008ad4871b155c2a0828311a9074e18581d31e450a0623a84730d69094623b8149029628920d5c43f0356110448c82511e620e3432985570a820a021c6c7330ca6274c3434251888206ac4898575087e244423a82511236158c3298ad3158e0b3c16887a115762a2c0bd81bd01920e3434c86690d2e1644211862684a3194c1284281850221f237ac441088a07140d346238baa1c6a255c0f900920c4c6ff447794ae0554514446583b614ea11cc441088a07240d341ab88ca194c37a8239159206ac128c9bd0c4506ae0d58653137a2af438f871b13bd06ae32985570a820a0c0d58a5d111a0b3c5598251019229fc08d8e5501fe03a45358d1310d109463298abd035629741678ab3037a237c21f88cb09b2158c44682510c323fcc12642518ca62af41678ab3037a2924088871d0e3210fc2fb82510bc22b3c185853501ea01f407180fe84a31c6446584770bc106ae3298abd0aae10fc22084450a820114146810b1546069c0d582331a5234ac0d681c914662acc1408acf017e1c6446584ab08ee094238fc04d009e21b211cc79f0e3e1e7c23284bb0aaa13142ab843f0966110422284430a82188c40b8f2b1cc2208433c8255042234ac34381930472020403e808b0062223417a886110cd21a609388b490cf10fc2aa8557088203cc0818d13116a049c4348a7290c304e41d14817898a155c6b886791a220ae23d0c6530f41188e329843f0882111468785cd032a124431187a195a60b3c58f479f8ca626f2232c8610882111410d81ab087e205c3cf84f9033a2a9416782d114ee1e844a3895310ce158c0bd8fa3129e17444a889450d16108c23247a1953e1e8455186530aae10fc2228541050606543e781f915191e8626284b303ea3cac32985411a3235b23cfc86108821e843cf89df126121b652e828d1545205e2208445043606ac21f8d0f0b9a188c2488aaf15a606741678817201227da37ac65308821bd2433c653098a155c25985411546) (q (ReplayFast.packedGroup 6 0x1ebc2b087311c4616cc3a34655807e01042b5864f89ca117a326cd25062f0fe4038804100ea0c5c1ce464b88020e8a320c3d508020e72313c0411b65005e00b8041073a01c403a85c90c81005e01e8019002e01041fc83ff0c4e04f409982c71b7a15142ac83a100e201d4320c62107a918ee099813c8c4f10041ff83f90c4e1dcc20387848c4f0f9c1fc83ff073604dc6c886270abe18ec39e86c90b661c9a31dc3f90816101c70085870eb5189e3c084070ee118660ab8b408c0f0d1c7bb4603808215bc2ea85658ab20e8a276c53d0a960e8a274cc471ca22fe2239c3191d4d119639f82f90e89118639482f90e5d110e26c84e10d9910a60b6814687e3138423243bd8e92103c3a5439b84aa3f02198c04107960e7217dc41308221da217cc56509d10b6e680874a849f078c2768f2a849b034c7ff405586420fc2029c0530012001c002800300aa015c73c4213806a010c78940fd843a093207acd4f1c86068a02fc3ff1d310176008800105ce15542a0805d00be1c7452b405f80ba000417385550a82218402e801100b2000417385550aae10fc22280f300be03f451f8a2901ca030405f8a8714f6395c19886f514ea277453b80f51ce23d020d0c00105ce15542a083a281fb155402e800105ce150438e405f807a111422180fc80bb000417385550a820e8402f805d018e004454380c505ae2ae202ec0010342017c06280bb145e0d3455b82db14b201741d782f90c9a17d47408a44834302e42958e8680bf28240088a0d00020b9c2aa854102ae189c50540118186004402f81511411017e0618011049e287c1988a23017a281c2398a11069a2874230805f00961a3c0d0405f800210fc220803f00be1e2a0d0c01101860534505405f8892283a008c24f019602e40088213011611cc555805f088a10fc72b8a9b035e07d4055405f81960044109804b007a022c6b480e300b218142fc80f5149d004600080bd00be004451b82db049e0cc451e8445087e395c5158449007a017405c81a1009a0dbc197811f01060bac0e28641145a192c17d436f80020b9c2aa85410741068605e8a370002093c1988a3d089215242aa843f144a0684197836f14760ef41d68161130d068605e8a2500020b6c1278331147a112402e81a114760eb47b941a1817a28940008449049e016c05c843f08821bd451682fb08c2193c3c686071ac606845184011849e02f402f85490aaa0044191839b0c060eec214852b1e0d180e000832305ce15542a08a0107410e6e00082e70aaa15043018a010735180e0a88a2480bf017c2a081390a53000417385550745106e0a68a7280bf093c04580b9029a017c5364331866214a2127c0c90c32054452c824f029a299a1e4c1ad037e06ec3004089887e1104044400d8192058a000c00d0d7a0002117c15114c5064e1878d92815b0c4c6c9405f845e02da000c00d0a4a106c000805f15ce06d46d78aac80bf000420d83c90002064c0da841b001a38ac05686031556109c02f46039b5e106a300c4c5087e12cc2228a55151d017e02f805b035a10fc2228daf148628446db819103ea180a0c9c00100be016c0d6841b001a38ac056843f088a3c745298193032207d43008a230c0739f47b14601883600041e4c193087e111472b8daf1e31064e6d78db6800300043018adf0d0e02b40068e2b15c6032c5738f2f14a200dc74a86008003106c0068e2b015a0004213819301920b4c55c4193815a106c0068e2b1c76180c31d8117032600dc32a4193815a00040068e2b1e290006387800d1c5638ec301865d087e106c0c980ad022e11041ff86d700021de43bd84751b5e0f2236bc63b12d119760068e2b015a032c0648213143e2ae479682551cd118063008163015918ee6d7844a8c07180c0064193801a10fc2218e17015a045c0068e2b1e3a18ec5118ae5019638ec5708049006a175c2fa841b0cae294c1d381931ede047407181008c772b8402480ad001a38ac57280cb1e3a045c71d8a53006e1cca20dc00d1c5638ec056843f0886106c32e863b0dae2b9c5728a231e3a032c52982f5006e0c8457080490e67195c2eb81930bea093c7a78a728daf003432e863b015a106c7158e3b087e110c36b8ac5158628545238427019600dc17a83211582012432b85d7075a17d452d8f4f049e29a236bc70f001a197431d80ad083638ac71d83ff0dae1ccc5718a511442032c09c85e301ce29c2399c58f083a027236bc00d087e110c38782f5064238ac056804915be2b7421386d68e3f039c2f1465d898a10fc2598441088a06b432e81c1037606d45488aa11922064232ec1ad0882111456381b3034e2aba31dc687015a030c0068e2b1c7618ec7a58a528c770034715865d0d0e02b40618035083638ec301863b15811976343870f0cba1b5c528465d8d0e02b420d800d0e1e38ac71d86030cba1b5e2c783ff0139197632e8ade8d0f02b40068e2b1e2d19760e080ad018600d402486548c3303240618a12889701240238aa88837045c08a8ac4861306b432e8db68427032c51c419395ce3cfc57040ad801a02b4225416f8116024c0a240f188ea2652056c0ad001a38ac1f380f1097610fc25984450276330404082d705aa26f42968193139a05f455d8a23159e2a740fe816e82fb11044638687050211fc46640f18a4a0032056c00d015a) (ReplayFast.packedGroup 6 0x1ae416d824f0576005c3708fab049e0aec00b8d010ddd0cc61278019007e0104267835d08850be601f804100320d74272824f0abe1ad212bc5d50031093e00c856f007e347c12780170de2095c01987b1007a00fc10786db05f2090c2e387a685f3093c3aa8041003215bc7f785590e8a00fc1d18257007a083c36d83f90ee60cd41ff807100ea0e841ea84e3002e1bc439781dd0b3e00cc3d8801b0c1e1e6c281865a84af095c127801700661ec403780730b8e09a212bc24f003201046fe825704c61e9a12bc24f002e1bc4198824f0f26143c03980750936093c00b86f109ea00cc3d88019003601cc2ea874503461cbc0ee846b0c221e6a10fc581043d00661fe80170dbe093c38b80330e360be40388019003601cc16782c3059a3f040d186f901fe1bec12b8d9f182d0ff6019871b0b921c347b2840b0e010fce0438dac877b00cc00b86f308e211d423586ea85f300cc2e3871a849f17141274245848a146216dc01703ba076c35c424f80661c6c17c80330f2a1ebc2b085cd0f5211fc26880170de613d401f824f04fe1b741498731048615e4768424588fe11d43cc40338066091438a42578e26090c35d42458066091416d82570482090c7e086ba85b70b6c38942578066095c17c8eb70e2100ce16d824509f600cc01f824f0baa09fc14983bd0ae60fcc39584610d7e1584268847f04863b421f9c2db048a00cc00a87410d82401c23243bd807e09fc2ea824f048a13ec01e86d90e5a1d0c0ec8d2105aa1f2a198c24104863f0436d4317807e01047e9845d099e3eda17dc56f1a3d0b6e2e68257806600fc38b856f1a3e1cbc3a280150f590916122857c849f00fc7e082d304fd09162b78017007e347c37086e3002a1bba019c03304ae143c2d485b90ba500ce019824507e619741de4245806615ac12283970ea60ff43a642459a4a00cc19883bc8067095c01982450aba40741f38316848b00cc12b803d07e60914207824f203a0f9c214424f8abe1dc2122c3f30cba1d6c335855f0ec500ce12b869d19fe00cc2978d608067105c17d856b093a349435186490d4a194412b84d309e6143c00b80330dce1dc435b82db049e15cc1d385150a2616442c98245048e0d8c08c8656893b0bec2b583ff04ae103c039850f00ea126c2d48041073a0cc41e187630c821d7a17dc65d07e60b6a12bc2fb0e260bec2b782570cba0fcc3b0840f0edd095e17d86b50ade192c2dc803f00821df42d984711c621e3c204825685f7195424e80170dbe194c24e86870c96166c36686230d5e176433582fb0b95188e6c186be8b971b1c69286c88b37127431181d909f6192c26f859b0876193468186af0b95193619a864d0e09172e6c186f88afb005c36f449d8ca6005c32a85d50afa127435c457d8ca6192c32a85d509be13ec2be86cd0e7e0764143457d8c9617542e58563087615bc26f8dc30e42189c2be901f0e711a1e2b186228ca700f401f867a8c971bf432586530b9700f401f867b0b961afa329c64b0b961caa325c6fd0ea2195400b85d50c96127637486e30dc2158c24e464b8caa192a143c2bb050d192e3a686530e69188e32a87108bab15bc6dc45cb8ade00f401f85cb002a347c360867b0e81172e01e803f0d6a19ec36c449d8afa12722dbc4f30a2913de02285b6862f00f421442fb8ac634fa16dc5b905f610543ad4017862e0ffc16d856f062e0cc400b8d250e090e6e11d8d4f0469005e16d8017081e15bc38042db8c46172c16d8717002e388c3a280150e5d0b6e343831707e60e6c2e584f70abe192c2ea82db0e0a0aec71187388bab1a1c18b83f3002e172c2b980410d4619242c8859307860a4c1d085590baa1c12325c0170abe15cc020866b0d46192432585908d0f0c5c32e83f30b9600fc02084711c621a1c2e8824e8d0f005c207875f08fe17443b0465d80820dfc1e583a087370e6c2e8831687370c5c00b803f008201cc03a839b1c6215ac22f849909d60fcc363840f1bda1b121f9c04107020fcc1d1439b862e19741cd8d250d8d1976039807509361a1c32e839b0d991a1e1cd86d48cbb0c5c020801709ee172c31186410c970f0c1ff839c8c8311fc27984db0ac215cc01e8edb1daa103c34b86910ca21764289866b068e1d941e58b328c47173c18b45cb862e0ffc18b83310ec6005c692840f0ee113de2e5875287fb1584020839d07ce0fcc1fe874b0eaa103c26c85ab0e921a941bf85bb074237b429e874f09ee0eda2e5c0170e46005439a8e230df90c5e31185cb002e0c5c39280150e72388c38246238826005a2e5c017013a0c5c20287708b6715cc020855f1c3a1a8c32485910d360f0c1d0838106fe10143ad451988f21e2a12bc47108fe11d43b08e491a0d093e3b7847f0ed9005e00b875700e601d412b864105f2126c31180170f5e1e542b087a909aa16cc037803d0b961a5c33486511efa173c3c38375049e0d9459886dd03f61462311c0170c461eba320c01700821c6c2b786411b661dd2320c01704ae1ea43d787b10abe16cc33586a30c92172c311c5790e61172e38d856f008216442c983c305260e842ac86228b6701c4037803f008201cc03a847108fe38c43cb4257802e095c2b7871a84af005c3ab801704ae1ec42e58071008201d42d9837f0c8116ce020864a84af005c32a87950c9a1dd41f6871b04ae))) (q (ReplayFast.packedGroup 6 0xc54007467b86520dd2338c0d90d4d197623c8eea850f076c14340178096005a32dc093013208ea32ac0371e41194e22a8f851d05180e76481c90c05193603e901a8c972d54622814f17d109e601382788c8305dc0d3463d99d632a42248ce4868f315c62c83471621188e3118aff018a2f2a311c0c7019a2bf22cec43d0b3a188c4c84279804a09e22d0c04f0392020a231c1db0cf9110e22184628b3b104c7f241ff83fe15ee224833e8ad301ec040826888c7329c0fd8b2a887b1034205840713090fde8098930878b13fc77d437d83e239aa19fc33f10221f64368837d0ff20fe429187e5002a20321d4c27103210df619f841310210cfe19f85c910010cfe2e285c7101e20342af83c50fca0cfc2bd869d1a460ea416287bb0fb2101c6aa837d0ff10ea61fb85c70b8a203c40683a9067f171419f880e878b1714407833f05860f141fbcf650fd90f1616185c5101e20342e383a990160f14233860910110cfe1f787e8867b0cf419f42578aee19c43248e4508c60ea42c8421f8c7a1734711856907c617142d08903122e209c2e7890d11d60fdc48c84d5066a13d42ce826f0356100c47b8e4b043e15c4489843d08f2144c341868104ae340c48881d90b661f8231ec5690b8a21f22b4c5cf0ad116d618182e4806709bc0198d508ad310042da85c50ad2101c46045b58b9a0f8c2e289c512c626bc45a89c10af2388c13784d5109a16d47828e8f136a18f43ff45b587c6171445a85cd138209bc2d085b50c82352c6ad46419c46190426580568c8321340d584cd1a6e07c43ff860d1376378420589848c7b11fc12b86830b59095e2b086430c9211342c9817b0526095a1fbc91711d60d9448643e387ee12e41f1463780fe383231ac1cf03aa095a316c4f111a5189e26a83650d951816302840b0c4d1816313860507fe0fe4311462786fe18141ff83f9130a101c4c84623882226ba308c7c30576220a302c3f906fe0ffc20984150c09183e00a88f88c0b10344bd44939fd20e7a02bcd51059a34f2003c1e3092500160048007000a000c02b8e788c07095c13881a28bb700d40628d9285730ae4759855704ee078229ccfb10d65004e00380130c790a9e29c82a68bab0cd433583ed1aa5172e7a680aa8b6709bc6c545ad84863ef22cdc59b192e1084649459b8846109c67a420189ae08022cbc277093915a66a882cd0ad1080601a8039040106be0d786050bf23a0200bc0170f55160600b89de867f005c19f457d802e242217ec01705f9097e00b825e833f005c0cf41e1802e0782182c01706090db600b836c8717005c1c5455d802e3ed229dc0171f0514be00b8e6e8a47005c67d4519802e3c0a27dc0171d75138e00b8e52899f005c6e844a1802e355a24ec0171af9119600b8d8688c3005c6b44031802e00c2041c0170105110e0fe81f9163910a600b89df0779103e2d18ff487fb08f474341a58a16140c0d240d381a61e9202bc03700ad064e024819281fb02fc07e428f8ab20a3a1edc5a71a8909362af8e34845b08b4126405383fe014a165c2c505950ef62b78df686bb160431642e98b123b2a050c4b71fed026e2b98e668033130c04d400f868e0ba42f580a10006003c00c41938196064a198c04b00a20d5a18bc5051f910be625884b706b10a960d88dc901f90a1608b81150b29095e2b7828480c307f4030424f8a4613ba07ac1711dee3b2412a80f4848b0c5401d80cb022a175a10fc5a704de3bb206fc07b00f2126203ac32f01bd01ce18a831d19e101c601b803515f101062bb83c51db500fe2b78ed2807b18d431b85db0d520f6c25085b080670b346fc401b802e0134344401980760d1c18a8dde802f00642b7801704d63fba00bc24f007a158c26c80170066091400d86e103ba14ec00d8033007e093c15d82570d7d006e019824f00360aec039401b854a15e401f8293003200f42b7801700e2006c02080751fde087c2ac82570d720e8431683ff07aa378436942db8962130410b42a5848a00cc01f824f007a158c26c80170dde077429d82bb0db2095e1698fc080e700cc01e824f1b821a7469182570d46192401f829300e6005c00d81a30ac612fc2bc83bd0b25095e00b86ef097e1cb2019c033048b0f9c10fc0190ade01042b28fee806700cc1278df3007900ce00c82570e421d0c2bc80170dc600cc3a3803f052601cc00d81a3049e00f42b1843b0b3215bc02086a50d4616ec3248da51f4e0ddc498846b08e227bc2cb403f803200fc13f406f9b360a9201ec257007a1d0c12b8017007a1b8c02080190e7e37f4360803f06ba13943a0824309ea15bc22e8471099e1c84127855f0af2359c76883e70526180a01ec0190066005c038806f007a006c01f804100e601d416d82451bfa1e5c7e081a30e5209fc33d824105263ea43c7846b09ea087c3c5424585b6093c00c803f00820cc4122835d0d9a0aec39484bf0c6e1aa43c88f49049d091612780190ade00fc02082450d9a117435f86c308e21b642af857904fe0a4c31385930d8e1a442ec866a848b0cc412782bb05b6005c00d807303460ff43408245062e12fc31b86a90b5a157c17c8790862f1ca4272872a848b00642b7803300e201bc03980750a1e13d41218515062e11c43cb879108d609121fec24f0c5e176425f85ad0abe1cb216dc019002e01043748dfd0dca) (q (ReplayFast.packedGroup 6 0x3e46a4800c843b087415282990d7d0a9607e851100062f4c20b8c7d195a3fea10ec437043a051a14dc3ff0ade1b6414cc5591a75092e5818b1704670c6427b421d8ade34ec13f81410ab2023470c83a31f1e0f4c0c38e271f25086669d85590c35000e10e80fd037e1444120856f0a1e34ec13f8559054a044407c82990bf618ac14d847900060ffc20083f9001202e4123821902361b0435e83f284331b142e98ec908d6213c2038846801310041ff811101f217ec315829b090a163c23f85f90c8a17d401b827f1ee2143c10c8d9308ee0024175823302361b046098395181908ce3628ec917e636a4636400381fa06fc152811101f217ec30e82991a76156410e8511048215bc2878e19074608cc00180b9017e092c33d82bf02361b041f9c3f3051a0b4465b43f385a230ca15fc14119062d8415f8ddd0b521b12001c0fd043a0a9469d85591c3208cc2b783a3037e044407c85fb0c560a6c24285f90bda17d401b85110a1e08646c984770092000c1f9861b1e12046c3608b05181210660fe809e87e734ec1f9811b0d8230421f9c6c3192508ce0df8299022209fc288824102da3afc24f8e210862351c5fe8219051a02fc6358b6104663b22152cd3b0ab2087407e85110482143c15284190c3e0fcc05c86290c451b1e0b486bd86ea19ec36b43f39a761564152861f07e604f40b482d117b618a674383750652389230fc56f02761b645da43f384820a940df813702722ed416c8baf15f201c431481fd171e0114085858d176e0e547438bb301aa0c641f98b388b1b0c7c79444198a1e03f42888d3b0ab20874152856f0746163420c814705a22f6c0a381691a76156470c850f1d0d163669d85590ade0e8c0a081451e120b445ed4419826a3c245da42a59a7615640b683ff176a10c470c421d82a2087210cc0f909ee17ec2428218843b34ec2ac815d01fa1444120856f0a1e087409e849f0db20a940a68bee854b143c0ae82919ee234ec02681410802127c09e85d305b21b142e08f2d0da1087669d826b1ee20454064815d01fa06fc2888d510a1e087401b80f9053217e42fd85f50c5617fc14d816308f2163c2bc858d090a105c23b8d930092010c15282910c3e176420c840b203a1af420087670f391af63618c3a854b03fc6d4807f00ee3ae41ba813301262e2210ecd3b0ab2153413f8f7102ba03f40df85111aa2143c1528e410c522e645ce861b07f204e457b81fd043a2e4c0278d4d1a563b24234821b06063b5c042852e843b04cc04280931dae087459a45e98bd2000c04f46299a7615642ab855304fe3dc46a88da91d72386409984010052174c36685c11f19186e2b781471e120e8a152c3ff1d7e38641e9810108622e720c9c23302aa2d9a07ec6bd0a1e3dc407e8c7f17aa032408780f90bea17fc0b1819302a230a20c9c4171b5203fc6708637084e337a07ecf711a761af46a881bd0d8e0a940c9841701fa186c14c828d18de0524626461b8d922ee20c9c10b037a1b5414c8e81051a17d463785ff001903f60de850f03260fe409c80fd05323a0414685f918de32d459085ed019207f404f8085026503f60858045037a143c5e08bb917b21b54580828d019207f401a8d311b6218a418583690c362f7c07e837501aa2cfa0c9c10b037a15642b7814707461b0c78486db006e0a64740828d0bf231bc65e8193197d1b6e5dc8bdf17c6109436ac1bd17822ee4146899a854b1af428782a50da91b667838f090daf0cbc1d046d58282100424f813d1a763dc412082d90d8a174c2e08f2d0da6013436846d396a22fc40a58c028da303fc31b853b06b50a9635e82410a1e0a940a383f908020ffc69d85590aae15342a9827f1ee235442b782d90ba617040998dcf0052024c3668c0302a62d42366cf4501fe389403f8f86854b06f435e850f0d8e0a9408880f90bea17fc2fc80371a7615642b781391c320e8c3618f45180630f4064819302c6310420b8f088d970e2c80046c380a21b0a152cd3b0ab23dc46a88bc117422ee45ec80470192045407f81051b5201fc03b8ebf1c323ae45f0813906ea04cc5808bdf012600d40fe831b054a2cfa364c14917511b1e35e8d3b009e09fc6a6854d1a5611a436186c71d911b0e0a386c302811b1e120850f07fe1004362c2d9058a174a361c5590ade04e404683a305ba14ba35ec6bd0d83013c0b481651a7609fc695854d0ab235340e18469010615f41908e248d7f0ffc21a8e188d7b1af41688cda8d7b1af412082450d7e0a6414682d119751afe1688bdc8237046c7b880fe81ef17ac2fb80f68533044414c46bd82ca3dc407f82d1186d1aee5dc84f718050ece19283b3023e0f5235cc5270ba51ade26384bd06b51a161038b6484b701240238c68848b091412d81bf036232c212dc245195606d46634245836607040de8cae845706d40e08c66838b31bc0d98c7e82eb010c5848c31186e30cc04381c11ed217a412240f5845603d40a88b4881eb07140d18255045603d414986851ee234e412d81a71a9e05d402784e30ab2153422b845308d23894354c11f0af91a9e0e08fca8b2f03fc08e811b05b10a3e13b828e87b70b0433c83db1c1e165a34dcbeb188e053c5ab44e989d2052c0a48b488d1f053430cc68f02b21862347cb5302b62f92344c109020e2eaa343cdcd013d1a0608885e28cfb) (ReplayFast.packedGroup 6 0x143c001827f1a76156403883f9039e3dc46a880851c4a3a0c0118029062605a431d4313865a020c0b2863a810b000c04282410a1e0afc1ff84010ba60b34189860907f50c4e042850f0482000c15f840107fe0a7c2e981d50ade0c4c6b985ef074215541d5811d00da0c7c6b985a3000602ac0138e6b08a60eb628485ca875701ec03380a51f520614232431f814e060423240bf817e2d82189c1d50ab238941968d0b1f5204741fa82f105d7029429742bf84f60ccc74583fb02460afc038818d030a0dfc1ea8435093e023423282c780ce133a15fc56f1ae600fc2a6855904e20e8c16a82f10282023401880671f923e54267427b9c320e742ac85ef1ae5047624c83f50105021600182410a1e34ec7b8827f0aa615342ab855904e2073c03883ff080204ec0428333093612642e9818d08a60b6416285030c063d342e5830504790216287800304fe34ec2ac8553039e09c47b88e2508aa0cb47418653092a008c102820d09c501c62b780638bde0e8a02fc0510642020a001c08500c604f408e80630006017c091850f00e20ffc20085d3053a0b3406e804b019e39a40418de504933cb416581498c8234ac6b9411d80be01c41ff84010006143c16685d3022f3d9470d40718282018e02f80710006143c0318f45023a051c1ff8401072a174c6478116823b000c038805f00c63d1408e8511037e051c1ca82cd17b60c4c18c8ce4823b018c02f8003024601c4287811d07fe10041668f45083233ac064830b17ba043c00680f906ca17e42f6814909ee09242194149961a30bc0fe8e3e823b051c031c00300e2018c08e8511078d04761668c8a80c704e402f8003024601c40318511058e0474211814902a215bc2948a6118721b0c19283d50762392a0b8c56f0a52048c027817108ca124c13e83d50b1234aa08ec2cd17b5018e09c800300e2018c08e82cd001a10946774149882e003208ec2cd19d5018e00182cd17b9017e08e813d0a1e000c02f81490802174c175811d00e2018c6a08117822e14440df8bfd16322ed406284f6822f15bc2c78bb9057e1aec214804b012634d413d8d2b02e21194697406380c614440df811706260c7c1668ce88627043c07c85f9006e032427b8d93185a2c2c0fe8004822f05445ce40638192018c2bd85f90bda045c0068365084e338c59981fd0145045e67b841d0019018e0648bdf17422f845808117008a109c18d80351b560eac03142eb823a0c4a0c9cdd9027905260a3811d85d6017c03880030a1e064c28883ad023a05241e3c2cd190d05261e3800d083a316c0a48c3e878f2e9c0a48b9c823b10042e985a30ade04721d6c2eb0281064e175805f00e2000c2b7850f028210042e985a30326047608e8ee506fe161c71282e700023d9a0c9c58f075a0f1c6a08c4918061aec0db8d3518c63b240c98c8a878f0b340068ced084e33aa1d6cbb9175205245d042eb8272023470c8383070a096c17585111c320dfc0388003100a3a641ce8f53059a0eb45ed83c7190e108e01b81bf0192043c25543c78b3633ca175c0710b1e38641bf8e99073a3d4c001880505d60b342d48ced084e108c67c405f80e2000c20b83ff1d7e017c70c839d07060e142ed8511093e051c046880504b63d4c1d6c2cd17b600345fe8c931a82326c07283ad078d176e1ff814700e2163c1ff8e19070a0e0c1ce805f1d7e105c001849f011a096c7a9880505d616a6166800d17b9096e027825a8b1f03240668c9c8af703e47408113188511ae0fd857a88532c6c06284288867028c596442998c6300c58d81b703f639dc27b407180e2021616a800280e302141ff850f0c6e10040018071065e10662e983d5059a3d92189c13d058f376400142bf980632145b38b1b017e0afa038c003059a01c215fc1fd010e1a1a152c0d50126377433d82c7003e04ca12dc52f006205c46b94071800602141ff850f054a04f420085d31bb218247b28e110a9a152c6b98e251a5619ec34680b901aa0afc038825b1a6a0bac2148419063e0c4c64a4419886603e42fc8d930bb602fc57542bf8192106415f44338226041c5ff44299c7204f220cc1bf067600dc08780f90bf217d40568b7f0086339c18f85d686770ca459e41178212045c5cf4329829e2e6a188c1331c1e119421442eb9a6a327c64c83110d750afe5c1814f186d0a9604283ff0a1e15bc36c86050a96000c14dc2cd1c2103f60bc80a708c90376274869a810b143c04280dd01fa086419783748433037433d839c81fb05b404240f7865e10cc1ba40858a1e000c030c06102460cbc2188ec50c3501860a38141011a38641ce855907060ca47c78d8b05e9000e2b7850f01fa1444001821907fe021409b813b1a7615643638bd318aa2ca466a80e701ee0182042c219000603f4288850f05362f4c63e810f01f217e42f68cad07f235441208f7119aa0a9409c81331652021420c42a598fa31541488149184d0a6e287821905360ffc00183f90802090414cc13d1ee2087474380d51b5227fa10ecd3b0ab2153413f8f710c6e354471286c50ba60ca433d8ec90a12035423580ff02660eec19d4219843a03f4288800304320b4466b421d81fa1444001821917a600dc0df8c7d195a043c07c85f9015a33743618d3a815b01240564219843a143c10c856f1a76156436342198a1e087410c400d821e))))) (q (q (q (ReplayFast.packedGroup 6 0x42c0074087890e120c23e89e28017045407c85f90bda002c04f808717162e145a581c108e5002e5988b2f01ca2c2a002c10f01f217e42f680d7000a027c0518f350016021c1b18b870bc607045bd414b82963142031cbcb17a22bf45e18063178d05c601b831d09ee11dc603416f809e020a07bc49518ee31d46478c711756350c07b8b1481fb142c6e740f78222003a072c1c10465035e0a98af515d215445774063822a070418c800e80c32ed46478bad171e2be45dc8bb302161492011c06300c2389c0118e1901ee156428381468047143c011832f01ae05b47c540d780460184287814701523a1a011c061030e0d24030818700c6389c001856f028e050405480fd01ae105c75f83d307a239342be8171010610cc0118eef05ea156469d82eb0469035e03080631c4e051c054818701ae06042b780e502de124c0b881231aa20862072c00300c2018c7138187028e02a407e843301ae08140c080a7118a143c02b8219053e0b3419485d30afa168c42f80e5013a0d3c21242198ade34ec7b885590746124c17a80230d95061e0c3829d04fd05be025816f08c903f610380d681ef029c70c839d07060e1412d82f500da03f206bc56f1ae609fc2ac8123015b0e8c2498f910105018603080ad01a205bc05b850f05ae018c73481451c4605b416a82d11ee21b047dd8133097219dc74685d2815b0184287816d015a08640b480f6815b018406b82d7015a38642ac850785aa34ea056c1451e8a02b41a4c16902ca15bc16a8d3b0ab2124c1988082857f000c24f82d50d820912056c063000615bc0d6829d057e127c13f85590176062c1d18349017600d425585f90bda10a428380550aba330c08880ac8abb3de41b184f7184110a65b88b7708522d1205dc0bb018e2dc21a4cbcb179e0d2459d4551863a070427b45299d0203e40898c1e86930d2428345258382003a283c03500863ddc2f585f709562e545e58bd11786042c35344e98396074413f44ab9d0203e40888c14893f2bf45768b27164a2c1c060842881af018406b8165093e0b542b78d3b0ab2124c00e80aa893f15bc04082bf053a156413f83a303163e6a24ac4950186032c5924495962a031c63b44898912125406380c115d5125658c80bb16c1122606180cb017a2bca030c48900c10c4e3478312891301e4267406180c2051a056cccf015a332a22acc7718f62fd4214c31d09ed0ebe0ad8bfc868b107c18b432d806e2d745b08b4116ce04440228e8103820c746ff431782a22d2a17cc11502122e5a163c23d099d08d65e78bcb172a2f1c5e48345075e17920b8c04b019e020a09fc68f0c950186734813f058e050404682350652018c11a813f0006143c16682d300c20be42d18433085203962198317065a2d6c5fa8c7718f6010c34480e506d2178c69981b502e23192214c429013910ce72f8e3d16e110a62128487090a06cc7fd84f717e9109663d8ffb17a10d3e23c89c885f3143c030813f0ade174c1d28f05099e3d641d1805505f10cb613d8b71084a2dd2194c29f0282143c1d98e4d06fe186c1ab4317979e2f2c2128baa858f05040468235027e000c20b8ebf07a20f4c72682c7010602e406c80cf059a06cc175cffb0ccd08d62b7827f1a76156413883a303220bc411a84ce857f0a7469d427b829e30620d9cbab06522cea0b5c4e90c9504fe70c8559073a051c0a08d73011a0b1c09f807b099d04fe1c18465030a0bd2059cc4f18a6312c5d28c5117d22c3c02381b301ca0d3a038c16702d6020a031c50f00e209ec0318e8b07f6362c12f854d062d021619983d480e30214038850f053e09ec19980b306fe0f540b681470ce20afa059c27b07f63a2c14f81d50ade0e8c2f780b302da05a417540b39ae60db409f40858a1e018a038c50f04f60ccc2b787fd09361264031812300e20e8c2ac837f1ae60f54229818502da0212038c27b06661ff424c8507093615bc29485ef08a235cc059855300e23e340a240638ade34ec13f855900c50bae0ea856f1c320e8c74583fb05e212241988d94827f15bc1d1814705e2153409f806705d504fe1968d95003a3f247ca80aa810b15542a585510a0e02142328f4d1f1a04fa211c56f0c6a34bc24c43f58b6a14ba1d5c5cb1e9a08d6033852e816715342a9849b09320bc428380851e9a14ba042c5071f9101c62a6832d1f9214bc16e82f11bc611ba001c00300e2021428780b306663a2c09183ab1f721062059c50f0482000c0428071016615bc13d83ff0802174c16a813d046a0e842ac854b1ae63b241fa84911dd238da1fac50f0482000c0428071016609ec20083ff0ade174c16a813d046a0e842ac8d730706155400f85a308a606141d88dd300da11941e3c5091f190ec62d185031f1a157211ac5a303aa149419685ef1a163ea46b983f50a0611441788f8d0a5d02ce059837f046a051c13d843506663a5a11ac381070a0e0c3028fdd0a160b3416a813d1b2e196c12d8234816702cc1998e8b02460eac1ea8fb90ba60b347f543ab87fe10d40a340b383aa09ec71283ff08020cb42f78d0b0ba63ea46b983f50a060a7c16682f10a5e02cc6ca431f88a213ba189cb371746053c5c640719aa20214001856f0a1e34ec13f85530a9a155c2ac81cf00e20ffc20083f906260ccc24d84990ba6114c2818dcf027a04840b4811c8627) (ReplayFast.packedGroup 6 0x91402f80b3017610a459d40bb82aa306202fc05b0176127a00fc02307fe143c02f8637000a15bc07083a1003e0dfc080856f000a03841d08559011e000c69d82cd16da035a07ec15116890386287802307fe017c31b8f0901c21ab409e40e18a1e008c1ff805f011e00141fc84010006035c07082cd16d90386784813d04fe17bc10e40d796b6056c5fa405f800a017c00f856f07420dfc2ac8d3b053e0404001808f08660b34333816b06763fec13d842716e5017e011840107fe143c2e980d7011e038407e82d91d220a7c02f835682d709ec5b840fd81ae04f401183f90ade16fc2e082c300320d6a07ac41f083a333206bc0230726000c047840107fe143c09c85d305ce0004119829f059a04fc005c56f0016165a047c2d3011d028e1778030813f12e40f581e30c7d023e16b850f00460ffc2008005137a13a469d827f04e21564712808f07f2354409e856f013e08242a685530a1e03d42e9409f800a008c1fc8d5109d234ec2ac8e250a1e0ffc20089bd04fe09c4047813d03220bc42e9827f04e213a40c884570a1e154c4de809f04d2019c1e3852e813f15342a9856f01f9023e2a980d9040e395c13484570b96142c2e9402183821632005c10304e6103a002c02308020ffc287800b065e18dc20c850f00460ffc005832f06ea01e42b7838f0db21b1c09e8005080226f469d8f7104fe09c401084990d8a174c04783031f110086001850f0ade008c1ff838f00161b1c002832f06ea03547b88da900422eac5ca814f16750086002827f0a1e000c01183ff080215bc1c7800b0d8e1b1476486d9065e0dd406a80b91ee236a40518035072a035c08385f5004205446118c1b180e0c6423b40218a1e15bc01183ff071e002c36c832f06ea02e420086c7000a0fe414c827f00061b147648245001231ea005c00300460014005809f004205ac1fc8d511ee2018c1688cc882d70b34664409f813e0b5404f829f0042002c0118395071e10041ff850f027a024c0d983331d160fec0b580848367002c010813d013e0a7c14e800500460e541fc840107fe143c16685d3036601ec20c42058ade00fc077817b0c0106ce2be885f0292024c6ee8e2305963eec09984b903d618fc01f414b9756319463d81b508a9027e010800b0096008c1fc8d511ee209fc031816502d2027c19981cf0105027e002802307f2002c0108d511ee2018c3608245023605a40b2815d00960e5420083ff0006143c16880b10ba6052c041830b0366027c57e41b3800a008c00184f71846002460a414b8102084a058c0c71645018e6cb813c8043002c0118395071e10041ff850f1cd2033c6fe818700420a7c745857d0ba6061c42f82488043022c02589bd1a7609fc297820d040a154c02580b0801700140118003004206cc14e806305aa2dc40708c77027a002c0a5406380c62dc20d9cb711ee206cc09b811b18a2055460e41b398ee36a40a5c14f1839018e09d8139029631da010c00500460e541c7840107fe143c031829d053e00841998e8b07f614d4042858904563f24041816901c202940b5c589053a14d41158fc90ade174c2d1842307ea09f4330402182d6018c14e800500460e541c783f908020ffc001850f05aa0b342e9813d01c2002c010830b0366125406b85f90bda191411a8ffb04f60d942148b7716de120c1764235962a31d43038b5a80430a7c14e83d51eba020c00e8587004204cc01982fb0ada06420b5c063004604e409d829f000a10041ff8003046a0f3470d82cd02d508d6287841880c7008c20083ff0a1e09fc031816502d208d40e7811d866604742e9423580c6143c0018023000a08d408d82bf018e1b041228165072a10041ff82d10ba6084c185823f013f2f0c5e3809f172908fe27b8c188427008c1ff80f79eca0f52031c50f0006008c00282351a7615342a9827f137a35441fc840107fe15bc16c813d00c60ccc0e7849b0ba6114c2e08dce80c7000c2878023000a08d424a8f711b52028c13f839508020ffc07b86c500c63b2425581071ff609142fc8369042610a211ac13b027208ce148813e800b008c1ff850f1e4a0b4c002422b8ade12c425e827d08bd086e1a7809c8433009c015813281eb14246e7408f8936126422983b0800b34ec138854d0aa609fc7b889bd1aa213a401183f90ade143c16b82cf011e04f46cb8004816314ec1a982e4800b0b5c287856f004613a44de827f1a76154c2a68271059e023c09e8d51072a0fe420083ff000a09840c880b10c7e12c42e185d2816301ec34a80b10d71001616b850f0ade008c27489bd04fe34ec2a9854d04e20b3c047813d1aa20fe420083ff0016001419986950d72126c058c50308a6373a005c04d023e39341e68082800b0b5c287856f004613a44de827f1a76154c2a68271059e023c244813d1ee235441ca83f908020ffc2e9821905ae1224167850f020e02c419680f504d207d4002800b16f9041e088810f020e2fda10cc33b00c103d609980990a1608fc07a8b78816302c40bac14f02ea3092058c04301f217cc2f885f5006e323c2eb80b10346071611581c48163086c058813281cb0074099408f872a10041ff8139040e395c3428e6901b209a4048808f01ca0ccc34a86b908a63ff2072c63f096208fc695846d0d52037206bce8101f2043c5fa40a3962a2c1c0a78aec813f)) (q (ReplayFast.packedGroup 6 0x16c0798e3107460dfc75140f38a1e18242b5843f0b463a247b285bd07fa1a347518e4f08b5039e0a88c3680b718242b5843f0a9a15647b2805b1d46116a070c009000616fc2d182c300c715ac21f81471d3e15ac21f8147027a0fe4077806281bf00241ca81468193073415040918436004c19d815f0bc501ce04082a080bf0c3c03940138902121423d89e2801b3cb406e40098012004c09c84ed05360024009813909da003470840238a8a1592006c50f001a036c743400d8a1e17242e282cf00be00340118153062d008e1d78b60801b004c09c80090586022c1d1856b0a1e17242e282cf00be17042768e011c7a0d6c1ab84b7064a003405c80e10a22024424d8ee900f23a4c267400d8ad6143c011800d0936150c750409182a62cfc1a28ea481170e141c090008027172400982cd009f000c09182a1010203da009c5c90b8a00242d180030a1e05041cb838f0db2004c04882d90d8a017c2e085bf05860d6c2618e930ab63b247ad80e30c32013c04580b9008a27fc347813f062603240de83150bc5035e07984608123004c2878141072e17241c786d9059e09543048f2d0a120d6c1ab8f6505c224f2009c50f02820e5c2e4838f0db200242d180031cd2024416c85c10b7e0d6c25b84c30b96156c03c823d1bd6129c5de800d01be190412289ff0d1e022c00980c8812339a45b280911c0d01862b4864d07a90036287800d01ae008c24c80610921035e199832f001a008a045c14d011501862b58ef480b33bdc1ef8288804701640114045808a0182064cb59029e2fb2047c177006101666478d43011e016205fc0cb063a36aa051c15316d62cfc5a881af16d1022e0a88bee80430114010404f819210ca011c0a3176900360118432801317241cc832b07220e540018009001a03dc001839507220cac1cc80090a1e003417380010b46048c16c80e701ad00360a082e700020b3c2e080bf01161bb47ab40098a1e3c240048e69009e05440068153166900360068153068902e608782f8809f39a4004804f01720364070c15301f902e617380010656168c7cd84510759013e1cc8391072a000c02780d9047a1e8c2c382e70002168c0a080ef081e0abc1e080551eb6016c22d404f872a133a004c5c900120904173800107320e441ca850f0b8a013c2f780b901523a4c0a08f95017e0b6409181d5023902fe2d182c30b7e016c1ee8dce8173000c2d182e70002143c2e2804f063e0e4428485cb047a122c06f800904821b14174404f80120904173800107320cac1c883950006013c05481411d5a022c16c812301ed022e2d182c30b7e408a027c395099e0b9c000839907220e540018079047a013c2c3840f00aa016c6f5845a80b7168c25884b70b860f74161814101de4002027c23d0b0e0f02011c0cd017d0026001850f004617241958f090012013c2f78c5d03723cec638404f80b606b40a58d430116013c09180a9010500260d682e700020cac1ca85a301b20b4c07380091d5a05041b681c500d2023412a82030416069477384cd05be00c2045c05b18f6052c77b8d328047172401180030a1e3c240458bab17ea31dc27b836906c6224a045c50f05ce00041cc832b072a168c06c80e701c1008e04585c90a1e02e4743800301ce008c63b40e786561a5416786088117172428780b91d0e000c0738bab011631da073c32b01720b9c0008399072a168c070c4cf01af081c101820b08b63d5c28484cc819f06fc0db81bd01663292058c0b30161031e7c68030817711142ad40b3835a3bfc12240b18372070465140a3975614445dc408f86c21aec28884548117008c22a406384f204ca02ccc8f09ee2ff2010c049008e303a009c315022a032c01080610da6004c5c8871f17cd004e224801300b101860238043168501662ef85e702fd008606584f70625003e007802118fe06ec62f400f86c2323c007805900c6022a007c361191e1aec0308107049613dc0078bfa81172c4c63080c7001d018e063836b06ce2c6c58b844912c9008e1b58367112500860dc81c118c5007e00f8bd503762eea00fc1b903822efa005c1b9038230140a78b68801306b40b781c48007000c011840107fe143c06b85d30006007c01183f90012064c031400980460ffc04784010a1e04e400f805f059a0a7c00181010a961524005400586f212a2001c01f000a008c1ff856f0a1e02ec00180d50cf60e842a58e1105a215bc002850f00460ffc00f808f0176000c06a867b07420fe42a58e11054a10040454003811e001401180030a1e028c0ae813b026e0b4416a8d3b04fe156471285ef0d82091405980091796330c07383f31d6100260478005000602c40048bcd15fa2e545e18bd1006a011408680208013023c1228005000614a42fa80090636044c27b81711845002604780050046000c662800919a1028e00f808f000a008c1fc840107fe000c287808b02721254031829d059a028c2a6854b0b0a35cc71281490bde052c07a8ffb1789028e031829d0126168c02582050621018e6a88f7100c5022e025813d019e022c734818700be0a7c04180e10a9a152c6b98e2501e606040514101803e04f4070ce011e59017e3628f2c803f007c02f80d785aa046a05dc4011c65017e011801f026e04ec047800507fe000c2b7850f05a20b5469d827f0ab2389436385ef0d82) (q (ReplayFast.packedGroup 6 0x288c0db8053021e39dc32a400f83960ffc00082e70a9215542ab854f087e11042a080db1a76003c0558195003e0a240fa8d0f010204e405383e508c202441b780e303ee0214086844b074e018c28781eb10d622e42038d8c80c704341b7800105ce174c7838009019a07ac03140db83960ffc2a484bb096604e40558195039a343c05380a901220dbc00d8117039d02ae09c81cb09761314259821103f614b406d80ab1cd200941b78da9016107ee26284b3042212ec26181fb1e4e0c8c734835e83f71314259821103f5073e2e982cd0b85072e1ff843f088212440448581039e17342ab8445087e13142598215131a35cc2208491039604740fec15d0b8e06aa0e7c43f088207f40e7849706660dba0fec4c50966084404481fa839710fc2208f55064e3c7a0dccd9d06dd004e21f8441067e0a040098812809313142598215000200ec173843f01e606e40e281d5067e1a8402488bc837f1314259821100020b9c21f81ca832b155c21f8445037e06520fdce69047106fe0df8d3a8023000401d80111b5507e615d83f0823b155c69d8e6100020b9c5598a93142e2b3408e41ab881a06aa0f5c0010076004408a88970d4229120eac1f903fa283a08ac10f022a291a0e5ca7513ba35e419f41bb809a012c058406180c2000421f81ba838b000421f8a17152611ac56740c5802229ec0628a0c837f000417384b3088a073431f40cd80222a1c0668a7a837306e45eb81b7152106ee53a8a7f141a07fc54541b997ae2ac20d9c06d00ce0dd2085c06d00d614d2084c10914fa042c52b41098212045452d4149870237ec0a4407380fe01ca0d7ccd318560a3465941ad86de0e8429f8f4c834b02744608877002a22120ccc47908fe21620cbc31b0cad044602580510221006600c89e88327157c2c8418f90f6005446d4181854e0aa20bfcd990516095a0bbc6470a2505d668e8d8882e307340c7416f891e1234041416b84ba3e5a0b1c685040e009c7cc41619cd2051a0afc52105b1057645f888505761f120a7c07b1365052e7678f0b0a5905261c0839e820304044a1413f89ce35fa099c9cf12760054482410182022782090c9db127e0054483411d83f61f02063c21906f603a4063411786660cbc296411391ae0fac457411189fe0d7a086c00106320c34570410788ea1a62080c015121503f64998849097e23f207cc4ff1d8103de1808030803b0f341e7801c81a303445a340c382b22d7a05ec0c3017a2bc207ac015104903b624e865e81cb135c2d640e1870637d203ac43100e9037e278866e81af162418240d182a2054c5a740cf98e204445d540b3897a131c1af400f8166003a065cd611aca16da064c7e7048620e202dc18900b5023e0288f510606023a05dc3330d2902e62978d728163094451340a389e224c2046c08d0155027e61b8cbb051a336a04bcd3b075209fa048c5570aaa035a043c5770af215d447840459a7609fc2ab8044801f003c0678ca10376331a042c0811d41018e6468a7d0d0228fa030c4b3098a085a005c46500c10026005800905a23d92030c56b1be200c202fcf5d01c9016e2b58ea880b312741ac400b80b6002409084350b8a0b4416b8e971bca0cac19280811ebe016404283c3000614246d3805f027604dc0318d91001638c477b809f046d002e0cb800b1992110c31e833e801714246eb8e11099615c411b819900c2002c4598407117d018e11e80b7012e0e1a005c0390abe164434b86910b7617647e3800b0ce60aec3e44061813a0d9444c40598012048421a80850006016c06882d71d2e0204195805f0276083c02c802105963d0a02fc4ed1efd016e0048435047a3a5c036808105f9013e44d889107d6224a022c20d1ee900e6287870908fe230a01bc03108ca0b9201ac3eb07de2582010cf6d1ed5002600485c9076600842e0850f006a0e5c1c78e1b0a1a0f3426180ed1bad00d67a281408043045c004401993da27e44f2400b9262221c2bf88808013000c005800902460322004c0190c12037c005800901ea051c16c83970a1e000c01081cb1ed6051c013802b1c1e0fe4099402186661a7a00cc5c90b7e170406f800b0012168c001850f01ee0fe41cb838f05860b1409e80630032008401a83331dc500d62d1801f00f237741ad4021865e3a1c07680791dd2007e7b58e7f0175002e00580e10b92013a009c47f1029002e2e4800a801f033c058400b80b6002428780e10c12124407a80f708020fe41ca82d900ea003c00982d90a1e1824248800b03ea09546938f970145002e05c82d9006a143c30484910b4613bc0ba8ceb0196002c7cb822d045238042a483530042017c01b801f01f217d42ff841f02c500de065841f1b55002e06580b913fe2e1c57a800b0cf9004e16c801305b63f0c12a8f9706b5004e3048013010e086c05c82d90b46143c27781610a1238447b28549047a01847c682b304b204cc01580e3034e00dc48a83510042178c20f8bda806f086c0b08087008a0242007c00f190d00d601b8039006a2bea07bc009028d03d6004813c81c317142df85c100b600242d180030a1e0b3c161820f01c103ce000820f14262acc55d81ff151d03860a3813d07f20e5c2778dcf088212440be822f1515016e2e4850f01c203cc1ca805a81e718242b58e3108be3a8c2588e0880b7143c07086090ad6) (ReplayFast.packedGroup 6 0x3ca0b7c56b02dd075604081d481ab132406a40898b4e0222084c4d30211005e00b8edc81c7154c07140c987c603220f0c0030d2506ee0dd887082df0bcc0b7845883a717f40e941d58ad60bcc7b58e3083a70ad413b8e02839f32e461a828d19b1072e09183d480cf00bc033405586fe01520d0c3ff028d056619d8bb082af06840ac8157169106865ab815b17d502261c28277011103ce20981a0819303cc2e785c501921e0c04e40c9843e173c7dc80c90826072a064c1cf043e104c07780c9043d073e10f85cf0b9a0736209840d1351072e20689a4820707cc09682b681e717142e7859c81933c0435986690ae610ec268856108fe3adc75a8ec3089a09040bd8d6f0b9e03241b28341108a34143fb405d80ba1714079405d8b8e0174081862100062202081c05d0c4224a202ec05d074e369c081405d8b8e172420882c50816182449f892f11ca24c402e867682ff157c082c1b700061ad2081c92b082224d2016ce1b020a040c739839f073a00b403f8e1481e717246d3893712861884201892c80a7072c4178053081620aa029c0f3106e014c2e2883481e703cc02985cf106903ce206882e8147140c2d18589060e005c1c4863701e5014e0e5882f02fe20c426988330abe0dfc0e6882d07d616ac35286a30b761924202883700a60ba405140538b0e0ba402941cd9052072c417883302fe20c41f7836501be0fda0e5c1cb1a4a104c41641cb8b9220da0e4c3ff1ae905fe0bf85d1105d05fe20685c7106d00960148025014e05fa01cc039036d005e183801681ab130425c80d5011d06f6216842f08560532025c04b037903de02580f681df012c07740138096004a02cc04b00b105be025816e818f012c06340b9809602e201bc04b006d002e025800a81d7012c0754071809601c20e3c04b06790716025825e833f012c0cf40d980960362050c04b01410706025838a837f012c29141b3809614620bfc04b09f5054602584e2823f012c25041118096127205ac04b08c900c602580308107012c041404d82a22d7a025c04b0826012c20a80b51b4e013402540b5816a34943ae404d882610343b5404b8662012c0268111085a10dc068817f02221d640d9877707da047a0d9cd25022305fc3c483310366044419c84070eed05fe2e485c703660cc208fc5cf0f6502d61e5817e816704c40ef40559d32382c02a839c812315cc76c8f00802f39241998d77039216242828fc906fe129c08f8083002e0d5c05a82e8802f0dfc253811f1c9216242828fc9066635dc0e4808306e6005c72380b30ad602420dec56f0a5e02220ddc7bd057621ea0dbcda7116206dc6d388b103731724203809c83031a7432c8d23030106de20988dc836306f40e08514829f35dc724814f0b41024604883b51c3506ae18d81190bbd01561db856b00a9068644f84151169066646488ab07da22520cbc277025237520bbc4f508f205dc73140058b0600120cac2bb0f6902460488da883231844459417f809a372a02ec3e700b90486001812082fb0e942e686b500060efa0bcc003112504fe2af85731fbd047608e813f0ba2255a0a6c3ff087104fe001888e823b223c08e89590006171c4ab411d881a255208bc43b08fe12ba08ac1150502218c23f8864822b21740cc885a821f000c3da410d8abe376a085c1c71f75018e0318413082a25fa084c4df09b225b207bc49d1f7e00c2079c3071bd20e241ab84b700ee023a077c2c11b2219e47078129025a03dc14740ed9fc219fa000c001027d031e00080c681d700041ed40e380020eaa06dc0010b95036600081e0819b00047c640c580023e92061c001077902c600080ee815700041a540958002392a048c00101d5023e0008094811300042ad407588f20f62036c4d307b101ae1428daa80d3018435a406785e20642031c9c10822267a009c4e703ce004a030c9c111fa005449940518abe407435186490d4a19442698467049a037c4fa8d99008e06c41b3805080bf0cd42698599203a175429b86a480bb157c80e86a30c921664278847902fe0932029c65d1261014608c81968093096c0bc403b96c6054c0a88b4c803f007c0618c46803f05340a98b56803b0cc407640138b4e0ae2008c54d011d003e2708286800306840078011021601ac262843f0966111409d82d705a208540c880008023003c1ff810b00a20434026805d00d2019c035806d098a155c21f84b3088a0dbc1fc8011036601d428780130272017c10a8d0d03220b340848048802706ec00740119b42003a000c001087e2b4c50c8a9503fe2b22007c01105ae003a008c401001e0ffc2a48555098a155c21f84b30a82004410a8013032a03cc6b981c503aa160409b815d07ca101c3e14013898a12cc0088215001e0ffc2ab843f08821114248898d1ae6022416a811d0b0207f2008c13b001f100400983ff001e06e42a484bb027a00741c68061022a3814030800105ce174c0b5825d0a56320418481d31e3606ac008401d85a6003a009c00f0272004c00f80d906de39a45b2802504ca00744f380b0803f10fc2228e570372155c6b9817d08362a2a009c00f04c60ffc687800f0a9212ec70285d2801f000401d84c5087e12cc0e5800f042a03140ca81bf01e607140ea833f003e0c641e480130892143c5078a4104a6043c30b85e91e1d007e0ea8a9d14a6)))) (q (q (ReplayFast.packedGroup 6 0x1ad4168832b07f204ec1f3832f066602041e18087003201740788109017a027c0be810c81e308ac0ff8127068d027e35a8109017a03c408640198d261ad4168816d05aa0f0c0d4809f0032045405e811702f9060e0b680090656077c1d1856f02cf22bc45d84031145046e16a8d50814f09540f184eb19fa08540c1818907fe02a4053811a820b17440824071840a30d202dc4eb0b66065c1ff8d5d00b607541788071006204b47e2404f809e0fb41f788a8816b0dc4113404987fe059c1e981a11c32029c1c18385009202d205fc285017d0106155801500810336066813c817337f40c68ec705e207a405c41938a1e01820a1cf2d0285053e206809c80bf17240a7805f0b0a161c2a682c3016619e46868e1f0efe064c20889a7181621120c9c41111f1053e205805e823b36d40e541178d16265202fc54d1fb2161c08e854d05860ad4098858500be161c2e4825711de02744c4883f12f606741f6824d0b8e262a02fc1c30b0a161c2b8854d058637e42e3805f022e1fcc3f787f1029e3f643dc414f88f2134c7318177033a16ec12686970842064a02fc2c30b0e153402f82b50262053a02fc1c30b8e0b0c2c285870a9a157c12489970cf2343415a884103ae049409884f500be25f2124c1c30abe171c16185870a9a0924147882311e613d41218479056a359c09883eb11d90a3e0e185c704920b0c2c3854d1a1a0ad40eb812502620a3c203897e851f157c2c384f10c1a20f402fc3eb00be0472124c54d1fb1070e2c3821f0b0e15341618df90386161412482a1051e388c14c85c70c1a08ea0f0c0a9129101e643f80790ba2247c0f0840d124d07860f085c9123d07860f0840b0239078649181e10b8e24820f0c5c903c2134c287855f10a6247448f83eb0b561a9431085bb00a6028c4988e6311c10ae60bb89308567101c4ed42af806e0ada0ddc96712be0fac0ff415b84e602f60ad80bd082226da0adc411135102f608480bd0806257a05ec6b50aee0fbc0868281080626c2026cb5f017a10747fd402b82b60132013c02700560122020c041037506660208198832301040c84019808200620c7c041031d0406020810082bb01040ae41138082044a0fec04103f9013e020804e849f010412742ab808235c2154c04113e10a9e02088e6854b010448042a1808223d214dc04110950a660208842852301044ba428f80822682146c04113b10a2e02089ac8513010444542878082270a13ec041126d09ee020898284f301044dc42738082235a134c0411215098602088be84bf01044f0425b8082246a12cc0411285095e020898e84a70104502425180822152125c04110dd09260208998848b01044d142418082254a11fc04113f908ee020899c847301044bc42378082280a11ac041103508ce020894c845f01044e3422b808226fa114c04111bd087e02088a4843b01044594217808223420ffc04112e107be020889a83c3010449241c380821fd20cfc277006105f64cb847f132505d628e85210199045e0ba81170fb505d60ba85d10fad05d60cf817d0386345c0ba87d483870fe43ea819f02fa05d62c38e0102e9067e0e187d507f2070c3ea819f1a2e1f4a0e1c4050fc1067e20487e082fb05f46d387d482fb100c3e9417580821f7c3ee855f02ea1abc2ec866b0fa105d60ba87e10fba15cc7f187b682eb172420387d6829f102c20389808083173c02041458ff610443f840ed89e603b42894011802211a2090c1ff0289046e05a819e807b16bc2d885310a66128c01e82aa822f000c3de40c980ba014a03dc4f51f4101563fd81c5136100b602a802c80c3174c020c061019201ec020817d10fe0054439407b8192018402085b900f60694020817d1f72173410584b50d2501ee0648061008205f400a8885008205f400a80c900c201ec25a8fb9110d01ee064817d008200542e6888900c303242e680410b7205f409080410b9a05f4030801503c1018600180610b9a0bda030c0410b9a16e40be8003080a018203cc0031241010603c85c50b9e23042e280791f72232c03c85c5118a1f3c03d817d042e0d9410f85c500f23ee4446859f0802159c0ed80411d860b9c08b88a7080636ec45a411789aa143c68b81ef116a0f3c1e68335029e18b408b404188fe190c33486830d2e189c02088d3114e01f61bf801680f7173403c85c511b101e62e282170b9a000c46285cf13b63ee4200891700f6025c69d8079010201f46c783e907aa3fb44e0407b800617342e2817d043e3ee44f58917074a12e425884010ac223144a782d5043a133c1e1807b02e901e604b827f00f2070c267811b05a2073a10ec57905260b5416682d30b2a051c0a086911cd20494317823b0dfd086e001889c842f17142e6889d000625ca109c003036d0836403809d0fae00543f140f580a603d442b420b841a082c488420d841a171c487420d800621e2105c20b082623ea105c40d1a4a24120c5c18b02de020a033c067006108261b983711aa2081e14f829d0105019e033863e806f132c0f981f1006d08160ad8b8084070bdc03141ff8bfa051a0fecd2d1356275c4bc411f879e0f3408f41fb882a04720a1cf97028503ce0fd8063000603ca0fdc5d10b3907de2c580c283d715cc27985391ac1023e27f808e82ab09b40ee84f9033a37146d186250cea05542ee40f38b72) (q (ReplayFast.packedGroup 6 0x3600e8021001a064c002400d803a01dc0108059001a34f407e84c103e207cc01581310252167400d8030805704a47118d3d03e603f40f884c10042021c015400d8072016403b804f0126383c16c80d31bba07b47dd8679011a03ac77c82770019013e01c807705b237640094039803a01dc2fe8131026e046c01c8019009e03bc778403980ee04dc03880391de101c603b811b026e04c42fe801d009f013c0384059804200740c940558006018a01ccd8f0cf100761ff807702da00740098f45029a00040968f8f0241007603b80210126023c00e80b71c1e034c69e84c1011200aa00ec0551c4601dc1ff816d011e10e47a2800100c6024c06282311c1e031c33c85450a9a09dc02c8073003a02ec16e845d0072039c645408f80ee3fe402a80771ff207b42d380ab01260d3470786790ab209dc047805880ef364408180771c52074c0ab4077856e130425c82b504ee364468485a7027a3cb406e80ff00ee036a063c1711f320b62047c11104aa007417282f1049d015600083ff1c1e07b40b6816105b201541cd405b83720a1a01dc3f90702071c13883e101c206ca019cd150b3900ae26084cb01aa0d52009c02b01d22d22000c03303ce016c07880050102065c2d3808f0116000400980b5066e00ec37680c6811f016c03181971b5202cc2d381e700b6042404080cb011e03c400981350272013c06840cb810203aa030c01713a9016e010819300b61854089405b836e0084030861500b6043444e40618042064a02dc061082e008402d8719116a0fb42088051114e37b4469405b89aa0a8c0fa85731e0204fc35782bd0bb21874335901d0e061c1c0f5819910ea016c0538471103e026c04880cb01da091c14a81aa82270084089405b8ad63aac02d4113843a104c114410d88262242060cdbf0281027e4a2890d01f6201a032c6510a2e0c7430982230c160764100866d0442084c0cd80c1017e29e46388663052e0d0c03240119d720fe400c82c6801b027c0084005801a0012085cf7b000904260f0800481fb082400240f983160012047c08f000900a6014800481ef143c0bf40a38a1e028a009c013000903ce355800481e3252400240018002001206cc64f0009031e0a580048177143c05d40c58a1e08b2061c2ff000902d606c80048163300400240a9818a001204fc51f0009025628d8004811b1404002408b89fe0012040c4e7000901fe272800480f7171c00240638ba20012030c55f036d017e001881e80b309d40cf404185460102008c54d002101560e8810a809f013c040404d89aa01ea01ec5b901e500a603f816e800b0014030800500aa0f5c0148ebf00c500a6002809e80430b0c02f8e10800b025402a83d7009a00141f680b0800b01540938005009a060401e400580421724002808d11750016010805500b2049c02686930116071404689cb12ce158c1f680050baa262c1bb80170c4200a435a408d880e0152045c059009a0aec02a840710050086026805905760154151808d07ae236440c80210093061c0e2856f07fe05b40248147011602a40564059809a023402a805907da02544b940b18b9206ea04fc08d11b1016602a83d7012a008403183cb07fe05b40e4802d00b1025602a8411080e172449f8d8513150236209805480d3015c137837c80ab369c02a897f00d2102c4d440699a4a02342e48068811b17241518055040501ce181846e80ab214c457885300aa0dfc02680c31c4615c42c3884913821ad47f186af0bb2257c70e8ebf1351015634988531266027c046804d05761fec45781870b46161c04a82710c42068c02a8d77136e0a04039408d90a6027c2e489a9011a1a74691862101f9027e4298068811b01344f9895e80e721240aa89b680b30ee41a680d0809b369c115804d080e0a32026c04d1d7e09ca026c23b009a08dc2e4840b0519013620a823a807704e41ce402990a2274414689cb0d16241a00dc30100b10036006809f00e60b3c28e82d702be003401d80b1023e098c133837f027a2d9406d81ad0a8e0c841db400d807602c408f837f013e098c1328267059e0b5c006801b02be1474293813d16ca058c01481ad1ef60bd2006c03b059e097416b800d027900ee058811f02d60b3c131826504ce0b5c05a808d018e00ec0158159009a03a60a98bf8818f13fc074801b1de6057c1ad83c50d6e044470780c6817b08a40c782888163171c05883f907fe1672058c26304ce0b5c267409f84c6099413382d705a61484293851d1ee234ec13f855302e6019c06d8175027902260948087806203dc18182e303ed02060f7821d07d2098202ec55f01f500de6d3843c806b027401a828707d20a42010c1cd0566270200cc021003205b40308325065e0ccc16b80f8803300842e38018804305b474b40198012168c168816d05ae0b54040833306560c946f286b5003204d409b80231a76021c010856b1c2605b41e1815b1316265c11d897f07d6027a010c02309da0a0c0a480b1004200dc68640218d2608640d38021035e073c107811302b90066004816d05aa00642ac83811a76059a00cc2d505a20cac0048de5064a0cbc199818302760fe41cb805d003238c477e8e550d2634ac0d78089028a0aec49484111265022607882328033060c168832b064a0e5c02e8e550031017602f8089055d00660b680091bca) (ReplayFast.packedGroup 6 0x1abc2ec86730056012a00ec4131a4a238a009c0f7005d003e01780f7005e003c01886af0bb240741f3802700aa0b3c00e816d1a4a030402a816d001e009c01780310d5e176480e83e702860b3c009400f802e00bc02a80310d5e1764339901d007a00bc029800f00060652007c011001e06da01ec6150826017a007c01709e600bc029800f002a043c008881c804f005c017805500621acc35786510bb24074109804900820044209802700da01c42388d25007a39244564027805e134c00b80310d66194435785d9203a084c02384f30092010420980010c2601540268043004d011e27981b1090e026a021c047008608940ee8d250e75013600b84130022000402a804d002a1bda026cd250e6d009e017801700621abc2ec901d0092010400d836306861acc328804d000219cc10985730d62192402a816d082e01ac03285e10c72009c2888050804f005c01784d300aa05b453c80270579019603c851100c901e604d81190121019603d8c728093005c0178031042615cc35886490d661944309860b09e6134c02a816d082e0804121866d044203941118517036a02bc24280bf18e60b340248c71019e36c2025c4131a4a0642020c04b005e00c435785d90ce6084c00180410f7d014604d829300f60b62025c01700aa185400184130f8500c600b80551b023c042098d2511fd005e0018055020a00bc20b807f00363494039841107da01e4028837f002e00c2024c055048606f42bc84f5005e134c2cc816d082e184c328866d01ca145c0cd8065017e31e2017c02f000600ca017c02f0006020a01ac0a7041500be01781bf0826000c10e402f87fe0152013cfcf1e010046008800100910046008800b0002006c025803507d20fbc0178015054900461f380270381002600480108033002400c4037801200da041c00901790106004804080ff002438c407d80120aa203dc009059101e600488a680ef00244e24075801224e2039c009116901be004884c80d300244dd40678012240a030c00904b5016e004825280b30024125405780120912022c009048100fe004823e8077002411a4039801208ba019c009045100c600488d2805300243ff401f801226d2005c01f08260024014800100162302014c009003e00a42098944803f007c014892f0002007c014892f1152002e005844700d100a600f82a3005200e404e4029801200c44608009013a00cc0018081003e00c40fe841113220dfc12f800b005233f40bd869908ea0182014c009001600c412f84d90ac600a413684a510ad00ce0048031100e0024018825f0576076c005802904da01ba018c029002a0272014c029003e104c47c40298012243200fc3f91a2e00241fc83810065002e004809d001604cc0008069116d002e022805700120274001804f00b20714106803b00b60a4c14f829d05aa00a40188185003e002c09584130073002401c892e801700242b9807f000a157c005814707ce38b4351869d0c9233fc2c9847100ce024c04c80f31fc603d2005c0a50272002a00fc1c51fa2007a018c00300fe07142b5810b01b235cc01f809505e2154c138803101c60332014c0290105016e001800504fe0b640b2816901f100ee004804f00b20714106809d05a20b347b88d3b04d6153401d855f20020f9c0fc8413125d016600481c500b2027202bc00900ae230202cc55f013d015e00481a50166104c45440558012064a025c00903f901161308009009e040404e402f87de0fa413e402d8ffa025a004c07b0006369c004402187de006a004c5c9001200842058407113d008645084111151002600484170c42008400d802f06ca0fbc10980df0146101c45640098c42172410980a30012161c1bf83bb00421c2c1d3801b005e00b41f38051117100461228411045e08a40e280108033094c1548561048a15dc20b8241003208bc0fe83790952096a00cc41700ae08f4042838107f20064114854d0a7a02b40918d3a8033105c02b81df025e0fe41c083390b4a006402a808b0452012c08e8011008a051a02bc0571d7208a202bc245082208ba02ac02f000608a2017cda70b9200bc02a828b081609ea02ac02f0822000c10f402f8b92369c7b2801b00aa0b1400d84d5005e0a2c14d836500fa0a9402d817704f1015626a825901920d9403e82a70572016a017c02f080e0942017c127080e09a402d80a3202a000c10b401b8036015411c807b005e015602b85c90036015444e405780ae0164039801b043501ce00d807507ce25dc2af807312c6001403c88eb01f61fac44e80810af20e042af801b0b4a15bc0ef8eb9038a37bc092812b078625bc1d180a109b20b9c054883b1aaa18cc156863080eb006c4bb855f00e6258c2d2800500f223ac07d87eb010222740ef81c51bde0494095896f014237cc054869d0d9e20ea039c01b080e25aa02cc05900f6101c0bc40599b4e01cc03d4057801a008400d82cd1aa2227200dc07500c601dc02c800d00360ac402b401b80b200346a5801b07fe01de20688928037016400d814080eb0164059840d082607ec4ad83cb07fe37b401683b912ba35ac4b0407380062242038c4d300e9016602c807900e200540db407190e6016602c8055081a23a202cc00300c601e400a814e809f352c006402f800607ba013c02f004d00e630789ae80570b04006401b85a2))) (q (ReplayFast.packedGroup 4 0xc0088007000a002405c801f010237bc000800b00ee019c010800f0d1637840344009800e002c203800100ce01d403b805d0051001e206800a8003000c003800100c60022008c4070015001e001806310a6005400540018006018403e801101020014009805b0ac2006c26d8033004a37bc0c380190982078c000800700b20a4c7b8827f01ae05ec01f84750cca3e9a00cc003000a004404080331bde01f400d805b002608440bd8017007e12b41498d3b1ee2154c05a40178006042400280811bde030c1038d3b1ee2154c0a8400180c20044000804504da016c009807d03c6079402c835d1bc200fa009c0030026018c00c800a80270004008c0130022002c1fc8015880e00e2009c003007600cc03e805b0ac20044030857909ba004c69d8015005a025c13f8023078602140bd8d3905ce02c4227803f0cd211d47ea401380b601842b7804f0026011200ac56f1d72382c01c841100ad004e21d85790ac20a4c2cf826d002618c416a8141024a118a009c6491b4a0ddc27e40118006018a007c40700dd000e1098017005e003c001801b00260154008801500621abc2ec901d03d600d2008c01b0056009c80e80a7002213cc00e86b31f62221a013c02b0d3a33fc00e40038006009a00ecd810039009e009802f00aa005c00782131e02) (q (ReplayFast.packedGroup 1 0x1c0058001001a0b346a8840700e50006003801100e6000c003801100ee002c00080090042020400280b9003e003c0f18cfd002e05ec0838068801f) (ReplayFast.packedGroup 0 0x6018c005803710a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21335 : (runProg 6 (evenMask 217) (s21335,get4 s21335 0) p21335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h26 h31 h47 h64 h74 h78 h91 h94 h96 h102 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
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
  have good : Claims4 f s21335 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5172,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1099,(R Z5870 u124 124),Z1099,Z1099⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7198,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3471⟩,⟨⟨(R u68 Z173 68),(R Z5331 u26 26),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1336 u94 94),(R Z6314 u31 31),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2678,(R (R Z7444 u31 31) u94 94),Z2678,Z2678⟩,Z3827⟩,⟨⟨(R Z543 u91 91),(R Z5486 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u103 Z1802 103),(R Z6746 u74 74),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u117 Z2836 117),(R Z4278 u26 26)⟩,⟨⟨Z895,(R Z5793 u124 124),Z895,Z895⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7005 u31 31),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z3014 57),(R Z4662 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5207 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1153 u31 31),Z6010,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2465,Z7234,Z2465,Z2465⟩,Z3575⟩,⟨⟨(R Z250 u14 14),(R Z5383 u26 26),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6406,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u53 Z2724 53),Z7501,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3875⟩,⟨⟨(R u68 Z590 68),(R Z5528 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1848 68),Z6816,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u128 Z2900 128),(R Z4314 u91 91)⟩,⟨⟨Z941,(R Z5814 u124 124),Z941,Z941⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z7051 u74 74),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,(R u121 (R u117 Z3136 117) 121),Z4708⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5280,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,(R Z6114 u74 74),Z1182,Z1182⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7281,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3632⟩,⟨⟨(R u4 Z341 4),(R Z5402 u26 26),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1581 96),Z6506,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u117 Z2745 117),(R Z7633 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4134⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R Z5569 u124 124),(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨Z1925,Z6902,Z1925,Z1925⟩,(R u121 Z2932 121),Z4406⟩,⟨⟨(R u4 Z990 4),Z5834,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2241 u111 111),(R Z7105 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u128 Z3246 128),(R (R Z5076 u26 26) u102 102)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5302,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1222 96),Z6212,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2623,Z7403,Z2623,Z2623⟩,Z3746⟩,⟨⟨Z384,(R (R Z5419 u91 91) u102 102),Z384,Z384⟩,⟨(R u65 Z1698 65),Z6646,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2762 53),Z7725,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4194 u91 91)⟩,⟨⟨(R u15 Z767 15),(R (R Z5684 u102 102) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2030,Z6940,Z2030,Z2030⟩,(R u57 Z2948 57),Z4606⟩,⟨⟨(R u53 Z1043 53),Z5852,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2345 u111 111),(R Z7165 u74 74),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3353,(R Z5101 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5178,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1115,Z5962,Z1115,Z1115⟩,⟨(R u47 Z2407 47),(R Z7217 u94 94),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3505⟩,⟨⟨(R u1 Z180 1),(R Z5336 u26 26),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1340 u74 74) u94 94),Z6330,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2693,(R Z7457 u31 31),Z2693,Z2693⟩,Z3835⟩,⟨⟨(R u4 Z551 4),(R (R Z5491 u91 91) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1815,(R Z6755 u31 31),Z1815,Z1815⟩,(R u117 (R u103 Z2846 103) 117),(R Z4284 u26 26)⟩,⟨⟨Z903,Z5797,Z903,Z903⟩,⟨(R u121 Z2125 121),Z7022,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3039 121),Z4672⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5223 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,Z6042,Z1158,Z1158⟩,⟨Z2491,Z7246,Z2491,Z2491⟩,Z3585⟩,⟨⟨(R u78 Z268 78),(R Z5390 u26 26),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1471 u31 31),Z6422,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u53 Z2731 53),(R Z7533 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3879⟩,⟨⟨(R u78 Z631 78),Z5555,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u68 Z1857 68),Z6833,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2904,(R Z4346 u91 91)⟩,⟨⟨(R Z968 u91 91),Z5819,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2191,(R Z7066 u74 74),Z2191,Z2191⟩,Z3158,Z4718⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5288,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1195,(R (R Z6130 u74 74) u94 94),Z1195,Z1195⟩,⟨Z2576,Z7305,Z2576,Z2576⟩,Z3641⟩,⟨⟨(R u4 Z351 4),(R Z5406 u26 26),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z6534 u31 31) u94 94),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u117 Z2750 117),(R Z7654 u31 31),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z4162⟩,⟨⟨(R u15 Z706 15),Z5580,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1939,(R Z6908 u31 31),Z1939,Z1939⟩,(R u121 Z2936 121),(R Z4478 u102 102)⟩,⟨⟨(R u68 Z1006 68),Z5838,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2268 u42 42),(R Z7111 u74 74),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u128 (R u96 Z3300 96) 128),(R Z5083 u26 26)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5307 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1231,Z6250,Z1231,Z1231⟩,⟨Z2660,Z7416,Z2660,Z2660⟩,Z3780⟩,⟨⟨(R u65 Z424 65),(R (R Z5447 u91 91) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1734 u42 42),Z6714,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2784 117),(R Z7782 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4230⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5690 u102 102) u124 124),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z2047,Z6957,Z2047,Z2047⟩,(R u121 Z2979 121),Z4618⟩,⟨⟨(R u117 Z1059 117),Z5858,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2350,Z7176,Z2350,Z2350⟩,Z3373,(R Z5132 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5182,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1124 u94 94),Z5978,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z7221,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3539⟩,⟨⟨(R u65 Z208 65),(R (R Z5355 u26 26) u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1367 u31 31),Z6358,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2713 u124 124),Z7466,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3859⟩,⟨⟨(R u4 Z560 4),(R Z5498 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1827 4),(R Z6770 u31 31),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2878,(R Z4290 u26 26)⟩,⟨⟨Z913,Z5801,Z913,Z913⟩,⟨(R u106 Z2164 106),(R Z7039 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3073 u64 64),(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5231,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1165,Z6058,Z1165,Z1165⟩,⟨(R u128 Z2497 128),(R Z7257 u31 31),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3593⟩,⟨⟨(R Z304 u39 39),(R (R Z5394 u26 26) u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1487,Z6450,Z1487,Z1487⟩,⟨(R u117 Z2737 117),Z7586,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3883⟩,⟨⟨(R u78 Z635 78),Z5561,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u68 Z1863 68),Z6872,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2917 57),(R Z4366 u91 91)⟩,⟨⟨(R u4 Z976 4),Z5824,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2223,(R (R Z7073 u31 31) u74 74),Z2223,Z2223⟩,(R Z3182 u64 64),Z4730⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5294,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1207 u32 32),(R Z6150 u74 74),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2598,Z7337,Z2598,Z2598⟩,Z3696⟩,⟨⟨(R u68 Z365 68),(R Z5410 u26 26),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6570 u31 31),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u53 Z2754 53),Z7680,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z4168⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5585 u124 124),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u103 Z2016 103),Z6915,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u121 Z2940 121),(R Z4498 u102 102)⟩,⟨⟨(R u68 Z1013 68),Z5843,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2279 106),(R Z7116 u74 74),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u128 (R u96 Z3310 96) 128),(R (R Z5090 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5313 u26 26) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1270 121),Z6274,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2666,Z7423,Z2666,Z2666⟩,Z3787⟩,⟨⟨(R u65 Z431 65),(R Z5476 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u106 Z1746 106),(R Z6722 u31 31),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2807 53),Z7801,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4246⟩,⟨⟨(R u65 Z840 65),(R Z5703 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2062 103),Z6976,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2999,(R Z4638 u124 124)⟩,⟨⟨(R u117 Z1067 117),Z5862,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2370 u14 14) u42 42),Z7186,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,Z3382,Z5161⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5189,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u94 94),(R Z5994 u31 31),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u47 Z2458 47),(R Z7229 u31 31),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3547⟩,⟨⟨(R u65 Z218 65),(R (R (R Z5360 u26 26) u102 102) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1415 u26 26) u32 32),Z6374,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2717 u124 124),Z7472,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3866⟩,⟨⟨(R u4 Z566 4),(R (R Z5507 u91 91) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1834 4),Z6787,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2885 u64 64),(R Z4309 u26 26)⟩,⟨⟨Z917,Z5809,Z917,Z917⟩,⟨(R u106 Z2176 106),(R (R Z7043 u74 74) u94 94),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 (R u53 Z3110 53) 57),Z4694⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5250 u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1178,Z6078,Z1178,Z1178⟩,⟨(R Z2502 u111 111),Z7272,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3601⟩,⟨⟨Z334,(R Z5398 u26 26),Z334,Z334⟩,⟨(R Z1498 u94 94),Z6470,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u117 Z2741 117),(R Z7601 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z4122⟩,⟨⟨(R u78 Z687 78),Z5565,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6886 u74 74),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z2928 57),Z4390⟩,⟨⟨(R u4 Z984 4),Z5830,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2237 u111 111),(R Z7080 u74 74),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3211,Z5064⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5298,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1213 96),Z6186,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2607,(R Z7364 u31 31),Z2607,Z2607⟩,Z3733⟩,⟨⟨(R u68 Z372 68),(R Z5414 u26 26),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6610,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u53 Z2758 53),(R Z7701 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4178 u124 124)⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5679 u102 102),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u103 Z2026 103),Z6924,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u121 Z2944 121),(R Z4512 u102 102)⟩,⟨⟨(R u53 Z1027 53),Z5848,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u47 Z2308 47),(R (R Z7135 u74 74) u94 94),(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3331,(R Z5096 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5321 u26 26) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1282 u91 91),Z6301,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2671,Z7430,Z2671,Z2671⟩,Z3803⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z5481 u91 91),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R Z1787 u39 39),(R Z6733 u74 74),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2819 53),Z7838,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4254 u26 26) u91 91)⟩,⟨⟨Z859,(R Z5707 u102 102),Z859,Z859⟩,⟨(R u57 Z2095 57),(R Z6983 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3003 57),Z4649⟩,⟨⟨Z1087,(R Z5866 u124 124),Z1087,Z1087⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7193 u31 31),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3417,Z5166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5174,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1105,Z5871,Z1105,Z1105⟩,⟨(R u47 Z2402 47),Z7200,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3489⟩,⟨⟨(R u68 Z174 68),(R Z5332 u26 26),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1337 u74 74) u94 94),Z6318,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2679,(R Z7447 u94 94),Z2679,Z2679⟩,Z3828⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5487 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u103 Z1803 103),Z6749,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 Z2843 117),(R Z4281 u26 26)⟩,⟨⟨Z897,Z5794,Z897,Z897⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7007 u31 31),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z3015 57),(R Z4664 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5213 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1154 u31 31),Z6022,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2467,Z7236,Z2467,Z2467⟩,Z3577⟩,⟨⟨(R Z254 u14 14),(R Z5386 u26 26),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1447,(R Z6410 u94 94),Z1447,Z1447⟩,⟨(R u53 Z2725 53),Z7510,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3876⟩,⟨⟨(R u68 Z592 68),(R (R Z5529 u102 102) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1851 68),(R Z6820 u31 31),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2901,(R (R Z4322 u91 91) u102 102)⟩,⟨⟨(R Z964 u91 91),Z5816,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z7053 u74 74),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4710 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5283,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1186,(R Z6118 u74 74),Z1186,Z1186⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7285,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3633⟩,⟨⟨(R u4 Z345 4),(R Z5403 u26 26),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1583 96),Z6510,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u117 Z2747 117),Z7637,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4142 u102 102)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5570,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1926,Z6904,Z1926,Z1926⟩,(R u121 Z2933 121),(R Z4410 u124 124)⟩,⟨⟨(R u68 Z999 68),(R Z5835 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2242,(R Z7107 u74 74),Z2242,Z2242⟩,(R Z3263 u111 111),(R Z5080 u26 26)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5303,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1223 96),Z6226,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2634,Z7409,Z2634,Z2634⟩,Z3756⟩,⟨⟨Z387,(R Z5423 u91 91),Z387,Z387⟩,⟨(R u65 Z1700 65),Z6654,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2763 53),(R Z7761 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4198⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5686 u102 102),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z2042,Z6941,Z2042,Z2042⟩,(R u57 Z2951 57),(R Z4610 u124 124)⟩,⟨⟨(R u117 Z1053 117),(R Z5854 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2346,(R Z7168 u74 74),Z2346,Z2346⟩,Z3355,Z5108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5179,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1118,Z5966,Z1118,Z1118⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z7218 u31 31),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3531⟩,⟨⟨(R u65 Z202 65),(R Z5338 u26 26),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1343,Z6342,Z1343,Z1343⟩,⟨Z2698,(R Z7459 u31 31),Z2698,Z2698⟩,Z3837⟩,⟨⟨(R u4 Z554 4),(R Z5492 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1818,Z6758,Z1818,Z1818⟩,(R u117 Z2847 117),(R Z4285 u26 26)⟩,⟨⟨Z905,Z5798,Z905,Z905⟩,⟨(R u121 Z2126 121),Z7025,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3050 u91 91) u124 124),Z4674⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5226,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,Z6046,Z1160,Z1160⟩,⟨(R u128 Z2492 128),(R (R Z7248 u31 31) u94 94),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3586⟩,⟨⟨(R Z277 u102 102),(R Z5391 u26 26),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1472,Z6426,Z1472,Z1472⟩,⟨(R u53 Z2732 53),Z7567,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3880⟩,⟨⟨(R u78 Z632 78),(R Z5556 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1859 68),(R Z6842 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u128 Z2905 128),(R Z4354 u91 91)⟩,⟨⟨(R Z969 u91 91),(R Z5820 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u47 Z2196 47),(R Z7070 u74 74),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R Z3179 u64 64),Z4720⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5290,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1198,(R Z6138 u74 74),Z1198,Z1198⟩,⟨Z2581,Z7320,Z2581,Z2581⟩,Z3642⟩,⟨⟨(R u4 Z352 4),(R Z5407 u26 26),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1637 96),(R Z6538 u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 Z2751 117),Z7667,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4165⟩,⟨⟨(R u15 Z707 15),(R Z5581 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z2007 103),Z6911,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u121 Z2937 121),(R Z4482 u102 102)⟩,⟨⟨(R u68 Z1008 68),Z5839,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2269 106),(R Z7112 u74 74),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u128 Z3304 128),(R Z5084 u26 26)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5309,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1235,(R Z6254 u94 94),Z1235,Z1235⟩,⟨Z2661,Z7417,Z2661,Z2661⟩,Z3782⟩,⟨⟨(R u65 Z427 65),(R (R Z5453 u91 91) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1736 u42 42),Z6716,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2786 117),(R Z7785 u31 31),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4234⟩,⟨⟨(R u78 Z799 78),(R Z5692 u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z2050,Z6969,Z2050,Z2050⟩,(R u121 (R u106 Z2980 106) 121),Z4624⟩,⟨⟨(R u117 Z1062 117),Z5859,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2351,(R Z7179 u31 31),Z2351,Z2351⟩,Z3375,(R Z5137 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5183,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1125,Z5982,Z1125,Z1125⟩,⟨(R u47 (R u15 Z2417 15) 47),Z7222,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3540⟩,⟨⟨(R u65 Z212 65),(R (R Z5356 u26 26) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1394,(R Z6362 u94 94),Z1394,Z1394⟩,⟨(R Z2714 u124 124),Z7468,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3860⟩,⟨⟨(R u4 Z561 4),(R Z5502 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1828 4),Z6779,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2880 u64 64),(R Z4298 u26 26)⟩,⟨⟨Z914,Z5802,Z914,Z914⟩,⟨(R u106 Z2167 106),(R Z7040 u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R Z3074 u64 64),Z4686⟩⟩,⟨⟨⟨Z35,(R Z5232 u124 124),Z35,Z35⟩,⟨Z1172,(R Z6062 u94 94),Z1172,Z1172⟩,⟨Z2498,(R Z7259 u31 31),Z2498,Z2498⟩,Z3594⟩,⟨⟨Z310,(R Z5395 u26 26),Z310,Z310⟩,⟨(R Z1495 u94 94),(R Z6454 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u117 Z2738 117),(R (R Z7588 u31 31) u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3884⟩,⟨⟨(R Z651 u79 79),Z5562,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u68 Z1864 68),Z6876,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2918 57),(R Z4368 u91 91)⟩,⟨⟨(R u4 Z978 4),Z5826,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2224,(R Z7074 u74 74),Z2224,Z2224⟩,Z3183,Z4732⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z5295 u124 124),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R Z1208 u32 32),(R Z6162 u74 74),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2599,Z7338,Z2599,Z2599⟩,Z3726⟩,⟨⟨(R u68 Z366 68),(R Z5411 u26 26),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6594 u31 31),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2755 53),(R (R Z7688 u31 31) u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z4170⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z5586,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u103 Z2022 103),Z6917,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u121 Z2941 121),(R (R Z4502 u102 102) u124 124)⟩,⟨⟨(R u68 Z1015 68),(R Z5844 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2281 106),(R Z7122 u74 74),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u128 (R Z3311 u124 124) 128),(R Z5093 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5315 u26 26) u91 91) u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1271 121),Z6286,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2667,(R Z7425 u31 31),Z2667,Z2667⟩,Z3789⟩,⟨⟨(R Z436 u74 74),(R Z5477 u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u106 Z1752 106),Z6725,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2808 53),Z7818,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4250⟩,⟨⟨(R u65 Z845 65),(R Z5704 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z2066 103),Z6977,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u57 Z3000 57),Z4642⟩,⟨⟨(R u117 Z1069 117),(R Z5863 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2375 106),Z7189,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3412,(R Z5162 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5192,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,Z5998,Z1129,Z1129⟩,⟨(R u47 Z2459 47),Z7230,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3548⟩,⟨⟨(R u65 Z219 65),(R (R Z5361 u26 26) u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1420 u26 26) u32 32),Z6378,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2718 u124 124),Z7474,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3868⟩,⟨⟨(R u68 Z577 68),(R Z5508 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1836 4),Z6791,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u128 Z2890 128),(R Z4310 u26 26)⟩,⟨⟨Z922,(R Z5811 u124 124),Z922,Z922⟩,⟨(R u106 Z2183 106),(R (R Z7044 u31 31) u74 74),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 (R u53 Z3116 53) 57),Z4702⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5257 u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1179,Z6082,Z1179,Z1179⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7274,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3603⟩,⟨⟨(R u4 Z335 4),(R Z5399 u26 26),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1509,Z6486,Z1509,Z1509⟩,⟨(R u117 Z2742 117),(R Z7603 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4126 u26 26)⟩,⟨⟨(R u78 Z693 78),Z5566,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6889 u74 74),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z2929 57),Z4391⟩,⟨⟨(R u4 Z986 4),Z5831,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2238 u111 111),(R Z7084 u74 74),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3233 u31 31) u64 64),Z5067⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5299,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 Z1216 96),Z6190,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2608,Z7383,Z2608,Z2608⟩,Z3737⟩,⟨⟨(R u68 Z373 68),(R (R Z5415 u26 26) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u1 Z1663 1),Z6622,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2759 53),(R Z7703 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4182⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5680 u102 102),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6934,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u121 Z2945 121),Z4590⟩,⟨⟨(R u53 Z1032 53),Z5849,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2320,(R (R Z7139 u31 31) u74 74),Z2320,Z2320⟩,Z3337,(R Z5098 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5325 u26 26) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1316,Z6302,Z1316,Z1316⟩,⟨Z2672,Z7432,Z2672,Z2672⟩,Z3806⟩,⟨⟨(R u15 Z512 15),(R Z5482 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1788 u39 39),(R Z6734 u74 74),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u53 Z2821 53),(R Z4258 u26 26)⟩,⟨⟨Z864,Z5789,Z864,Z864⟩,⟨(R u57 Z2097 57),Z6984,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3010 57),Z4653⟩,⟨⟨Z1088,(R Z5867 u124 124),Z1088,Z1088⟩,⟨(R u78 Z2384 78),Z7194,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3418,Z5168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5175 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1108,(R Z5872 u124 124),Z1108,Z1108⟩,⟨(R u47 Z2404 47),Z7213,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3493⟩,⟨⟨Z175,(R Z5333 u26 26),Z175,Z175⟩,⟨(R Z1338 u74 74),Z6322,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2683,(R Z7451 u94 94),Z2683,Z2683⟩,Z3829⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5488 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1805,Z6751,Z1805,Z1805⟩,(R u117 (R u103 Z2844 103) 117),(R Z4282 u26 26)⟩,⟨⟨Z899,Z5795,Z899,Z899⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7010,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z3036 121),Z4666⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5215 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1155 u31 31),Z6034,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2469,(R Z7239 u31 31),Z2469,Z2469⟩,Z3579⟩,⟨⟨(R u78 Z256 78),(R Z5388 u26 26),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1469 u31 31),(R Z6414 u31 31),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u53 Z2726 53),Z7520,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3877⟩,⟨⟨Z599,(R Z5530 u102 102),Z599,Z599⟩,⟨(R u68 Z1853 68),Z6823,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u128 Z2902 128),(R Z4338 u91 91)⟩,⟨⟨Z966,Z5817,Z966,Z966⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z7056 u74 74),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,(R u121 (R u117 Z3148 117) 121),(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5285,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1189,(R Z6122 u74 74),Z1189,Z1189⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7295,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3635⟩,⟨⟨(R u4 Z346 4),(R Z5404 u26 26),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1588 96),Z6514,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u117 Z2748 117),Z7638,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4154⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z5571,(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨Z1935,Z6905,Z1935,Z1935⟩,(R u121 Z2934 121),Z4414⟩,⟨⟨(R u68 Z1002 68),(R Z5836 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2248,(R (R Z7109 u31 31) u74 74),Z2248,Z2248⟩,(R u128 (R u96 Z3294 96) 128),(R Z5081 u26 26)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5304 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1226 96),Z6234,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2635,Z7411,Z2635,Z2635⟩,Z3776⟩,⟨⟨(R u1 Z389 1),(R Z5424 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1706,Z6666,Z1706,Z1706⟩,⟨(R u117 Z2780 117),(R Z7770 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z4206 u102 102)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5687 u102 102),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z2044,Z6942,Z2044,Z2044⟩,(R u121 Z2977 121),Z4614⟩,⟨⟨(R u117 Z1056 117),Z5855,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2347 u111 111),Z7173,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3357,Z5109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5180 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1121,Z5970,Z1121,Z1121⟩,⟨(R u47 (R u15 Z2411 15) 47),Z7219,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3536⟩,⟨⟨(R u65 Z206 65),(R Z5339 u26 26),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1349,Z6350,Z1349,Z1349⟩,⟨Z2704,Z7461,Z2704,Z2704⟩,Z3854⟩,⟨⟨(R u4 Z555 4),(R Z5493 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1822 4),Z6762,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 (R u103 Z2848 103) 117),(R Z4286 u26 26)⟩,⟨⟨Z908,(R Z5799 u124 124),Z908,Z908⟩,⟨(R u121 Z2128 121),(R Z7037 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3067,Z4676⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5227,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,Z6050,Z1161,Z1161⟩,⟨(R u128 Z2494 128),(R Z7251 u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3589⟩,⟨⟨Z281,(R Z5392 u26 26),Z281,Z281⟩,⟨(R Z1473 u31 31),Z6430,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u53 Z2735 53),(R Z7568 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3881⟩,⟨⟨(R u78 Z633 78),Z5557,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u68 Z1860 68),(R Z6854 u31 31),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2908,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨Z970,Z5821,Z970,Z970⟩,⟨Z2198,(R Z7071 u74 74),Z2198,Z2198⟩,(R Z3180 u64 64),(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5291,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1203 u32 32),(R Z6142 u74 74),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2582,Z7330,Z2582,Z2582⟩,Z3644⟩,⟨⟨(R u4 Z353 4),(R Z5408 u26 26),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6546 u94 94),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u117 Z2752 117),Z7673,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4166⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z5582,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u103 Z2010 103),Z6912,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u121 Z2938 121),(R Z4490 u102 102)⟩,⟨⟨(R u68 Z1010 68),(R Z5840 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2270 106),(R Z7113 u74 74),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u128 (R u96 Z3305 96) 128),(R Z5086 u26 26)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5311 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1248 57),(R Z6258 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2663,Z7418,Z2663,Z2663⟩,Z3784⟩,⟨⟨(R u65 Z428 65),(R Z5473 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1738 u42 42),Z6719,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2788 117),(R Z7789 u31 31),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4240⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5694 u102 102),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z2052 u39 39),(R Z6973 u31 31),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2981 121),Z4626⟩,⟨⟨(R u117 Z1064 117),(R Z5860 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2356,Z7180,Z2356,Z2356⟩,Z3376,Z5159⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5184 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u94 94),Z5986,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z7227,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3543⟩,⟨⟨(R u65 Z213 65),(R (R Z5357 u26 26) u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1403,(R Z6366 u31 31),Z1403,Z1403⟩,⟨Z2715,Z7469,Z2715,Z2715⟩,Z3861⟩,⟨⟨(R u4 Z563 4),(R (R Z5503 u91 91) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1831 4),Z6781,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2881 u64 64),(R (R Z4302 u26 26) u124 124)⟩,⟨⟨Z915,Z5803,Z915,Z915⟩,⟨(R u106 Z2173 106),(R Z7041 u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z3075 u64 64),Z4690⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5233,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1176,Z6070,Z1176,Z1176⟩,⟨(R u128 Z2499 128),(R Z7261 u31 31),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3595⟩,⟨⟨(R u103 Z317 103),(R Z5396 u26 26),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1496 u94 94),Z6462,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u117 Z2739 117),(R Z7595 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3885⟩,⟨⟨(R u78 Z680 78),(R Z5563 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u53 Z1879 53),(R Z6884 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2922 57),(R Z4374 u102 102)⟩,⟨⟨(R u4 Z980 4),Z5827,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2225,(R Z7076 u74 74),Z2225,Z2225⟩,(R u128 Z3198 128),(R Z5057 u26 26)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z5296,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u96 Z1210 96),Z6170,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2602,Z7347,Z2602,Z2602⟩,Z3727⟩,⟨⟨(R u68 Z367 68),(R (R Z5412 u26 26) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6602,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2756 53),(R Z7691 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z4174⟩,⟨⟨(R u15 Z716 15),(R Z5673 u102 102),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6920,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u121 Z2942 121),(R Z4506 u102 102)⟩,⟨⟨(R u68 Z1016 68),Z5846,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2293 u124 124),(R Z7126 u74 74),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3321,(R Z5094 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5319 u26 26) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1279 121),Z6294,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2668,Z7426,Z2668,Z2668⟩,Z3792⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5479 u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1761 u102 102),Z6729,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2810 53),Z7819,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4252⟩,⟨⟨(R u65 Z849 65),(R (R Z5705 u102 102) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2082 u102 102),Z6978,(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u57 Z3001 57),Z4646⟩,⟨⟨Z1076,Z5864,Z1076,Z1076⟩,⟨(R u78 Z2378 78),Z7190,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3413,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5193 u26 26) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1135,Z6002,Z1135,Z1135⟩,⟨(R u47 Z2461 47),Z7232,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3550⟩,⟨⟨Z244,(R (R Z5362 u26 26) u102 102),Z244,Z244⟩,⟨(R u96 Z1431 96),Z6394,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u53 Z2721 53),Z7477,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3873⟩,⟨⟨(R u68 Z580 68),(R Z5524 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1837 4),Z6800,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u128 Z2894 128),(R Z4311 u26 26)⟩,⟨⟨Z935,Z5812,Z935,Z935⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z7047 u74 74),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,(R u57 (R u53 Z3122 53) 57),Z4703⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5277,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1180,Z6094,Z1180,Z1180⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7276,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3613⟩,⟨⟨(R u4 Z339 4),(R (R Z5400 u26 26) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z6494 u94 94),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R u117 Z2743 117),Z7616,(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4127 u26 26)⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z5567,(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u117 Z1914 117),(R (R Z6892 u31 31) u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2930 121),Z4394⟩,⟨⟨(R u4 Z987 4),(R Z5832 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2239,(R Z7087 u74 74),Z2239,Z2239⟩,(R u128 Z3242 128),(R (R Z5073 u26 26) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5300 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1217 96),(R Z6194 u94 94),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2610,Z7399,Z2610,Z2610⟩,Z3739⟩,⟨⟨(R u68 Z378 68),(R (R Z5416 u26 26) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u65 Z1689 65),Z6630,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2760 53),Z7712,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4186⟩,⟨⟨Z758,(R Z5682 u102 102),Z758,Z758⟩,⟨(R (R u103 Z2028 103) u111 111),Z6935,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2946,Z4592⟩,⟨⟨(R u53 Z1038 53),(R Z5850 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2342 u111 111),(R (R Z7143 u31 31) u74 74),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3339,(R (R Z5099 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5326 u26 26) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1329,Z6306,Z1329,Z1329⟩,⟨Z2673,Z7438,Z2673,Z2673⟩,Z3823⟩,⟨⟨Z517,(R Z5484 u91 91),Z517,Z517⟩,⟨(R u103 Z1796 103),(R Z6736 u74 74),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u117 Z2833 117),(R (R Z4266 u26 26) u102 102)⟩,⟨⟨(R Z885 u26 26),Z5791,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u57 Z2099 57),Z6986,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3012 57),Z4658⟩,⟨⟨Z1090,Z5868,Z1090,Z1090⟩,⟨(R u106 Z2386 106),Z7196,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3422,Z5170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5177,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1114,Z5954,Z1114,Z1114⟩,⟨(R u47 (R u15 Z2405 15) 47),Z7215,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3495⟩,⟨⟨(R u1 Z176 1),(R Z5334 u26 26),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1339 u74 74) u94 94),Z6326,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2684,(R Z7455 u31 31),Z2684,Z2684⟩,Z3830⟩,⟨⟨(R u4 Z548 4),(R Z5490 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u103 Z1808 103),Z6752,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2845 117),(R Z4283 u26 26)⟩,⟨⟨Z901,Z5796,Z901,Z901⟩,⟨(R u121 Z2121 121),Z7014,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3037 121),Z4670⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5221 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1156,Z6038,Z1156,Z1156⟩,⟨Z2472,Z7242,Z2472,Z2472⟩,Z3583⟩,⟨⟨(R u78 Z262 78),(R Z5389 u26 26),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1470 u31 31),Z6418,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u53 Z2729 53),(R Z7525 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3878⟩,⟨⟨(R u15 Z615 15),(R Z5531 u102 102),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u68 Z1854 68),Z6827,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u128 Z2903 128),(R Z4342 u91 91)⟩,⟨⟨(R Z967 u91 91),Z5818,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2189,(R Z7062 u74 74),Z2189,Z2189⟩,(R u121 (R u117 Z3149 117) 121),Z4714⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5287,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1192,(R Z6126 u74 74),Z1192,Z1192⟩,⟨Z2560,(R Z7298 u31 31),Z2560,Z2560⟩,Z3637⟩,⟨⟨(R u4 Z347 4),(R (R Z5405 u26 26) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1594,Z6526,Z1594,Z1594⟩,⟨(R u117 Z2749 117),Z7641,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4158⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),Z5576,(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨Z1937,Z6906,Z1937,Z1937⟩,(R u121 Z2935 121),Z4418⟩,⟨⟨(R u68 Z1004 68),Z5837,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2264 u42 42),(R Z7110 u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u128 (R u96 Z3299 96) 128),(R Z5082 u26 26)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5306,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1228 96),Z6246,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2639,Z7412,Z2639,Z2639⟩,Z3778⟩,⟨⟨(R u1 Z392 1),(R Z5429 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1712,Z6682,Z1712,Z1712⟩,⟨(R u117 Z2783 117),(R Z7777 u31 31),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z4222⟩,⟨⟨(R u78 Z797 78),(R Z5689 u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z2046,Z6944,Z2046,Z2046⟩,(R u121 (R u106 Z2978 106) 121),Z4615⟩,⟨⟨(R u117 Z1058 117),Z5856,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2348,Z7174,Z2348,Z2348⟩,Z3359,(R Z5130 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5181,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1123 u94 94),Z5974,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u47 Z2413 47),Z7220,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3538⟩,⟨⟨(R u65 Z207 65),(R (R Z5354 u26 26) u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1363 u31 31),Z6354,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2705,Z7462,Z2705,Z2705⟩,Z3858⟩,⟨⟨(R u4 Z557 4),(R Z5495 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1825 4),Z6767,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2859,(R Z4287 u26 26)⟩,⟨⟨Z911,Z5800,Z911,Z911⟩,⟨(R u106 Z2163 106),(R Z7038 u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3072,Z4678⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5228,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1163,Z6054,Z1163,Z1163⟩,⟨(R u128 Z2496 128),(R Z7255 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3591⟩,⟨⟨(R u15 Z289 15),(R Z5393 u26 26),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1485,Z6442,Z1485,Z1485⟩,⟨(R u53 Z2736 53),Z7576,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3882⟩,⟨⟨(R u78 Z634 78),Z5559,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1862 68),Z6857,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2914 57),(R Z4362 u91 91)⟩,⟨⟨(R u4 Z973 4),Z5822,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u47 Z2207 47),(R (R Z7072 u74 74) u94 94),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R Z3181 u64 64),(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5293,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1205,(R Z6146 u74 74),Z1205,Z1205⟩,⟨Z2585,Z7332,Z2585,Z2585⟩,Z3649⟩,⟨⟨(R u68 Z361 68),(R (R Z5409 u26 26) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6562 u94 94),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2753,Z7676,Z2753,Z2753⟩,Z4167⟩,⟨⟨(R u15 Z710 15),Z5583,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z2013 103),Z6913,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u121 Z2939 121),(R Z4494 u102 102)⟩,⟨⟨(R u68 Z1012 68),Z5842,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2272 106),(R Z7114 u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u128 (R u96 Z3306 96) 128),(R Z5087 u26 26)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5312,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1268 121),Z6262,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2665,Z7421,Z2665,Z2665⟩,Z3786⟩,⟨⟨(R u65 Z430 65),(R Z5474 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u106 Z1740 106),Z6720,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2805 u102 102),(R Z7792 u31 31),(R Z2805 u102 102),(R Z2805 u102 102)⟩,(R Z4242 u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5697 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2061 103),Z6974,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 (R u106 Z2982 106) 121),Z4634⟩,⟨⟨(R u117 Z1065 117),(R Z5861 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2362,Z7182,Z2362,Z2362⟩,Z3378,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5186,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u94 94),(R Z5990 u94 94),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2454,(R Z7228 u94 94),Z2454,Z2454⟩,Z3546⟩,⟨⟨(R u65 Z214 65),(R (R Z5359 u26 26) u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1404,Z6370,Z1404,Z1404⟩,⟨(R Z2716 u124 124),Z7470,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3862⟩,⟨⟨(R u4 Z564 4),(R Z5505 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1833 4),Z6785,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2883 u64 64),(R Z4306 u26 26)⟩,⟨⟨Z916,Z5807,Z916,Z916⟩,⟨(R u106 Z2174 106),(R Z7042 u74 74),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3076,Z4692⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5234,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1177,Z6074,Z1177,Z1177⟩,⟨(R u128 Z2500 128),(R Z7263 u31 31),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3596⟩,⟨⟨(R Z328 u79 79),(R Z5397 u26 26),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1497 u94 94),Z6466,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u117 Z2740 117),(R Z7599 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3943⟩,⟨⟨(R u78 Z682 78),Z5564,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6885 u74 74),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2926 57),Z4389⟩,⟨⟨(R u4 Z982 4),Z5828,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2236 u111 111),(R Z7077 u74 74),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3209 u94 94),(R Z5058 u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z5297,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1212,Z6174,Z1212,Z1212⟩,⟨Z2605,(R Z7362 u31 31),Z2605,Z2605⟩,Z3729⟩,⟨⟨(R u68 Z371 68),(R Z5413 u26 26),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6606,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2757 53),(R Z7699 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z4175⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5676 u102 102),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6923 u31 31),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u121 Z2943 121),(R Z4510 u102 102)⟩,⟨⟨Z1023,(R Z5847 u124 124),Z1023,Z1023⟩,⟨Z2295,(R (R (R Z7128 u31 31) u74 74) u94 94),Z2295,Z2295⟩,Z3325,(R Z5095 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5320 u26 26) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1280 121),Z6298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2669,Z7428,Z2669,Z2669⟩,Z3801⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z5480 u91 91),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨Z1765,(R Z6731 u74 74),Z1765,Z1765⟩,⟨(R u53 Z2817 53),Z7835,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4253 u26 26) u91 91)⟩,⟨⟨(R u65 Z851 65),(R (R Z5706 u102 102) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2083,Z6980,Z2083,Z2083⟩,(R u57 Z3002 57),Z4648⟩,⟨⟨Z1084,Z5865,Z1084,Z1084⟩,⟨(R u106 Z2380 106),Z7191,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3415,Z5165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5200 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1151 u31 31),Z6006,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u47 Z2463 47),Z7233,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3574⟩,⟨⟨(R Z249 u14 14),(R Z5382 u26 26),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1432 96),Z6402,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u53 Z2722 53),Z7481,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3874⟩,⟨⟨(R u68 Z581 68),(R Z5525 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1838 4),(R Z6809 u31 31),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u128 Z2896 128),(R Z4312 u26 26)⟩,⟨⟨Z940,Z5813,Z940,Z940⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z7048 u74 74),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,(R u57 (R u53 Z3123 53) 57),Z4706⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5278,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1181,(R Z6110 u74 74),Z1181,Z1181⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7278,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3620⟩,⟨⟨(R u4 Z340 4),(R Z5401 u26 26),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),Z6502,(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨(R u117 Z2744 117),Z7621,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z5568,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u117 Z1917 117),(R Z6899 u74 74),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2931 121),Z4398⟩,⟨⟨(R u4 Z989 4),Z5833,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2240 u111 111),(R Z7093 u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u128 Z3244 128),(R Z5074 u26 26)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5301,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u96 Z1219 96),Z6202,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2611,Z7400,Z2611,Z2611⟩,Z3741⟩,⟨⟨(R u68 Z379 68),(R Z5417 u26 26),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u65 Z1692 65),Z6634,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2761 53),Z7721,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4190 u26 26)⟩,⟨⟨(R u15 Z765 15),(R Z5683 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6937 u31 31),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u57 Z2947 57),Z4598⟩,⟨⟨(R u53 Z1041 53),(R Z5851 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2344 u111 111),(R Z7161 u74 74),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3352,(R Z5100 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5328 u26 26) u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z6310 u94 94),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2677,Z7442,Z2677,Z2677⟩,Z3826⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5485 u91 91) u124 124),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1799,(R Z6742 u74 74),Z1799,Z1799⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z4267 u26 26) u102 102)⟩,⟨⟨(R Z888 u26 26),Z5792,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7002 u31 31),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z3013 57),Z4660⟩,⟨⟨Z1093,(R Z5869 u124 124),Z1093,Z1093⟩,⟨(R u106 (R u78 Z2387 78) 106),Z7197,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,Z3470,Z5171⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21335 ok21335)
