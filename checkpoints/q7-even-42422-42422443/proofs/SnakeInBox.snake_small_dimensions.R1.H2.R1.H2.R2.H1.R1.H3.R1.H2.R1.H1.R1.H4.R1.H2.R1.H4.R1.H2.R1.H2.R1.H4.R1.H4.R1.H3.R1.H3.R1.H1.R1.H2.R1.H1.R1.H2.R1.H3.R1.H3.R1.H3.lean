import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s27454 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 1135039056553410672) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 8855392030659290234956) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 124809335406672) (lf 893003) (lf 893003))) (node (node (lf 1384601) (lf 8925921308) (lf 1384601) (lf 1384601)) (node (lf 131403519221927) (lf 1135023662652096540) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 9372081014206750490710) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 6125057700878335901710) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161191059) (lf 1135006070465789957) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 963865984480493614) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834291348) (lf 1022418280415428628) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443449529) (lf 6494001593950499291158) (lf 16443449529) (lf 16443449529))) (node (node (lf 102264984453258) (lf 1144027564110495822) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551866543) (lf 1080977167783411766) (lf 140200551866543) (lf 140200551866543)) (node (lf 6107619407) (lf 1022421580024102948) (lf 6107619407) (lf 6107619407)) (node (lf 3440925) (lf 96768163708966) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138823) (lf 3391845) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 954862082686615580) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 9298113889528636407886) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 7231790286609372577804) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 131950455947292) (lf 13624369291) (lf 13624369291)) (node (lf 1369155862660497448) (lf 1080987063388209180) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 132506252353743) (lf 9298240000213807661152) (lf 132506252353743) (lf 132506252353743)) (node (lf 811059) (lf 118756785979406) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 138546787041285) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515701) (lf 9372026949020989390894) (lf 1515701) (lf 1515701)) (node (lf 135804116066455) (lf 1022418280549646358) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756268) (lf 7010483408616565243930) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214813711) (lf 1144030862645379156) (lf 2214813711) (lf 2214813711)) (node (lf 103366442483872) (lf 1135030259721961526) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890961617) (lf 1044959919260631078) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211569) (lf 14765391920) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 139646432886812) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 9371954909019137376334) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974509) (lf 91268860657676) (lf 1974509) (lf 1974509))) (node (node (lf 783705509597364358) (lf 954858787574546478) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686353) (lf 8264952088618760306734) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 1022413881831981068) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 87970862596116) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1008908580172857402) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 9298086853637220974644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441764505) (lf 1022420479841370138) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204511707326) (lf 114359544709146) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 188431) (lf 9060515930) (lf 188431) (lf 188431)) (node (lf 117111747289283) (lf 8265096210403906191418) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930430971941) (lf 1022421581366280248) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359035) (lf 107764890763326) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335889) (lf 3506557) (lf 335889) (lf 335889)) (node (lf 1062946280492531852) (lf 1144026463994478620) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5436465167) (lf 9371954912317672259668) (lf 5436465167) (lf 5436465167)) (node (lf 16175194319) (lf 6936651389728249266190) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 98959670804485) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 9297996778346138517550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237843) (lf 1130494775464869902) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523800663) (lf 107762072190996) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 1135019264605519877) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 1144013269855141940) (lf 16980091061) (lf 16980091061)) (node (lf 139103053717709) (lf 1022420480244023328) (lf 139103053717709) (lf 139103053717709)) (node (lf 3260685) (lf 990895282852429856) (lf 3260685) (lf 3260685))) (node (node (lf 12013854883) (lf 126452763508836) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 9298167921729048674362) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 1022435875420307518) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 15571058792) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 1144052852273938437) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 8486466156383682871372) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 124809335472216) (lf 811083) (lf 811083))) (node (node (lf 1138699) (lf 112159246352412) (lf 1138699) (lf 1138699)) (node (lf 105015105904783) (lf 117654455762972) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192781) (lf 1135030259721961562) (lf 62128917192781) (lf 62128917192781)) (node (lf 8892402629997261095088) (lf 7305658328797149446158) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013756563) (lf 1144013269854748679) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 95664223240238) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401671) (lf 1022431474555158548) (lf 5973401671) (lf 5973401671)) (node (lf 135256306548920) (lf 990895282181341206) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 15944730714125) (lf 1008922873824018516) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819341473) (lf 1008922871206674486) (lf 12819341473) (lf 12819341473)) (node (lf 745551) (lf 1022435873675477028) (lf 745551) (lf 745551)) (node (lf 3211553) (lf 104464745218086) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3539301) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 98962757812252) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 963883576666538062) (lf 13893197963) (lf 13893197963)) (node (lf 2056363) (lf 990874390789013516) (lf 2056363) (lf 2056363))) (node (node (lf 9887580933094851559428) (lf 139646903238684) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450159) (lf 131948912345116) (lf 1450159) (lf 1450159)) (node (lf 132506252353741) (lf 1144046255204073572) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056437) (lf 990874391325884436) (lf 2056437) (lf 2056437))) (node (node (lf 7822230218758660702340) (lf 139646903238710) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515673) (lf 1144013269854765108) (lf 1515673) (lf 1515673)) (node (lf 9076770979996205891734) (lf 1022431474689376278) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347516) (lf 6789140494130157486106) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228128791) (lf 1008923973335646294) (lf 4228128791) (lf 4228128791)) (node (lf 13624713411) (lf 1144046255204073526) (lf 13624713411) (lf 13624713411)) (node (lf 123709823844560) (lf 1022420481317765168) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326257) (lf 990900782021263416) (lf 3326257) (lf 3326257)))) (node (node (node (lf 122887) (lf 3424627) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 102260621656092) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629957) (lf 8265105231896812109908) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 990895281510252556) (lf 1957999) (lf 1957999))) (node (node (lf 927837190347636870) (lf 1008901982968873006) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550840499) (lf 837765192095285294) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 1022431474018287628) (lf 14295916739) (lf 14295916739)) (node (lf 8389566549) (lf 6936723450620822208532) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893719) (lf 1080966174076698682) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 8265096207105371308084) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 1130517866014703642) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 6125057710773940551712) (lf 3482023) (lf 3482023))) (node (node (lf 2214830097) (lf 138546787336197) (lf 2214830097) (lf 2214830097)) (node (lf 954873085387358340) (lf 9371900854828492554298) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 107598382910851810972958756) (lf 15235219512) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3506491) (lf 14765506622) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 1008919572671741980) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 9372026969911710318676) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 82472901722126) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 927840488210939956) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 9371864819434403758126) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237829) (lf 1022431474152505358) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 127553281785876) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139161) (lf 954876379760590926) (lf 14564139161) (lf 14564139161)) (node (lf 4228341815) (lf 9372080995515052818484) (lf 4228341815) (lf 4228341815)) (node (lf 138553297895628) (lf 1022431475360464928) (lf 138553297895628) (lf 138553297895628)) (node (lf 3293455) (lf 990906277968871456) (lf 3293455) (lf 3293455))) (node (node (lf 12148056227) (lf 139646903238756) (lf 12148056227) (lf 12148056227)) (node (lf 8486466154191170060422) (lf 9371981919621785370682) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 1022425980218163268) (lf 62129454243941) (lf 62129454243941)) (lf 3293511)))) (node (node (node (node (lf 548875) (lf 3440987) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 927837185984806940) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 9371954907919625748556) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 1859804) (lf 1958125) (lf 1958125))) (node (node (lf 9597722763) (lf 116557292929052) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1144031961552699420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298487312) (lf 1080990361923141722) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974965) (lf 101164599672846) (lf 974965) (lf 974965))) (node (node (lf 29139004465171) (lf 112159112134710) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730988573316399126) (lf 1008901980754280494) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839151175) (lf 15234924564) (lf 5839151175) (lf 5839151175)) (node (lf 1024123) (lf 990900779739562006) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477269) (lf 1035944471454072916) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685090993) (lf 1080981565829988406) (lf 12685090993) (lf 12685090993)) (node (lf 1040471) (lf 1022418281623388198) (lf 1040471) (lf 1040471)) (node (lf 3195173) (lf 127554489745446) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 102258474139676) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 1008919572671840334) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194661) (lf 990876589812301836) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758472331) (lf 95666437537838) (lf 13758472331) (lf 13758472331)) (node (lf 11879702673) (lf 1144040757645852700) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353681) (lf 9372081028500401651824) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056439) (lf 7231817312605183361044) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 927843786745823290) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 8264979113515059462196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348821) (lf 15234940950) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054572732) (lf 96767358402586) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 516129) (lf 1080981567373705302) (lf 516129) (lf 516129)) (node (lf 1613893) (lf 9371864826031473524794) (lf 1613893) (lf 1613893)) (node (lf 123709555343520) (lf 1130512369932877872) (lf 123709555343520) (lf 123709555343520)) (node (lf 3408183) (lf 990896384243122236) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1171591) (lf 3449251) (lf 1171591) (lf 1171591)) (node (lf 12685025445) (lf 1144016568389681180) (lf 12685025445) (lf 12685025445)) (node (lf 8707800064226900869260) (lf 1035944469373599828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 118756651761676) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 1080959575597105157) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 1008901980485500974) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 15234859020) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 7010609506107596963860) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825475609) (lf 1144016568860000314) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810909) (lf 9371909858729212428340) (lf 68723570810909) (lf 68723570810909)) (node (lf 14564368537) (lf 138003474497562) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 6789149504627947126816) (lf 3211529) (lf 3211529))) (node (node (lf 15100813457) (lf 139647037456474) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 9371909862027747311674) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 1022431477239513148) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309885) (lf 990906280519008326) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1646727) (lf 116557158711303) (lf 1646727) (lf 1646727)) (node (lf 34637770711055) (lf 1135020364117164060) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 1135024762163773526) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 990876589946519566) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 963869285229969460) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447573) (lf 9298086850338686091310) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 16845488142) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 7674539171474529533974) (lf 17114783975) (lf 17114783975))) (node (node (lf 6107144219) (lf 113258758094926) (lf 6107144219) (lf 6107144219)) (node (lf 8523341883) (lf 1008908577555300406) (lf 8523341883) (lf 8523341883)) (node (lf 8523620443) (lf 138003474546720) (lf 8523620443) (lf 8523620443)) (node (lf 3277077) (lf 14765260832) (lf 3277077) (lf 3277077))) (node (node (lf 56628540153895) (lf 1135033558256893957) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528773) (lf 7822347340931912024140) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 16845930564) (lf 15638257865) (lf 15638257865)) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 1135002771930857500) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 7896161339924160348238) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 5682263784414951669772) (lf 1941675) (lf 1941675))) (node (node (lf 10403045515) (lf 123154362794012) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 138546787336220) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1144052852273938522) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 990900779202691086) (lf 974947) (lf 974947))) (node (node (lf 83418980732527781374738436) (lf 8926298166) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11511025036863824265240) (lf 1144009971320258606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415303) (lf 1022408384944848918) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 114359276273686) (lf 2072827) (lf 2072827))) (node (node (lf 10478020867438799962124) (lf 1135023663256404052) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 104466222612656) (lf 6711623734) (lf 104466222612656) (lf 104466222612656)) (node (lf 6510288929) (lf 1022425978204897318) (lf 6510288929) (lf 6510288929)) (node (lf 3309863) (lf 107763951239216) (lf 3309863) (lf 3309863)))) (node (node (node (lf 106501) (lf 3457387) (lf 106501) (lf 106501)) (node (lf 1433771) (lf 6040240156) (lf 1433771) (lf 1433771)) (node (lf 121509793849541) (lf 1008919572940324942) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693645) (lf 990879888347234316) (lf 7315693645) (lf 7315693645))) (node (node (lf 5301985295) (lf 918829990421299246) (lf 5301985295) (lf 5301985295)) (node (lf 1450129) (lf 810743594062610478) (lf 1450129) (lf 1450129)) (node (lf 8855446076609906966672) (lf 1022401787203895308) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056419) (lf 6936696429023057936404) (lf 2056419) (lf 2056419))) (node (node (lf 83573018345606) (lf 963872583899070522) (lf 83573018345606) (lf 83573018345606)) (node (lf 105016045559979) (lf 8265060178308352278580) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691792317210304249880) (lf 1022407285701640218) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544902529086) (lf 104463939911706) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228079631) (lf 1144031962157006934) (lf 4228079631) (lf 4228079631)) (node (lf 55531042086981) (lf 8486430117691059191866) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 1044959919931719728) (lf 1892579) (lf 1892579)) (node (lf 3211577) (lf 114361826410556) (lf 3211577) (lf 3211577)))) (node (node (node (lf 139271) (lf 3391869) (lf 139271) (lf 139271)) (node (lf 12684927117) (lf 112156897542172) (lf 12684927117) (lf 12684927117)) (node (lf 1695823) (lf 1008922871475208276) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 990873291411587086) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957261) (lf 1135002772535476270) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 7822257252446690033710) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623764) (lf 1130488178395004942) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549845) (lf 104463537258516) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780631) (lf 112159112249420) (lf 10805780631) (lf 10805780631)) (node (lf 16980091067) (lf 1144013269855060020) (lf 16980091067) (lf 16980091067)) (node (lf 12765696388194831515674) (lf 1022407286104293408) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 96767761055776) (lf 3326217) (lf 3326217))) (node (node (lf 2885984291) (lf 1135030260326170720) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 1135009369000984634) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 1044959920737026108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 118761215164496) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646725) (lf 95666571690012) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 1008922871206674460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781587041621250719886) (lf 1035945568885309526) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992432) (lf 7010483402019495477262) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 98962757812231) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 954858785225736238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 1022405086275698708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577798329) (lf 990879889018322966) (lf 16577798329) (lf 16577798329))) (node (node (lf 10403070090) (lf 1080977169327194190) (lf 10403070090) (lf 10403070090)) (node (lf 8523341871) (lf 954875276826345526) (lf 8523341871) (lf 8523341871)) (node (lf 794711) (lf 1022408385884373028) (lf 794711) (lf 794711)) (node (lf 3277079) (lf 101166076067876) (lf 3277079) (lf 3277079))) (node (node (lf 88859811120682653817520134) (lf 1144040758115811430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 954875277229064268) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110232232) (lf 1044959921408114758) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 155653) (lf 155653)) (node (lf 1035923583082487942) (lf 1144046255673950320) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 9298113888429124780108) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 1044959922079203408) (lf 892971) (lf 892971))) (node (node (lf 1646745) (lf 9060139036) (lf 1646745) (lf 1646745)) (node (lf 105015240155279) (lf 1144030862041055260) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412365) (lf 123152013983834) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789224625) (lf 90169483231246) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403111059) (lf 1135006071070359604) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 8855401021365870575662) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1022420479438716948) (lf 1761367) (lf 1761367)) (node (lf 15638143161) (lf 91269531746326) (lf 15638143161) (lf 15638143161))) (node (node (lf 18143888236565) (lf 963886877550231636) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650796044462) (lf 1135020364117164086) (lf 139650796044462) (lf 139650796044462)) (node (lf 8523571287) (lf 1022424878559035428) (lf 8523571287) (lf 8523571287)) (node (lf 3473693) (lf 101166210285606) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 963869282075574300) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 9371900865823608832078) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 990873291277369356) (lf 1859787) (lf 1859787))) (node (node (lf 7453250302387237781643) (lf 138546786828293) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 1135030259721961500) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573265) (lf 9372026976508780085344) (lf 123709085573265) (lf 123709085573265)) (node (lf 679987) (lf 14765113358) (lf 679987) (lf 679987))) (node (node (lf 117110136316053) (lf 138547391594550) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 9372080992216517935150) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068102) (lf 1022420479572934678) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050675347516) (lf 7674566195271317061658) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228128795) (lf 117656670388310) (lf 4228128795) (lf 4228128795)) (node (lf 1597507) (lf 1144037459110920246) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 15235072038) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244337) (lf 103366441533496) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 927843783054671900) (lf 12550791339) (lf 12550791339)) (node (lf 130306960662733) (lf 9298239990318203011150) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980484301) (lf 96766418878476) (lf 16980484301) (lf 16980484301))) (node (node (lf 927820697673220230) (lf 963865986695086126) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3691421747) (lf 810743597149618222) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1022418279878557708) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 6789140490831622602772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910037) (lf 102261292744709) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 9371873829932193398836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622509769) (lf 1022421579353014298) (lf 123709622509769) (lf 123709622509769)) (node (lf 1148555360443678910) (lf 118757591285786) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 516119) (lf 126450683035653) (lf 516119) (lf 516119)) (node (lf 117111747322053) (lf 954865382295502906) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139018789) (lf 1130512370469748792) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 108864402407486) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598033) (lf 3539325) (lf 598033) (lf 598033)) (node (lf 1062952877965000844) (lf 954876376337989660) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 43435743043599) (lf 1144030862041186388) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 7010438366023221690382) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715087) (lf 98964972421172) (lf 10805715087) (lf 10805715087)) (node (lf 93091568007182266614972436) (lf 9371783754641110941742) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311307530437) (lf 1022413881966198798) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 114359142055956) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877013) (lf 1135019265209892940) (lf 14563877013) (lf 14563877013)) (node (lf 2072765) (lf 9371981916323250487348) (lf 2072765) (lf 2072765)) (node (lf 1135030266232471756) (lf 1022421579755667488) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326221) (lf 103364830920736) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 131950321729636) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 9371954898024021098554) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076843046387410583718) (lf 1044959920871243838) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211591)))) (node (node (node (node (lf 548871) (lf 3342681) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 1144052852743716988) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 9371909871923351961676) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 1044959922616074328) (lf 811051) (lf 811051))) (node (node (lf 1006739467) (lf 113258757996572) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 1035945568885194780) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 1144037459110920282) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 91268994875406) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161240211) (lf 102258474139653) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1080959575597465646) (lf 34638307581975) (lf 34638307581975)) (node (lf 7986683991) (lf 1022435872601735188) (lf 7986683991) (lf 7986683991)) (node (lf 1108019664322756792) (lf 103364159832086) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 33537051025429) (lf 116557158842452) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819308721) (lf 1080980466318344246) (lf 12819308721) (lf 12819308721)) (node (lf 1040475) (lf 1044959919126413348) (lf 1040475) (lf 1040475)) (node (lf 3244321) (lf 108862791794726) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 1080962874132037660) (lf 12416589993) (lf 12416589993)) (node (lf 927853687049044106) (lf 8855401038958056620110) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1663147) (lf 82472767504396) (lf 1663147) (lf 1663147))) (node (node (lf 81000833945388945089052676) (lf 139646432673799) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702673) (lf 138546787418140) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556881) (lf 1144052852273938532) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 82473304375316) (lf 2007267) (lf 2007267))) (node (node (lf 954862087049461892) (lf 139646432886791) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 7600896326860307644468) (lf 1531963) (lf 1531963)) (node (lf 1108004270018969750) (lf 1022435872735952918) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1711436585663037500) (lf 90170288537626) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 270359) (lf 117656670470230) (lf 270359) (lf 270359)) (node (lf 13624729795) (lf 1144052852273938486) (lf 13624729795) (lf 13624729795)) (node (lf 1013430876934635680) (lf 1022421580829409328) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375413) (lf 114361557975096) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3473779) (lf 188423) (lf 188423)) (node (lf 11879669925) (lf 1008908577555300380) (lf 11879669925) (lf 11879669925)) (node (lf 121509793800333) (lf 9371909876321398472788) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 103363488743436) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 95666437914670) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 927837185984872494) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 1022435872064864268) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 7231871355800711905300) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797333) (lf 1080966174210916410) (lf 2214797333) (lf 2214797333)) (node (lf 33539064504349) (lf 954862083760619572) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709622493385) (lf 1022435873004388378) (lf 123709622493385) (lf 123709622493385)) (node (lf 3514795) (lf 6493992592248802672672) (lf 3514795) (lf 3514795))) (node (node (lf 6509830173) (lf 138547391594586) (lf 6509830173) (lf 6509830173)) (node (lf 954875284410613892) (lf 8486466146488078221370) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678076771388835266596) (lf 16845832248) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 127556100358206) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 34637904994343) (lf 113256409186332) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967751) (lf 9372081013107238862932) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 5903651735997144842254) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 954862085975212084) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995733) (lf 7822347324439237607470) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510599237781) (lf 124809334865934) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089207) (lf 5903651740395191353366) (lf 2089207) (lf 2089207))) (node (node (lf 7969822190145161576596) (lf 963883578881130574) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705591) (lf 927843783054671926) (lf 69823216705591) (lf 69823216705591)) (node (lf 1135030266232471756) (lf 1130517866417356832) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178773) (lf 8560226086891635212320) (lf 3178773) (lf 3178773))) (node (node (lf 12148088997) (lf 139647037456484) (lf 12148088997) (lf 12148088997)) (node (lf 8486466157489772093574) (lf 9298239979323086733370) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498697) (lf 1022431477776384068) (lf 57731273498697) (lf 57731273498697)) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3473755) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 954858784151683100) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 9371981929517390020684) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 2056412) (lf 1941731) (lf 1941731))) (node (node (lf 10403029131) (lf 117656804573212) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 123151745499164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461298454544) (lf 1144040757645852762) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 103363622961166) (lf 958563) (lf 958563))) (node (node (lf 29139004497941) (lf 116557158711350) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 8855446057362144362542) (lf 1515577) (lf 1515577)) (node (lf 5839052823) (lf 16845537300) (lf 5839052823) (lf 5839052823)) (node (lf 1040507) (lf 8560181045397803286550) (lf 1040507) (lf 1040507))) (node (node (lf 33537319477261) (lf 1080980467727859796) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685090977) (lf 1135024762163740726) (lf 12685090977) (lf 12685090977)) (node (lf 1040463) (lf 1022420480646676518) (lf 1040463) (lf 1040463)) (node (lf 3227941) (lf 101166881374256) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 112155286749212) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1080977167783510094) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389533805) (lf 84671790792716) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 95666571755566) (lf 13758505101) (lf 13758505101)) (node (lf 16174686383) (lf 1135039055815114780) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906966728) (lf 1022395190134030348) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023651) (lf 7674539170375017906196) (lf 2023651) (lf 2023651))) (node (node (lf 5838921751) (lf 927843786880041018) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 8855274923874838855732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103971162662587912732344344) (lf 16845553686) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1139548160517701820) (lf 101165404979226) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1812127759) (lf 1135024762163740677) (lf 1812127759) (lf 1812127759)) (node (lf 55530505150531) (lf 7822347331036307374138) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013430876934635680) (lf 1022431476434206768) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424567) (lf 104466221613116) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 11879620749) (lf 927853678659469340) (lf 11879620749) (lf 11879620749)) (node (lf 8707854109071898132620) (lf 1080980466318393428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 14765096972) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 1080959577006932014) (lf 5435957263) (lf 5435957263)) (node (lf 837768498751226002) (lf 1135002771930923054) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48933972254741) (lf 1022398488803180558) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072821) (lf 7674692292762348781588) (lf 2072821) (lf 2072821))) (node (node (lf 5972959257) (lf 1144016568994218042) (lf 5972959257) (lf 5972959257)) (node (lf 1423171021246464028) (lf 1008905279020679220) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 15101272265) (lf 1044959918455324698) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 91270202834976) (lf 3227913) (lf 3227913))) (node (node (lf 123156108083344) (lf 123154228609120) (lf 123156108083344) (lf 123156108083344)) (node (lf 98530627489893313900199942) (lf 1008908577555562554) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 1022435875286089788) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3350935) (lf 114362497499206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 138547525812229) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 1144027563506122780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 1144031961552732246) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913489) (lf 84671925010446) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027202705) (lf 98962086723589) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 9371873826633658515502) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 675621314609987604) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783959) (lf 990876590483390486) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738724379) (lf 113256409186309) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 1080966172666970166) (lf 4228309039) (lf 4228309039)) (node (lf 794715) (lf 1044959918857977888) (lf 794715) (lf 794715)) (node (lf 3293461) (lf 127554087092256) (lf 3293461) (lf 3293461))) (node (node (lf 56628540203047) (lf 1135033558861054054) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 7896134317226884448332) (lf 5436416071) (lf 5436416071)) (node (lf 15638257833) (lf 1022431477910601798) (lf 15638257833) (lf 15638257833)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 1144009971319816220) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 954876376740692046) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 5903624713299868942348) (lf 1958115) (lf 1958115))) (node (node (lf 11476787339) (lf 9060515868) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688745) (lf 139646433181724) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595533) (lf 1135030259721994336) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 108861181181966) (lf 974931) (lf 974931))) (node (node (lf 83418980840614172431630340) (lf 126450682740741) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1405154423445192728) (lf 8855473078959908634670) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 119311441649815) (lf 1130494776001740822) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 14765178902) (lf 2089211) (lf 2089211))) (node (node (lf 10478020865789331144716) (lf 1135023663390621780) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 104466222612640) (lf 131948912263222) (lf 104466222612640) (lf 104466222612640)) (node (lf 6510223393) (lf 1130512369261789222) (lf 6510223393) (lf 6510223393)) (node (lf 3408175) (lf 990900781484392496) (lf 3408175) (lf 3408175)))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (node (lf 1400995) (lf 123151745204252) (lf 1400995) (lf 1400995)) (node (lf 121509793849485) (lf 8486511193479468286030) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501005) (lf 87970325725196) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370723237347941498886) (lf 927837189676056622) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1974449) (lf 6862999539014284247086) (lf 1974449) (lf 1974449)) (node (lf 8855446076609906933904) (lf 1022405085738827788) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056403) (lf 7010483405318030360596) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 102263507599418) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559963) (lf 9371864822732938641460) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622509781) (lf 1022408385213284378) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204511772910) (lf 107762474844186) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 221199) (lf 123154228576346) (lf 221199) (lf 221199)) (node (lf 97926090784102505085681668) (lf 9298086856935755857978) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 15235153968) (lf 1859779) (lf 1859779)) (node (lf 3227961) (lf 118759872987196) (lf 3227961) (lf 3227961)))) (node (node (node (lf 204807) (lf 3416479) (lf 204807) (lf 204807)) (node (lf 15906152589) (lf 1035940071326973980) (lf 15906152589) (lf 15906152589)) (node (lf 5436465223) (lf 8486511196778003169364) (lf 5436465223) (lf 5436465223)) (node (lf 7449731119) (lf 81373390077966) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288604689) (lf 1135002772669693998) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 7896044228741662457902) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 1022405085873045518) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549813) (lf 7305793440084505690132) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393367) (lf 1008918475777507404) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 1008905279289163828) (lf 12685107381) (lf 12685107381)) (node (lf 123709890928845) (lf 1022408385615937568) (lf 123709890928845) (lf 123709890928845)) (node (lf 3178765) (lf 101165807632416) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 1144037459580928096) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 1144016568389943354) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 15235252284) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260741) (lf 14765654096) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253521) (lf 98959536390149) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 116554944118812) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656526) (lf 9371981935014948159574) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 111225344864161882050265136) (lf 7674566188674247294990) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10134659219) (lf 1035926877187244037) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 9371900848231422787630) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 1022407285298987028) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577667257) (lf 87970996813846) (lf 16577667257) (lf 16577667257))) (node (node (lf 12483518610) (lf 1135020364117164037) (lf 12483518610) (lf 12483518610)) (node (lf 12819325103) (lf 1144026463994478646) (lf 12819325103) (lf 12819325103)) (node (lf 8523620431) (lf 1022413883442593828) (lf 8523620431) (lf 8523620431)) (node (lf 3293463) (lf 103365099356196) (lf 3293463) (lf 3293463))) (node (node (lf 127005338443943) (lf 1144040758250029158) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286981) (lf 8265096220299510841420) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 15235334214) (lf 909421) (lf 909421)) (lf 3375445))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 1144046255204073479) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 9371900864724097204300) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 15235416144) (lf 909411) (lf 909411))) (node (node (lf 1646761) (lf 102258473926661) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 117653784674332) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 1035951066443415642) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587536) (lf 6936723447322287325198) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 1144013269854748677) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 9371909855430677545006) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401683) (lf 1022421578950361108) (lf 5973401683) (lf 5973401683)) (node (lf 135256306680024) (lf 96767089967126) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 18143888236557) (lf 116557158760532) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819341497) (lf 1144027563506122806) (lf 12819341497) (lf 12819341497)) (node (lf 745559) (lf 1022425978070679588) (lf 745559) (lf 745559)) (node (lf 3490077) (lf 103365233573926) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 98962086723612) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 963883575995449422) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 81373255860236) (lf 1859755) (lf 1859755))) (node (node (lf 1155085) (lf 138547391594524) (lf 1155085) (lf 1155085)) (node (lf 1369155862660448272) (lf 1144037459110920220) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132505178595473) (lf 9372081019704308629600) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395718072385586) (lf 127552879132686) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 138547525812278) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 1008905279020384308) (lf 12416622745) (lf 12416622745)) (node (lf 972895731106496662) (lf 1022425977131155478) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1711436586065756220) (lf 990879889286758426) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 270363) (lf 117656804606038) (lf 270363) (lf 270363)) (node (lf 4765294659) (lf 139646433263670) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 16845684774) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260721) (lf 104465953177656) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 954865381221548060) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 9372081009808703979598) (lf 121510062301325) (lf 121510062301325)) (node (lf 2072813) (lf 101164465455116) (lf 2072813) (lf 2072813))) (node (node (lf 7600842263877932630150) (lf 963865986829303854) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 9297969756748374245422) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1022420478901846028) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 90169885884436) (lf 2007157) (lf 2007157))) (node (node (lf 2214797335) (lf 102263507681338) (lf 2214797335) (lf 2214797335)) (node (lf 9224218816401005428890) (lf 7896161325630509187124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272279) (lf 1022425977399590938) (lf 15101272279) (lf 15101272279)) (node (lf 3162371) (lf 14765211674) (lf 3162371) (lf 3162371))) (node (node (lf 516111) (lf 126452763508826) (lf 516111) (lf 516111)) (node (lf 7822338331541218279556) (lf 8855392020763685584954) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280644) (lf 1022431476971077688) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 114361960628286) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335897) (lf 3359103) (lf 335897) (lf 335897)) (node (lf 1062952877562298508) (lf 963883575726948380) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5302181903) (lf 9371981933915436531796) (lf 5302181903) (lf 5302181903)) (node (lf 17114718439) (lf 7305586271203111387150) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456911) (lf 837768490630152197) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 7822338317239982850094) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307530389) (lf 1022420479036063758) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 118757188632596) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458905) (lf 1144026464464650316) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 9298239976024551850036) (lf 1564735) (lf 1564735)) (node (lf 138553499295956) (lf 1022424878290599968) (lf 138553499295956) (lf 138553499295956)) (node (lf 3162383) (lf 104464342564896) (lf 3162383) (lf 3162383))) (node (node (lf 55528894308389) (lf 138547391594596) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 1080966172667314234) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 15235268670) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 95661135872028) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 1008918473428697164) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 15235481688) (lf 614443) (lf 614443))) (node (node (lf 1812045835) (lf 116557158711324) (lf 1812045835) (lf 1812045835)) (node (lf 131404458745999) (lf 1080981565829988380) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461298487368) (lf 131948912345178) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1085498367650955440) (lf 7674638246268285353998) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7748434236364146507923) (lf 102263507337270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 1135002771931217966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401623) (lf 124809334915092) (lf 5973401623) (lf 5973401623)) (node (lf 135255501242552) (lf 990896381692985366) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 33537051025421) (lf 116554944118791) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819308705) (lf 1144030862041055286) (lf 12819308705) (lf 12819308705)) (node (lf 8523538511) (lf 15235055652) (lf 8523538511) (lf 8523538511)) (node (lf 3277089) (lf 114360350015526) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 1135006070465789980) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 9298122896727891165262) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 5903651734897633214476) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887797105876965343236) (lf 139647037456412) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686383) (lf 139646433263644) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579089) (lf 9372026979807314968678) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 5903651739295679725588) (lf 2007251) (lf 2007251))) (node (node (lf 954862087250813060) (lf 139647037456438) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638710399003) (lf 7822257255745224917044) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108003719927611542) (lf 124809334931478) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139548161054703836) (lf 6789149501329412243482) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228128783) (lf 1035945570965700694) (lf 4228128783) (lf 4228128783)) (node (lf 14161600707) (lf 7822338323837052616762) (lf 14161600707) (lf 14161600707)) (node (lf 123709823844512) (lf 1022424879364341808) (lf 123709823844512) (lf 123709823844512)) (node (lf 3424565) (lf 118759604551736) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (node (lf 11476967565) (lf 102261292744732) (lf 11476967565) (lf 11476967565)) (node (lf 8707854109071898132676) (lf 1008922871206723668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 104463000387596) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 1035923578652311557) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 954858784151748654) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 124809334849548) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 96766955749396) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410069) (lf 1135009369000722437) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 8855392017465150701620) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272277) (lf 1130522264061280282) (lf 15101272277) (lf 15101272277)) (node (lf 3383707) (lf 6789140497428692369440) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164750401552) (lf 138547525812314) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 954875284611965060) (lf 8855401027962940342330) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 57731273252903) (lf 1022421581634715708) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244349) (lf 990900782826569796) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1253511) (lf 3473791) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 1035941170838618140) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 1008923970718351446) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 6936669404126758780942) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 954862082686615559) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 927837186790375470) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 1044959917650018318) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023655) (lf 6125012669280108625942) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 963883579015348302) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 963872580610506806) (lf 4228341807) (lf 4228341807)) (node (lf 6510305367) (lf 1022435873407041568) (lf 6510305367) (lf 6510305367)) (node (lf 3195157) (lf 114359947362336) (lf 3195157) (lf 3195157))) (node (node (lf 810740302977712260) (lf 1080990361923141637) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489704943750) (lf 9372026955618059157562) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960348811304) (lf 1044959921273897028) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3490139) (lf 548883) (lf 548883)) (node (lf 7046766629) (lf 963865983540641820) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 9372026965513663807564) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 15571116136) (lf 2056429) (lf 2056429))) (node (node (lf 11476770955) (lf 9060433948) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 126450683035676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461164236816) (lf 1135039055815114842) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 104463134605326) (lf 958547) (lf 958547))) (node (node (lf 46732801187861) (lf 117656670355510) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 9298167915131978907694) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 1022401787874983958) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007707) (lf 108861718052886) (lf 1007707) (lf 1007707))) (node (node (lf 33537050976269) (lf 1080980467862077524) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685025441) (lf 1144031961552699446) (lf 12685025441) (lf 12685025441)) (node (lf 1843297) (lf 1022421580158320678) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 103365904662576) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 113254932594716) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301387) (lf 1135020364117262414) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194637) (lf 6936696424625011425292) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 837765197128482862) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030849681) (lf 1144046255204073500) (lf 132503030849681) (lf 132503030849681)) (node (lf 8265082710607389065360) (lf 1022398488668962828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023635) (lf 990876590349172756) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546404981246148614) (lf 954865384510095418) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178115550791936065562) (lf 9371783757939645825076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691760790363645214744) (lf 1022405086678351898) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9335178535360133824700) (lf 7674692296060883664922) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4228079639) (lf 1135024762768031830) (lf 4228079639) (lf 4228079639)) (node (lf 55530505183301) (lf 7896134307331279798330) (lf 55530505183301) (lf 55530505183301)) (node (lf 827491) (lf 1022435874480783408) (lf 827491) (lf 827491)) (node (lf 3473719) (lf 107764756545596) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 15906250917) (lf 954875276826345500) (lf 15906250917) (lf 15906250917)) (node (lf 8707854107422429315212) (lf 1135023662652145748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 5682263785514463297550) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 1080959575597105159) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1144009971319881774) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623812) (lf 1022399588314824718) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007253) (lf 990895282047123476) (lf 2007253) (lf 2007253))) (node (node (lf 5973155865) (lf 954875280114745420) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 1080962874132348980) (lf 12685107381) (lf 12685107381)) (node (lf 15101272217) (lf 15234973722) (lf 15101272217) (lf 15101272217)) (node (lf 3260681) (lf 6789194540624220913696) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 123152013983751) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1035930175722438714) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 124809335242812) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 14765572166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 138547391594503) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 963886874261880860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656582) (lf 8855446079352376918102) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129454063665) (lf 6125039686479826386958) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 1008905281637974068) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 954858784554647598) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 1022399588717477908) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 84672461881366) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 1035941170838618117) (lf 6107389979) (lf 6107389979)) (node (lf 69823216672815) (lf 1135009369000722486) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510272591) (lf 15235022880) (lf 6510272591) (lf 6510272591)) (node (lf 3326229) (lf 6936723459416915230756) (lf 3326229) (lf 3326229))) (node (node (lf 88858040197222780681601030) (lf 1135033558995271782) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 9371873843126332932172) (lf 5973286983) (lf 5973286983)) (node (lf 16175145161) (lf 1022435875957178438) (lf 16175145161) (lf 16175145161)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 98959670804508) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 8265096221399022469198) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 6936642381429482881036) (lf 2056431) (lf 2056431))) (node (node (lf 13624270987) (lf 126450682527749) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688721) (lf 123152013983772) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858316945) (lf 1144037459110953056) (lf 114912858316945) (lf 114912858316945)) (node (lf 974899) (lf 990906276760911886) (lf 974899) (lf 974899))) (node (node (lf 83418980840616371656237060) (lf 131950321729590) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1405154423310975000) (lf 9371981913024715604014) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 135804250415255) (lf 1022413882503069718) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056379) (lf 127553416003606) (lf 2056379) (lf 2056379))) (node (node (lf 10478020867438799912972) (lf 1144030862511161428) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 104466222547104) (lf 138546787336246) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332287299617) (lf 1022431475763118118) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440943) (lf 114361021104176) (lf 3440943) (lf 3440943)))) (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (node (lf 1532075) (lf 131948911968284) (lf 1532075) (lf 1532075)) (node (lf 121510062301381) (lf 8855446074954330406990) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980517101) (lf 6936714439023520940044) (lf 16980517101) (lf 16980517101))) (node (node (lf 113811198713999) (lf 927837189810274350) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686353) (lf 7822230230848925761582) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 1022407284762116108) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859795) (lf 7674566191972782178324) (lf 1859795) (lf 1859795))) (node (node (lf 117657945956486) (lf 102263641817146) (lf 117657945956486) (lf 117657945956486)) (node (lf 105015911276699) (lf 7822347327737772490804) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764553) (lf 1022413882771505178) (lf 119311441764553) (lf 119311441764553)) (node (lf 1148555360443678910) (lf 108861986488346) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 516123) (lf 6711623685) (lf 516123) (lf 516123)) (node (lf 97926681115941660810297348) (lf 9371873833230728282170) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859747) (lf 16845766704) (lf 1859747) (lf 1859747)) (node (lf 3277113) (lf 14765490236) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598023) (lf 3441021) (lf 598023) (lf 598023)) (node (lf 846773498378748044) (lf 1080976068271767580) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 44535523106831) (lf 8855446078252865290324) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 5682272792713718054926) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436088337) (lf 1144009971790233646) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 837765194242801710) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308434414017740820) (lf 1130491476929937422) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443416757) (lf 990899680093700116) (lf 16443416757) (lf 16443416757))) (node (node (lf 14563877015) (lf 1035940071326973957) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 9298167918430513791028) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218709) (lf 1022413883174158368) (lf 139103322218709) (lf 139103322218709)) (node (lf 3195149) (lf 7010609512704666730528) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 1144037459715145824) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 1008908577824047162) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 16845865020) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293509) (lf 127557308317776) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384593) (lf 98964972404764) (lf 1384593) (lf 1384593)) (node (lf 105015240155303) (lf 1035944469373550620) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074416623758) (lf 9298239994716249522262) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510795824) (lf 990879888481452046) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 1035926879268028468) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 963865983809404974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 1022408384810631188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443580633) (lf 6125057705276382412822) (lf 16443580633) (lf 16443580633))) (node (node (lf 12483518602) (lf 1135020364721520718) (lf 12483518602) (lf 12483518602)) (node (lf 17114325179) (lf 1008919572671742006) (lf 17114325179) (lf 17114325179)) (node (lf 794703) (lf 1022418281489170468) (lf 794703) (lf 794703)) (node (lf 3326231) (lf 104464611000356) (lf 3326231) (lf 3326231))) (node (node (lf 783718705347707014) (lf 1135039055815114757) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 954875277900152908) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 16845946950) (lf 893027) (lf 893027)) (lf 3424597))))) (node (node (node (node (node (lf 90119) (lf 3227993) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 1144046255808168048) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 963882476483821644) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 16846028880) (lf 909355) (lf 909355))) (node (node (lf 7379454317793767374980) (lf 102263641554972) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904807) (lf 1008923970718318620) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192783) (lf 1080987063388209242) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 7010510423617259749390) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161207443) (lf 1144013270325116980) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 1008901980485795886) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 1022425976996937748) (lf 48934106587207) (lf 48934106587207)) (node (lf 135256306679992) (lf 101165136543766) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 33537319477275) (lf 1008922873689800788) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819341489) (lf 116554273030198) (lf 12819341489) (lf 12819341489)) (node (lf 8523571279) (lf 1022431475628900388) (lf 8523571279) (lf 8523571279)) (node (lf 3522845) (lf 990896382766727206) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 1008905279020367900) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 8265105228598277226574) (lf 13893198019) (lf 13893198019)) (node (lf 2056395) (lf 6124994649384040972300) (lf 2056395) (lf 2056395))) (node (node (lf 42333143965709) (lf 138547525812252) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 126450683117596) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556937) (lf 1144040757645852772) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 5682272796012252938260) (lf 2023669) (lf 2023669))) (node (node (lf 954846693886673028) (lf 139646432886789) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1515689) (lf 1080962874132054068) (lf 1515689) (lf 1515689)) (node (lf 1108004270019068054) (lf 1130512368188047382) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1711436586065690684) (lf 87971265249306) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2214780943) (lf 1008923973201428566) (lf 2214780943) (lf 2214780943)) (node (lf 13356277955) (lf 1144040757645852726) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 1022418282294476848) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 107764488110136) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613957) (lf 3391859) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 963872580610506780) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 963886874530332756) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 7010609501709550452748) (lf 1941709) (lf 1941709))) (node (node (lf 927837190414786694) (lf 95666437832750) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3959873587) (lf 9371756733043346669614) (lf 3959873587) (lf 3959873587)) (node (lf 14430150867) (lf 1022425976460066828) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 6789149498030877360148) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 1035930177802911802) (lf 3825410071) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 954862083089530932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564384969) (lf 1022431474957811738) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 127553684439066) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 131950321729626) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 9298113878533520130106) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 1044959920468590648) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 118760007204926) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062952877964951692) (lf 113255738097692) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912858300615) (lf 9298239993616737894484) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 990874390923231246) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940559) (lf 837768495663366196) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 8265060175009817395246) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330785941) (lf 1130512367651176462) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798647) (lf 14765162516) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942553) (lf 1144026464598868044) (lf 14563942553) (lf 14563942553)) (node (lf 34638576148527) (lf 9372026952319524274228) (lf 34638576148527) (lf 34638576148527)) (node (lf 138553499295948) (lf 1022425977802244128) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211535) (lf 990900780410650656) (lf 3211535) (lf 3211535))) (node (node (lf 10773132748219717271556) (lf 139646433263621) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486430125394151096454) (lf 1144016568390025274) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 16845881406) (lf 1908841) (lf 1908841)) (lf 3260743)))) (node (node (node (node (lf 286731) (lf 3391835) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 837765192095219740) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 9298167931624653324364) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 16846094424) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2885787659) (lf 116553869918215) (lf 2885787659) (lf 2885787659)) (node (lf 7010555477762724118670) (lf 1135024762163740700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553310987325458780586000) (lf 139646433263706) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085497268139327664) (lf 96766553096206) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1220629) (lf 102263641554998) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1144009971320176686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 1044959918052671508) (lf 48934106488855) (lf 48934106488855)) (node (lf 134155989614776) (lf 104463671476246) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 18143888187405) (lf 1035944469373550597) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819243169) (lf 117653784674358) (lf 12819243169) (lf 12819243169)) (node (lf 712783) (lf 1022413883576811558) (lf 712783) (lf 712783)) (node (lf 3178789) (lf 14765309990) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 1144013269854748700) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 9371909873022863589454) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 6936669403027247153164) (lf 1941613) (lf 1941613))) (node (node (lf 9887797112474236461060) (lf 810743599364210734) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879702697) (lf 1080990361923141660) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353737) (lf 9372081023002843512934) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 6936669407425293664276) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 918836587625283642) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 837768492777685044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 1044959918186889238) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703804) (lf 91269800181786) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 270351) (lf 1080981567239487574) (lf 270351) (lf 270351)) (node (lf 8338874188302428700867) (lf 8265060181606887161914) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823778976) (lf 1022425978875985968) (lf 123709823778976) (lf 123709823778976)) (node (lf 3522869) (lf 14765457464) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 12684976269) (lf 1080966172666970140) (lf 12684976269) (lf 12684976269)) (node (lf 8117504253868195217548) (lf 116554944168020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 114358605185036) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731791) (lf 1035923580733145134) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 963865983540707374) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1044959917515800588) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 101165002326036) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 1135009369605242938) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860061) (lf 9371900851529957670964) (lf 68723570860061) (lf 68723570860061)) (node (lf 14564368585) (lf 124809334964250) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 90170691190816) (lf 3178761) (lf 3178761))) (node (node (lf 15100813465) (lf 139646903238746) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 9298122885732774887482) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1022425979681292348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277117) (lf 14765555780) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1384583) (lf 3539327) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 1080977167783411740) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 1080981565830021206) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 7010456380421731205134) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879587985) (lf 954862086109429812) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447589) (lf 8265069182209072152622) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 15234875406) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023639) (lf 7010456384819777716246) (lf 2023639) (lf 2023639))) (node (node (lf 3959660571) (lf 113258623877198) (lf 3959660571) (lf 3959660571)) (node (lf 69823216705583) (lf 102260621656118) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510305359) (lf 124809335013408) (lf 6510305359) (lf 6510305359)) (node (lf 3227925) (lf 118757993938976) (lf 3227925) (lf 3227925))) (node (node (lf 1368103) (lf 1080990363332509798) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 15235317828) (lf 16175145191) (lf 16175145191)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 95663551791132) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 9372081008709192351820) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 78074720927756) (lf 1941707) (lf 1941707))) (node (node (lf 13624254603) (lf 123151744991239) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 131948912263196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858317001) (lf 1144046255204073562) (lf 114912858317001) (lf 114912858317001)) (node (lf 958515) (lf 107761669537806) (lf 958515) (lf 958515))) (node (node (lf 83417800140907063963435012) (lf 8926216246) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511025036863824265240) (lf 9371954891426951331886) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441748119) (lf 1022405086409916438) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 990906277297782806) (lf 1007675) (lf 1007675))) (node (node (lf 10478020867438799962132) (lf 1135023662652096517) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12416589985) (lf 123151745499190) (lf 12416589985) (lf 12416589985)) (node (lf 6510288977) (lf 1022424878693253158) (lf 6510288977) (lf 6510288977)) (node (lf 3162407) (lf 104465416306736) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (node (lf 3959775243) (lf 117653515976732) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082829) (lf 1144027563506221134) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 7010483400919983849484) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 837765197262700590) (lf 1171471) (lf 1171471)) (node (lf 1450153) (lf 1144052852273938460) (lf 1450153) (lf 1450153)) (node (lf 8855378520966094717072) (lf 1022399588180606988) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023603) (lf 84672327663636) (lf 2023603) (lf 2023603))) (node (node (lf 118207768879251) (lf 963872583764852794) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124557991190806554) (lf 7822338320538517733428) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691792317210438467608) (lf 1130491477735243802) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089087) (lf 103364428267546) (lf 2089087) (lf 2089087))) (node (node (lf 221207) (lf 1144031962022789206) (lf 221207) (lf 221207)) (node (lf 55531042054213) (lf 8265069188806141919290) (lf 55531042054213) (lf 55531042054213)) (node (lf 843875) (lf 124809335144496) (lf 843875) (lf 843875)) (node (lf 3522871) (lf 108864268189756) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (node (lf 12685025421) (lf 1008918473160097820) (lf 12685025421) (lf 12685025421)) (node (lf 8707854109071898083468) (lf 1144030862041104468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 5903624714399380570126) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 1135002771930857477) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 7600896323561772761134) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544182333624451366932) (lf 1130485979371716622) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007221) (lf 103364025614356) (lf 2007221) (lf 2007221))) (node (node (lf 10268893333) (lf 963882479369502796) (lf 10268893333) (lf 10268893333)) (node (lf 1548475) (lf 1135006070466101300) (lf 1548475) (lf 1548475)) (node (lf 8265118743802991411352) (lf 16845586458) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3293449) (lf 7674638256163890004000) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 123154362826848) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1080966172667232314) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 138003474776124) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 127556637229126) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384581) (lf 95666437472284) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122137102) (lf 116554273030172) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936862535504150670) (lf 9371954913417183887446) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577312605488510992464) (lf 6493974567954688507918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 98964972798004) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 8265096203806836424750) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 1022401787740766228) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577798361) (lf 7010483406417541988374) (lf 16577798361) (lf 16577798361))) (node (node (lf 102264984453258) (lf 1080977169192976462) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341879) (lf 1144016568389681206) (lf 8523341879) (lf 8523341879)) (node (lf 8523620439) (lf 16845635616) (lf 8523620439) (lf 8523620439)) (node (lf 3162391) (lf 96768029491236) (lf 3162391) (lf 3162391))) (node (node (lf 88859811084653856798556166) (lf 1144040757645852677) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 7896161338824648720460) (lf 7047028807) (lf 7047028807)) (node (lf 16175145129) (lf 124809335324742) (lf 16175145129) (lf 16175145129)) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 927840484519739420) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 8855392031758801862734) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 7010429357724455305228) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 126452897726492) (lf 11476885643) (lf 11476885643)) (node (lf 1369121227842846736) (lf 1035951066443415580) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 123709085573321) (lf 9371981940512506298464) (lf 123709085573321) (lf 123709085573321)) (node (lf 811091) (lf 114358739402766) (lf 811091) (lf 811091))) (node (node (lf 99516071190675) (lf 131950455947318) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 9298239972726016966702) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 1130500273559961622) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 6936696432321592819738) (lf 2072701) (lf 2072701))) (node (node (lf 2214813719) (lf 1144030862041055239) (lf 2214813719) (lf 2214813719)) (node (lf 104465954111648) (lf 139646433181750) (lf 104465954111648) (lf 104465954111648)) (node (lf 1585320401054597152) (lf 1022435873809694758) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457327) (lf 118759067680816) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (node (lf 1400971) (lf 138546787041308) (lf 1400971) (lf 1400971)) (node (lf 130306155323589) (lf 9298167932724164952142) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 90169349013516) (lf 16175177933) (lf 16175177933))) (node (node (lf 113811198697611) (lf 954858787440328750) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686377) (lf 810743596478529582) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 1022408384273760268) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 990879888884105236) (lf 1859763) (lf 1859763))) (node (node (lf 117657878806662) (lf 1008908580038639674) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224227824150620029098) (lf 927840485325258804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384981) (lf 1022418280818081818) (lf 14564384981) (lf 14564384981)) (node (lf 140204511772862) (lf 990906277566218266) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 4228046863) (lf 8926298202) (lf 4228046863) (lf 4228046863)) (node (lf 97926681115943860034904068) (lf 954865381624414266) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 59930430971973) (lf 1022420481854636088) (lf 59930430971973) (lf 59930430971973)) (node (lf 3309881) (lf 127555966140476) (lf 3309881) (lf 3309881)))) (node (node (node (lf 204817) (lf 3473789) (lf 204817) (lf 204817)) (node (lf 1062952877965000868) (lf 1135019264605519900) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 7449747535) (lf 9298167936022699835476) (lf 7449747535) (lf 7449747535)) (node (lf 17114734831) (lf 5903633721598635327502) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219409) (lf 1144009971924451374) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 8264979110216524578862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486509076) (lf 1022408384407977998) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800679) (lf 8560172037099036901396) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 1080976069681348684) (lf 10805780629) (lf 10805780629)) (node (lf 1548469) (lf 9371954894725486215220) (lf 1548469) (lf 1548469)) (node (lf 139103322218701) (lf 1022418281220735008) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244301) (lf 7674692299359418548256) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 126450683117573) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 8855446063959214129210) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394310) (lf 1022431477373730878) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342661) (lf 14765719640) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646737) (lf 98965106622492) (lf 1646737) (lf 1646737)) (node (lf 97318524477583) (lf 1080980466318344220) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071970524325265550) (lf 9372026971011221946454) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192074449) (lf 87970459942926) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 1080962875541815348) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 8265105211006091182126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 1022413882368851988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443580601) (lf 90170020102166) (lf 16443580601) (lf 16443580601))) (node (node (lf 102264984453258) (lf 1144027563976278094) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325167) (lf 1035941170838618166) (lf 17114325167) (lf 17114325167)) (node (lf 1040481) (lf 1022420480512458788) (lf 1040481) (lf 1040481)) (node (lf 3375389) (lf 14765293604) (lf 3375389) (lf 3375389))) (node (node (lf 8486285992611741450374) (lf 1135039056419192944) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 8486457149184428113996) (lf 5973352521) (lf 5973352521)) (node (lf 1007725) (lf 1022435876628267088) (lf 1007725) (lf 1007725)) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p27454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc841af82f4a17342e42f789f30cae179c4f285b50082011415d826104ce08c411e8349129e1c5c16289230dce07cc1b385d1219a0cba860c6210d15414e82387c6a007400c35242778cae1b9c0f9905304ed3b7e1048da09db7198425086848e7b197c39e4ecb8086011c7658edb0b9a3b7a85dc041008a1a1c3108260a173430c02080450c420aec13050b18cba1782812c6ef0a8a1c126cdc66305661a1a45ec8bd0082011486286291b361a0c1304dcb8a7e148a412c8431049366e30e8d9a9b87153427e4db18ca6173a3a9c84f0ea6019a6d2c4932162019a45ec61d117a366e15d868a9a67019c85c81e69047208c428885c9a4f056c04348c5a1922314384477790a61dda670c555010d23160b290c6908f216c42386a4917b43148608ce10d621aa445e87090d06402c7078dbd0d761ac4314861d00a6014402a80571a6633c46d282931bfa14a4136850f1189347e67381191a3720143b6c8550ed9338625884ad19c11d763ae90250549339e1fd853899c3159c7094cd78f16073245ec8bd0962129425690d90a7e42ea45ec7030d0617dc314861d1b961554250854521aa4084029805100aa0a4c6708ce71a3e335c693826d08ca22f2673c0511b36346c6734d9b99c2366c68dc5131a35366e02a861d0c5201441498db121c2370a68dc71b12da26e42c389a499c30154028805319c2346c6cd851308ca25b26e5d0df0aa2372c04350dfa176126c86f8dcb8c3a014431480550526014c6e58dbd1a6633c46d290e1860a09b445950df810e152486cc71b21b2437686e856d0ade15c461750dda1ba31042c08c76a1bb160c2c38c26a1b31c6c86c8c8b21b730c42c68c6ca1b31c6c86c8c730aea30da86cc5770af6309286bc15d027143562aa90d38962021a868c8510f65433e367884990a221243524807909e201a3b2c8530ec9433682787c6a19721543ae50c982ce431e0778086a18b1874861c2bb0d0d4306358861d0d5217d434290bf88261c1285ec0f1010d42ee2b18e12938327044df808693af1fec26c49d393a6275c04350b98f221d4285bcff10f6142d629c875580ce1d5440450b1a1621d4a24ac3ff02a6167429c84952167201c858c84f0fe942be1c886868f27213c3c949eb93d227ac04350ad81ce021a0bec169010d05ee0be802902f542ae16082bf010d14061568663052913e627c86ad0a01419e38d866d20cd42a63e587d5102d429e38d86f10cca1cf2826c7192099403638b8173201942963ea87caa1470aa414850a18f6a413e421883090cb1c5c1b5904e8e7321943e0869d8e261ce434e832ea13f12e442b509d87a237ea84dc0e5018542661e885cea12f02640bc472f8c7a1cba84ac49b08f1424e210844ca1231044043508f8eaa019a3ddc84f0f751efe40c87bea10b14ec842508d8e3a0e043a0508b8c7e1a1241cc6630d15183e41c860ea113197c39d48598de61cea3a3c74710b1421e38e824306f60d0a842c4c70a4d420e35786c109f5420619f86b70e852036433880ca0ff01fc04181d29037197c3a0474b8e96206a83ec10302f141ee081813e899313242658034a0f31c74379837d0e7d41de38e837d0e8514ae1ba90708a4b14ac35a8524a0eb196438986e306ea1ce27c3c1f31f0d41ce330862ca0e31c4c390874920df1c4c36f86530e7141b62db85d2a0d716e433383e30dea1792834c63b0e571b24395506787021cf241bc5b90b7a07fa3a6c74d106e183a394c7290c1e215c4338836902b1d2c40a480f90b6203a211c425084600d2832c03102f121ae417886aa0c716ec2de8034a0c3217c3f7c8430fdd417e2af86430e6541763638722a0b719e482cc85910b620fa818c6472061415e32690558e261ce23e1cf651db2063c7264749a0922192231c5b70f861f1c3a387490f3620b441c82790ba6118c30750538ba21e74417c851105d41461198272a09f0b1c197504d8aba1b64396504b901a41264338856a08f210c3cf504580aa07f4334800ea0870c6c03387bd0eab20ec3aa45d7874e0f9a140c0550bae0a040ff42ff808a08740ed81ec85eb0bd435782fea083015410f827d03f9040608080ff0d8540fe164833ea07b010c36a86d7025940ee35b86c10a453dae20183ff1ed540e60218161010d40de2ec840b204540d610f821d04bd40ce2028407089940c638e823d0c5940be33384210c59408e02a9022a05b086410a8f4aa05701541108086a05303f4092502781fa0584092502590aa1e82811c20100660fa2810c0570816021a7b9cf730cea3db280fc0fd05e6049280dc0b50c8e097a3c8c8550f21003e10e901a8003003c00081e6a03b0e347c4501b80aa076c100501984fa405e02a821f0405001e00880070002019c1e9874f0fc3214c3f050158e361bac8075013894e021a808c74d10ae1ca2807c66d06fe1cf2806c3350d461562805c3270652021a804c415010d401e802872910ae1d343e08845065e182c35250058bfa180c352832f2007212442887c4a00303ec0954fff80f6155a25cc8670f8112ce259807f09713ff638e823d06ae0d0a7fdc2c905f93fe619082f89fef103c3824ff582ea0cda398c7190e613fce4348ff190b61f0a7f7c2c5065d3fb638c872e9fd70b1c19a4fe9874e101436a83c89fcf1c540ba83329fcb219c43247358db21cd27f1c3ab07d9) (q (ReplayFast.packedGroup 6 0x20aa3edc83b0fb51e5641d87948ec320ec3b047a590761e923f2c83b0fcd1f6642787d88edf213c3b747d5909e1f923dbc7d50f6d1ebe3ea87ae8f0f1f543c34801903a20023f8c81d0fe11e1640e87848c1f210c30747fd908621023d6c8510f591f7e42887fc8fa71f4c3ef480b8fa6202a3fcc7d30ff11fae3e987ea9033206441a47d190321f423d3c8190f4d1e6640c87988faf21543eb401790a6005a3cbc8530f2d1a9642686a4908b212c3524759908a1a92033c75900cd1d5e3ab80668ea31d44033474f8e9e019a889c3b90c721b3421980a504ca078c2e5432f8e2e0cba19bc717066d0cc638b8330866b1c5c19a47218e221c82393c7110e4d156638a85588b8f16d42e345c98b6a17222e5c5b50b950eae02b83aaa1f7014487d50f18c8243c286bc05321ad1cf638d873ca137014484d505d89364172473c63f11cd22f638c88bc8a0308e4280481b8e36206a397c7190e5d422638d9088a11b19b484648598e362162140c21f0501411610e90448e6b1c6439a45d780ae175a83dc05320f5417e38c905ea07f1c7481f50278086409a81bc223206d40a60219028a01f1c6c80741fd80aa07f20ffc05503fd080602a8200840b015410243e980ae0fa21f6c05707d90f9e02b83e687cb015c1f243eb80ae0faa7f1c0571fc51cfe38d873e8e831c6c3a0473b8e361cea3a1c71b0e85080e02a8202868f1c741a340b5808202d21d7c5bb075d04ae021812a824f010c093412580860492062c0510189032602880c88bcb16e42f250018086400209dc053027504fe029813e827b014c09e40c780a2031a060c0510181030e02880c28253010c094413980a604e2888c0430259178e2dc85e28bc316e42f045df8b72177a0f6c04503d90f1e02383c6878b011c1e243cb808e0f2a1e4c04707910f3602383cc867f1c7419f43418e3a0d021a1c71d06850d1638e83448e671c64399472d8e321cb287fc05121fd3a060228e80a18b1904862483780aa20da7f4c0471fd11d161be817a802f1d1400b510d81be4432887d05304f144361f98da4a217030404d809d0c593e467c886751f1944263128249048e1b0c883c4cd099e00d2882cf631f7216747dd51038c4a440a68fc14f007e347a881c6230146418a215c031005210aa880c6530ba143fe073846921f5119e11c80e701da0a4c00782608757119c1d583e6a1fb1aac3598704a1f7027406150f980a2015414950e7a1ce43de02b8524a1eb16f431281ed04c143ce36a85510e1143c615e87caa18f3a541368f88a177431c85d50ef8dde149c3568708a1db1bbc36a853f0e11439e37785250a4e0eb41f350df898e13f2863c57b0ae230d285dcc3f0b0e32226e1c5690e1f1b546e1470d8e1a1a9c3874ce18aa63382718c183031e38c285cc15d02b61c2282ec6612023108423d4f758a921492740c06f004a07b24a3cf251df206cc73e49458042008c0bc48e78cc2126c34548318daa153c38247cb8cc2129434547c186420bd2034d0c500d11ece3e587d5218d1e7e38887c08e4705cc4e7406980860114861806888c716dc23145d38e224172231c6570dce437a034c8bd21721c8c8758463103601a445788f711ce241c31b86c70466174a034c8bd08c642e487580688ba70dbc7ba406990361c8c3888069119625144f482bb21760dbc32c8f1f0bce3d444f087c70b6e1b7c42188310ba207cc48c40698d96206c391804100d2007402280770c6e174c0fe8efd0f3e22d446e88cf057609841b5865304621ce23cfc7230f3e0d9c1ba89508f3f01a403b801d03fa3bf43918041008a251a2e9c8b110361c8c2e9890d06de24a22e9c6370d96206c3918041008a1ecc32c82bb04c208c439c87231219118e85c872321d61c44034801d00ee0d9474081fd1dfa174c45788f711ce23f42da863704660b1c19781f30dce195c3e3846310861e7c47445d3a17243ac2e98e808f3f1e7c418866104e6439c2e845d380d201dc00e81fd1dfa0d9439187110ba6232c4a289e11ea20aec2db81f30dce195c3e390bb1086179c41885d08ba70b0c36583650e461c4402080450c6e174c45a82bb04c208c480849478f660aec13082310cb218dc3658739128d437e0f985d0928f41c44a345d380d201dc00e81fd1dfa1c8c0398019018218dc36583650e22437c00d807500d204e431b86cb06ca1c44022894703e61b9c32b85d2a1d70104022834921c30aec1334f758cb21ce6388873889f3010c02384f89d031c8c7404ecb8d5a145c3844e8191c60d9438886cb121a24644588f510c6e1f023d9d0e113d11c8e022804121d1174e7408723058616d442f885d1086214441887b30ba6174418683cf0bce170c16d8eca9e931b1c31b8f2d8e221c8a77ec5b91e593a067ba8efd1d020e240d38f48a1d30aec11e8260a1cf179c14c868689f3153427c50b1831234d27f7c661094211f2392c7110e493d461198fee9e5b17bc37690b09d8f3cb476381831ea1439614c8272a1c73b0471d81891e4d412633084a10d153c7e2f7865d0d0d1ce639190490e7138d67178e3503123c7a717c183031e38ba870c6370d961c444a888dd21bf08cc1629011865e1f0680887c09a3f134c68f50d98a2a1b0a866c71704660d9c19750c790de41ba85cd0b9218b010402282ad0472098285cc8d90086011485c89032187) (ReplayFast.packedGroup 6 0x1bee0ad87010df649a609d9267820e041436152658122038405a92290182498e210866f23b54986017918ca4bf13ac3cb525d89a6496e07b811aa4b3184430f845088af115c30b844ea4af0b3c1238344a4ab045c18b92538f7e1dca3cbc15f024d07de2e681f683eb1e5c0fa8269018110fe21f83c6a4a3035401c804b01ee1d443b687d2a49f00bc015817ea49b1a0433f862c8fa7063c08c40ada19602b23bec5a10d1511f63f5877c88ef11dc23e476387761f4c3b1524b888a12f2924c0ed0975491e20583eaa02319ac80852458c22187c22951db8c8e476a921c08500fa12ea920c10321ad416e319905a89db0fdc3a944478c2e18ac12f4437886e111c31644e389c613b4361523fa09e211291ec1090d8548ee07b8118a47307740f642ed85da049291bc21d03f948d608b800d015148ce07e8126a463024c05a522f813e05e2916c08b017548ae2758126a453024407080c28d3b3f9425c869ca44f41547f9cff3065d489611281eca0b7416c3905091808e4242911c5fb20a9400e80188429eaf208c2e24e7781a2033c7ab449181ba034c73b448d891a018c248522187fe380a90fd1070a4d45b6365916c9fd710147f5521d83ae079a90dc377170148660b19110a42f08f41a1521582ce155c03f81d2a4270d648fa823d0d5e0d12908c2d10689483e0ac813ca41b038c063520b812605e2904c1b31cf1481e3d682e0a40b0d1c168813ea4070d041a186b70c421d0a8eac63923a9480620e8432a3ff045426e51fd8da61c128fdc64506ba3fb28fcc103027547de36e86c2a3eb19148f9c3631fd947c633386f507c6177a8f7c115156947b61a68842a3d70d5c8c3519b8d921c92429c37d06b2466c4298feca3d31b4c38451e781de074a8f2c6db06c23fb28f1c36d046621428f0c6030669477e3018726a3bb08e414a51db847218b28ecc1750669475e375854d0e0947561dc85caa2130b24884903ea1d314fc36a84c70dde43b429386c3065243a28e9d109068947462a291c6a3331cfc3a086b72331454e876853f1062454a8e7c6eb0e7d47360488034a3971bb48e151b586f646d28e4c37b05520e728e3c6ef2385458e3659162a38b1bac8e151ad858e46b28e1c6d706421c228e0c157027121ae4358462a1431b9c0f9846321420c328dfc5b70dce21228dec2c9068146ee1a88b66a3730da45f6483180f220c28dbc249068546d61219174a3670d44365872484eb02e432d8274a3631d6442b51af83e63e228d6c2c316653fe636b8ff8a35718ac13151a9858e0cc28d3c1cb1e4d46960ae813ca34703a422851a1a3422d941a58beaa3430d441a78b32a33f0884101519d80fa02040e948538c221864429519b8d4e1abc3a191998c420cfa8cbc07f078d465626384faa32705bc198519185920be28c7c33b02f546360ac8138a3170df48bd5189858a0cd28c3c23d067d461616486c2a30721a43a38720a30318dc8bfc6c70e4145f604d80c8a2f708f48ba517983d2097a8bbc165010d45d61aa903ea2e71bc4332873aa2870dec8a1517186421c1a8b7c02b05a51d263a48f2ca2db04541a884dd1e5a2004430511f9e5a427c19847ff8772135421887ef0ffd1cb60b7911e8abf157c396516b8aa617c43825169898e13da8b3c19f1e1d459611181fc97230404174812497032e6c8b28b91170145962c48b9a972316142c58b9122362ea28b1c3511e5945863649122a2b71024205870490631bbc2a38085010601fc36a84c710624084208915aa2bf0264060515d8daa153c384515b89fa14a48acc0fb02711ca620d8728a2af040c8aac15b0271454e37790e702b604e48a8d01f229f00c41f3514d83a2402a8a5c22f0bf1452614a8297048208028a3c7a70ead45160b08124a287090c19f51418132032289fc7570f4e0a8a80dc639203544f68258f2ca2770ee47e751398102152489bc5f90e191cb6321872ca26b026484d51338132030a898c499084211d2897c6eb0e7544b62a6870c85630ac41578086a25719b43a051298b8a449e26a91259002209a891c63b0e414486379900ea23f08cc1a78f2d213e0cca88ec0e7018d446e3358858a23303c40e947298e2208cc1a78728a22f15841e4511581723a8a886ce7f035239a2885c22d0bf1440615c82b7010d43a60828138a1c31f7c40850d587ce00c409c5099820604e2840c7570f4e0a92838c63b20e1407e2928523099e04e280dc3b90b8940361198336a00f1bac802c66b0e753fd607280c688ef187c23b4feb874e0fa27a8c15120853b2e027910c9c5f1c44803446780a2442a155c2ab08cd36c625790d490cf1074806485b8082406a2ffc5ff200909de2db8276892b037424a48558dca4262429c71b2101214638b8ff4909f16dc880484d8d6a3b2a425c1911c5d210e38b8f50908316dc6d8483b8c82438241ac64121d104b6020812c9057058480f43338e2e0cca2e2c5b50b89045e01d81168b9f16dc2e741e7807a079a1ddc03f07750ef601f83bc815b00e405640a9807202a2055c039015502be01c80ae826b012c09a411b8076046a05dc049017507de02681f683f301340fc41f5809a07d208ec03b02390efe01f83be823300ec08c48218e2e3faa1eac04f07a90f5e02783d687a7013c1e943d9809e0f622e8c5b70ba1207642d88208eb3219c3ac47e790ce))) (q (q (ReplayFast.packedGroup 6 0x4c8e0f6825e903b171c40e882ca64302648314d7d99f635f46df82dd1a014c7e0678ce8a5ff19d46b440af885e03640574ded85b2053408b4deb9bd637b41fc8e029dbf4bfc76f8d8aa63b0b7490e531b82a6052c6855319a11e1dc408c531781c24c5604880c0998b35040c28cc4a62736fc0c98cc2a62301140208264a613189435f85bd0d56098c12f87db26114c3e04680a8a61b16f4912530b81be03446745117a22e0f1a984c2f903d94c1e0ab80fb024d33ee9838d0305ae33ea983c2d905b635fa982c08103d64442981c0e701224c0622280b4a5ff08541078d78a5fb00fc01e8d829bd710041fe8dea9a67075c69952fba5f606440c38cf6a5f7340c0c18d40a5f3035406e8cc8a46b1db491a52f789e6112c1e552efa5de33140c78d02a5df064497752c9804201ac05a4c198d661af4291861b0c4611d467c8d691ace35b49648c18a5eb0bcc96d52f38d563fb2978ce030b3a382a66fc04d0092337a977c193196936e69778db904163682977c219041e363a976c59b0b3237fa975cd690306351a974c68322954b9e0c180f91a3d33b61368cec9833116c2848c18a5cb057c88852e386624b860cb87850f914b7e07e812aa5bb40a403687da8017055c00552db8b7a23b296cc02901694b5e69f8d3905b633da6b2c5c31ac94b5635986bd0a4d4b4e19a92d18c1a1562967c5bd259b08a40f651298c720ee489452cb9bde134c70652c99aca134c6b642bd857a1a2a963c5bb09d20f2287ac07300fa03b407990f4903320643ab52c584da44fa961d0cb015121f643e887f010d4b0643b8879010d4afe7068e050b3a35d295ec43d257710341e347db80861f6a95acd8b1a1e0b6c6e352b382c24442925c40d01da110425e515b8b7201c403785f88f670dbc3d98842a28f33340c78d0ca1bb03b492550dba28e0a7a85fc2ff0521408e07684b4a0031acc3558415217d33c635986ab22b52636204870491f3164c61348ed844e07b2438c73721ba436a3edc0fd0126418a3aac5b90df7020c04085f88bbb13ac90c43dd882a1a0c07984ba8013012c0048e68877b1d5429941e18c22186414a405b8fca2022004ccf119de013c0268e9b1d16016c2ec85dd00121c14383851b0df5056e16d811b824a396a02ec1e105a5016e0268e8b009e3a6c6788cef00b6080401781e10012147c811813a80131b54004405b809e3a6c042808100b63a8428d83e9006204ea02dc04d1d160884111852f0e19002e07d81248013013c74d83dd0012176c74b400991f2396c1ee804f1d36056c28d8ea10a064ad40268e8b09a621c400488ed00160ef417f8e830b860b6c75286ff1d21002e02985990b2e39fc74f815901e2021c815821d1d220b6c741400989a6140c005800900b6017416a86db02361dc43ba87db10160eec299842d0b2a15ac75148f9a56a1b5c80045db874e0f221eec04f1d36056c28d8ea10a060134745808507ba102c2038405001e08047528e9f1d2e3a0c01785970b860ef42698e5b0f2e16c44ea43bd8016016c02e8533077a1f6c404415b82b6020c09e415b91f23a840278e9b009a3a2c81b8ea50bb6056c09d45dba56a013c74d8031005e03ec1f48e5b009e3a6c0268e8b0bb61a9c36b8fe925663a5c74184d30b86263247cc04f1d36013474590371d4a4ad40ae813b01f61b5c7f487011cb63a5c74882ff1d060b6c2e188f8a56b0134745804f1d3633c467792b502ba146c204813b0062499c2ee83e88a43499c09c451f8a3e148436152b5809a3a2c0278e9b19e233bc95d851f0a421b0c93381e1256a08040408138a56b013c74d804d256a3a2a95dc04d1d16013c74d92bb0bba33bc6789267027d4aee0268e8b009e4aec74d50238106020481152bba06e4aec0adc15b0e194aee09d9037005e1c3495cc22104014ade07d815702754ad62ec85dd0e094ace0f682ff04521782958c2cf048e0cfa8b2c5e522ca177a957c64704c941de3759076a55b03ac0798450a34703c48d152ab81c6457a954c37d10354a369468f2ca54f16c40e781d1254617d4952c68d072e1c32951d00b010e17dc38652a1877249fa94fc1390a494a76371905490671bd4419529b805e07b28fdc6d323f5197632e85ef0d094a6627e844b09f547de26391f68d1f42ac346c68f0c221a3242ac5b710a94a560ac813aa507285c94a8a15a506285294bc6f30e7d4a569438a1b0de61cfc943837d14354a4e01781fca5230df4853528f82b604f2946c7e710ad4a2e42f87fd0ced4a261be91cea50f162c50b4cd787c61bd429147358ea6335a2b0c5610e6940be2dc902e90df429443790548f43035c14f80a921961e82399c3630c8a1cca942d0550c0e0cba42cc65f10b14a0e2c185811436401c5085281904a204a93fc5c5086245fe3f888269fef0f342088ff68e631b6439850938932424a561c63322fe2b0a584c6b705ed2c06319872695872c24319872123661b245618b1115f215348e38591160149f640e883e847f3f9482a41e984ce098c0f4823f00692c2631987210d8e15c4584527b8c661c8293cc6cb069a3cb293bc63324eb1b2c39051098b9a3f82566c36b159920ce38e91088f6f118c0f988330f6e0c42939c5f700d2021a938c4b3097a039c23f4107820a041c937c6fd0dee1b0a09bc02f005204dc90f526d82021e5a935c2db03cd) (ReplayFast.packedGroup 6 0x4040954241848a090401a4673a24a172a31ac3b90d9a16d420e8635104a1fbc307901b0ce610c2a07d04f0ca945fe8bf92008d4b135440086a4866742a4199540d901a4f92407c80f1fe2502e2ac860d066550263068334a80f024c0bf540582e64f92969c80d09724b4aa01d3a727c950064068558a7ff1f142ac860910914ff60c484dca7f71b9442453f9a0a609d240bc7171022205c42490a50c160cda9fbc40f07894fa6261841f0ab14e4e210939327d14fd6022804104b94fce0b78175153106060168180a7e312642108452830300c40c04f6182160602724ced51c92063c7b04ef9832a3d82765c45b1d9539f673e81c11df139860d581af1cc14fbe0b09232a7db08f416493eb86b60d129f4c49908f54f9e1218342a5031b341dc928127cb130c9f053e3822a3b52889c8250fde444a9f0c41d0ab149f693e8678a7bf1d6440f5281a502172a9eec6110c3e11321d4c3a907954f6e20783c88bc31bb42f05065805a41929ecc0670ff2123a9ebc16302510f8602b83e100694f562f48caea7a70a44147866f22654f460ae813aa79f042c0bc53cd898615628f7d1ef16cd40ee81d90d70a5945e616793b7068d1b6e36d91f48f6b0aec320868a84e708cc16381f3061a09cc82387b496131a9c584423b847645e29e5c36917194f26748928f1cd14f1e04d8344a78b4a3c09e815705f14f0e2f381e3278318dc36385c6a02712ac80953bf8c824ef611e825ea7774edc92b53b98472190431652258c8e4abc9128262a76f00ac0178178a76b1a9c844481d8c6217a440e93b08e931d2482a50d3895e434a9d9c2d71e59427e93c909f23d94ec62f48462a75f0b141a59192a66f16dc99b52738bea49ca8e9c71d23a5460e3199182a75b18cc9d64d1b829e346a984c613261100160278004a4ab053492a486f8dc621ba9cfc403273d04de03a8136a4a3051492851c181f647023dbc6e70f6d44e60419138a53b193494e411d829a047285ec05321790f561fe83d4a63b082498e47d382961f4a92ec14924b907de10781f6a4d7084c935516b8dda45aa8e4c357239110fe20a843e88d7102c23542e7844e0b9a9b1c411078d4cee1119362a43b169c99d50f58412487242ac61321e9195632a8854a45b03349164e7781a639da248c0df0921213e36f884e90831b7c420412d82be04b2415c0431055283e9418a0ea58f057c9194009809200222edc4050bb5190e20792c68ac3190c2b043ab880e0eaa45ec615117941160ed90448baf10142eb486f86d621bc4325183a3064a729c6c2cd27194eb63a4929c9cdb39b46305325829e4c929d5d0a510c61c929d4c6eb211139b63718b8897f70d3c53c485398b218bc31886390c6e31745fd8c5f05760d8c8f9871923ca47d44738b490d4e30746268a7927523184429865f201e2f043458af702e60d2c256846702f602e473653a98c722fec3188c5d189a0aec473858718394e9e85483348bf717ec301922682fb08ac0be53a58cde030202dc5090b2e4e9402d8532a74b142422d83d2a747012c0a48752a7431514292539f84364e760aa8752a737049c88881eb26814e66072915ea72f1884315847e823b0b6c08e539581da11149185393851218b29c8c6110c42097a3c6c7a50f1938661168e188143028404f862ca71f03c425e446b8baa11ac1f3536d81da4db29c6c2cb006948de0ed9236a717198421093898c7e18b29c3c63b083a10c285ec159217942de1638311216e0cba8c2c71d230909ee31f842120ba09ec0728466a0b3416433e51b1a2c60b0c8d853858d5a1ad4384484d8a4a1bbc4268522a70716ec2dc86bd0d66148c617c40707cd0a5e14b8c2f0b1231ca14bc58f0b0a30da147c2970c420a3a0f0c23905520784131538185920d547fc537f8c8e1132227c5db089d4df642f88250b954dee2dd83c8a6f3038c899537786960cc291dc143247548f684788090a6d042e085923ca6eb022c06680aa849b09343165373886e02d29b8c409010d4dbe071934087cb101c23683e49a37046468d8534a6db110405a530181da4c029b5c08d26ad4da621e83c484cf105c9b3425d84ba1864133447d826a11f41eb536782ce4cb29b2c18f0f13073491a8788a6c71764100536188160fa29afc44b01694d7607480b4a6b70e9c20283c4a6b3103c2ab535781b210bc0555355811a02aa239c6f308e54d4e1178086a6a31efc3bd534f8c2e11fa9a6c40907c94d2e04880e101694d261149020a68f19ac3a053458126216a9a1c0fd245513b602784eca683006c0118086a67f00640108086a6674ccc093533d8202049a91ad0cb2469494e929811ca677104c07884b4a6730ea41e35337908e20b48365335824a4cce81e810085cf0b9c0f6533185e2451204bc2f1204d025604a80970c594c6620883c8949b00ec98c4a29949a28a41a68aaa87ab0e942e683d4857b190415e47318aba1cc2997c4c70a594cb602080e9010d11a6234846f0c591f5e1f883a507a60eec3eb87e288e719ac3a1428588e211cc316427b84f60a14316532b8eae4ca63df831683f31e640fc532780fe01f41e4803303d94c9608c8d1b0a6548ae0b1922a9fff01fc7ff5009805603023f2c4c70a7e1b5427e40058fca423c00283d29c3303cc804484b909638640c38e1ca3e7191435591f2998b33140c981871971)) (q (ReplayFast.packedGroup 6 0x1b9c186405d8b721bd41f1866729161b0c2f2926700b91a7e1a5817323111a66119827520a63f9a349c69f0d261a643508e2eaa4f429443187269fe753f442b47398e72549c34b8ff2aa4f41543488738aa4b0dac94e55238c663cb22e9c6390ba55486319909eaa3f1b4408a82e4a5bf04ac96f9210aa3b18ec8b1551b812600d2a8cc6d7008a010c17d48338dae0b24a268832aa2f0d3ca0c54c188425302a8ac37d08e5544e5dd856f17b154460268d32aa1f0d3c2fe53c9817204cc9e4550d894216a2a5ac2c72969542e15d868caa13102c1f355078e2e106a0ecc1d903cd54160b78334988b16246224f578c6e3d5c8c0550386aa05eaa7fd4ff20351cb61b6872caa03411c8284c379f32170c7bb41c98afa30da0ccc1c9014e0662a7fc82322c153f67f29074a9f7164c60d54f98b16164462354f7888e4dfa9fed1b5250543861dc863724024ff4796818d032a4f9487094f4a70f460442e87df10be1fbc26183b9270e165c26a54f589860ee426e517f877245fc8ea54f38f2a1ef2a78c37528c153be07984b6a9db406c4118f2ca96317a4a5845fb8dc617ea825c16d27ca412c8b0506d809e013483654eb82da4fb2a74c3550681539e0a3932aa9cb15348a7c6d50e1144de0418081226d2066205914e8bdb20642f654e38cd611d2a70c47526a710241f44be9857651525eac54d23892ee6a708bb917d12f2e20a935297732f2c5dc858917a92f2e88d8bcb0b0a2f52a70c58b17a9537e2749258a9bb131c29f8526a9b711ec21393609a67082469954d9827a04e43779266a9af3e7c76684d31f3153560af9028a9a70b441a354d1a0360ee48bf54cf8842126c226405b87ea016aa66c64f20b5532e2f394c5a782208c8c05483a906098aa5fc63f298950de07b8a4c8c1f10743074ef9831e3be28bcc24722f104de0368136a3ab1b348ea506d8dbe41b28f2c63f286d406e366901aa3af1b548eb42e78c7a47920eec1dd05cd46c636591b0863f0c7ca5f54938552524aa64c63f0d0d0c36163830d2199531e20984b4a7f308cc9fc91eca98b12a434554c384664fe486654c1893611d2a5fc22905e952ce04194b2a97b12a4a5dc65f0f690cde1b48336a9730b1c1b4819f066d52de26184c118e552d61a7836928d952ce03d84b6a3270b1c1b49192a963192c33b54af86c6417aa56c56f14e552ae1b38ac6902f130c1b48816a19b0b1c86654a984660cbaa45c6f52915528ea518ca0a94f0e9c1e354a58c9a19daa51c5711929296631d863714b152561b594608dbb1b7427b84fb078652529bbc17326ed52860ed92cca93f0d3c53b549d8576526e3209048a933187c22a5497894216baa4ac123010d524e11c825ea92308e433182ad052152062549480a91f175c27e548d82e64f82a45c3e30a59422e330908aa91319046cd46078c0e160c432c58d14cd181e542858714c917ee163836b0bf63cb43038864a90f08e414954858c2e187c3434ac586962b12a41d34b0525520631f874c8497092c12a862ca8ff063471d547d87060e62a3dc3a120820e6a91fc5b7247e118aa3cc6630f6951de2c88c708d4b16d41dc86a48f471e8c14f54758b2630d2a39c17127c921962fd8748847f130c11f460790ae181c25c8864a7bf406c26093dea8e308cc2fe546f8c6e17f2a36c16f223d4ebe25c93aea8d7162c54953ff8bf64ffa170c11506960b829ffc7490c0e17f2968c66104f504a60118128902f0b1c38a8175102e4ffc9685223820a04fa560c34d1581181632086868bfb1e7c197423fa44617f4302823f0e414eb632693aca8d318449228455081a12ea094c06d0251519e1ef83aea8cb05940e95207a40e2172186c1f30f8a4344186508b8936422aa31c34f2835518632691829d0f07cc05c8e86883708cc20d545f801e0a42968d2d1066d488e3888847109221a442e9222902f0da41638175102d4d7615d88e6a44f024c9ae4839858a0b923a6c2b31071196e1b786590466489a20dc65b08361d32a2ec1751fce1f24852881510c63cb430093cca8b7188413154598c820982a2bc85d0fbe1362911d2230e4151563208262a0db194c83653e386a24f8a421c34d1085476625c91d8a8a70db484f54518de61b0aa27c40d08e95136022804305f945961f186f50cce4592a25c6b70e8531b62c88c6ca8933b9c7ef84d31f9d182e38b8ff10c15511e32686330e9108fe11f8856a757460454e4c419882164c2c58c309883322c2c48c4090874eac42154459d2606bc7b154439f763ed42698ed6a773198c9dc544188161492a1fc5270a4a13341f3427b84f6239a120c5270a4a1aec35e84cf099a015c120543d9ee23b9c0c78e52a8773a4c0e08f0aa87316245db460b8c16211a120c2410c5950de24d9435884211427b0c17527c902860508f609c5b065471643e187c24592a19c40f079950c63798522a66f0f4499b542f8e4a50b63d78862a857094c17a53fd90ae20349f284c310ba1f7c42f87ef27fa4802a0dc2c70d92506aa14c4032479509e0b985588c17182c350832ea8371304a0d542582ea05bc54d54238a162122789c5e91e25508608a8906a83f16145e8541d8dda177a394c63b0cb61ca2a0dc6e91c5d506625c880d098605cca05541780aa015c2f2541581f2045aa09c03b007e13729fdc5b727f5504603d92d8a24b) (ReplayFast.packedGroup 6 0xe2c19f82bb195a2ea45f682738dce195c1b38272a5fb34cca4192fd05522c8297ec6ab0c2642bc7f692fd03e2186c3428d9b058201a420988df2015520e30990af0c4a4c8e2de832706424c8a699c32127f616f419381ed0d56184c8578fed1a66189435f85b906120e2c19f9483069a54c45f354839bb642be0f88e151bd24b9c1c2839103e242bc9be93d59b4656146f2537d8b722c7459085e916314bf60f890fca5d3186c31286130552520a973c61b0c4a0e441c28290a443153487e504d8bd237622afc6130b761aac826855f0795428e8518d66a35b46b420184011bfd46b69108e0aa2b716ec95e4e039c0617346ce50a39ab617346b94d7f9afe385284ec6370d8e4df48c04de98b7216f495c4dad8a1e48f26c2cde90b8636126bfcda30b9a37ea6bcc92d13f607cc46f4d338b724f52655c2f12565327e70a8def0b863632502c6cd2ad521566d68db483e316e40f88703193e452c20a8855072616c2416d111228a156c96c45079a224b9c6aa41f183e20c8496783098c4a184c12f41f1993e456caa6822f0eaa424419092cf25fa16e48a58cf1082a0fbc42a85950e0616f410085e70c4a1afc30986ab07160e5c1c8833f1fda28140f88d9f1b3a36646bc8d951ab6364c027815301ba0aa418485cf0a0e2c8c1b38bee8b9f52ac59a4507869a0d445f381e50e690c265d58b29069a2dda0f8c6ab0c263fb435f8625067e16e402681f1174a2e9c5d58b2916ee18c436382c5069a35fc6e782090a0d07c635586131fda16e42e78ca719562d840f886330d960c222e7c6ab0c263fb42e786cf0d8e2da22e7c6310d56184c7f685cf03e20c222e7c6bf0c4a0cfc2dc8caf16c62ee41a68dcd05520d9c58e4309809a1aac3098fed0b2a192c0f986e7213a0c242e78df31bea36146b3882d02a603743a3873522c634ca84ec2a916450c260f986bf0c4a0cfc18482a915c60d345634309809a37341848506940b1aac3098fed0b7232b45028ca917522d9c8d68cb117da1b3c1a686371b26373c0f88506993f1c0c30986ab2146327c84e8329058255ccac1509d8d66186c31186bd0b72014c028805713f611e42948981213a26e2851c8550e0616e42de822f0402184c824950921464ba42dc8053125a27ec46f92d503e626e46cf8d190a1e3662974c321214616ec2fa88550c3652fc1e386130d1612c42dc85bd045e080435e903920161c3c49489f911ba26740f9942119f9428e42a861b0c261a2c25885b90b7a08bc10086250d5643e41488329070a560a42ad57f0c36215431285b90b7a08bc10090a2993f16e420a92e890ab1c0c2dc85bd045e0804abf83210652327cabc84152296560442a95871bc9215646e8854ab0f16e420a914b0d0656161358dbaab073fb493955818b7216f411782011b45327e35f85b9193e2c5c5d181f31b2a0d9c8f58be2aaff1894309832107160e14abed2cf04bd55ee11786b30b721aac8a588c52ad955e619092cf0e06189430992bf07260e5c12f485591be2154951557782f64b5a858d0b1031e061467b4d839b0e32f42178d82aaeb188c30985bb222e114c1e355738c36184c1c8868aa15f186c30990aeaae3189430982bb04bd55be94c83c6aadb186c309868aaad718dca7652cba5963442ab4c26d1ab542c68588cf8aacf1f841e95565876213f2ab1cd811b820b6c68255618d661aac384555f86be0e82aaec21701b60a92aadc441078d55662dc85bb0a360fa26cbcd790b86365aaabc4ef2a9155562ad83c69acb35946ac53d5a7aa32aa9fdc5b927f5554e328864b16394fee5b085e916c5141e6e88dd30e2216546b080dd02a63cb491e885d0a0e4fea6d6ccff09a636b2aa8cd8d1b920b6c688554f844620daaa6c5b92a9701fc03e85f8aa1316e42dd9508aa93103c9bd55478cea36ea97fcd7325fe3572aa2c6230d7a184c2dd86ab081a103c22984fb0795550e2dc86b30d560e84aa0c709082e442a990c103264154fe20b85f899db33b46d0553d882612eaa10d421115147be8f78c68aa7715148fe553996d22adc08a8c6aaa6f18643108686a15b104c85655359e92313a9a7c0a50335481e9038f2c928314fc38249398bea17dc04349339ee2063c0c28ee724663d12497c611269d12f625e89410a8a014402b84bd128224bc4a589391265252e24c8476925f24bc25e894100a2015c49984770b4e1684029893d9d463c6c0d38f70925f24f44a5892f00d601c422c84b7090a015c02889539d3e11947e9493d897a250449e953512a524f60288057097a25047f789330b0e24f2a9ac05100ae3fbc49988591273163c49c44bd927a015c02884bd125e15c42b78953126619ac210847e897b015c02884bd08ee15bc49944bd885a16540358071097a15c49d48952a12b198402b805108424252a99ce4f1e82062477155318bd22ee2378c6650de2505aa97c409082611d2a16c3512a4546ce1a891b3285a0b929a4c045269154b602980570a5925e64bc8977006954ae2c88593185554a631b8ca8a0771adc81d54e98932115a9f0c2a904c1424e32390929dbb0ee476e5371816a190404a51e180ae4dc28dbc2c929d11a9636686a4a31304240bc47398cb21ce285bd1e122c5414e1b5941a9dbb045476e4e47831e391a7f3c0c122be46da717c857101a4f82350c40707d1179609990b6861b)))) (q (q (q (ReplayFast.packedGroup 6 0x34948ad8bb50abd36a63638f56976b38142cb8e0c8abf37bc3218c270abe189435f8613185a17141a78349176a0cfc1c782629a4b36a4284850d1a4936a66fa85131a5530a60ac91f88b8b30a461686370d8e3cb442f88250b8a179c87e4d93816e37bc359861b0c461af42dc8d9308f635a42eb84611ace35bc3218d6d257e148c28485b1184d368e2dd80930896465c9af492980a6040c4944d93a2b635ba6bcc0f11a83059c0e94d3f81d2074a462c0ef0d661aac11688c500da074c1cb94e49a671af42dd86ab082255bc98c4d239bde03f469184f31c21348e9bd8083024d340e23084651be533ee35986bd19cb014c02b852891670c2c4594cad80a24732649c4450ad52ea607d9062974f13ac2b24ba589d632aa58ec44523e6159a4fdc05113f51a862dc85bb0d4124b607181d29257432c98749298b7a16ec020951a906f087c13f8836924f023406b80a88f970d7c96745758c7249fa245c28322bd0c6618c94f303cd0a4635f86ab04a20be498641f18d661aac6f4848a801f07c46e48575001e0c042dc85bd215e003c1b281f11a66385430d8625023e0a4415989f88aeb52ac00783650b7216f42ba820527aa2b522bac1f1001e0d94359861b0c4a1aac148848b823e1c1a007d1f3001e52ac58e834903e21acc35587090e0e16e45d38ba50c36184c5d586370d8e122c345857516f64a3449345758d661aac0f887070bee1c24494892d0c36184c3458db117462e945d586c70c6e179ca768b8d21da43cc5ca92730aea1f2c5c249278bce24b424d84ad170a49cc32a85491729122e0078ba50d8e18dca558b1d06921acc35581f10e0e1c2420b85e70b722e9c493892b0c36188c2dd8ba90bf2081c6498cad09162e8c2a28b9526c23cb423a885f281e2e12245cdbb1b9235d470280db02a2122c8214cad8b722e9c3258ba50c6e179c240928b1e91324e00794ab163a0e246f24b1d8d661aac0f887070e12105c49686250c2616e47f683a102ce2c742f585f8963b186c309868b01e249ca2f5c22904bd003e00785eb070e37924fcc6b30b721aacaa087068f7716e42de821f04011e7e0b98c9682af055c6c745eb8bd61e7c00785eb06f61eec4fc834906be2cd45b08a2f058e18dc363946c93f31eec8f9800f06be2da23ddc5eb163a1eec4fc837b16c729440b88bda963b17ac3cfcd330f3d1eee16a86250c3617ac87c81f10b7216f43dd800b163a0a4c100811f010240a46998d52963b27ec6a1828b192527ee02185bd0b76026407e80348f770b544fd92cf0f7527ee00781f12ac6463c96b49f985aa18942f581f10c260cac3dd92cf023e4f844fc94252aed27e60f8800b25ba509464947bb83e21e8e35986ab0e0d1e7e30d86250522047c6f145eba3e6003c1a48b6316322c8c363863706be0d5c5638ae314361e7c1618b6326ee2c3a0abc3051a39047e2dc85bd04460802007cb6313f2047c6e6800f0d7e18941a281f11b7e1acc2dc85bd0d56450c10287091b2649044fd400f83e21afc355800f1a46055c8e082f882af055c0078d23158e2cd42f58da90f46036c6b081590272040c58e8d408f4707c46df8157158e003c69185eb1b52085c3d181f11b7e2b1c2f58da9042e4704681814d0d131eec18e45eb96c207c41c782b32a8641345b3400f82ae07c46df86bf0b7216f4355804b060a051c6c98201040a0a2c80c800f040e088c6728da905ee3764068890516c24fec2f5913e82af07c42dc85bd05aa055c6c98201040a0a2c007808119ca35f48ac8d23036640a46a0415783e236fc16a85bd060a348c34481390102055c0f68cfa8d130b540f88dbf0d6616f435580fb19f64b3c0f68dd9010a17346e795590e15047e08f8b630d7e32b434491431643237c5b48b35069e28ba58ec17516b1237e46f835106962fba46fcab7069a2942344cb23158e0d4450d411f93f22d8c0f886bf0d560bdc46f811e892f346469785cd1a49047e2dc86ab03e21afc17b800f03c60be4a8c861b0c4a184c2de85bb23e607ac58e826326120d14590829325d2024407080c3006a470408f9341092e324c3448a5102ea2a6a344c68902de2fba649cd3b1a2a0c1469f46898c36184c1a78be719262fb4a65868899272f9c2f494c496432c8c571834f14352c768f985b905320aa415d8b1916462c849be86372aa62c7246fc5b9001e186c312805111be0aa41494b1da4fa4f024fcc5b9195a32bc5b18b1d1af227e24fdc3051a4527e62dc81f11b7e1afc8a18bb913f227ec30d86250c2616f42dd82a904be098c0078d9305260c140488d23006a040c6a08175192535e62dc86bf2286520c5dc4cad8c264bca5b1c5b90b7a09a41028da3262632b40f983570b7209a46bc81f10c4a1afc30986ab1fda0e841a28caf25562ac45b18da904da33925b1c1f10d7e16e4355835116c60bdc0f59308a62732b40f886b30d5651f41c3838f0e0e0aecaa152fd9b7e357c0c893130fb63402656d2fd0b7216f41348205195a368aa3ec6bf23d54bf669982c70b7251f41a494a90f8e4294827886308c6329c8f992fca8fb07c4195826928fa52ae35586b303e21c1c38484170b720aec8855483869e2ac297ecf49195d42be1028da29a671acc35581f10bce1c1a656cbb903e62b8a0f8c1f11c2a42bc312861326464bf469990af0626189435f85b90532) (ReplayFast.packedGroup 6 0x157c208870922960e5c345455f816e43f21e1c5bb0822555498c42a3aa8e385205bcdbf0c86555c69995490c36188c30985b908a6043c29d8feb08ea02da087c0e91a8102ee6f7915b1c2102de9148cee811737bc2af808b017637bc05b85bb2632552487e40b78b7237bc22c85d71a0637bc05b86bd22b61aac08784fa823b35f443f410f81e2169c08740b79bde348c2dc84590bae02dc023811d00a603ec1519102823b37bcaab85b908b2175c2dd840d078e047469286bd0d6614a40a0ca850ade2a1a05dc5b908b2175c2328d668117157c6f7808b0176359c0a085b90bae02dc136c61b0c4611ea0a0cd67080a176c35e86ab22b6070468b9559238213ea05dcdef0b7602ec206915b01e24dec1e38d95023b3644910410fa2b6365205dc0b71bde186c31185b90dba02dc30d862308f229ac311861b016e11e42dd8def0176104498c80470d66222c087957b21e637bc208888b0bce4cb4aba902c821f02dc30d8625045a088c6d78d99052609b450840bb816e186c3118dcf08f237e430d86130b7229b45da8a6a8117157c6f790190faa022c70285bb081a4dec1e384d1085a02ec9ba875f0eb61dbc3b2922d021e05041e185c5023a0e3c6dd411d9b5634146e08291023a36021e1c6b30c360f0a0a0c0bb0b7610341e3842d26ea1d6c3b2922d0d66186c0a083c386ca0de43a1800e8283043c0a083c30b8b0e5c1c68daa8787369c1c78dc08283555c08780bb0b7610341e3842d26ea1d7c0668039079e011c0a090bd0b8905060248207215e36d41c78de0821f02ec2dd840d078e10b49ba875b0eca48b4134875f0ede432c066803926f6134402480b70b7216f4136810f19da07fc110821d040e371c6c590af023a382caab8d0e821f10349bd80f122b60f3c35e86ab07ee08643a88141021e13ec2d38d948283348c02385b90b7a05041e18053220603ec1028cfc87870f0caab85c5881a4b542dd83c71a4603c48ad86131b2a4fc46f14141828216ec20683c71a4603c48ad861321320f0caab8d9527e23daa1e1c5b90b7a33f467a81ff0442051c68042a398521acc35e95570a4507c60a1943681170f3c208808b019a03441518d231b1e3302045c5bb08220f1c21683cf01161d7c9ba81f1054716ec20883c7016e186c31184791992112c1e1888b265a08b411185c51b6609b46ce40bb9a463342045c5bb08220f1c1e780b71af6231405d808b0b8a07c68ad80f11b22365205dc0b7079e23146bd85bb08220f1c216804901761da43b387a7219602ac2e28d231982413433882a303e2082c65f504d8ede16ec98c84d1082216e42fc914b040e08a46618cbd007a04748578cb52aae332a6cac3c303a5364635985b90d5612a42d3914b0e1117162dd8411078e186c311862508f23324225888b078628442e2932c918b16ec2089319008e23126bdc5bb08224c6402382692a9e35ec6ce826d118a36ca6bdc2692a9e10446918d8f1af600e465f826d1981363e2dc904c9af735ec07882692a9e01246c7826f1b2a0e346c88217215e367c2d38d409af703c43b785bb08220f1c024826d04e235ec25486831b5645641c68da6a2b308348578d411b6942be1fa939c9af716ec98c84d108221acc2dc86ab0bf2452c88582291b4e35ec08e8cff2aae1c223eac5b90b7635a4206915b1a464dec1e38cbb085a00e404580cd01561d7c3ad8765017609a43ea954f1ab609b46ae904d8d06442a3eac76f0faa13440248d7307ee41346b6955719f248ec68b90af1abe053410d8752a15f37a46b983f7079e428c1ec8503251d41361fb80490d7a1aac297939f09f6357c97a8d59042a4e8c8e08d16a05b36a453850198c460f3c30d80b7090211e42af8def1c221acc30d86bd0c86148c39d8a6714ca160c0074f6b8d661af42918c291bc734945324d939c12143c6964d338d7a16ec35583cb078e103c27d4bb58bd21a1453745c584460a4a2afcdef176a157c69a85c51ade348c6b480d3009216ec32192f71ada34cc67c8f6b029e35cc01d818b1ac2096412b8d5d205a4bfc84045c59a6a1acc2dd86ab197642c40c695571ade35842798cab26321c2a2afcbb5016e37bc2e28e110c86378c6c9855f09e640646ed818d19a1406635986ab19561c227abce152a8e38122afcdef016e38446f18d932032188c8ad861b08f23d5c6f7915b0c8641340c48ccb0abe3322826cdef22b6190c6848d0b0abf11742af50199bc6190c35986bd0a453d5e66381891a0d378e8ad8dcf8c36188c2dc86dc9b2737bc708915b1a8e02dc6a2845d1b25157e28485970abd364e6a286231bde456c30d84791a8e190c6a586b30d7a165c29185090abd0f0e02386bd0b76020c040806d00f6059c9bd83c3078d171605b8def0c36188c2dc8d230b8a1b7623d85d68b8b2ed42e243c38dba1af435583c309f6057c9a081248b8b37bc2dd85c52aae4bdc6a786bd0d66148c6e745c59bde188c691861b016e11e46c98e110d661af46f786430a4647cc6fd8e0d1aaa3444284818b0b89373e0d992b71a59364e6918e050b7211642eb845d1bf5348e2dd840d2ab52ed66918d93176a24a46f78da31b9b07046964bb59bde188c35e86130b761aac5da954526f60f1c27d84531b7f169c6bc4bb5816e37bc30d86230b72456c23d85d71a0637bc32185b90bae1af435985231852)) (q (ReplayFast.packedGroup 6 0x336a009c3d9078e083c0fb92d50d42000402f806300c2001424a83971ada356c8518d67074a143c1eb847d0fd2004c0fc449587b200041cb8d1687b30f1c0fb86b3041e30a21e3c3c719a107de66880d91c0a0d1c66880d7019a032c20983d502ce0f64671805103ee12ec24a80190185125630d861312721a1a0fbc00507b2334406b80cd19c607dc6d783a51a3a0f540b38413068e018c35986bd08b214b42ab851309a20f4c3eb87e3014e1db46db923b09d633fa1ecc3d5072e083c3d143d5800235d21a3ccd100020d1c1e385a70b4235ba1e3c0d91c090d1e35986bd0a4e33440008347078e0f6424a83d51a2e169469644959ada169470443d9800a0ec4311861308aa16946ba43d58b2a035c066800100be018c00285b90796336c6ae8d67041e20dc1d2850f21460f5c6048c790fc20ee440185328797169470843c7868e334406680d90c36188c6948ce908ea032c0db91331a8d0d1e2dc85bb03eb4d8487e40f58b4e4b54350406582be074a000c0d5000201940d58cb680cb0354000806525f2083c66780cf196620dc65f81f7198e17340fa8051264203d20fac0050b7201144f085c3197903d606a8001034a32e2000c06501ba032c000855f04ae014404888371ba2367407a81f51a8e0f0c0d18dde83eb094c6c387db263a342207ac0dd000201941298d870abe20dc6ce81d700a20104048906301ea095c02f806101961e3c3ca8771078e34a40fa8347060a377c1c58dc4878f374402089290ed24bec68482dd022d0d1e03080cb061607d2000c0cf000233ba0fbc46d00b100060009395125206ac696408b800a0ec46c285cd1b2d01662dc85bb185d0006048800121360192000c08b00a20104048906301ea019441b820f04a6016402f8061000a00fc23681f71bf234bc6d08d531b160e943b481d71a1e060c1a381170ed61dc400b879500010d1e68782531b160b7495a83911bb107de03282530122116423680cb034a20dc00286b30c36189435f85b91a7634e46a283d503ae0f0c2e687e90e860d1c6a18bb90f32003c1b781f687870a0c060420f882a363a045c0912602022a055c3a507a5022e0cf8d4e80cb036c6dd40059bde00143218e10800f0fdc8474005811637bc2dd8e1122b600142089319078e1344279842d089602ac1168065000e1254685818f199501966f78e1122b60014208808b038e4afc2dd91170786179c03240ab9bde00142088e1122b616e4ab0956d2295019654e8da91545001e664818f1a1100166608005000e382c1078de91b3d001e0028cc107960014003820f015633046f78e1122b6022c1ec8d9d0b3a01921eccde91981019603280611bd233f465f8edf25b60b549b24007815600140328061198237bc708915b01164bc4687800725b60b541778dd903220f643c48cce8917039424543d9998200141e5c00704a637a46dc40ab800a330497a80079bd23b7a002ccc11bde38440458005000e13cc0b092331a96067c9838d2a800f00140558df51752022c6f78e1122b637fc06e8e0b0b764c6c685803b09da1e2c1ec84d10796112c0038cca87b30014685808b2636330405585391bde38448ad8dff01ba46b45268d4b07b2368c66543d9800a022c6f78e1122b646b498d8d0b1bfe037466080ab0a7200ec3a8876d24a21f4c69580f522a902ae5d4808b1bde38448ad80051bfe03746608313235a16e42dd85d7080a176c22c83c709e6156c216844b2636342c2478ccb0b8a063c3fa88970ea500165d48cc11bde38448ad91ad1986022c2dd8005085a0f2c05583d90a72054c26883130b8a42d21ecce111bde456c8d68cc1198616ec002842d0796134427980ab078e020c03f85390116054c6d1934b016a00a41ec803b149a0ef46a285030a1e04ec68a43d999ee068466940ab9bde456c045855f26964be2002cdef1c22456c04583d91c2237bc8ad91ad1982330c00285390116054c18980ab118a17146688751219620245da8d071a8a13cc9f74bb5a2b62ed42798161246635525dac45b1a1123166f7915b0b764bdc2258d091a0e11749a58cd2815738446f7915b235a330466185390116054c2dd803b0ea61e2c0038cd108960f2c26890b4800f022c0c781cc800b14e40458153062637bc8ad80470b760014268937b079601c4041844b25f217143a8806721961fe42478df3199220245da8d47031e02ac9ba800719d2143c9908d28901306149aa45c5807600f401c88c5196914e66f485c4800b022c0a98def22b600144048ced091e1fd4403853899db37bc8ad85091be529360c18a4c901337bc8ad808b07b3032c2af92f901224d7a002c1530a66200c3f0800501ba036c2af8df31b660f6441b8e02800b14cc4048767000a37ca661cdef1c22456c04585b90b76175c2028feb0bb611641e3850309a213cc216844b0ab62ea497c81530a661d9c4058cc91a1200e40c7889700cd293607c8a4c99831acc614c6ab0e152ed668492331a8d2ea60458def1c22456c9764a6d895a5532462ccbd25ea330a3eacd4f030634323c6cd4f030e37523b4c05317511d9e1ff848f216614ca24ac5b90bf219c424a4765839a1e3414f475b82a6051469546dd8a1e0ef22e2c04f009a36622afc0dd263d02de2de919d03d9022e04580b71ae902ee1179038816f37bc359861b0c2616e435580b70176) (ReplayFast.packedGroup 6 0xd5c12e4539808e010c3f285390fa5157e2448fda8a7317f436a855f0a721b542af85fd0ab6190a29cc041008e190ca7485388bfb08fc2fe87a30d8a49ea3d1c5fd047e18cc3d1858324f61b1c4df47a38abe010c02391230e4e1b2c1a488f10f4651322fec8571fca1b542af87c120ea17f448a47c1892a230c2c188c68bfb41d44ab423f8bfa08fc4c98043008e1f944d78583138d1e8e360870e8bfb1f0402080450bfa0d2441d45fd847e20d42fe865910121e8c31d87490dc21b8c48a8043008e1f9448948358d8e1b2c47b45fd90121e8c24a88af0d96190431d8041008a20d415d90eb116a098416282310bf9202632087a30c761254020804510120dbc457834d24f20aec42b8261101a12e4118887710ce231a404c495008201144048835116920261ba883712191e8e3d18808906f0104022883490131da411f8043008e264c4af88ff0c8e278c31b883710121b843f289ae906f1254469837512392026365849511a6196484f874912920d2411e93108f830d7c3e0473984661ce23e0c041008a20ea11fc23f0f471c7c034c64100d108fe11f891c8ea70dbc8f6472186921f02295c043008a1b5c1aa8ffa847f14ac3b486e30d92125446989c7047e23fa295c76900ee125400e81fd0d921c7c77e80690c5e14ac261872110ae3f9483a88af05861d4a295c6c9092a231c29589c48ea701dc24a801d03fa1b8c389885d237e1eec2c385830ea6125400e8977135e45944f747539dfa278211fc375058608fa27cc2c30f75125627c84950d921d4c41b864d1012245c8c1836b0f4624ea41bc753218a162c4e347e98aca115a276c64d06ee460a24ac7a309da12544a745db8dae45c2276c4f90086010400d8019008a011c11c849509da0aa44f2835f114a098448181150c8e258c1dc817702de3ac22aec64d0cf113e603a80730086011c03b807909f215743f289ab1382160c3a941f1809607c22aec98b09f321542ed84f9230212544cc44f98ea6010c02387e509f215748c088368bb71fa42ed4959830a060c71245db8bb61d4a462c5e723f9215646288548fa725643e989a68fd325ac02380430fca269c3f489a292d71d4c4acc5770b0626ea462c04700861f943a988c5122a255e2c18916918b215c25c8fe50ea61b8c4ab836b058e231494249578ea61b8c42b8fe50f4643144a4837720ad215642b8fe50ea6244c86289932a4a2152462c34909d921563d18934906f272c2c189b48abf010c02384c70a7613f229cc7370a72157a404c58b0ea51fa62b887528fa715c44d147bb8b6a433a3a9c753202a011c02187e5136e16144e747a386ae13b23ccc1b71cbd1e3e36084fe8f133c849048ef68ea740543a9449586c612523a9c8a90ed2267411c8907022a010c0208045008e0aa477082610c8e1d4c4f44769808601148614753877225923a1ce1d1d72061475746a18a8a16b2321c9570b0625622edc9850ae2261a2e2c6cd2251157e4d1858d12dd14e629c85830b0225fa29cc9b70b0e25aa276c2a927e9125611c8645262111f62c883d98b2625b21ebc58b0b2625c21eac405294d0f2e33a8401227d0d1e90c86d72679043627284f10d8503d6353873a816f1b9c91f40a794921a9c0538a51200a162452140a78b162922048c4810b51017e31c92a080270f5402f83cb0025018601181248027032c1ea8d4100c2017c35986ab0026083c385401387aa004c03080cb0c26189412f86bf0d56019417c80b68027017c96a86a1012200141d886ab0d7a13dc1ea801304ae36dc7048df701a2364c675934b085a029c2698d0d02be0d7c88840a7800a3124623856f0fad02468f9805f0122004a030c05f07aa004c8f980610b4a0246222856680c30f540b2805f00260104065800507621af431286130d5601842d384f701224bd40938cab04be008c014822b202602d2048c6b307aa017c030800507621aac35e85a709ee03d429486b30c361cec00785a703f253e2030c0cb28c9017e1ea801300c20d1c04880a70d7a189435f805f021a0f1e1c68393067e05ea1a3c0050762188c309844d269638040698cea812301841ea80cb000a0ec435e86ab012213f4120c1670b46074a0fbd1f30ad1024603083d5002600141d886b30c361af435f86ab0122094c17d81f70b46149c39d800f072a35f49658b470b062d120fcc00507624b2a0fbc09107aa159430986ab072a3fb2048c06107aa004c02080cb0d7a1afc03180510122017c08691f3245203042b286b30c36188c30985b90b76168c0bd824108ea0fa404283572611018600983d500c207dc065802903f247cc3098623000a0ec405a844d0d661aac2b285a30e1107e63098623000a0ec406581f7005202d4226815f0ab6074a0fbc15f0d7e1aac02f812500c6094c1ca82f680c30f54009806100be029e1cb8063a616338c0698db280c34bd41ea8013019618940148393072e216a02fc0410b7a16ec656401399a2035c1a381f7078e4b5435080131b5e347406b8db50a1e00046ae80cb00ca035c0668ce3019600141d886bd0d5613f467f885514ea06240538d3d0fae11648994013878e07dc96a86a119a2033400080cb000a0ec42dc820f07b2004c3dd83971a2e336c6b68d731ab6428c6b3830b0a1e358c63c82831aca457c97a90b11515004e1ec8cd1019a00040098837072e))) (q (q (ReplayFast.packedGroup 6 0x1334a33483d8dae464241dc6d723090bde36b82f685fb1b5c17e42f98dae0be2272c4c709c920de15d8357277d20d6337939290131c448d847d38c3e51a23e2c6c928b91f0636b93c485c30b1417047bb8d96210a31ac7150c691da600c8417045a4322391c0f7022d1c860af9029236a05da34ec69d1eca071473f469d836206bc74a469b9fe6448a348c34f232519f678d81b31d4517f60d08e668a57067c78d417d898e14fc0be44798c22185c23c44e580ae014c29f86ef0a51137e4ee89d10ade260226bd08b11ce126c31f84210cc216ec2dc800526c20ec423c91e5255a0ab498a427b8032422c473822d09361984210905d08ea09ec07290210d561af435985492172149a25ac18b1bd90bee36b82fa88a71154229840d01ce12ea24ac18d124d0d6e00c900a818743fc06380c3097612d404d866327110a7600c8bca821b058c0868346853711b4061423f898e1bbc6e541ff80321ad43829385045e45da0bec6d509f503160b184e5068d01e637786d5128101de15491dd051e41149c840759dae063c72540738dae0d6c17b406989be1a5426b40478f92429440a88630ab2180439340458032021c0be822d0e0d010600c80f31c3205f438340378032014c693401f8d9244f49e6401da2e62ee200dc3672a1d00663b48019239e00da00cc1ff008e0b0c01b8075003604e41be8365003a0064039849500820314034864300f2007c25d804511b222ec46488b50d9618cc243834d1e32447c0d98e9e808b010400f81ff008e0b0c01b837d06ca0074321804512fa15f44ec4045808207fc3198045126215f449f40458d96011200fc047006e01d400d813906fa0d9400e806900ee01e48b9852b003e08fc2fc91d6803f010403c801f07ce01a424a80771176233c46183d10266232c2fc8f12847f010403c801f07ce07fc1618643047e2ee44c889f3135a1c5c8f684c10dd21f143dd89e0847f0064039849500820314321823f12fa26d405c83d10266399211fc1f30dce19440ff82c300821c443658659126224d449b84c1266d011e01b837d003a07fc3218495124622c432d890c803b01a400e80190036010400f89790b12271a022c34d28e1010e31d9274806f00dc0ff8069140601044bf823f10ae011c4ce84b90c86282c319807500e6010c022807700f20a6c4f589cf11525084261916d0b863b1214dc643006e282c365849511ba194482d85fd12a20b141a68233066a1c8c4544047806e010c02389cf0b021f944db423f806e01a45018643141607fc365942d1151010601b8495200e237402089510466190c50581ff069a0b140348a030c6622a414e9278808300dc03490071406190c505863303fe1b2c24a88dd0ca217f402089db0d362594891848920b1010601b900700821a6c4b24041a00e07fc2168643006e282c03a8073008e01dc03c88a906a201041ab89eb047e0a6c7da45fd8532010602080450bf9196e31994528cb318cc2aec367213d07fe2ae8495115e00dc48380730032007403b9005018a23a48b981ff11fa02e447181f31d15157601b86eb120d14ae375900500f2007c8b983e700ea006c2a2929e876f4294431951c853b215c25c872306690a6e01b89650772267211fc043008e1c3c2a686c1270a0e2c8f540378c861f0411f8043008a00dc295894f04661c843e94037847e240c01b8043008a0a6c14e8ec4853708fc03489e50d9e27fc318829b006e1f0432c8041008a248c37190750cb621b44a788250ffa0d5c34d85cb0cfa38f42178962853b0a7401b87c1047e011416c88090716248c1ba8f7c853b0a6c01b80451eed0a6e01b823f0f821964021804705324fd41a48357114a253c1b78233058a196c34e86910dc21eac4da883705c900de11f806913fe21d43e08659008600dc023855d05320a6c14e93f506920d5c1af88a5129e240c1b7823310de0b1432d869d0d221b843d589b513ca1f944cc811505c23b8476c83b707123d44760467983123cc22aec7c10cb208fc02180450aba240c29583211246253c17a8233069221ba2aec23f00d227fc3e08495003a01dc4f286310cf208c4119894f06ae4c440fe89230c2241d4436904f0ffa4ec42ae89f30bce178233cc23f00d227fc4f286310086011c33c8835107a15742e18ee105ba0b6c7da83911f4d19e611f806913fe279431887c10cb2010c02280471d9a4fd461b82dd06ae19e44a7883d06de1a723e9c7d30f8120d611f88350f8120de3f28115133120d6a7e89229013010c0228f7905ba3b3a32dc2c50cb51f4e32c823f0a56248c437894e80d30104022883b06c601a23e0c495047e2364321c6d323e914e61a68738847f190c29c87c1047e12543e988b5292a22c23e9c6430fa51f0636486c71315190e34d86428f47179c82d469b8082011411e8357255d190e29c864310121a6c1b28375122624447fe904b122d1a6e321852b0f461f043658539047e18cc93d946110ae244c7f2905712321a6c1dc916d11011e8e29c823f12aa1e8c48848098a7208fc3268495117e1b2440491831161202624a83771161190e29c823f092a1f4c45c88bf116a458442b8fe50c851f4e29c823f0fa624d448686c929e11f4e11f863306de1ce41a78539111a08fc32686c9230622023e0c539047e238c47587a38d92518239cc36f0e71190ea9288b08bfb) (ReplayFast.packedGroup 6 0x21964328a9a9043208471b8f5d032a3aea410c89d03222082432c8651509250e14b858b0b26164461249418912120c537493f9542295c2428a688b8f1b342e3493b86422c2417a8347238524e61ba8a0e926f1bbca6e49359e623d04498c6751e8d249e2bb8ace924715fc2bc857318e524860de891d83863bd248cc6ef1231246e2cd85991fb12466a20870492170ddc1bc8ab8920324045f18ba306ce2c5a480c90115be0dd45b8490186de0dac56848c986da0de45bb45df95c60ddc56442038406232437685f1131a177a438c57f10e123fe36782c50c72406c1dc881f24fe12e4306832e91f70fc484048f7a67e4d040bf4081810a02042ab48f3947615c451c48e596e215cc5b748e196ee0b0c59a4289851243fc31648d786f22aea26bcbe317b615bc5de427b84f6135c96848cd8d960d342fd48a39dce48647ef489d9c8e3b42442c42d0ad121ee0e881cf10f624542a985a70d1d21ee0e881cf11ee245425792a490e712c4257835b0e1a1a0c1cf4851817239ca41cc1f30cae0dcc11982c7221e214227bc6c309ee0ec4002482982e228ba410cebb0326387a3f3c1fd0442088c38347af898610741dc91d50f5e209c2cb87f108611ebe1dc912723a911e61ad90ec85f708a411782fa856b129415a80bd08f21a2a3c1c2f10015173e2e7836b06ea2aea3c0c22b044e09723b1c2f7059607f2389c0f71bd91b6e04a93728d474d5c2178762879708641e543318d460cc231ec35920bd0cce19993e88c5f107c00f93e90c064e9a307c6610b9318f434245618e2a183a219c3570c860d2401e803b06be10cc2e4888511ca1b2c317916310ba1eb42b082e48c5f18dc4a145c98c860d7c21983490c5e21ec365942f0b9118be321835f08660d2401e803b0c5e05cc36d88f30d9646ca36dc2c5058e2382317c0390076066c3c0877f0f0e1eb425c88630b92477c41088e088670d2401c803d0076228c4a68901058a18bc0cd87810f5a0b9421989c88c5f05cc4e445c98d9617222b0c2c31215144636a854d09b71bac38442e3881a12da0b6c16d05c6279c80389730b1226f21e7c29920b50b8e0b6858b137905b6171816d0c5e190c49083cf0d9e1b34480899723a22f544d9878314110f3e31c803d007e172c4138801079e153426d8996879f18e401f803d0b9620a43d78511103e1f9c38685e708c6235c2b09015132e282487683ce8ac300f401c88671391144601e803b06260c8436d890089b700fc01d852f0a8a136c26089b285c705b4321862f12c2248441c9015141252044fe85e90c62158440f87e710821b7c41487af104a1c4c2db82e3120247441e7c78313650b8e1e7803d00761b3c161884505c6144418989b30a8a213241cc9c910722824803858912f520e646b8873007a1e0c4d9854523a224043678921103a27f425488fe8f07160c4e446db85860b8a36cc703074118be01e803f21391806254950a8b9300f401d834d1071158601e803f0bd217220b6c9c302da22721b0c03d007e1b3c2e5416d919a27c40b6836123f62ee21b0c8cd13e20d2c36d88fa82db00e401d83610c0618040b68bb902e6066c3bf880d09721564351833482db0d8431788cd13e200e401d835d24263fb40b686c50db2066c4c7878109861f7ca0943618f060d844c786cd13bd10ce34b8695007200ec0b9819b25a61dfa1b0c7830d2a00e401f836112ba107421987ed101a05c42ac4361919a27c42b089df0d9e0d8447d4783807200f401f803b02e2066c3c188251261233646689750b12270a466c039007e2464466895d0c76249c4e148cd919a4d744f64919938622741a8834f11f62ee48bd837d12392336466895d1246270a466c671119a2ee448c89c2919b00fc002871d1236498c466491b926a21b4210803f000a40c433589f720ea246a49ac9350d8e277a49ac8250c6600fc01e89318b96277a491c67112322ee43198039007e107421987ed0fde203442f91230d2a1b2c2ac94eb11f524664f686331246549c48c4923869e227248cc919119a27b43198039007e248c4ae8927883a1c9c8308432924700fc00292630e3624762c589f69233433448d4019803242b248bc0192af5245600c8938922700648f0468f80321a3a1f0c01907c1244600c9012921b00648694907803242f2481c019271923fe00c92a691fb006470c48f780324a8a478c01923a523ae00c921e91d3006488342b180320ac2471c0192299237600c910091b3006467048d380324322467c0191b61232e00c90aa8847006421144c980321322464c0192055231e00c9020806b006401a40878032021a45fc71d02f51b760a486dc83d31b5c1c4838f071a22fc7fc883d05ea1adc16691c30e0e059c11485f50c8207a499f817683d3006403580e9030207a245fc0fd117e05e2461c039210122fe1c783890126190407e922f04c522ee38d9450917315142d448478b6a1b3c1618846916b44340df81ad1df522c636690e0915f1b349c3472181fa1c821a3c163068d1a661b6869891531b0481d48a5807a544240bc6c9102d1cb6364872c818b1aec062488d82b2074a440c4151b2121de365942c90eb1b34a7a486f8c725342433c63922fd0c361b3830c85c31b4417048558c724a02391c1430e4512d607c84b48537039c14d40ab87e202aa039c2c900e50f0e07283c29087)) (q (ReplayFast.packedGroup 6 0x1b642a791730bf21c1a36cc07d2486334a085c71b0215138630d84e309c1132e2658745239d132e265854d09ff190c2b344cb8aa2473c36a89ad09fe132c09d854d200e19c42598bd51a1617f466086d8935b44bc2a7854d0aa21b5430d9007239e1bac8b9871b0ce2138c5e59269135a2f5418f85f897ab19c425983891ee232b45ea4bcba25e186c8d286eb0e36138c2a690070ce212cc80a91cf18e62f2c685d12f0c2215342a8862103a603bc1314c7386fa0e2463985fc9a13058c17483a09a0f39847b142eb82c60baa682c0cf01aa385a270c6c309c21242680c2cf006933f649f8e0497973dc47298fdb17963b9a67bc02711b133d64458589112933b60c181911e6d31b60a1814d1e0d30de2b28c78975330dc49a8c6d03062ea266dd56919b533a60c4818b1c95338e323826299c3063c7194cd3a9be1f4a33acf1d1e0a19d478c4ccf8cea3f2a248c6112931034624880d099970c2c1828fa499930c8417b498d931a190c20b8cc78ac631e2661c67d1e891b6636c8c7899830a0c7fa4cbf9ee23ef40c38f4485d34cd4174810c997b03ac0224cb999723c9c77d81b51ec932e665c8f3903523bd265cc1a322cd32de7668ee90cea3b8a645cbf90b122fc263ccfdb1f4219d47f046a38d4631e46454cb58ce216e4a9f8f569967190c2b54cad927e212c91485fc994f3da47928ebf1c72062449f4c8b9ce6069c77a4c798342067c73440e581ca0112295c52b1ee12ea676686751dd127f64fe8f308a5714ac7a24985a5d634224a3cf6d1dc6060c7a045fd975226142fe89469097212c7b84c779dce3dc40c18f4498e70b4c0644c6d926a30dc0c18ee2989b17cc0434c379ee63d62617cf3f033e3c5a614c4570842103c1e483a708e9309622b802d0791109621280a29367012c78844c98c26188c2264423884626cc2644c0992060be2223c44708f52f560d58f169797063c49f4bb582c648ca1f4c66b2a5e0fa24eec04b13b92ea64c28ef2938754f4228484b9c623ad40c28e228e87212c3a189c31c5a3ab25d1ca2715460d3452542ed84ba2d141764b77805607b25b7c6130c4a0992175c2eb26692d16309862504c50bb60b1810105da0432567d37f01692b3676981831e6929d630b91aa94a71844a2d494194a6250475f4a539c92064c0c88e2292833be471c493f8ce224fc4a0848714a5102620483ea8cdb429c336945e84b716d42db8ca6849b096c12644c9806a13241d74a6f8d96548a024c04f009a01247444a4d807600fc01c8e20940707b491c8a0293bb013c4ee49c1842e084476143e987d2538a3c4c9c10f111e3e357878e937f06944df4a0b8cd611ec23b842707d126fe0d58ef08923036c24847898f1226fc73581bf1dd5034606884908ecb036c3b24a098422085c7a640d181be0342501c5bd0d8527fe328950093fb3d640cf8f0493ef22d474a8f65034e3c3a4f4c0dd13d127ce6de8dbb0d8505fe028817e93e306cc72b49c1937e27040d681a91cb927be1b48ad487ef27bc7ee83f71fa527be20083f31fad2796112822b05e91e663cc89e493db0144070808693d3033c74f44919cee124474649e7842e0534929831c93cb395475681a71d4d03460688e7a93c711049b149e180ae101404349df86560d4a4eec0491cc9276e07b81348dbb012c36e4007809e001a4ecc28b246d273e86e924b082613f230ac63f299d166e30a859a924715dc2b6c56d15351f5e0b393588c2b185438d89228c2b381c38c85950c2a384c2b38565085a134428185971c1e146c2748dfd1be2116c3eb46158b2a384c35d86b10a4e273c0e986270c2a1c642b2856709d2468a4e7c6bb0d6205640b38526839315cc0e4459b9c0e166c6bb42eb85d604324e5cf8304163e4a4e4c21f03f90c5e9a88316938f162c62649c585a222a2425c7430326212a4e1c18b031a386a3a1ce350e8527067778f21034e39ba4dfc9bf0372068c0da8e5e937f1e240d0819f1cc51e660d286a38d4606ec3cc46a39cd60704775400d9a3e134c00680150d4526f67ed8e53085e3f3a4ddc46108b63a6a33cc6791c8526de2b88a84936b0c84a7249b3878200d24d7d005148526b635b86af22e126ae1b291ce934f0da452048cf86da0da4506487390e612bc25888cf06b60afc1cf49a38a8a16c24cec6d123fd26662d685a9132f0594078829c90d721ac83a4993898e14f427e499181fa482a00cc05100311046201821b2479027e04c809f05290a0602b840b0175092e0ed828100aa104412584232671263e93392948a1f143c07b8d1a931b059c2ab498b8b0a2a5a4afd21912bd0b4e01582d2930f0d9c5204985825e251c0cf81a71ce125fe16282c7165125f65438583152525ee9c284fc92cb0b144b2417f81ca021a085c10b02fd25e6375894892ef25dc525817117a525de0b7817515252526491894918ee161464549758aa2041c09d49739eb63eb42ce8faa92df038c072839e92d70dbc56642d380520b4a4b2c2c316e1258e2b9857f1535258602a8223010d072e0e5816f25c2541205bc2c3016d0f361ea944f079925364a690ee92bf449495991110dda44da0bfd16f02fd2576073915f06f605ea4abc4a3093e021a4aac6170c22014402b847e92a30f5411f494f8d9a1b445b0494d8dde149448c870507c6452a4a4c58b18d922762c5859314cd) (ReplayFast.packedGroup 6 0x14407243df87be00d2270c3031d9d0abe2708391072a0e1c157853d0a8217f43f4805112de0ac48af85671ee23f240d18f448fd3159c7b88fc9035a3a8a2fec4e1055e150429e8cdd00a22372157c4e1070e0e54157856b1f9215ac0d88f70855f0abc27085fd04ae159449142af89c20e1c1ca83910fd2095c670896f252e426c89a8ff5055e30942b5842512b133862708387072a1a72612c53d0a824cfa3f4c5fd19ba3094207853d24521fa2612c4e10bfa3374028909b1fea48a415885410aca309266ec5fd19ba14f420784e104ae1fa266ec4e1070e0e544fb84e102ba014c46e45fd99c217f41ac817a8bfb337427083951a1215042b285fc9a1333842708413070e0e544a282b119ef4e6434e4ce189c20e541d78cdd89c20574029841311b933660dd8e7899a70da41ba85de8b0f2bbc2c38b06999f431c135826f1d15331e0e181c51cd1330e76c8e4d03123ce233cc6791d9906fe66081bf036a06e473441bf9ce606fc77a4cc19d2a3c3c0d98f38995b108487d4ca7994e34dc0dd8cdc994f06940d78cd8917f22fc9e744e189c214fc290c6430ac9138670885208217042c2704c739aae06f46f34c37aa0640a24a9c103241517f67b881ab1e35148629085fd0dfa152470994d88a4314842fe8703073e15240e980e312a517f62fe86430a7e30da290c3890c8617f42a4853f0dde30dc37e8e130a42463c295496392c631b6a358aa4905b058441648e192fe238215ac663056931060a1925a85d303a417449db8286276a617c15f1a7d2f2e33094c0818b1ad406248438dde54ea213c4271085010620980408797037c1e5431984260c624c6c6cb240d0f8637a83e08bfb38442a485470bfa014c4c680e706b62f2a614cf97037a3cc25eacd77034a355a5e5d119073e25744e1cf71034a3d124c6c5fd0a3626342a489bb138644641cf918f034117f64c686ef0a9244642fe846d0a5a133c5e545fd8a9244642fe49dd86760e7a2fec5fd02f60cec4ee4bcba12e14aa4eece7d036206ac78649b79ea63c0c0d38e8a935b0de41b885de931b19c44db898d0dde26b439f837d13b926b670986ef0a7e0d1c33889b70a8e49244d64b0f999e3f124e1c701138528260c28ccc839331042bf81c893bb05ec0d049c38a9253624d9c04f136526ee30e862708fd06867a28f7103423a8a4dbc41301e212ea4d6d43d12b12636073953c92fb2c3c2b78af292b325644be8a730ae2299a4bec56f0af62a6a4accaa514d2161c5494923a48a30a236cc6d50e0d181e5048f4b04263d522c0c60715222a6c2c08a728c3f16ec2dc86230c365382308c611154a248c548461192fa248c4db44e99bae061c6a8402b8056077c42d43af875e3c9c0db8efa889b039c8af44259ee2394c0c28f4487ef48a435142e9a5b21e5a0c0c4251fa1009e0c0912f0c36473c375802722e61c6c1c583470ce213c42a7910b0e0d0606897871b004e1bac30d818105d634240b18d3f26660ba4a72426786420e820c0d12f0c42184438d80270dd6186c1758262804f4694013410b835e06ac73440c78da63fb2013d007018e48a48e7810b004e05b61c791ce804f0fdc897861f0c2219c406390070db2473c1c683890dd603a40b381d30b465394226816d27224c64114802704cd05b61fb8167018e03a40e98671200e1b64897861f0b46473c1c68611089a45cc0b6842d0812405498b818087ef031c89791cf071219c480386d901d2059c96481d311b24e442d1822918f106064ee85530a9a165465b83f718da060427483c9040e33da4a9cea30faf070478d47d397c20d2c5ae47459376254a36cc4130b4e4922274c9bb27b2034e06980df1d1d0ebe0d283ae82170df408544e19df6070473f44cb8512119a248c0d701b23e7203ac0751ec51156871895919c23ada0c0cf1903823a7a09dce2b031e3aaa085c17b0d45031e0858671200e44bc0638491027611548e7837d202a401c9ed802d03022f2a248c61f0c22124422885a11ffe54f209dc15d027600c49ed44558c3e184422a8fff0fae270a22ac5a30b4e4912229c193032238921e0c6430ad1031e8e787450216401c33880c70da60f0422984550aa653bc2b485ae88cb052c0a88ece88ab0f0406386d30216401c33884b30ac6212c653893f234a30ba229c3c10216031c37e86d3200e405422991a50ad216bc88e85fc88a719c42598cc68783031c08586fd239e0e3c1e0442588ca3a721e0d007243a26342d18c78818f190c06343af83563bd2063c0c7021615a2063c0c70aa644bc3108611200e19c41e083af0b5e12dc0798262875f44bc06385550c36405480386eb0e3648341d743c1a25e031c2aa85530c36401c375871b0ce20f042d784b701ce49a42fe43c18712473a1d7d26919850b4e7a28ee70312394a063c10b225e184480a90071ffe0b4c7f6856b018d0b4e0858cb3200e473c8d28bd4818f469490a80c70bf9042e8979173200e1024375871b0ce21b542a8854d0996138408582c902f61b64360861f0c4218441e084e908a20ebca9e801905a50f0630f86210c2211543e9845307820b4e03584251205042e89784cb0e361bac36a84e10c36473c169833d02150b4e803912f09961c6c37586d509c2154430d91cf202a4a244d6838d24d20b4c5e5c0c90d4526b636a854d09961bac8978671200e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14f4669834d0d0d1a4e8dc8b808d0f232456445fd86e623222efc9ef0bbd173e48585cf165116de36486c70d962d2a2cfc3731481161e8e186b71ff1150634183a08a7b0dc41bc8ae08a7328645628ae0864b1304352425b864a096a26fc9150e09135e7b885991fbd12b63209072886f02c42114433886e1a2a061c0e70185106e78a8f1d0b9a3c0a1fec3f307f23f32019c00507fa0fc46fc401b8c86006c29f85651c21006e00d85490a8e00cc1ca83871196014c02889450f1100ce01982af190e162c65183d7a23601a2199c05100ae11da18dc5490a8e2372186cfd522123e3a019c357061a1bbc019873d070e006a019c033061b0c3415d801a861b0abc2a38549003615fc50388dc854b1b2c5a4425b8646021a0a5c0b9107101261b98f868067446c80a86430a7e0abc1a480330296096a019c03318cd006e00d86ef2112006c88d853f055e012412dcc5d0afa307a024c049003641e40a5c2af202a0d240658bdf190e2c4c119836d0f89032e88d80a78ae615f46194069987a162464340498036190c37782af2112446c650857d188500ce58f8beb18863254119836d02ea0cca00dc35706be14fc034801b0dde17f445e8347069200cc024853f0c823c7c321856b0a92029ca4488a309ad029e321856b0bce1c0c1eb8ee71f5e032c0a58abd014e2be20a5c36f0e721eec31d8b3681972cb45e180a785b65312024c53f0c8615ac2a48c5f1502266c451891521e2029a019c0690a7e151c37785fd2866190c3208f1f0ad622f41a382af04b61a34a9b86870cc2531c811921d00fa032c073826105fe07b4526803307ce01247d08fcf1dce3f847518f711f1e08641fe814b2589096e2fe86430a7e01a42b5801b0dde22f41a385490a8e0abc1a485e728660f5c12d82a5061a0c6c20d90f108662b9c5028b1088671b241b78693086630343948c38886718dc502909f1671106e2fb85e7122a274c502895a8637295c5028a9c861b2ebc5028bdc854b1b2438186411e3e0d24297919b1f423f3c7738faf10be2184219814d042e413c3a5830d0bf60c6c3de87a5054a557406f859e861b179c25e8bb9122a41b442080cb11f5096e29f94330c8615ac37788bd068e096c18643d78c823c7c331823921f2248c48a430d9546303c5ae8edd1935096e321825b0f6a198485d425b8bce1504240825b0a9219fc37e8641117a0c3487889150ae22732186c53f0ad61bbc1a3854720464874050884a84b7297c5168aab14320dbc47f40698bfa006c034835f11ce152429f86ef0a8e0d2412d830d0d1a5224256841b09be0f5c383835b12d623bc3dd88c087af1b141eb44df965a1b2c1eb44d79442291453e87b31425106e5a48bc115ee214c29c43d78e4a215c25c857b17662cf43a98aea861b239c2db89890af625a212dc8e70c86317c053c57b184101a61af825b0bfa18fc78f88e70036151c1a4841b0d1a5324a4484ad0c9201a41eb835a80d3029c2978481061a240403485870d9208cc26b8b2516b60b1ca3744d7822a427c3f48637190501a65dc8b3116e22f7456f811512ca07cc7a4885f10ba413c3ef87ad109e01a42e1951e861b466c42b88611fca1d2c2cf81c70af60e7c1b2906f20aa1b8c5bf40a78a92151c0538313064e0d6c9608883097a0c3444f40a78dde1c1c05386c9233617ec42b8a1d141a12e43a9441b8bfa239c00d853f0dde22f41a385490dfa16dc0298051004201ac20d8d41117e15fc47a81150f31106e445857b1131096e2fe801b0c86239c85d401b86ae0d7c00d41cb88c62e3200dc7870c8614fc37785fd117a0d1c2a485470692190478f841b003615ac26f825b03962f244d08b4f180a245431d951d21e2248c42b8c232a0e2bea0e5c52f0396135a26fc6410d1a54dc34391190cc2531c811879e8397190478f85e709be14f449188e103962cec5028b60839704540e549238c82198c155874c91c32ba45028b18914719042a3868d2a6e1a1c33094c7204648743cfc07d1096098492781ec8a7b30445028c9c89bf17dc2f3891513d628144b344d797622cd4a8e811510ba1f7c03483b917cd006e29783490a7e15242fe87870036106a0e5c2c50466072a00dc64100362f244d08b4f0b6e366c57d8c630c6e15745c6401b91ce190426b84df0b6e366c470801b16be3274480853d162d006e364879f16c22b1c59486370466006a3cfc79f173e15bc5c2479f92fa04542ae83670c6e1fa464744d791ce135a20dc6410a7e15245418a51145e106c3cf8a608b6f190448a84ad01661ed492c8621264e098220dcf1f156216dc36487110c763cb442b88a30d0e366c3308a1b083629ca451c5e7140a2ab23cfc79f1b36286c55686370aba29023cfc8ad122a2ab425686370e9a29042ae8a1a8f0f0d7c321853f0a5e54e43cf45fd86ae0d7c2fe853f055e0d2490c878711462d344918bc49147190c364898d11461b242fd896f147926365998a4f12df04542b28ee692471b2c2fd8b8a914717ec59347e98d92545c26189d68f3f159445147878c860abca5145fd86ae0abc29f8ab517da1e7c1af8ab50c8632c41a491ef16ce17f40e382c5032e1dfc3c384b910c642da2fec2c50c8632c41a485fd073e0c4ca94898c8bfb190c658952906ca458c9d788568a8315c45ec453d8c6e427a09dc13b1df50abe1b182ae81cb) (ReplayFast.packedGroup 6 0x1aac359870925ea018c3128613072e09820fbce110c86018c0fb85a1000a0ec4311861308a21af46e141f78d7a00141d8870f03ee190c00283b100c6188c30985a508a215a20fbc5b10d7a00141d8870f0d66184c2dc86ab0e0a1c24800820f045e452c82484b1023f4e0c02c80371a4a1aac359870906b607e44c14063800a0ec431183c70a9a155403181270052047c0fb80e90b4e2b3a0fbc3c70a9a15540318b172432154c4b5411f878e15340318bb5260e0fda031c063078e07dc3ea85530aaa1acc35585af01da1a944a28911197a047c1ad8706823f05ec30d86230d7e184c08f41f78c46018c1e38545000a0ec407485a709922b3c9a5802919d64f446e64063878e15142a985550d66186c31186bf0c261aac2d0873b0c3e003c031817b128a32f43be952b1eae32d408fc2fb06ae0932031c6b3078e186c39d800f0a8a168430f85a30c261aac451898500c61a143838391054654aa031c3c70a8a1684359861b0e76003c355859503ee187c9148593000a168c4c283f9085a228c2a98555007e1c0c4408053197a2464031811f04b2181c2478cdf27b21fdc3d3829f08ca336a440c3c707ef168c2a285a10c3e0fda0fbc3c70a9a07da1e3cb39012600141d886b30c461aac1e38b4b01d2489c56788810e092d2e2d683c78d662ce431286bf0d562d2c1e3870896972ce49ca85b0830f054c6a581871ba52d066b681491a2d2cf6026804b1a312ce635986250c261aac382870916720e4c1cb91c32af92ce635586b30e121c1435e8005076216c459c80ed088a40048f992c90176370a42dc61b0c4a184c345954d10b5228e45192fb1a6a062c67c4b398d66186c2dc86ab0e0a16cc3848415045e083c076914b297e4b2481c87d4940f33145038cbb031a34d2596c6b30d562ed4593d3ef0e112c7e1c6833e96331a2caa64b17804601b409344e989d235c2588c17b245e40fa4e5c9cb1abe051c68b49cb828a054469047a5a56e1152143d1c108a906e61438382835b1e944e541a3837206b40d18e728867197c2194b0f83da097255dd2ef197635840ca8cf894fb451c6b749c19f12332c787484f909e2aec53e8ec08a7b1cf429e853891af1114811453d86de14f41a888d68c0f181c10b89c10422060c7944b01855e009a0c2cabd03090f3635383cc95f303a4a324aeb84ba1e645bb80c0923333fc6ae81831a79102e01581fc812b00a48a2809483ff1bbc2928a2b0a4e015c48c81fe847f24dc03c823f081600da573c4c7265e2b3648985268fcb25443f24ac9807600fc7704ac58dde15148f440c78dde1b4c063801b0e112b0e1858f82957b2af4a3f8f26957b061c0c98e32957733b40c58f2688a701d42298e3b032a3b02559cd050f4238ea4c9c4c7080e103429186a7132529f60c38eb683133d0c72881891dc9293e7738f4503163ef2526cd131aae060c6bb4a45999e3e5c7c082711d1d28f630c90c0945b28ac8ca46db81da1b6a095c6ef001624dc0954a09885e1d9a4e9c4c70a510f8612483e092034d24292424d8e3a09349de40958eba13f43548094849b4b3c1264687842e28221efc9010d0e274a199c33307be11da475c52500ae23aa515c6a70d5a149a50ec51921b106060c0845b08c23a62504c20b1d8d27be4f78a08888f4e4422345e1941e178250cc3ff091e42cc4eb4a138a92151c0434a0f8be23132504cacd1ebd281e6628d60940b28148f5402b83b600aa502c1dd277927be4f7818703223aca4f7cf2303163af24f5c4c7291e50c21dec3ff077904ae888812b243204da4ebc3ff0a6d274e4808b40887313ec21c84fc939b3b3c79981891c8926d60b485569343101c9c745058a0a508a29cc53906a20d3c55d499ba77607b24c6ce2f2a39262610490b48c131ba430443ad875a4d3214ac669052906167b18e4b030a3cda4b7c6d712dd25f698384548be7394c7de81951dcd0f6e33383db0be250721e6c6b509f907ee0fd85f30bc10ea61d483cc92df096c384496b86be23741334969900e14da368c717058a1b448014967853218124b2d03307d5256e37689b492471b5c8e5916b04ce155446e491b869e18cc82b873910d21d1c561490186a20d3c59548ff869e2cba47dd1e51fd62f2a47ac17306630cc4a0548ef8cce1782470c6b70e11182636583511e5a202442b86092801233e7dd850d1e152326262948c89ef1acc27b48c190d21d1c1a78b009093552c2fc88c7082a11da152c6c905491fa637482c710911f4e87886610c821f4c3f492730c091f563ea8d6e917f35bc5048d4e91474bec6b0484f9dae3d8c0c18f3690831b2c9d6472b869e18cc39547e991961f4e84a92c88f7b1874313847a8f671adc38347ad961e3e5a0dacfc91e3606d47a247a5841a085c7c047a19a0a033473f479f857618123aec6ab0d7a559400244f78d561afc35e84f68dff1d7437f4799847242fa3c4c2170f411d7648d87888dff246c7b7449581ae085c3ae849487cb0a0c1c1429b853600b41f2426b84d6082c86d46f98dfe1be436147898b2e3db208bc14f022d06e67938e7f03723d923c3c23d17d11d9610b87648ea72e8c3e98ba3069e0d44598474b86ee0dc4518459f919e283c1bc859e8d27486c349468786962eea2e7c5cf0d0e237a39ec8df166a0d3c5b44729a34228ac559834d149d1a9607692308d0f)) (q (ReplayFast.packedGroup 6 0x16498686ab1fda018c00283b10d7e0e2c8f58ddb193e28a2040cddb1a220b746c6405980260e84190801325b60c2201bc6b30c36184c2dc86ab0d16061c38340139c22000400d86b30d56004c0b18ba509d600dc00086b30c36168439d861f0115006e2a2801a806f155c20b870680271acc3558013006e07e435986ab00261c1c3e58013000200dc2d08059082618943098643012e15440408260812f16842b240818fa6235a02cc6b30d561c1c000801b0b7254fc1148058806f004c35986ab0e0e00040098417006e00141d886230c26095c22880810c8600141d886230c26095c2288566812b039404a408193f2000403180050a9a155407588ca806f00040098097006d016602c8080812f186c30985b9052208a4345953e812b35d40d78cee8117018c2c04037882e186c309868b0eaa00dc00d855700b31344019c0630d661af435f86ab13e634446e4955113cd004e00087030b7216ec04a85a100364d4c0198413136a134402c81691bd23b7c03186b30d56025c0208053113e226c0098497011607c4687409780021c0c04a85a10036104c4da809700b218943098260812f186c35e86ab139e095c3024095806e16e42dd800100364d4c381805900c600141d88de91afe327c55340378002003630d80630d66151439d861f0b010006ab08e11006e000400692f50d66189430986ab0e0a083c130400da60200a41909144800300dc006809725ea00040318b6f0fb64afc44c400d801a025401b92f516dd025695f80050762188c309800d08a2055c01b92f50002018c1788783144e295c54e88970026064c6c181e50129003601b8001257e1acc3558705001a179c97a816100c616e48f98aa3153a226454f86c709be2a8432581cd079e0c220e6c0630d561acc382800d05021af43c185291a4a2a1a02cc6b30d7a1ae4355822705de280a01bce110c861d742b28001aac2000419480630d66184c2dc86ab0e0a4004107822f22964124258890d00b200dc67d8d25112503ae44d889107722222000c6ab0d6600043844095800a00fc3a88735219635a469a936b1975000600081570b2a025419084d125ea001401f85b90b7a002c009819325722cf40758d6d1ab226246ad40eb80c6001401f81cd0e6a1e2c4038ce71b1208246cf409582c20c84888400d8c36184c0758b188003165400690fd0c36184c2dc81f512520004129868b012a452a000c0c70d7a00141d8870f0b2a1afc17e800083eb16546ba80050a0e38320c9c75b1681055e00283f907f637fa006c0051c1a0fec03180051c1a3814688800d19a100060318005007e0ec470692cb1aea363468883fb029e28844478a7b0002079485a40c78d661aac30d870900c60e146f4874125ce167c6f2409599e20fbc0318005076238349658dfb1a22143c6984063812a031c0b3806323ce018c04a80c703ea043c5a240c7812a0a7c14e8193053a0a7c063809500c607dc12687db02ae13945da415780c6055a0fbc4eb03ed0a7614f809502c6031c209806300360a7214fc0c703ea2aec45193951baa35bc0c88d0c83f3083c38341f5812a018c00d81578c3644bc4a440c7812a07d40ab853f02c6031c8884193940e4d0c6ea8d6f03263332063c0c70d661aac8b84157800a0ec40638deb012a018c01f86b30d7a189430985b90b7607d400d952d0a8e152455d88a31252004c29683e704da4c5c07089ed04d20a9c1039035268a2cf411389cb25fa436c0ab904283eb0254031861b225e07d400740c7812a018c381841703f2058c063829d8aae13ac70840c7818e02520fcc0950c3644bc007806303f22aec00d81f483f3025430d912f001e105c38180630d661af435f86ab03ea006ca96854911460be465e8093259e216a0fac61f10e1031e0318613018e43b400d8b2d0aca09320c3c2292a7d047e11482f6812b1acc355870903ea558408f829f012a281c08f80630d66186c355912f0e120bc40958948812b047c03186b30c36188c35e86b9012a27ec3ed892900e2015ca968b171a4a11fc27b89a911ae4afa04ac6b30d561c24031829d163a07e404a811f25ea018c95f86250d7e0d14002803f12ee34d46a58d391aa600040c382150b8627546418585285107e614e811f02c207e495f811f00c647041514095853a1af408f8063000a0ec430d86130f0632ac178809526024afc87e82a38d7a1acc293861b0c4616e42dd9361225e11d469288f9001d0a7e1909026853b047c35c84f7195609363c68d6e83f3111407692c90539047e35986ab0e12047c0fac1f500fe01ac078891721f907d603186b30d565194384411f8eba018c00286b30d7a07e408f8a7d1c1224a42938d0d1ade34b426985990a1a312208fc6430d661aac38285b90e1207d4800914b045e083c3ae80630ad6239c536811e83eb07d43ae8063000a0ec4311861308a232ca0fac1f90eba018c35986bd0b7216ec0fb89290a4e07d435e86b31252149c95f875d000a0ec430d8623183211d46929229184e340c0d58cd483f31d7403185210fa907de8f98c9280c707dc0fc854d176a4c1c03185a31a5a06dc6a7406383ee07e42a68bb500c600141d886230c2622fc2d08451078107e60fc81f70d66186c30985b90d5644bc38287092002003c107822f02c2452c82484b1121a4e0c02c80371a4a0f620fcc5b103ee) (ReplayFast.packedGroup 6 0x204ad1c1027a04e404a915082774a3c89b813c812f025c2d880010e36405488e813b0962216432f92a9095213240bd81628277405488e813b0ab6129c222816b251205ec08e416ba2e60df40bd81630de625f4a1f41638f4a1a8a09dd015223a45cc2b494b302c64a5c944817b0275058ea59911d06fa05ec09d86f3203e421420390d4827704f43514097800216c488d8499027500062d881b902d6058c00080970ad21264a3a416b8ab605aa0dcc0010399058e0008097193104de8af810a82570aecaaf4001800216c409584a90ad212c40ab40c7a23a0a3414440018b6204ac25784b1095212841ad80c700021c3487f842b0a8204fc8c786a2800312bc25888bd06b6031c38686830d0219fc2a0800109960ce41c181b9290d04ae2d8809702c60a5c2ad84350886111425384ab09020c240958a97153618cc140885f0ffa52942f3835b0e1904ae25584a7061204ac24c8455026e05ea226d1570a9d0a5e2b4816b02c7025c2d881630ab6126425584a710ca111414b835b0e1a179c14f84810c66193433b883f0e8e1c9c140844d1579058e0fa85b10277058c9ca907b021602644ae817901fa04ea0b1c163075d11360bd907b236a1134085413b8276070c3e1454f93ba0e820abc07921da08bc0ab4097812e16c42a78499113a091a2a7c569012e05ac0fa452d86aa0e72123c58914e5025e2d882470932025c2c58c4480030004926452980021b6a219c0010865147e0008a1c895b000425642eb80020baa265c0010995143e00092688513000414445078002263a27bc00112bd092e000824a89cb00044ba44e3800224ea061c0010185137e00088ba818b0004062410d800204321a3c001068d1326000937089470004a6c40a18002028224fc0011069125e0009262890700049dc447980024e2a234c0011075119e0008468850b000414244658002147a228c00123ed104e000926687ef000493243e1800249b21ecc00123b5041e0008106879f000493743c78002138a1e0c00108cd04060008100876f0004316433780021b0a123c58b012e311404b85690b62127c25184790399025e2c585b1012e111425484a7095612642ad824702f6115498383ae848f110c21a824686131bbc4b74247852e04de000871d06b61bbc38690ef109a083c2ea8a0f0c5a04dc121824707c1083e89c90d483f3000438e90e8812f15a404b833702d724dc8e087e4812f162c10781710b6215a424f84a308f2128404b816b1816305459d8b7b0c6607e20b5c58517a22e545a883b70d21025e24f84a306b611e44b5835f012e05aa107c5690b620c24107833702561f9219bc58b052d083e190820f0e190c262d88569093e128c23c85b10ad2162c251849f06b61c34a7285e70dda083c2c28b5118162e5463d951d10be413c23191c91609083e107835504ce048c47e42fda69e50d2177c1f3136d0a9e31f865c85471624611429f8b2231ba14ec591171d0a461b49462850349ec93b86c9168d09b61b5893884c3162c54a41fb918254920e6c1cd03f5093664b858518fd08fe1aa883c844f0ddc94e420f86aa161a104c17127e62f62101cc710b1e30d20fdcc810b0a32620b5c12302d5058e95b816283f3131430441f78daa1c6c37591d70a220586000816117221be20fac1f51522161454d41f58b16164454241f1a0ce4a0a0e6c58b28ed068e39b89ac823b04740d18cd91e41068e0d281af1cdd058e0b184548327269c52841878d8a1c220b4c6af11c1058e9a586a3027a504409f4157847e43b208ec365034503ae7f18964818f21ec4394097a4461f0204ac4131325022e05287a081030b1c19b406386ae1e1a030c66903f5016611082028083140c9e4403794562532019c6cd0f5d003e1fa86dc801b05443b240058daa25ea000c041000200142d3803300c61acc30d88990e7622542b8800e800b00dc00283b1099200cc028804104da018c0068899111622242418e00806f018400080410066008c92f80630d7e00dc7fc805880c30004019805500c6186c312839521f20e249ea887880b33a0408e40418d561acc3848037806601b4011800100c60e4c19092db10fe0494040403380c2000402c8167006e03c420980870066184c35986250d5601042f5870680c3384402c80010d661aac030808b0ed21c1a045c0590002168c03081670d66186c30986ab0e0e1a2caa681d280c300041cb87030c36184c3428063000a0ec47ab8aa906424b6c64f40598d561acc384803780020e5c01986250c264c8a019c00100c61acc30d80c7003600cc2d3873b0c2100ce35986ab006601643834033818e000438184170ed200dc708801b0002059c2d1855709a213ac019405987260002009c06d00c10006009805900021afc04582f704a618945f489f88117016400089f900264c34ab840019c22000404583210bb9022e70880590b7a004c35f808b05fa094c2dc92b90c261aac000822b0e0605a4031800507621acc3118095255a025c228409580b216f42dc92b904560004381816900c61acc355809501e6025e020891301d5025600087030b7216f495c801300b205a435986ab0c263fb404a809701ca16ec13683e700c6186c30986850b7235fc67e8aae81d716e46bf889e812f00042a7856a812b000402c86ab02d21acc2a980948117000438186130026))) (q (q (ReplayFast.packedGroup 6 0x321c319909f16a616e48e242039912401c000854504050c6e00e823306ca0f7432182c705320c6c80384db18690c6e1b2838f06fe0e2c094801d07ba15f418d8587004e16ec2aa855311b916ee9d48c868b0f0d94094801d07ba0dfc1c5857d200e47141ee801d071e0a641b2858686370a6488d831b238a161e2d68c3116a60d34a61457d8ae6161c321857d0af231c22bec643223615f461a4587a75215cc2dd86eb053216f42e38651004e161a2e3c57918dd16f63758299223616f461982b9056e530c509834d238a2d522dec2990ca20c6c2c345bb8c861bac14c8b0d16160ae415b857915fa446c5098aed0c9e161a27cc58915e1136e13a879b1fe24fcc806449f85de469449e44138826435a1eec4f9003a04a41c5837f071e0d941ee82bb1702127c14c8b9715a2136c1a68b25238a0ae415b85b99426009a26dc2330d321f145be8b8922361b5401384da87bb1bac27c801d07160e1c1bf838f06ca16e41ee908917010f762ca86eb004e401c1ee45b98b2a1bac27c801d02520e2c1c3837f071e0d9488d82bb17020c6c1eec299238a1c2438686c50bce0f742dc8ad116fa4fe459245b9a20a0d3482d8651157113e627c838710b216e45ce8585172513e6094838f1702190c5ce84f901ea16245c144f98c8615cc5d040f5a23613e200ec129070e0df41c7801d01e916e69da872e81eb03d447245878e121c3436287a281eb03d424f8b7289f3009c17740f58cbe13e45ba80f50e5d13e642c8b6d02fe525c2c78b6a893f0bbc188c545004d007624f93a902520e2c1c3837f06fa0e3c1b282b9056e007446c82ee84ef20fc33d401d856e0ae432186eb0622284c88d87090e1a0f7436285e7003a2fac5ef8b3317ca25cc88282d7298900762f3911b053213e456f8bb7017209dc00e44f9a23613e457094cd15ad13e6328905b2a250c4632186eb05320c4401387090e1a1b1436a85e709f2179c14c8bc70b0e2b6227cc4f915b62f3c2c3c65120b513e63748133098215e45f08b3117ba1c4431982c30b6a13e4423884510ba1ec4412830f2766171a24fd3a90dd604a41c5837d0dae4714383822d0572284c46c802706232f7c2bc8bcc85df00042d641b3843e127a094c37f06fa0e3c029805100aa1bc40948bb9116e0bbc487412987160e1c1bf838f06ca16e40948643124a0d3c441412985320b1c378805500a2190c09489f511b61b9c0f986570466161c3ce879b21a23fc4188900d297206cc73a4129869e129c1a7834d0dd60b1c02882330b761b9c13981f30cae161c3ce879b21a220bc7f883110ba240340a385e704360c7438386d90f721b5c3b68129282a067c4f845bb8de2227a2dcc053071e0e1c0288d068b5f421c8a182a906f6027c8c4458787360e841b290e48b03014c87b456b8a7e15141974557882604fa197c2e71782155c8f586b70d5e2e241ab92b11ffa271c630832f15ee0dcc83b90a70fce19ac62d8c1d22823a1a2abc9c718c20b9c1be8bc0865f40544e38c6085cf0b9c62e8b89054a31843218c5f2a4a21a43a38c5917f63d22152c6eb17120da416382a516921b5c80a832115ee1c1c11985e70aae0cbc3e3904f08c645cc62d45578c862fec62f4551804e4712173cb8905ce154442994b514f115463638c5885cf317c15282e716910a96152864318bd0a962ab855118c20dc416282d5054a0d349ff45579cda15464298643202a317c57b89ab213d15062a08c0b200e2fcc2c48c06841f0dfc10745418b16301a09dc0010b5503268be813b0191140680a84a689c708cc37281f30bc912ae2f3879e894f285c50a8a17250e286c37990050b12284224fd2370ec504ae190812a891b333c7cb4443952e162c55a443582be0564516442b8856395c0dd8eac885706bc0d28e548837507c5ed4407a84a2d8a149ca3d05250fa6330847a87cf252c9d29130861308849e9429f8736122c1d0429d8d1a1c0c2a7409d818200b404e83e8826f04dc1d7417f800215148d2829f052e15542a9854d053a0c24013817f080e315a0bfc633004e14bc0bf85dd03ea52dc36483e716a20454a2b916287cf1ba4099858516b20454679880882ff1c741aa826709c64e04112923302fe1a8a184c29d053e00042a2802707ce2e7a14ec0010a8a0a7c2a6829d29f21b24276429d8b160a7214fc30900020a5c9448545049b0a7c12644078b0a312a1f3c58517290a7e2c5829e84db09b450d898714a109b61368a3106de283219ccf6503563c3a150c5fd0bbd0a5e00085550aa6237414b80010a9a15142d091a502f60a843759007201e1a8c89792290192496401693da85430a5c00085550aa616844b586470bba15140fa817b0a8a46942a9894305422ea4381839f0706293424f42a188b210b42ca8cb913fa1a8c1c1849f017a0a2c134835b0d0e0a843d487f9091a26fc6b54309800215542a985a111961a3c38183a106ae00042d085530aaa232c3478703073e4ea414b948107050a5e000854d0e3e15a2140c69b170d083ea3c848321fe14020dcc1750d920b141a68f2d003e215c30691d8816f17a405b41638dde23a4234413b813a0eda04ac2c5022a4b8a000c64300024ea40b180010b620ebc8b986eb200e04ec04a84ab094e0d6c0dc884c812b52cc04a856883730f9c107803122a9058e0b1817a82d704cc20d4163a512) (ReplayFast.packedGroup 6 0x3a441c980151cfd00960018e9101163a4c1c980251cfd022e036802301b6049443f808b1cb5036e00380031d22015474580531cd2008c16a888306163a541c5838d002239fc06d81450026396c39187730d461f444ef940680270b540018e9100ae3a6c02a8e8b162e0bcc00988a51d05034e22289e8802b000c74880531cd2008c9988e5b00da01c4037806b0352060c74a8e73067623da003c0071cfe385c0368023002a049472d818f10fe0094749808b85ba3a04741402580063a440298e69070a06a474a401580060c8474840079c2e000c7488023000e396c8a282f305e20e5c12e400780063a4402a8393072e0e347498011051e065466788788007001c0018e5b00a639a40d680550252276c0a38e8b041a0c5a001c025035a015402981291d160834734814700ae3a6c035802100122c5c05a84d1002610b4045877b0fba04d400180150eae0eec0698e971cfe4db44f4408b800e015402981291d160834734814726510096003805500a604a4745820d1cd2015c74d80210012385c01c8b1700260094a7380d700220e541c78e93110606341ec8e72804b00e4003805500a604a4745820d1cd2051c004808b2655004e1f883f51d2e13bc750400780da008c16a815b1d06001c12c8e9305b2046a003c2d5004a056c74181ad00aa014c0948e8b041a39a40a380571d36385c01c80131cb6276c16c87791d26094400880d7000e4b34752415b85aa056a009c2d5002506b602b8e9b00a6144c734415b80da008c0ad40d382be03a40e9855b1d4502fe44e8247153500fe1fb818480230f747ac80111e0a00fc1ee8f5900223c146de81c103863a3c7cb83f7017e390c76680d3032a0ea2069c3dd1eb2004478281c11d1e02fc76680f703863e5c1c68f9325560a2c7c08305035a0e24069925487530e247ca43238dde1c247f4884c81a70b647ca401182b204bc7988011037624b474740ad84ba294c3cc40119f4200447cf85a3015900460088f0500a614bc00081592132034c0088f0500a614bc00085a5064647047988e4309223b346148389071a3e547c984b50ee21d8498743239e6236f41fb81bb1d1d034e0088f051b7a034c1fb8e8f12a606ec79840d380223c14029852f0002034c33c812f82064632069c01123823c12008c011015b0f747ac4011802200fe0db8f30802310847d08011255602643908ecd1b7a0fdc721812f0b4605ec292908d03ea06540e18f9506763e5a008cdbd07ee4de40088f9908e200fc1ea855b1f4100fe0088f99080a104401f844f26b500fe0088f99082216542d18f9f08424b1c7668f9d1b7a0fdc95593791c8619bc22c8491007e10b41d4403f8a1a050c50c4011876210bc00894d70b463e82008c42f1d9a050c2088f9d07fa16546de843b00220fdc72184911f42168c1918f9e802310447ce842f1d9a050c21d83fd07f200fc025859501a6123c9ec87f50fe6081c3b787d918820efc1dd82d503ca00447bb80ad03da390c017920a887711649bc84611d1d10be1f4842183823a3a1fec42d085e0ff2208c5a51f410ff69138e4287d303f484b40bf838206dc7478f3125564de405f872087bb0f740d58f0487bb06bc0d28e8f1e62040c8aa8099038e153c0bb43d982f205ec0849186864714343b3422f845e231a15ec15508210a760e881cf010d08ae25882bc81cb1514377829d204a1ab4672870d01ca1a3425784b106b503961918545053a1c3411586ef204a1ab467283290002243407243238a8a0c8a14ec64305390a9e31d85b71e590a7614e82770ad21514a8685f50bee17bc45c85ad120e439a14ec6ef04ee22f4a728951098e1b54377854502c2437a13bc601095209dc37b85b110f652f413b86ef054d09de14e84a90b6209dc14e83238b0221ea13bc4a9064652f413b843b117a0fdc1f48942864712a42d4829d84ee18042fb85f50aaa27b437e88bd082612a41919367197a1a8c14e817a864752f42a282a7a12a250a152c0530d4509de13b82a5054e21ea18dcaf306e62e12153c277297a42542c08942854b12a42d842778c0212a415385450dee422447d894281cb1c341cb85b2815f145c28a84cd099e151c377854901ca006c2a2853f0a06116423a861708423fb41e485631fb63e847ea8fcf1e3626cc1fe80df015600fc3f187eb219602bc10380670286051c7738faf06464f5a057c5490a8e14fc02889ed1426394c0718933015d09d621c83d8840704e457341299d160c14734401d82520e2c375801d21e6457446e401d8c8600741ee82c702520e2c1bf837d071e0a641b2857d040609dc11991e30f8e411c13a831b054a401c14b8ff50d42127a152c2a5102e1b9c8b9900718750c6e18d9007187d0c6e80384db0a8a0c6a26dd00700021a8418dc585185909de101837f0c8609dc80384f884ef0074101817506ca0dfc1c5812907ba15f41638277054a161457f911b05720adc5778a130c5e47145604277840604a41bf837d071e0a5c35085ad004e15542a988cb0b0a2c0a101c365071e0df41bf838b025200741ee857d0c860b1c1018b0d15ea2c1c36482970d422bf437484c104ee009c2aa855311962c2a13bd00715da190c5868299238a1c342d98abf0bce0aec240834d1616182c2ff864f04ed080e1b2838f06fe0e2c094801d07ba15f4321831b040605fc15d82b9056e)) (q (ReplayFast.packedGroup 6 0x1b3433984d4831f15cc1978c9d10aa30420bcc92b100902e607384ca813f05e4572809f180a063c2a0911b17e202e494b837d175a2de48b98bff1072000a0c7c18f013e401c602418f8b1e2fc20bcc18f013f027c3218c0302f22cdc93b88571fca07820bcc643180605e4572809f236a2eb40fd927b10ae3f94a928b7883f7190c60186c717f907861138b7882f3027c3218c0302f22cdc365828116f20a5c9d6417983c2027c3218c030c6607ec2f3826905662eb40bc873885671b5c37683210e161c74164801508d248dc47785e30a3e0eb20fdcb7903f62eb41b78269013e1b8c3218c03123629520fdc1fb16f2190c00a8c0303c641d4436882527822ff20fdc09f166e2de483a88690c861d1c601887714a907865ff81fb03c10a5e1a88a5485030dd45bc41fb97fe027c2f48bfc83c321ac5bc418fa02a301204fc09f180a401c645409f813e3004072859117ed027e04f832e82f30d3c52a409f8ae6000a049c1a30d1a16cc16082bf00a5018e18891c48007190c049800306be018a049c003013e31545df949f01263ef204fc7330127190c2b286430126315c62a8003177e05fc0d18b8714ee07ec629409398aa000c0bf86eb0b46470c031c18f170d000e53b800306420d5c1648ff927da4b1c5da9233239604ac89b40038006190c62a4003968e0d440318c5706ae4eec1be835700062bd483b866b0cca480c60d914118a208145c380b903e63a12031cb470c8631543658c5500062bd4031828117f1000e001901518ad000e5c3809f18a605e41bd9087228641940018093013207820bcc37706920d641aa8c5510822d1a04fc357013e0b448a1409f8cc60dec84382b3013e05e20c7cc55168e1b2c5df834d031e315c371836b06ce511c62980e50346311c14b858d292e306a0c7cc55168e0d341b4901515ea47b485288632a69018e3238b8700c60cbc3218c5507522d1c53b856506a2063c2bf8c56831f0d5c1be818f1f620dcc57a43a9a3160d9c62b40638c7a018c62b907906fa4d1c623858f1835018e62a823d0e3a2e1c0318b470d9629dc1a88377275a314c23c94fa80c74fb462a8b8700c603f49c04063a7da45ec62786c706ca05e4049806328c2314a1b3c57f065d0d6e11987c480330f8c00c43378c42186407383c0862f0dec8da817d855201dc1fb80ac815f131c36a90ed02c205f2001c003015d0a76001829c81eb000c07a413b800604ea177c00305dd058e0018162852f000c14b40978006025a000c003000105fe001817e85e3000c4cb42cf80061782158c003141d0a960018a1284e7000c491425b800610da12cc00304b509460018c088407000c21141f1800626620d6c00312ad068e001887a832b000c3b440458006011205dc003017505de001891482bb000c419410d80062442084c0031219041e0018902810f000c9964071800623f2037c003212101b600188f080d7000c15840578006238a02ac00311b9014e00188d880a3000c4694035800600d2011c003010d00861ad800380aa255402b8051272e014c0358023004201c41f380b5000605e43519347071e0e24131400380ae014c001852500da26e42c589a480db16442c289d080ab015c02980030a4a01542c2858f12e101564b685891349000e028805300062514351400380aa01ac001806d00ae014402981d30b4e168c9d0854d0c8611dc23e806f239e0c449448365136228044ca891f28c612f2037c05100ae11dc0c08980800701c4028800300de014c08385a50fad041e03893a901ca015c0288fef0e8a11f44c040f3821a0be2045c6390329015602a8643114d015602a88ad0b162252038c06d00d6014402981d3021501be4a280510549015603888a10de2227c036806b00aa008c010805100a6220c03784a703e603cc1b2801d06fa05dc04581d3136d022e44386f1113e07cc450865f0e3601ac02a805310b252fc44984c909c604cc7138f011dda125404540f3a68e33d2037c65f0de2014403782b306fe4522038c6710de2227c035805500e203cc44c90151106129c0f98107110e41dc335888b0976121c7c641078de2227c80a84a7110607cc079806d00d601541b386591f1221fc00e91c503a62c0413340f381e6221c18886eb00da01ac0378071202a470c44184a70cb221f2079d00711161bac02881f10172000a076c37b071e4aac5298a7508f502be0848d0102ed01767b281a51e7100662a286f50cce505c8f8841720d6088c057948b02ba021c2f786fd0a7e03b424e80191fee49c44dd84270852041c1e781a3006a0b3c02e40ed88ea189c25140afa3e2105c83582230dea199ca0b81ad010e006c05780f3003203b4497939704c506b628b8f74815f1ab4057847681170b1c139808b2141068e36b8903066d0656261841d0ffd063e1bf8239055219b412f40839eb60694799407f80fe020c04282028307068c150415b86e20db4574414781c601920a2c6a3238210aa09ad22b0a4d04a68b9911b13d5046e209851d2349036e29f802681a74674587408b8bce259a012c1151d9100561aa82c91991004e0fc8948800f05648e08139059a0be2001c0031d22014c734806b0046008400380b5004a0054749808b1cfe05140c88e5b1d46451406980128117000c74880551d16014c7348397071a004474a828f199e22ca00ac0250006) (ReplayFast.packedGroup 6 0x17e1bd91b50e3a0d5c0be4015951228dc3218a8f06420d7c36b86c700be1c748da8015107a129c0f1881d0afe2a2c54386ed04e6256c1f0405f8c862a3c3638a47292a28da01ec5a50001007e156823928b1005e00b801f04ee22f413d4033a4324b942d8401f8066130c4a780170e2a00f402f808b0c8e190c00f8bef19622c8c38e823d175602dc657902f1889007e0198643002e191c045805f007a253c31b801f047a0d5c96f93bb244a0294047856527c61c74261871525062ad45528a41016e2ac481794ac811f08f438e86370c8e130c38a808f06a24a0c55a8a41016e0242047c357047a1c7432384c30e2a3cb442e88610f0a023c52082c3237e0246558902f048d023e08a819d1daa071c0bf401f8c86294420388df022a458c00f8861083e15cc3c28bbd17c6065c24c841b038e268a045c64300be00f401984c3002e022c5f68bef0c62101c3238a5111be04548b1916d003e15cc43083b1083e2f8c3c28bbd09320bf2045c0170c8e0dec1ab82a9140a0e6202fc05f007a2cd438e80170b12125c5a1405f807a2cd400b857316be08f41ab93bb244a02c498b85890b0a2d0c5a884990dde151419988eb0206484201ec033007a28bc55a86310c8606e455b403d8066190c01e8b67196218dc0dc403d80660cac3218573007a1cf400b864702ea130c4a7805f16d254e4162808b0efe1fec0cd819709b202940e3852f00024fc4622408b901a12e4a04811280bf18c40ba894f1e5a007c42b860d097225fca82403d96be328c6528631037100ce00b803318d652bc2b9832e806700cc5e48b4f0c6e2a0c8b1885709721a445c640338c8631ac31b871d169e005c323823d1506458c42f904f0b12308c24b8479205e2bec6348c650bd2072a00bc01700be179c0198c690f3e19841514033802e017c2f385e918ca161462591f10545005e01983b90986005c045803d14a22674203940d0ff500f601983b9083a130c04586cf047a00f44098811102a20943ef886123aa023c26e82dd0ba6024455b403d8066017c01e93e481230d743229112807b179c0b88963017e07d48f88ab10bd2039455a40338986005c02f85e701162ec438e823d006616fc5308171012216242ac858517ea106460584ad23e200f2048c81510c2458c048403d982617a460a4033811600cc53084c322da0242019c6370121005e02f808b002e170c01987fb007a3014530808f8986267201ec03310ae1fec3f6805f002e170c04581e50b8200f40f182c50d9e107413c8111098648044ce8875029e135421880d905ba100c455875121964c3c054808f280504462f38a8318d6480405281110f92205446485731896210c63041118c8a1a7c118836304c900ce0198111011500ce045805f06560b1400b803d0b8207942e18033101a501432184c3083a1b3c2da87151156237c55b906910be21743f787df086248040a784d50802165c06c8505247900ce25c880d180a298434f860d0225005e0ad860d002e20340198c0514c2044e26194268067005c0ad860d0c06022c16286cf022220342da871509860ee4019885523aa219ca02875903c2209c28587f1100210c40a780d902f2275a088c4b9101a2a0c1a593cb11e9005e0ad8235046e180c04582c500be1b3c40f877f0f5607642e5836123aa0ed41d98a83133e05cc1a582e505be044c088821b002e06643a7415b81160b14367815b0986131404f8c4b042a1eac42b8279150631ac0b9834b05be0c4c562818e842b056c261808b09721a7c541415b82b6022c40f81d923aa08545414279869a0a9a10ad48d21521a7a0ecc7ab058a3014530834b2a3d056e04584b90d3e298404584b90d3e20347b08a828123190c60b405f80be0764318808b0b6a02440ad858917ea19bc1ab85ae82b729840b88c05022a2ec40bd81b9182e1c6433886d309ee3ada048ca6102e230142618ae90ca202445d8834b02b608cc3689419101e02543d5879b035e0b8413c830716f50246321823d14c2301408a8c170ad20d441ab92df1da9017e2c2808b03b20244261886f0b8a1b3c20e805f01b212241ff901b103e20349f288271002053c1dc899d011a14dc96188048123076404580910c8631aa048ca8302e21c7ca8e898d0ad2217c25f84c50ffa15cc2c48c4b184608546328c61189618c4a58856b0121085600c8cd683b307646348641057616242b98c23209231820ecc1d9182a08542c482bb29362fd210ac1d90ae630420ecd01b104e200443a864329fe54e2045cb3b169e022c80d881f101a0852045cb3b01162d3c0ec8813042b20a49f241d98bce2d3c4a78639077210744828909104a1fbc8ea84312402085406c84010526023c0ec87910f261d443af814f01521fec406947285272d3c1dc86390fde480420e843101b212042ca894f120a24242da85610c6a192422f8b67092636942e487f316d2432c458814f0ff6203498793cc829f130c1dc8875029e1352045cb4f05662cec5af856f1686130c4a7808b0b8a120414985e7115e2d9c3078b6885672cec5a78b5f129e0ee420e852f0a622d443778597115e15d44628b6885272d7c2448b3a84f709ec0e441778b1615fc64340bd82ee129405e82b5206e0a4a14bc29715b6161456e4297852e2b8c56e86f3200a162456b42978b162b72140c539094d07ee905882083c3)))) (q (q (q (ReplayFast.packedGroup 6 0x3edc1fa896901b63eec0528fb7019a3b5c0338f0b0fea010c7b1819f1e6e341c0d48fb3091600440a080ae80873ef40218fb90b4a0202021c0b900863cda05cc067036e3c2a021c48101b63eec0528fb707ea04d40338113091e124c021852508ee0054955908d03e9029606d8fbb019a3b5c09a80b91f7a510c26880671e1603dc9ad842d087a112c7dc8e4b07fe032408b82d5014a06dc79b81190ebe1fd49ba848f1d2611649bc411981b63eec0338f0b019a3b5c0a18968814b036c05240c981b63eec06681350172510c76b8fbd09a24d6c21e8fb907fe019c78581430eea202c29b40b981b63eec0338f0b019a3b5c07b81431bba4c9408c83ff07f6100c1fa80fb0ed63ee47da8fbf1f6e10fc3bb846b13b603247c2830b060a3ecc7d180b905e2341a09ac0db00ce233a06dc0db0269050610582111f0a27647bd40db81b603e60338f0b01f205040adc067287501d60668ddd07ee01d20a4c1c31f65033609a80cd1f72057c0ab8fbc819b019c78581531f7a04d407e925f00ce233c09a815f02b6074c0718e93258e13cc7da8c2f1c96019c78580fd24be3eec0a484d10199056e0338f0b026a03f492f8fbb02924b1c2798fb509a20fa42ad88cf1d26489c0668e4a82af169488c40cd819a165c2308a0882a706dc79b413580ce3c2c07cc1ab1ec50376376935281b3054c06e8a18819f03540678e4a80cf019c7b19445034a3cdc8ab829e80cf47040338e93037604d2033c0671dae37741fb8ce90269019e033920f0a063eec06c8fb907fe165c76b812f1e6e03e49929443037a3ecc1c68322829f10349b4414b88da3eda06cc0d902b24462033c06701b7168c7de406782b244648d2851b1f6e3ee422d83f3025e013c28e85031bba435c8e08031020a3b5c01d814b071e004406f814f1f6a02ac3f5838d1f46036c0a68066829f0f1c9ed414b9e6e06f47d9414181c6350206dcfa3041a085c1098f851f2a036c7bd4135825e3cda081cfa30426040c7bd40a59f7a000405240cf81ba033c7de8fb926063a4a081cfa31bba083410b821b1f0a3e547df824b0062040a089c45908ba4de47494111859a0bda081d4a12632092c166812105f103ee1fa83fb1f6e0e9c7da40db81f6036c1cb8fa281f7089407d80fd252609fc13e81be81b70c4c014803103b6089412881ec81b316947de40c9874e11ac21f933b0bb2077c1d583b6816708b40374051843e0142057c1430076012c1fa8dac8143467483f815926de4632045c4c709ea4704080813480934ea432180491912446c2c48c3e8093022c13486f30e360f5c02486d5098e036c88d90ed00f220c41938329015e0584251856721be11242fc8665214e41dc06480a1071a1a8a024c3d70c66022c040832f0e5a012488d928928710126319808b04d20204059832f0aca1cb45e9837d214e45e45cb8049190902ce88d863301161bcc38d86d5098e036c8768079238a0ca40b08b9716a6128c86f855d13a62f4c94885d680930814024408ba242022c37990891625022e04586f3201e2c1c14b858906fa11cc577408b8116190c80a8b14811702048b986f3201e0d3c0b791cf22360d94568915323520b9c85288630e55020605980d91496040c253823318da029451d80810f8e413c04586f30dae0c8438385e722e6118c54f4103a02a31b2059c0d912ed022e0458a86814b036452580a50166129a052d015014a289c36580d90c861d4c5258103154902ce51380a50166196c55041038bf628ea06cc0a501662a849448aa501b245ec51386cb09da28ea06cd289154a02cc550864d14761b8c1b2905510d21d1c9d580a48167036405984a681b351ac552871b041d02cea358aa5016645cc54f40b38166292ca358aa514760364543911b14d2052c54940d9858e0da432f813309561eda059d46b25522a92058c73712c501ae03582390c8e338c12f80b303d6008a031c54505dd010e05f804301b6018c06c86d50dd61c6c8a787050162131c0b0812881b314448eb81f1000202de1c691ce8163163c0a040438c8610b42b4806300863f6c80a84a7223a4452031c0d900c629cc05b80b123a2287c36584ed146902c60318a730162299205bc95900c710b43388063096629a42af871f0acd018e0318671062245cc05b81030daa131c0fb89ea82071c7c44240b7885a16a42d680f103fe055c17193072892298a031c043085a19c4532802700c645cc05b85a90b5a03c417184b7082a475c535913b14c502de0bf85a51fb214342848f191fa64a5401883ec80c729942bc8a68808712140218a7300c64a245214063890a010c5399015094e28d4081842d127e19640318a1e8087121408180b70086215c7f282271469010e0218a1e816f121405b8a65085a474449f4103890a03663218a70816f1214058c58314cd02963218aa281232ab400b8a9a811f1c1c38482290aaa0a7402a83a081171614549401581162a3400a93a91521022e3218a8f0c6600545488027148e022c25391c51446157451b408ba02a2a4200ac643002a2a34045827726ba2a1c2bd8a6481172a3c00a8a8d0a82022c253863b055a08e4320866315121b1c3a68f1f117a2a2c29486df0ca6098c00f834906be0bfc3a483652921022e54486c7002a2a34523836f0c820aec78f90711515005600a8a23148e190c54788cd146d) (ReplayFast.packedGroup 6 0xde0b3801901d208f49448037068a489c69f82410a8a153483293db2126250a01bc01901d208f401b838d242e07749a240378d6e1abc94480190e3a00dc2a285530b4e023c1fb8447128500de0878019803201c401b825c8033006403893bb01a5006612e807105fe00640a9823d14ea294c2a285550aa600dc14e81d100ae08a41678117068a41940578942806f0e849dd88ec803300dc11e825d03ba0cfc1c6823d04ba00dc0ee8345003204ec37f882b08a6020201bc25d0e1a08a4038899a80330064386825d047a00dc0ee8b1e806f0064386825d047a338ca2a815303ba08f41a2915705de12cc01b8948803309741148415047a51542fc815319c629d40389239067e006414e938e80330bbc2598019129103b60bb8ca280e3099c19082c90dae1c7403880f30e1101c69f691b525564e04963917b04ba0c840f58153047a51546718a7514a61bb4038815b01da0722038d0ed225a01c44a1415b934211fc259415394a60df4a259186829f189c30e81ad08e9052e41e814985b20462084c1a3027612c425780208127068c194832701260424381813a81270ca4084809282834fdc1e2840d0b5104d6321854d04ee15a2093c0df01ae393a090c5730101046608c8a2f0b16289208cca25023216145114119a236287c2c48a24809f0c8415d835f0742036c0f481a3275209a41c1823f0592057c1a2911914790136027804d1f15045e35787b281b3167406c41138e2e1fa206ec51901b9040e0b3843481cf18a419b403d8b4200f200cd1f120d6088c1f180190cce11fc14581fd0dea407c03d900881b70e64017839a819f0134135407f85d60bb2038c6fb1091019e1af827280b714fc27240558c5611ec0e4402f82da016c1ca806700aa03bc1c78065005e0aa40c1817b01cd00be32180ef00aa0194038839500ce00bc1cb838f107a0aa47f380b300fe2eac1a88b2881673c3c0e08e9480ff0de456983511215016e0178a41005e0154479402f805e057c02a91e6805f0e541cb838f00fe00bc958805b13820aa44e4405b825e044a017c2a90c8601fc1cb838f1f4a0e5402180b300fe016c02a8395072e0e3c017810305b22cc416c857f166a429c80b91af177100be02d80b300fe0e3c16380cf01b607bc91b89c91efa00bc0ea918d1e1e045c3b8879524d5036e16c814d1f12036c106812f1e7212d43b987bf0639045e16c8299096a1c4c806834f0f8e0aec4ff8b64819f01fc1ca8397071e040a059c07f072a0e5c1c780b30c86033c14081038366001c06d40b380fe0e5c1c78fa480ff0e540778397071e01fc15480b30086040c097918d0052041406083411f063ccc748832d04e20a5a081c38f072e0e5403f82a901662b0c78340b39392405c95890a719a60a8203fc2a900b601fc16c80ce80ff0c041818395072e0e3c03f823f2562242c4e48373158e480c0978f0280ff0da41b9829680b7016c038c05501de223202dc38f1db23aac1cb84e080ab073c02a807f055203bc1cb838f239e0adc029816923d6060c88880ef00a61c3403880b3118e3e9476c8fc71f823f0c7e2815509a6016a06dc0db1e1d01fe1c7805500fe53540e7812501de0aa401480c1001606fa03fc397225a01fc15b829d0a960e5439880550552073c077838f0166231c0bd83cd203e1cfc08181f480ff0adc1548395071e03bc7f3829d0a96073c8c386af0d6e1b04168908309fa46642d289e100fe11dc4a1411386820b448c64103808614f407340fb82f6293a073cf3903163b6202ac055039e0e541cb80e701f60e3c8db8397072a015415481cf01de040c003818319820304014812705f2279408986c10d6e2b3445441138306001c0fa8cc1018200a40938cc28207040ca1540fb871e0e5c1ca8007055203ea081c12704a60442073d233107a05ea02ac397072a0154073812105520e3c8e08b11236e03dc0c180fba68e3fd40df40f79e1e06dc79c40e78dae0be4360878f0b4613f202ac1cf01de0e5c05980550a961c3206dc3051f11016e1d2805a819f0e54021406180c20ac4029870c819b29242c2858b14a2162400a86f3135d032609c813d099e041426f40c38202096c1f0407580ea384c1fb40759e8a01d421240b988de0a2419b8466815f169ca704075815e0b4c1c491c1036e01d2057c2d3238206d2055c01b238d01d603a8e28814b105c4b04075831a3c22021c04300ce033c7b1406782b637741fb80431c96035c7ca80671e160e3c0a4404382b6010c2ca80db1f7637742cb8fb900ea0fbc1fa814b018501d606d8fbb0086165c7dc80e71f7a16647b18067119e165478580cd1dae050c01d804b1bba02942689443081a10f40a7807501864d6c1d1874f08b2559c7db40a581b63eec02185971f723ef42cc8f6300ce233c052845908da3edc05783d301560e8c95e8fb4815f036c03388cf1f763c2c0668ed702861f844018534814b019c785937902a501d6206820702060594011404381b6019c46780af0086019c05280751a0d029603380a51e1502be02180af01b63eec0338f0b019a3b5c0a1803b009648f47d180db1f76019c78580cd1dae050c0818fb5288614cc40188050eee1db44ed831524b902be06d8fbb019a0ffc1fd840301f63ee47da8fbf26c6278c21e85f2814b0e340a4404381b63eec0338f0b019a3b5c0a18135014a)) (q (ReplayFast.packedGroup 6 0xdfc0358579010101fe28085791316197c04082690e36140c2c7858522e601fc533404f80d61514053401f8126007c04093a9039615c40f0401fa752033400f84a704da013c3dd8118803f007c00a8663117a52242fa85f70bde1904a3c848305560eac01082a51099007e9d4809f155a18dc52088bd019a02ec253801f0642176c8c093a90bde2ac42f386630a060aec42f885d209e019432a90f3017a29ca00fc637019a046493c8823003d02ee027855d0231027e04985770101024e06680e504ee00540d1813505764ea4080809307420d2405d81db013e29848298a328177068c15d81350202024c1d08349275203bc31d80bb0d8e3cb442e80650b06163451c90532936298a05dd3a9017603fc55641018a9a0424a7240ff8576068c09a809314f60e841a4905281df4ea438b81cb03be1b8416381ab01fe04240c380ee81ff14bc2a6832503b903be2da827703b60424386914f0bce4f7c0ee401f803e4f0ca4440eb810215cc0f040e98b0a078206ec58b03c1031636b811a81870e04035409d859a0b2c08383a7040501ae895881b268e4a5c0358211252e0824035d297004e4d1c05b92970e7e0274035817a816f04049068000814f066c177409d823a483c0df408d9f4a4a3c7874085873a4aac522407f8c8208ac1e0818e80d71adc1be91ea803f198c320823928f214a400f4069809e4ff2032ca41150613040e586c9022616d45564051810215cc54d40458ae6328a018c0a700d100b601884eb005a03a427880ef008a384c03f4045806215344bc4031805a07447ff402d82be01942a68553005a04b43cb939b04b20d7c088402d80ca068c032854d0b461e5c01885a70aa6057c81e80ff010a0504062802d00d6065402880450dda037418689bd14b501ae0358c791c260f3a042c3c908ad01ae4de8a5c806702343c4402d80ca0494017802d0b4e168c01980db010e0bcc12c840f29ed00ce09285a30b4e00bc016838d0066040c27780530f2e4b9498281108067014c0af8125005e00b432385a30b4e0214019806b29264b9410e84ef27ba521a019c02f0c8e00dc1c685a30b4e0e0c38d9173202203ac019854d25c900ce32386d7047607ac12e8b09018500b6019922705d213ac0168064806704946df8033147a2fa2019c15f1a820904019854b0046049404e822904b902761208dbf18f2350412080330a9609046df80b7049a45cc80a809d241902de0c080b70499060610880f3030100ce6df815f24661e5c0188e1300ea00cc37b80dd0d1a31e40c08477042330cc2c28c2a841f0c8406d41258482049495b8f4500ea19f2092c15f186d040e656937e81e30b5416d80871f5d00b69a580f1005a4c1c174893c81e34d2c95b80f105d21a8a078c02d256e02d678d81b71e8900b629d85a90b5a03c408180b5005a00a409286d7257645a20dcc1b10b0a06e2105c19b252d08262c7858918dd07fe043807083fb090c8be41f78a424a6427f40a3848a028a0e6c643039907c63218208812f190c04b41ef8c862c820f6c6430a7107a63218ba683cb190c1ef41e38c861d4a0f0c6431531077e3218a3e83bb190c54041db8c86297a0ecc64317b1072e3218ab68373190c63e41b58c86310a0d9c643196106c63218c94835b190c5ab41ab8c862aaa0d4c6430b9d067e10c85ec80bb01740d881bd1e4d067632185670ad214ec000419b8a8a45cc88d86f3039e0e3480f90ef0e1a20648c641999e8a06ec75140a582ce0292080d11d241a16ca019c0330f2e1b5c0804197810e1bbca7240c788ee146c08540b98172031a0adc15b197d064e5398ab107a22a420c7c4a11db6536c7f74135826a00020c5d24707d612bc346417d86ae023c1774179838606c477d4173825e490417740478e4a1c9c34a86970c06011c19a416d882a03c401141698dda178a0b2c143079505862c58a3882b71d0c22289ee823f3f241378ea2812b05bc04a41178a9a0bba05dc585173101f6042807d05f6008c05d811e815f3aa40d38e58815b0314593407183a202b42cf814f071a0e4c017816527ce090c08b80af00e102b6017839303a20e341908de7015a0fdc03b84a7148a088420540ad815a09745298781094e48dc5758a4482a73b6416e8f7c829f1d2c0c94117a7ce090c9e9410f851e2914253403f807e1a8a086d1c118ed03ce1f591731285021e0b2808681a700bc0084017992e005c65440b7a2e6446c505408f805e015a043c02b072600bc02b817a8057023c0748af9064e03cc117802b07ee053c914402b87260e3401780b700564e443a0402b805e0e34015828f0c863ff408680d28057023c07480f3064e021c1c9802f005617c495c40b785fe190c1c9838d1ffa00bc05b8043051e043629e848d0a7103ce321808f01e60c9c1c98af9005e04341c980e915f20e347fe80430e52043c4168c78821f1ca465b818b126904360748157021a02d40148125149d03ce04781a315f1023e1938393011e190c1c6802f01e6043c0698a53242e1d0429e8cc2821f4a6c8a240f3872600bc12e40d38726010a057c07d0611023e017838d015901c6017838d256207f41008243210e0a549bc80e307b6008a02bc019047a00dc02b80e9268a01c4958917b11da036a038c019047a00dc02b80e9268a0e343868229067a26447fc899a80af0d0c1a2838d02d1) (ReplayFast.packedGroup 6 0x2f145ef804f80422f32016c0030b0a15cc020804f006e09348e8802c809f01fc05440418b16000a00bc0731e9232a2001c003002e0932001c00d0006013c643854d002e31bc5cd8511200e0c4c619809517ae030c58580b7008102560278c87001a000c288831300d60d9400b8c6f173604cc3748073058e0c3c3d88ff10d222a5a027c5c7002f2a5c0278017001a000c29f9289012a321c0cb82ee812b15fc64b404f802e003400184c70dde11a200bcbd7002e01cc1a78a96802f005c42b84b9152e2f5c03986911735005e0398f49191900360068595002e00da016c07323762ad200bc00d002e15cc2e34017819600360168017001a013c637400d812a0034027807317020a445eb409580fe02d2027c585016a01ac1b2801700e62a3403f837f179a2c0c1a7835a805b005c1264025805a0e8200bc0b51702013c0398017192e2a5c1bb802517ae018c8e8834f038e02545aa4025816a005c5c0871d01aa0d5c11e80bb27762c2c8b28205192207cc8e88a9709a201cc5aa92df06a2009206ac017009e325c2c98c32802f02d402784d123a2162c00b404f809e02d2060c063002902ee1ab8316816b321c2c280ed0153012463a40898d621c2203ec07d02d901ce0d881b90b12162c0d9911b0369019e0bf81cc805b036c00ec07300ce00741c3802d09160a0c1e18ff50052026c1f2813f0e3a0d1412a8285138900b60178387008602d40728073055200741c5802d23820e0c0a58ec0805b06bc05a8067055248dc745820d04a6385c0178ab31cfe054407283870086022472d82d9246a00b2044d1c100e700bc15482b9026d019e07280b5070e010c1c5802f01d20cac0398067011202a40a880bb0182052476240c1a382069c77f40bb80860b5c10983530d121f32054c0431d060b5c1a987cd0f2603c487a81d528f63a2a044c0431e9e0b5c1a987cd0f2603c487a81d528f63d4a033c0e9071601cc19582b90552039405a838700860074017848b018202ec0338089015203bc7a780d51c7d02a60548f4f034a3caa054c2d706a61f343e787930ec243d40548e4081e30b5c10981e681df0b5c08c40e9855200741c140e5870e00bc0728185109e02ec8e086a281cb122c1c3802f01ca114c4a9802f02150396017848b2382042a05dc283262d02d61c5802f1eb6020c0d7848b1d2102c606d8045073d029e052815903a6038c2908198814b148405a408d923a3ce203ac0750712470449080f680eb010c015c3f7069200ac1f48184805702341fb802b07d206dc719402b81c6051c01183e90b2a00bc046804b07ee00e40c680750b4a00ac7998f41092200447a18155042e0ffc28683bd21b6134413480770f2d025e9e380c08057057c017834900560bcc12e408da3820fdc1f48e2b031a3bd2042d399073901e6071918d00ef00a40604045805e0e1c02e8387005e0114029c0510d3901161c3802f00c900de0bb8045192d00b63dc831c8047074402982070346168c01b8545002a384c01685a7005e008c0088faf1dce053403b8c79014a1bdc37e82291f1e141c7bf81d71e3603c4182831880ef008c2d18faf005a3b9c0a6803b0b4e3f6c2a985951d963f5407990070499016603a8198809b07147394037805e00da011c0230b4600bc0e8838d072601ac0ff807104b2150c016803701f5008e6bc839301f202c403b816723ce004403c802d0e060e34189870106420c9c04f80970046244c1f7840f159201640b48085009a4c5c7f38127035202347e587ad1db240747e181430b9a067a042d20f00221a341898a45010a029c33a8f9106162b544938ad080b348dc9c88058812f038c08c810f0b3e48dc04b40b180f2009c1c690a700ee1c0c0b391e70d1a1d04335920d0812029e907919f1702291458d816b160502160468fc51f963b64025816480f301e436b80770726059c8f38703071a029c04280b1214e446c8cf920d148902c62fe80b0810b05748de919f010902c60b391e700221a346f38fc51f961eb408d80df080208645c08f0f0096479c00881311a7e230c72640a780221b5c3469297014e379c7e28fcb0f5a046c06f840104322e0446888d51e1e04c489f40a78dae060c38e91bd207e0b2428f92ab272e1d145658377063501e604380770e06059c8f3838d1a82038c03c84a70022148408f407782ce24b41c6839300ed027e1908086812f054c021403786ae00da049c0970b5901fe1be806a80cf09f48209257070501960bc833880a3026483e402180d614ec0534015801a005200dc00d002a006c010800d002a4744058401b8dde014438d91c50a7e006c2ed834722e60c7ca9f405180d2007a010c00d002a4744028400d8b2201fc05d859100fe140c0068a41241e04cc03f8591080e05ec77a400d8b2a01fc2c881cb0a0603340bf80650576024ca4d809f04ee04ac520819303163d9c7cd8a59095e12c408c855d004200347d4406580fe164455a81170b2201fc032864b01ca019c558406580fe053c2c88a41019a01943ce80e506be019c1338ab105320aa425381f320a103962c8807f1506053c52081cb019a07bca0d40bd81b601c41ce40bb8ada020204fc2bb0d1a007c0d186f70275024e376801e80ff140c066807f012640542a884a702320db4a9081de8127033404984a700fe03a431983690a06154484f81188127))) (q (q (ReplayFast.packedGroup 6 0x1061bd809680630e241c68b09000e2402015cf411e66010c00c80011ce607042308ef52382483c064846505f23adc23b82d9167e162c5a1400f9e8a00041c6802f006200040178029007a00ec0088f4101be0e2402180231e8607440e785950056003a01dcf41019a0042015c6d7003200048e083e109ce3bd40458469038200540158e72801f0e34799802f0022085c1c482f51d6e0c7c9a48007007601bc79e8ef51e76134c0074031801a001200ccc73000200a435886a900460e34384400197aa00a417780010d4600a403191a4800300048e083ae800300640008029007a1a8200cc001134600a2000c3f7000200140188cb9004e0062018c0310052469409d40318002001414d8057008201541bd803080ab00a401e852a8083481465c40018052000402085ab07ee212c00a82c900aa32e405c861927d5015600083f7109600548da80308083000436b811b0a5500061d78029018a0002014c05b00aa010402c805d00c200a48e0806700e204744a4852109fe001436b84c721be11440fb8439013a028c1c1407180b6148427f805d00c2015400286d700b201048e089490392131c86f84510a46112404e809b0509019e02d852100ba018402a800500b201048e086d70252155a02ec061005201648e0805d034213fc2908067079a020421e86fe80cf1ad40308055000a1b5c0148059238207dc143405d80b201740308055005201048e083f708aa1ad435b80050dae020400a84df07060a3426b84ff04ea148202ec02900b9018602a80050dae0164020811a80ab009c02a405b8052270a02ad289005225240fc8521197e258a014c059233a41fc0ac80a1120e00a49448027027204141a2862100a900a602c8159014e010400286d700521ad4263850e8053016402080a702b202848ce907f120e00a40024007871a0e24003402980b61b5c8e089490392031423b919509fa04e423284ff0052027202dc6d70191010638e86bb000a019c020805b014d0106653871b0392019c236806709021c6c35d86b112c62524291806100820abc27481e902b5019e38d86270c3a1c7402c859b12ee35244a481c90a0611643de84750a3635340508d3701b210b4030c4ff1c25016e36b91191b7e048c27e84fb087a13fa02cc0a5126e252403b85512512001202bc6210c5607f412180e708e9012609794d3231900de81394d50a9d009e1af80268037006c002402786ae001200bc38301b60d7c002400d86ae015c0124009832202ba002c17b00e6010c00680090112033c0308257002e016429084ff0896009c1fb86a3023a002c1c28ba900b60012013c08917a9005e04480cf002e2f541fb40178112033c004802700c20434351400d8012022406780b7001a009c065824f002e4d2c0d04017804e005c22080950391009e22284fe801b002403d807f00920722004c08900b20024000803d004e00343818036801b009c02c80890002177401e8061001a2ea2013c009072202ea006c00900b202243818000801302245ea808900b200940678257073e00f400480b500fe0e0a004c08900b200940678257007a0fdc06881450002020c0088217029a0024013806680130164030803d011200042ee8947001200ec3518595019e003428d819d018e1d14216844b00e24f640b783f91e75033e030808908aa022400583ae819b24c401b40cb811232fc030408980e6010c04483890187030c73981bd1d29030e0dd81c51e710226030808700b2038c120808907ee1c3403980430712034c03a8cc3139a06240de81c302aa3adc7198ef50076035c0ac8157056254cc1ff80cf1e5e088c930820081131aa4044405980b20182060c08701b502ee021807380c201cc0f28589018101ce0398061017603340f1407380c20304039858903c901ce03080cb00e6030c07a91a703c5032e06581e300c203362b980c081970184061806b06fe01cc80381ed03ca483442840c383de01842c580c1818223fc0d640c186a20d2c0ec407382de05c40f88351165d01c6595811517650186030801e80d301cc00a4061802a033408c80690182030c105834d0dde29bc32d8857094e07440e780711fca0184a72809106e241bc13040c38cb6129c80a8962818301a400a81e101d6082c2c581ca80d303040408119019a0054075857f0cb6129c2b991211535007e00a86ef003d0076011817c8033007400c400380d2000a00fc01f000502eea4e8002816f0aec00140b5a8f2000a00bc017000502a62568002812b185400140218042000a049d4850005023e41b800280ff52ec001407b8f6a000a03bd3a9000501ce42c8002809f22f400140498cc2000a023c5f70005010624d8002806f1a340014031827a04fc03d8076802f1c6c00b402d86ae023a010c2bb2a6d005e31f8432801b14ec0494003801a01040108c690006161463f802d0a7605f400b402d804200da00bc0170043011c0184017800600840168041002e2fb442b880d09721a4c47a4047800605d40168073008e215c40684b90b0a1624198857306ca01ac63a8473187900860018443004200542b98048805b013c039802d069e0cac03f8021801a29fc010801480ff01cc016834f0242000a027c073005a0d3c2214031800616142b9804f00622f7ca8a8c74809f003403f804f178900b60208003001a15cc2c2802d17da) (ReplayFast.packedGroup 4 0x21c0014019802a0d9400c8000802f005c1b2839300021a741c9805100c9005e000801506ca005c00cd2ab002200041b28015025e005e67b839e802b0aa40138365000646d4060839c801b05cc0324003801a000c03492890007003400f8003002a011c013899b011d005600680b70126008402780a9017d00360068015251207d2007c3210049003600d800d001e02ac00b400fa51207e4048400d801e00341a4801702321b2c2768160802f1c7437786d7059211a4228806d015a4e02006c00d01ba072a008ccc70165003e0138042801b4a24003c17b0003000400680050056001c000802b07120e34006802f0052003c0db81bb003239a40088f0700860fdc715818d004600cc13480168057000400781bd036e006401480c307ee3c3c035802f2382330c01380bc801b3ff4000802f071a0032011c37d04160052007c00f011a003c011804d1e71008e007800100460014013820e804701e41218048801f00041c4838d005e00a40e881cf004600642ca800f0d6e3d0c7998011005616a401891c11dea012c0e0850d1ce60fdc0208e33000a00e406b807d057a3d1a018c0431e660be475b8a4f029100ae000802f071a00a41c4800f0d6e1a9c0e7803d007600ac35b800107120e3401481d1039e008c00c8041000a0be401880750029)) (q (ReplayFast.packedGroup 3 0x4edc07e8035013200b40854009a3820016003800500120004006805f02e60cec085813701c2114a004c01d000b009c00a8009001e0012004c015004a1c7400a80090642002c81380108013005402180070e3a000400985211282254c1fb80091ee1004e0039289002500560168006802300fc001400d801a000c04f802701b500360068001089a27dc000800d0a5a00dc38e83f7000600443e1400d801a4a2402292b1002a45d412481631291005602280010022000c8f582d10162409c0fd400d803a00340004011802e0d947fe836500220054042801106ca014c45a8011802a0d9400c91b7255604bc00840198032) (ReplayFast.packedGroup 0 0x300120014003800120ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27454 : (runProg 6 (evenMask 217) (s27454,get4 s27454 0) p27454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h91 h96 h109 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27454 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),Z4716,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z5668,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),(R Z6658 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z3990 u78 78) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1162,(R Z4866 u78 78),Z1162,Z1162⟩,⟨Z2030,Z5816,Z2030,Z2030⟩,⟨Z2897,Z6946,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),Z4305,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,(R Z5279 u114 114),Z1346,Z1346⟩,⟨Z2188,Z6126,Z2188,Z2188⟩,⟨(R u124 Z3094 124),Z7215,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4552,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1594,(R Z5460 u91 91),Z1594,Z1594⟩,⟨(R u47 Z2412 47),Z6366,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3454,(R (R Z7577 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4789 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),Z5715,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),Z6740,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4036 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z4885 u78 78),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2064,Z5848,Z2064,Z2064⟩,⟨(R u57 Z2927 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z476,(R Z4361 u91 91),Z476,Z476⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5309,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2235,Z6190,Z2235,Z2235⟩,⟨(R (R Z3179 u46 46) u64 64),Z7298,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4588,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5492 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2491,Z6442,Z2491,Z2491⟩,⟨Z3546,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4812 u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z5737,Z1963,Z1963⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6817 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4216,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1228 96),Z5201,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2086 57),Z5982,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,Z4396,Z546,Z546⟩,⟨Z1496,Z5371,Z1496,Z1496⟩,⟨Z2272,Z6254,Z2272,Z2272⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7387 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z4628 u109 109) u114 114),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1743,Z5544,Z1743,Z1743⟩,⟨Z2573,Z6498,Z2573,Z2573⟩,⟨Z3589,(R (R Z7775 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1125 86),(R Z4848 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u47 Z1986 47),Z5773,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2835 117),Z6907,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4253 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1311,Z5233,Z1311,Z1311⟩,⟨Z2163,Z6052,Z2163,Z2163⟩,⟨(R u57 Z3011 57),(R (R Z7151 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4505,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1539 96),(R Z5407 u114 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2391,Z6310,Z2391,Z2391⟩,⟨Z3376,(R Z7449 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z851 65),(R Z4674 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z5570,Z1805,Z1805⟩,⟨Z2661,Z6582,Z2661,Z2661⟩,⟨Z3642,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z4729,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5675,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),(R Z6674 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z175,(R Z4004 u78 78),Z175,Z175⟩,⟨Z1169,(R (R Z4870 u78 78) u114 114),Z1169,Z1169⟩,⟨Z2044,(R Z5821 u109 109),Z2044,Z2044⟩,⟨Z2908,Z6964,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),Z4311,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R (R Z5286 u109 109) u114 114),Z1352,Z1352⟩,⟨(R u47 Z2194 47),Z6146,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7253 u46 46),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z657,Z4564,Z657,Z657⟩,⟨(R u96 Z1635 96),(R Z5466 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6382,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3470,(R (R Z7604 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R Z4793 u78 78) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),(R Z5719 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2750 117),(R Z6760 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4046 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z4890 u78 78) u114 114),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2070,(R Z5859 u114 114),Z2070,Z2070⟩,⟨(R u121 Z2931 121),(R Z7049 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z490,(R Z4366 u91 91),Z490,Z490⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5326 u91 91),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2239,Z6210,Z2239,Z2239⟩,⟨(R Z3183 u46 46),Z7309,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z711 15),Z4596,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1692 65),(R Z5505 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6454,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3551,(R Z7714 u46 46),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4818 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1967,Z5754,Z1967,Z1967⟩,⟨Z2806,(R Z6844 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z333 u79 79),Z4226,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1268 121),(R Z5208 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),Z6006,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2952 57),Z7097,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4406,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,Z5375,Z1500,Z1500⟩,⟨(R u124 Z2278 124),Z6272,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3335,Z7398,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z760 15),(R Z4641 u109 109),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1762 u114 114),Z5550,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2583,(R (R Z6530 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3595,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3882,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1129,(R Z4852 u78 78),Z1129,Z1129⟩,⟨Z2007,Z5785,Z2007,Z2007⟩,⟨(R u117 Z2845 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4270,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,Z5257,Z1317,Z1317⟩,⟨Z2173,Z6078,Z2173,Z2173⟩,⟨(R u57 Z3015 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4516,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1565 15),Z5417,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6326,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3388,(R Z7475 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u86 Z895 86),(R Z4690 u114 114),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1815,Z5580,Z1815,Z1815⟩,⟨Z2667,Z6602,Z2667,Z2667⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R Z4773 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z5692,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4012 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,(R Z4875 u78 78),Z1177,Z1177⟩,⟨Z2054,(R Z5828 u109 109),Z2054,Z2054⟩,⟨(R u57 Z2914 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z446,(R Z4322 u91 91),Z446,Z446⟩,⟨Z1367,(R Z5292 u114 114),Z1367,Z1367⟩,⟨(R u47 Z2200 47),(R (R Z6166 u64 64) u128 128),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7274 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z664,Z4570,Z664,Z664⟩,⟨(R u96 Z1643 96),(R Z5477 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6406,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3489,(R (R Z7632 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4799 u78 78) u91 91),Z1023,Z1023⟩,⟨(R Z1945 u46 46),(R Z5725 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2754 53),(R Z6775 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4194 u91 91),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 Z1216 96),(R Z4897 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2076,Z5871,Z2076,Z2076⟩,⟨(R u121 Z2935 121),Z7060,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z499 15),Z4378,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1470,Z5333,Z1470,Z1470⟩,⟨Z2243,(R (R Z6230 u64 64) u128 128),Z2243,Z2243⟩,⟨(R Z3207 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4608,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨(R (R Z2505 u111 111) u128 128),Z6468,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3574,(R Z7737 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1113 86),(R Z4825 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1973,(R Z5763 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2810 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4237,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R Z5215 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,(R (R Z6026 u64 64) u128 128),Z2136,Z2136⟩,⟨(R u57 Z2956 57),Z7128,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4418,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1519,Z5389,Z1519,Z1519⟩,⟨(R u124 Z2284 124),(R Z6280 u46 46),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3352,Z7412,Z3352,Z3352⟩⟩,⟨⟨(R u96 Z804 96),(R Z4648 u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1782,Z5558,Z1782,Z1782⟩,⟨Z2635,Z6546,Z2635,Z2635⟩,⟨Z3603,(R Z7819 u46 46),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3935,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1146,(R Z4857 u78 78),Z1146,Z1146⟩,⟨Z2016,(R Z5794 u109 109),Z2016,Z2016⟩,⟨Z2859,(R Z6928 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),Z4278,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1326,Z5266,Z1326,Z1326⟩,⟨Z2178,(R (R Z6100 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u121 Z3036 121),Z7182,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z603 15),(R Z4524 u109 109),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u15 Z1569 15),(R Z5424 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u47 Z2404 47),(R Z6336 u46 46),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3417,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z926,Z4701,Z926,Z926⟩,⟨(R u4 Z1822 4),Z5653,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2700 124),(R (R Z6628 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R Z4782 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z5708,Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z6732,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4024 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R (R Z4881 u78 78) u109 109),Z1182,Z1182⟩,⟨Z2058,(R Z5837 u109 109),Z2058,Z2058⟩,⟨(R u57 Z2920 57),(R Z7018 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z462,(R (R Z4346 u91 91) u114 114),Z462,Z462⟩,⟨(R Z1418 u60 60),(R Z5302 u114 114),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2223,Z6182,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7282 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4582,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z5482 u91 91) u109 109) u114 114),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u47 Z2461 47),Z6422,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3505,(R (R Z7666 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1955,(R Z5732 u114 114),Z1955,Z1955⟩,⟨(R u53 Z2759 53),(R Z6789 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4206,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5193 u91 91),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2080,Z5966,Z2080,Z2080⟩,⟨(R u121 Z2939 121),Z7072,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4388,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1475,Z5356,Z1475,Z1475⟩,⟨(R Z2268 u60 60),Z6238,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3233 u64 64),(R (R Z7369 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4620,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1729,Z5537,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6486,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3582,(R (R Z7758 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3874,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1119 86),(R (R Z4843 u78 78) u114 114),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1977,(R Z5768 u114 114),Z1977,Z1977⟩,⟨(R u53 Z2821 53),(R Z6897 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4246,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,Z5225,Z1300,Z1300⟩,⟨(R Z2159 u46 46),Z6040,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2978 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4482 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1530 96),(R Z5396 u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2320 u46 46),Z6294,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3359,(R (R Z7433 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z817 1),Z4666,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z5564 u109 109),Z1790,Z1790⟩,⟨Z2649,Z6562,Z2649,Z2649⟩,⟨Z3635,(R (R Z7836 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3984 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R Z4861 u78 78),Z1155,Z1155⟩,⟨Z2026,(R Z5802 u114 114),Z2026,Z2026⟩,⟨(R Z2881 u64 64),Z6937,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4291 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,(R Z5271 u114 114),Z1337,Z1337⟩,⟨Z2184,Z6110,Z2184,Z2184⟩,⟨(R u124 Z3087 124),(R Z7198 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4540,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u15 Z1573 15),(R Z5444 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6350,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3427,(R (R Z7521 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z941,Z4706,Z941,Z941⟩,⟨(R u4 Z1831 4),(R Z5664 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2715 u114 114),Z6646,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u91 91),Z4718,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),Z5670,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z6666,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z3992 u78 78) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1163,(R Z4867 u78 78),Z1163,Z1163⟩,⟨Z2032,(R (R Z5817 u109 109) u114 114),Z2032,Z2032⟩,⟨Z2904,(R (R Z6958 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z424 65),Z4306,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,Z5281,Z1347,Z1347⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨(R u124 Z3098 124),(R (R Z7226 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z653,Z4556,Z653,Z653⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5462 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u47 Z2413 47),Z6370,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3455,(R (R Z7587 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z4790 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z5716,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R Z6744 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z225,(R Z4041 u78 78),Z225,Z225⟩,⟨(R Z1207 u32 32),(R Z4887 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2065,Z5849,Z2065,Z2065⟩,⟨(R u57 Z2928 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z482,(R Z4362 u91 91),Z482,Z482⟩,⟨(R u124 Z1435 124),Z5312,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2236 u111 111),Z6194,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3180 u64 64),Z7301,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4590 u109 109),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1659,(R Z5493 u91 91),Z1659,Z1659⟩,⟨Z2493,(R (R Z6446 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3547,(R (R Z7696 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4815 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1964,Z5748,Z1964,Z1964⟩,⟨(R u117 Z2787 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4218,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1239 57),(R Z5202 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z5986,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2945 121),Z7084,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4397 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1497,Z5372,Z1497,Z1497⟩,⟨Z2273,Z6258,Z2273,Z2273⟩,⟨(R Z3263 u111 111),(R (R Z7391 u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z4629 u109 109),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1749,(R Z5545 u114 114),Z1749,Z1749⟩,⟨Z2576,Z6508,Z2576,Z2576⟩,⟨Z3591,(R (R Z7781 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1126 86),(R Z4849 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1990,(R Z5778 u114 114),Z1990,Z1990⟩,⟨(R u117 Z2836 117),Z6908,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4254 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1312,Z5234,Z1312,Z1312⟩,⟨Z2164,Z6054,Z2164,Z2164⟩,⟨(R u57 Z3012 57),(R (R Z7162 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4506,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5411,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R Z2395 u109 109),Z6314,(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨Z3380,(R (R Z7452 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z864,(R Z4678 u114 114),Z864,Z864⟩,⟨Z1808,Z5571,Z1808,Z1808⟩,⟨Z2663,Z6594,Z2663,Z2663⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3732,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),Z4730,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z5679,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z6682,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4008 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1172,(R Z4871 u78 78),Z1172,Z1172⟩,⟨Z2047,(R Z5822 u109 109),Z2047,Z2047⟩,⟨(R Z2909 u128 128),(R (R Z6970 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4313 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z5288 u109 109),Z1358,Z1358⟩,⟨(R u47 Z2195 47),Z6150,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u124 Z3102 124),(R (R Z7256 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z658,(R Z4566 u114 114),Z658,Z658⟩,⟨(R u96 Z1637 96),(R Z5469 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6394,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3471,(R (R Z7617 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R Z4795 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1919 u109 109),Z5721,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2751 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z250,(R Z4047 u78 78),Z250,Z250⟩,⟨(R u86 Z1211 86),(R (R Z4892 u78 78) u114 114),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2071,(R Z5862 u114 114),Z2071,Z2071⟩,⟨(R u121 Z2932 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4367 u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1447,Z5329,Z1447,Z1447⟩,⟨(R Z2240 u111 111),Z6214,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7319 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4598 u114 114),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u65 Z1698 65),(R Z5508 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u111 111),Z6458,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3563,(R (R Z7722 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3839,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1103 86),(R Z4819 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1968,Z5760,Z1968,Z1968⟩,⟨(R u53 Z2807 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,(R Z4230 u114 114),Z334,Z334⟩,⟨(R u121 Z1270 121),(R Z5211 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),Z6010,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2953 57),Z7099,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4408,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1506,(R Z5376 u114 114),Z1506,Z1506⟩,⟨Z2279,Z6274,Z2279,Z2279⟩,⟨Z3337,Z7399,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z762 15),(R Z4642 u109 109),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1763 u114 114),Z5554,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2585,(R (R Z6532 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3596,(R (R Z7796 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1134,(R (R Z4853 u78 78) u114 114),Z1134,Z1134⟩,⟨Z2009,Z5788,Z2009,Z2009⟩,⟨(R u117 Z2846 117),Z6917,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4274,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1320,Z5258,Z1320,Z1320⟩,⟨Z2175,(R Z6086 u46 46),Z2175,Z2175⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7173,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z595,Z4518,Z595,Z595⟩,⟨Z1566,(R Z5420 u91 91),Z1566,Z1566⟩,⟨(R Z2400 u78 78),Z6328,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3412,Z7477,Z3412,Z3412⟩⟩,⟨⟨(R u86 Z901 86),(R Z4692 u114 114),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1816,Z5582,Z1816,Z1816⟩,⟨Z2669,Z6606,Z2669,Z2669⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R Z4774 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z5701,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4016 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,(R (R Z4876 u78 78) u109 109),Z1178,Z1178⟩,⟨Z2055,(R Z5831 u109 109),Z2055,Z2055⟩,⟨(R u57 Z2916 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z452,(R Z4330 u91 91),Z452,Z452⟩,⟨Z1394,Z5294,Z1394,Z1394⟩,⟨(R u47 Z2207 47),(R (R Z6168 u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7276,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z666,Z4574,Z666,Z666⟩,⟨(R u96 Z1644 96),(R Z5479 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6410,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3491,(R (R Z7642 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R (R Z4801 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z5728 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2755 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4196 u91 91),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 Z1217 96),(R Z4899 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2077,Z5954,Z2077,Z2077⟩,⟨(R u121 Z2936 121),Z7062,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4380,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1471,Z5336,Z1471,Z1471⟩,⟨Z2264,(R (R Z6232 u64 64) u128 128),Z2264,Z2264⟩,⟨(R Z3208 u128 128),(R (R Z7352 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4613,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1718,Z5532,Z1718,Z1718⟩,⟨(R Z2506 u128 128),Z6470,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3575,(R (R Z7740 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1114 86),(R Z4838 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1974,(R Z5764 u109 109),Z1974,Z1974⟩,⟨(R u53 Z2817 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4238,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),(R Z5220 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7131,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4420,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5390 u109 109),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u124 Z2285 124),Z6286,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3353,(R (R Z7422 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4650 u114 114),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1787,(R Z5559 u109 109),Z1787,Z1787⟩,⟨Z2639,Z6550,Z2639,Z2639⟩,⟨Z3613,(R (R Z7822 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3966,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,(R Z4858 u78 78),Z1151,Z1151⟩,⟨Z2022,(R Z5795 u109 109),Z2022,Z2022⟩,⟨Z2865,(R (R Z6931 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z379 68),(R Z4281 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,Z5267,Z1328,Z1328⟩,⟨Z2180,Z6101,Z2180,Z2180⟩,⟨(R u121 Z3037 121),(R Z7184 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z609,(R Z4529 u114 114),Z609,Z609⟩,⟨(R u15 Z1570 15),(R Z5427 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6342,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3418,(R (R Z7488 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z935,Z4702,Z935,Z935⟩,⟨(R u4 Z1825 4),Z5654,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2701 124),Z6630,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R Z4783 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R Z5709 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),Z6733,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4028 u78 78) u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1189,(R (R Z4882 u78 78) u109 109),Z1189,Z1189⟩,⟨Z2059,(R Z5841 u114 114),Z2059,Z2059⟩,⟨(R u57 Z2921 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z464,(R Z4349 u91 91),Z464,Z464⟩,⟨(R (R Z1419 u32 32) u60 60),Z5303,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2224,Z6184,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4584,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5484 u91 91) u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u47 Z2463 47),Z6424,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3538,(R Z7669 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3823,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4806 u78 78) u91 91),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1959,Z5733,Z1959,Z1959⟩,⟨(R u53 Z2761 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z304,Z4210,Z304,Z304⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5194,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2081,Z5970,Z2081,Z2081⟩,⟨(R u121 Z2940 121),Z7073,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4390 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1476,Z5362,Z1476,Z1476⟩,⟨Z2269,Z6242,Z2269,Z2269⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7376 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4622 u109 109),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1734,Z5540,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3583,(R (R Z7762 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3875,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1121 86),(R Z4844 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u47 Z1982 47),Z5769,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2822 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4248,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,Z5226,Z1302,Z1302⟩,⟨Z2160,Z6042,Z2160,Z2160⟩,⟨(R u121 Z2979 121),Z7145,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4488,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u86 Z1531 86),(R Z5397 u114 114),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2385,Z6298,Z2385,Z2385⟩,⟨Z3372,(R (R Z7443 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),Z4670,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R Z5565 u109 109),Z1797,Z1797⟩,⟨Z2658,(R (R Z6566 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3637,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3985 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1158,(R (R Z4862 u78 78) u114 114),Z1158,Z1158⟩,⟨(R Z2027 u111 111),Z5810,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2882,Z6940,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z415 65),Z4293,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,Z5276,Z1338,Z1338⟩,⟨Z2185,Z6114,Z2185,Z2185⟩,⟨(R u124 Z3088 124),(R (R Z7201 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4545,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1581 96),(R Z5453 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u47 Z2409 47),Z6354,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3428,(R (R Z7530 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z950,Z4708,Z950,Z950⟩,⟨(R u4 Z1833 4),Z5665,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u91 91),Z4719,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),Z5671,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3993 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,(R (R Z4868 u78 78) u109 109),Z1165,Z1165⟩,⟨Z2033,(R Z5818 u109 109),Z2033,Z2033⟩,⟨(R Z2906 u128 128),Z6961,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4309,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,Z5284,Z1349,Z1349⟩,⟨(R u47 Z2190 47),Z6134,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7237 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z654,(R Z4558 u109 109),Z654,Z654⟩,⟨(R u96 Z1633 96),(R Z5463 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6374,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3456,(R (R Z7596 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R (R Z4791 u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R Z5717 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z228,(R Z4042 u78 78),Z228,Z228⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4888 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2066,Z5852,Z2066,Z2066⟩,⟨(R u57 Z2929 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4364 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u124 Z1436 124),(R Z5320 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2237 u111 111),Z6206,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7303 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4592 u109 109),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u1 Z1663 1),(R (R Z5498 u91 91) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,(R (R Z6448 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3548,(R (R Z7704 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4816 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1965,Z5752,Z1965,Z1965⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6838 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z330,Z4220,Z330,Z330⟩,⟨(R u57 Z1242 57),Z5206,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z5990,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,(R (R Z7094 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z551 4),(R Z4398 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1498,Z5373,Z1498,Z1498⟩,⟨(R u124 Z2274 124),Z6266,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3317,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z4630 u109 109),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1760,Z5547,Z1760,Z1760⟩,⟨Z2581,Z6510,Z2581,Z2581⟩,⟨Z3593,(R (R Z7786 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1127 86),(R Z4850 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u47 Z1995 47),Z5782,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2843 117),Z6910,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4257,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1313,Z5248,Z1313,Z1313⟩,⟨Z2166,Z6062,Z2166,Z2166⟩,⟨(R u57 Z3013 57),(R (R Z7166 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4510,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,Z5413,Z1553,Z1553⟩,⟨(R (R Z2397 u78 78) u109 109),Z6318,(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨Z3382,(R (R Z7460 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z879,(R Z4686 u114 114),Z879,Z879⟩,⟨Z1813,(R Z5573 u114 114),Z1813,Z1813⟩,⟨Z2665,(R (R Z6598 u64 64) u128 128),Z2665,Z2665⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R Z4769 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z5687 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4010 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1175,(R Z4872 u78 78),Z1175,Z1175⟩,⟨Z2051,(R (R Z5824 u109 109) u114 114),Z2051,Z2051⟩,⟨(R Z2910 u128 128),Z6976,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z436,(R Z4314 u91 91),Z436,Z436⟩,⟨Z1363,(R Z5290 u109 109),Z1363,Z1363⟩,⟨(R u47 Z2196 47),(R Z6154 u46 46),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7261 u46 46),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z660,(R Z4567 u114 114),Z660,Z660⟩,⟨(R u96 Z1638 96),(R Z5472 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u47 Z2418 47),(R (R Z6398 u64 64) u128 128),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3472,(R (R Z7622 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4797 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z6764,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4048 u78 78),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u86 Z1212 86),(R (R Z4893 u78 78) u114 114),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2072,Z5865,Z2072,Z2072⟩,⟨(R u121 Z2933 121),Z7053,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4368 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1450,Z5330,Z1450,Z1450⟩,⟨(R Z2241 u111 111),(R Z6218 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3205 u128 128),Z7321,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4602,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1700 65),Z5522,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6462,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3566,(R (R Z7726 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3840,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1108 86),(R (R Z4820 u78 78) u114 114),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1971,(R Z5761 u109 109),Z1971,Z1971⟩,⟨(R u53 Z2808 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4233,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5212 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z6014 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4413,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1507,Z5378,Z1507,Z1507⟩,⟨(R u124 Z2280 124),Z6276,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3341,Z7400,Z3341,Z3341⟩⟩,⟨⟨(R Z784 u32 32),(R Z4644 u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1764 u114 114),Z5555,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2623,Z6534,Z2623,Z2623⟩,⟨Z3601,(R Z7799 u46 46),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,(R Z4854 u78 78),Z1135,Z1135⟩,⟨Z2010,(R Z5789 u109 109),Z2010,Z2010⟩,⟨(R u117 Z2847 117),Z6922,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4275,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1322,(R Z5260 u109 109),Z1322,Z1322⟩,⟨Z2176,Z6094,Z2176,Z2176⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7175,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z599,Z4520,Z599,Z599⟩,⟨(R u15 Z1567 15),(R Z5422 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u47 Z2402 47),Z6330,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3413,(R (R Z7478 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R Z914 u114 114),Z4693,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1817,Z5583,Z1817,Z1817⟩,⟨(R Z2691 u60 60),Z6622,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R Z4775 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z5704,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4020 u78 78) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,(R (R Z4878 u78 78) u109 109),Z1179,Z1179⟩,⟨Z2056,(R Z5833 u109 109),Z2056,Z2056⟩,⟨(R u57 Z2917 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z459,(R Z4334 u91 91),Z459,Z459⟩,⟨Z1396,Z5296,Z1396,Z1396⟩,⟨Z2217,Z6170,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7277 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z669,Z4576,Z669,Z669⟩,⟨(R u96 Z1646 96),(R Z5480 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2454,Z6414,Z2454,Z2454⟩,⟨Z3493,(R (R Z7651 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),(R (R Z4802 u78 78) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1952,(R Z5730 u109 109),Z1952,Z1952⟩,⟨(R u53 Z2756 53),Z6783,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4198,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1218,(R Z4900 u78 78),Z1218,Z1218⟩,⟨Z2078,Z5958,Z2078,Z2078⟩,⟨(R u121 Z2937 121),(R Z7064 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z517,Z4382,Z517,Z517⟩,⟨Z1472,Z5339,Z1472,Z1472⟩,⟨(R Z2266 u60 60),Z6234,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3209,Z7356,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z717 15),Z4614,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1724,Z5533,Z1724,Z1724⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6474,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3577,(R (R Z7747 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1115 86),(R Z4839 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1975,(R Z5766 u109 109),Z1975,Z1975⟩,⟨(R u53 Z2818 53),Z6885,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4239,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R Z5221 u91 91),Z1288,Z1288⟩,⟨(R Z2157 u46 46),Z6034,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7133 u46 46),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4474,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1527 96),(R Z5393 u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u124 Z2287 124),(R (R Z6290 u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3355,Z7423,Z3355,Z3355⟩⟩,⟨⟨Z811,(R Z4651 u114 114),Z811,Z811⟩,⟨Z1788,(R Z5561 u109 109),Z1788,Z1788⟩,⟨Z2645,(R Z6554 u46 46),Z2645,Z2645⟩,⟨Z3620,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3967,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R Z4859 u78 78),Z1153,Z1153⟩,⟨(R Z2024 u111 111),Z5798,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2878,Z6933,Z2878,Z2878⟩⟩,⟨⟨Z387,Z4288,Z387,Z387⟩,⟨Z1335,(R Z5269 u109 109),Z1335,Z1335⟩,⟨Z2181,Z6102,Z2181,Z2181⟩,⟨(R u121 Z3039 121),(R (R Z7187 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4533,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1571,(R Z5429 u91 91),Z1571,Z1571⟩,⟨(R u47 Z2406 47),(R (R Z6346 u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3420,Z7491,Z3420,Z3420⟩⟩,⟨⟨Z938,Z4704,Z938,Z938⟩,⟨(R u4 Z1827 4),Z5662,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2709 124),Z6634,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R (R Z4784 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z5710,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),Z6738,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4029 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1192,(R (R Z4883 u78 78) u114 114),Z1192,Z1192⟩,⟨Z2060,(R Z5842 u114 114),Z2060,Z2060⟩,⟨(R u57 Z2922 57),(R Z7023 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z466,(R Z4354 u91 91),Z466,Z466⟩,⟨(R (R Z1420 u32 32) u60 60),Z5306,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2225,Z6186,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7292 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4586,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5486 u91 91) u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2472,Z6426,Z2472,Z2472⟩,⟨Z3539,(R (R Z7677 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3826,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4809 u78 78) u91 91),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1961,Z5734,Z1961,Z1961⟩,⟨(R u117 Z2781 117),Z6796,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z317,Z4212,Z317,Z317⟩,⟨(R u86 Z1224 86),Z5198,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2082,Z5974,Z2082,Z2082⟩,⟨(R u121 Z2942 121),Z7076,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4392 u109 109),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1485,Z5363,Z1485,Z1485⟩,⟨Z2270,Z6246,Z2270,Z2270⟩,⟨(R Z3259 u128 128),(R (R Z7382 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R Z4625 u109 109) u114 114),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1736,Z5541,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3585,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3876,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1123 86),(R Z4845 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1984,Z5770,Z1984,Z1984⟩,⟨(R u117 Z2833 117),Z6901,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4250,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,(R Z5227 u109 109),Z1305,Z1305⟩,⟨(R Z2161 u46 46),Z6044,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2982 121),(R Z7148 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4493,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 Z1535 86),Z5401,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2386,Z6302,Z2386,Z2386⟩,⟨Z3373,Z7444,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),Z4672,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,(R Z5566 u114 114),Z1799,Z1799⟩,⟨Z2659,(R (R Z6568 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3639,(R (R Z7842 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3986 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1160,(R Z4863 u78 78),Z1160,Z1160⟩,⟨(R Z2028 u111 111),Z5812,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2883 u64 64),(R Z6942 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4294,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R Z5277 u109 109),Z1339,Z1339⟩,⟨Z2186,Z6118,Z2186,Z2186⟩,⟨(R u124 Z3092 124),Z7202,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4546,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1583 96),(R Z5457 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6358,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3430,(R (R Z7538 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R Z964 u91 91),Z4713,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5666 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3727,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z4720,Z970,Z970⟩,⟨(R u68 Z1851 68),(R Z5672 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3996 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1166,(R Z4869 u78 78),Z1166,Z1166⟩,⟨Z2038,(R Z5819 u109 109),Z2038,Z2038⟩,⟨(R Z2907 u128 128),Z6962,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4310,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1350,(R Z5285 u109 109),Z1350,Z1350⟩,⟨Z2191,Z6142,Z2191,Z2191⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7247 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z655,Z4562,Z655,Z655⟩,⟨(R u96 Z1634 96),(R (R Z5465 u91 91) u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u47 Z2415 47),Z6378,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3458,(R Z7601 u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R Z4792 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),Z5718,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),Z6751,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z243,(R Z4044 u78 78),Z243,Z243⟩,⟨(R u86 Z1209 86),(R (R Z4889 u78 78) u114 114),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2067,(R Z5856 u114 114),Z2067,Z2067⟩,⟨(R u121 Z2930 121),Z7037,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4365 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5323 u91 91),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R Z2238 u111 111),Z6208,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7306 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4594,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1689 65),(R Z5502 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z6450,Z2498,Z2498⟩,⟨Z3550,(R (R Z7711 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4817 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,(R Z5753 u109 109),Z1966,Z1966⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6839,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4222 u109 109),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1248 57),Z5207,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2112 121),Z6002,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2951 57),Z7096,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4402,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1499,(R Z5374 u109 109),Z1499,Z1499⟩,⟨(R u124 Z2276 124),Z6270,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3331,(R (R Z7397 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z758,(R Z4634 u109 109),Z758,Z758⟩,⟨(R Z1761 u114 114),Z5549,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2582,Z6526,Z2582,Z2582⟩,⟨Z3594,(R (R Z7790 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1128 86),(R (R Z4851 u78 78) u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2004,Z5784,Z2004,Z2004⟩,⟨(R u117 Z2844 117),(R Z6913 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4258,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,Z5251,Z1316,Z1316⟩,⟨Z2169,Z6076,Z2169,Z2169⟩,⟨(R u57 Z3014 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4512,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1564,Z5414,Z1564,Z1564⟩,⟨(R (R Z2398 u78 78) u109 109),Z6322,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3384,(R Z7470 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R Z885 u22 22),(R Z4689 u114 114),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1814,(R Z5576 u114 114),Z1814,Z1814⟩,⟨Z2666,(R (R Z6600 u64 64) u128 128),Z2666,Z2666⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R Z4770 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z5691,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4011 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1176,(R Z4874 u78 78),Z1176,Z1176⟩,⟨Z2052,(R (R Z5827 u109 109) u114 114),Z2052,Z2052⟩,⟨(R Z2911 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z440,(R Z4316 u91 91),Z440,Z440⟩,⟨Z1364,(R Z5291 u109 109),Z1364,Z1364⟩,⟨Z2198,Z6162,Z2198,Z2198⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7264 u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z663,Z4569,Z663,Z663⟩,⟨(R u96 Z1640 96),(R (R Z5473 u91 91) u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6402,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3488,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z4798 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,Z5724,Z1937,Z1937⟩,⟨Z2753,Z6769,Z2753,Z2753⟩⟩,⟨⟨(R Z254 u22 22),Z4190,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 Z1213 96),(R Z4894 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2073,Z5868,Z2073,Z2073⟩,⟨(R u121 Z2934 121),Z7058,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z493,Z4376,Z493,Z493⟩,⟨Z1469,(R Z5332 u109 109),Z1469,Z1469⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨(R Z3206 u128 128),(R (R Z7331 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4606,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1706,Z5525,Z1706,Z1706⟩,⟨(R (R Z2504 u111 111) u128 128),Z6466,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3570,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1110 86),(R Z4822 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1972,(R (R Z5762 u109 109) u114 114),Z1972,Z1972⟩,⟨(R u53 Z2809 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4234,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R Z5213 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z6022,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4414,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1510,Z5381,Z1510,Z1510⟩,⟨(R u124 Z2282 124),(R Z6278 u46 46),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3351,(R (R Z7410 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u96 Z803 96),(R Z4646 u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨Z2634,Z6542,Z2634,Z2634⟩,⟨Z3602,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,(R Z4855 u78 78),Z1137,Z1137⟩,⟨Z2013,(R Z5792 u109 109),Z2013,Z2013⟩,⟨(R u117 Z2848 117),Z6923,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4276,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1325,Z5261,Z1325,Z1325⟩,⟨Z2177,(R (R Z6098 u64 64) u128 128),Z2177,Z2177⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7179,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4522 u109 109),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1568,(R (R Z5423 u91 91) u109 109),Z1568,Z1568⟩,⟨(R u47 Z2403 47),(R Z6334 u46 46),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3415,(R (R Z7482 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z917,Z4694,Z917,Z917⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u124 Z2697 124),(R (R Z6626 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R (R Z4776 u78 78) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z5707,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4023 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,(R (R Z4879 u78 78) u109 109),Z1180,Z1180⟩,⟨Z2057,(R Z5834 u109 109),Z2057,Z2057⟩,⟨(R u57 Z2918 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z461,(R (R Z4338 u91 91) u109 109),Z461,Z461⟩,⟨(R Z1415 u32 32),Z5297,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2219,Z6174,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7279 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4581,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1649 96),(R (R Z5481 u91 91) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u47 Z2459 47),Z6418,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3498,(R (R Z7659 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z35,Z35⟩,⟨(R u53 Z1043 53),(R (R Z4804 u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1954,(R Z5731 u109 109),Z1954,Z1954⟩,⟨(R u53 Z2758 53),Z6784,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,Z4200,Z281,Z281⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4903 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2079,Z5962,Z2079,Z2079⟩,⟨(R u121 Z2938 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z523,Z4386,Z523,Z523⟩,⟨Z1473,Z5353,Z1473,Z1473⟩,⟨(R Z2267 u60 60),Z6236,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3211,(R (R Z7361 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4618,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1726,Z5535,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6478 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3579,(R (R Z7753 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1116 86),(R Z4842 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1976,(R Z5767 u109 109),Z1976,Z1976⟩,⟨(R u53 Z2819 53),Z6886,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4245,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,Z5224,Z1299,Z1299⟩,⟨(R Z2158 u46 46),Z6036,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7136 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4478,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5395 u109 109),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2290,(R (R Z6292 u64 64) u128 128),Z2290,Z2290⟩,⟨Z3357,Z7428,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),(R Z4652 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5562 u109 109),Z1789,Z1789⟩,⟨Z2646,(R Z6556 u46 46),Z2646,Z2646⟩,⟨Z3633,(R (R Z7832 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3982 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1154,(R (R Z4860 u78 78) u109 109),Z1154,Z1154⟩,⟨(R Z2025 u111 111),Z5801,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2880 u64 64),Z6934,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4290 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,Z5270,Z1336,Z1336⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,⟨(R u124 Z3086 124),Z7193,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4538,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u15 Z1572 15),(R Z5430 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u47 Z2407 47),(R (R Z6348 u64 64) u128 128),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3422,(R (R Z7511 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z940,Z4705,Z940,Z940⟩,⟨(R u4 Z1828 4),Z5663,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2710 124),(R Z6638 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R Z4788 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z5713,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),Z6739,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4032 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4884 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2061,Z5846,Z2061,Z2061⟩,⟨(R u57 Z2926 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z469,(R Z4356 u91 91),Z469,Z469⟩,⟨(R u96 Z1431 96),Z5308,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2230,Z6188,Z2230,Z2230⟩,⟨Z3158,Z7297,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z706 15),Z4587,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5487 u91 91) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6430,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3540,(R (R Z7681 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3827,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4811 u78 78) u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1962,Z5736,Z1962,Z1962⟩,⟨(R u117 Z2782 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z323,Z4214,Z323,Z323⟩,⟨(R u96 Z1226 96),(R Z5200 u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R Z7078 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4394,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1495,(R Z5365 u109 109),Z1495,Z1495⟩,⟨(R u124 Z2271 124),Z6250,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7384 u46 46),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4626 u109 109) u114 114),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1738,(R Z5543 u109 109),Z1738,Z1738⟩,⟨Z2572,Z6494,Z2572,Z2572⟩,⟨Z3586,(R (R Z7768 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1124 86),(R Z4847 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u47 Z1985 47),Z5772,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 Z2834 117),Z6902,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4252,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1310,Z5228,Z1310,Z1310⟩,⟨(R Z2162 u46 46),Z6050,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3010 57),Z7150,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4498,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5402,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2388,Z6306,Z2388,Z2388⟩,⟨Z3375,Z7447,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),(R Z4673 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,Z5568,Z1802,Z1802⟩,⟨Z2660,Z6578,Z2660,Z2660⟩,⟨Z3641,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3988 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1161,(R Z4864 u78 78),Z1161,Z1161⟩,⟨(R Z2029 u111 111),Z5813,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2891,(R (R Z6945 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z421 65),Z4298,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,Z5278,Z1340,Z1340⟩,⟨Z2187,Z6122,Z2187,Z2187⟩,⟨(R u124 Z3093 124),(R (R Z7214 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4550,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1588 96),(R Z5459 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6362,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3451,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z966,Z4714,Z966,Z966⟩,⟨(R u4 Z1836 4),Z5667,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2723 53),Z6654,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27454 ok27454)
