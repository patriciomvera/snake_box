import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s25757 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113254932381701) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 125351037141020) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 8486511200076538052698) (lf 1695823) (lf 1695823)) (node (lf 1085498367919587536) (lf 7674737355146901635140) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476770955) (lf 1144009971924451374) (lf 11476770955) (lf 11476770955)) (node (lf 3959840803) (lf 1080987063388209196) (lf 3959840803) (lf 3959840803)) (node (lf 974937) (lf 124807187562532) (lf 974937) (lf 974937)) (lf 208915598884972)) (node (node (lf 46732801122323) (lf 1080977169192976462) (lf 46732801122323) (lf 46732801122323)) (node (lf 139100906021045) (lf 8043699249423435006004) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892579) (lf 7305793435686459179020) (lf 1892579) (lf 1892579)) (lf 3359011)) (node (node (lf 12819112079) (lf 1144046255808168048) (lf 12819112079) (lf 12819112079)) (node (lf 5436416071) (lf 9372026955618059157562) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 846764701210902554) (lf 1941675) (lf 1941675)) (lf 3490145))) (node (node (node (lf 1597579) (lf 131950321729564) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1035953265466703900) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416623758) (lf 9371981940512506298464) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 679987)) (node (node (lf 9961593089371192508422) (lf 1144013270325116980) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363716796102272647188) (lf 7600896323561772761134) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510733439179) (lf 15235219512) (lf 121510733439179) (lf 121510733439179)) (lf 140204511707326)) (node (node (lf 1253401) (lf 126452763508820) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 8855419039062914973748) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 7231979438893234110478) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408175)) (node (node (lf 15100813457) (lf 810743593928343580) (lf 15100813457) (lf 15100813457)) (node (lf 14564335817) (lf 8486511192379956658252) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 990888685782564896) (lf 7315693645) (lf 7315693645)) (lf 3457387))) (node (node (node (lf 319495) (lf 113258757996588) (lf 319495) (lf 319495)) (node (lf 91277957943850287122137102) (lf 1144009971319816236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595529) (lf 1022408384273760268) (lf 132505178595529) (lf 132505178595529)) (lf 7852564533)) (node (node (lf 5435957261) (lf 1135009369000722437) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 8265069182209072152622) (lf 12819308695) (lf 12819308695)) (node (lf 138553297944780) (lf 1022435876628267088) (lf 138553297944780) (lf 138553297944780)) (lf 3326217)) (node (node (lf 14563942553) (lf 1080983764853276677) (lf 14563942553) (lf 14563942553)) (node (lf 14161584323) (lf 9371864826031473524794) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243881) (lf 846764700808249364) (lf 62129454243881) (lf 62129454243881)) (lf 3547567)) (node (node (lf 1026913085091496068) (lf 981883680853491740) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698537163) (lf 8855419053356566134862) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 990900780679086116) (lf 7584210991) (lf 7584210991)) (lf 3252619))) (node (node (node (lf 1253509) (lf 139647037456428) (lf 1253509) (lf 1253509)) (node (lf 62125695688749) (lf 981897974504865836) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 16845488142) (lf 1728595) (lf 1728595)) (lf 16376463544)) (node (node (lf 1812111379) (lf 1135019265209892940) (lf 1812111379) (lf 1812111379)) (node (lf 12416622761) (lf 9298167915131978907694) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401054597152) (lf 846764700271378444) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277077)) (node (node (lf 120409073868947) (lf 1080989262411497477) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026930679425286276) (lf 8855419042361449857082) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909421) (lf 12617678868) (lf 909421) (lf 909421)) (lf 3375445)) (node (node (lf 8486285992611741450374) (lf 1144016568389681180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082885) (lf 1008926169741606996) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040714415) (lf 12617973816) (lf 16040714415) (lf 16040714415)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 9060384796) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 139646433132572) (lf 15637881001) (lf 15637881001)) (node (lf 7449747535) (lf 9298185953719744233562) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367650955440) (lf 14765555780) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 42333143932939) (lf 927840488210939956) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148170915) (lf 1135032458745249836) (lf 12148170915) (lf 12148170915)) (node (lf 680007) (lf 15235055652) (lf 680007) (lf 680007)) (lf 139104127525053)) (node (node (lf 83417800140907063963435012) (lf 1135020364855738446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16912982202) (lf 8043708256622689763380) (lf 16912982202) (lf 16912982202)) (node (lf 57731139018789) (lf 14765096972) (lf 57731139018789) (lf 57731139018789)) (lf 3309861)) (node (node (lf 12819030159) (lf 95660598984732) (lf 12819030159) (lf 12819030159)) (node (lf 5973286981) (lf 8265069198701746569292) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 990888685379911706) (lf 1958059) (lf 1958059)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 139646432673797) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292748) (lf 1080990361923141660) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843434573) (lf 9371981942711529554020) (lf 62127843434573) (lf 62127843434573)) (lf 2007219)) (node (node (lf 113811198713999) (lf 918836587491065914) (lf 113811198713999) (lf 113811198713999)) (node (lf 103916265447573) (lf 8486340039101441851438) (lf 103916265447573) (lf 103916265447573)) (node (lf 1126020867820241050) (lf 124809066807384) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3260675)) (node (node (lf 3825410069) (lf 138546787287045) (lf 3825410069) (lf 3825410069)) (node (lf 4228325425) (lf 9298167918430513791028) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798918) (lf 107761669537806) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473717)) (node (node (lf 87650737709102135901454371) (lf 95663149137948) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5302231115) (lf 9371972922318135263308) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 12617777184) (lf 7315497005) (lf 7315497005)) (lf 3375473))) (node (node (node (lf 1368199) (lf 119855693643820) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 1144013269854748716) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556937) (lf 1022421578413490188) (lf 123709085556937) (lf 123709085556937)) (lf 2007221)) (node (node (lf 9731956877) (lf 927853682350473292) (lf 9731956877) (lf 9731956877)) (node (lf 12013854871) (lf 9371873826633658515502) (lf 12013854871) (lf 12013854871)) (node (lf 8523620443) (lf 15571116136) (lf 8523620443) (lf 8523620443)) (lf 3260685)) (node (node (lf 32437539397651) (lf 1144034161046044762) (lf 32437539397651) (lf 32437539397651)) (node (lf 1613893) (lf 8412643141396086767674) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 846766899831537684) (lf 16175145191) (lf 16175145191)) (lf 3342663)) (node (node (lf 10846892702916925472774) (lf 1080962874132037660) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8043708269824413548682) (lf 8855446074954330406990) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735119) (lf 855787295105073200) (lf 8523735119) (lf 8523735119)) (lf 3375485))) (node (node (node (lf 1384593) (lf 918829990421299246) (lf 1384593) (lf 1384593)) (node (lf 7583703057) (lf 1144027563506122796) (lf 7583703057) (lf 7583703057)) (node (lf 14698569923) (lf 1022425977131155478) (lf 14698569923) (lf 14698569923)) (lf 1024123)) (node (node (lf 10134659219) (lf 1144026464598868044) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 8855473078959908634670) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709622460577) (lf 90169349013516) (lf 123709622460577) (lf 123709622460577)) (lf 3162395)) (node (node (lf 18143888236557) (lf 1144039658134208517) (lf 18143888236557) (lf 18143888236557)) (node (lf 6912811079) (lf 8486511182484352008250) (lf 6912811079) (lf 6912811079)) (node (lf 909411) (lf 990900779605344276) (lf 909411) (lf 909411)) (lf 3490133)) (node (node (lf 7046766631) (lf 1080976068271767580) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301381) (lf 1135026961187029076) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 1044939579771912254) (lf 62129454063665) (lf 62129454063665)) (lf 8925839388)))) (node (node (node (node (lf 1204357) (lf 123154362794012) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 1080983764853276700) (lf 3959791659) (lf 3959791659)) (node (lf 100949364581849158054887438) (lf 9298239996915272777818) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958563) (lf 1044956073117417542) (lf 958563) (lf 958563))) (node (node (lf 80999653353768227677749252) (lf 981883683739484212) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 1144046255204073516) (lf 1466515) (lf 1466515)) (node (lf 5973385289) (lf 124807187660848) (lf 5973385289) (lf 5973385289)) (lf 1139548160517701820)) (node (node (lf 83572884127876) (lf 1144027564110495822) (lf 83572884127876) (lf 83572884127876)) (node (lf 8523341883) (lf 9298086853637220974644) (lf 8523341883) (lf 8523341883)) (node (lf 107598678058756990325784612) (lf 87970459942926) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3309863)) (node (node (lf 104464343318670) (lf 113254932512796) (lf 104464343318670) (lf 104464343318670)) (node (lf 7047159881) (lf 9298086866831360507980) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 12617728026) (lf 1663147) (lf 1663147)) (lf 3359079))) (node (node (node (lf 303109) (lf 95666437472300) (lf 303109) (lf 303109)) (node (lf 34637904994347) (lf 1144052852273938460) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192781) (lf 9372081023002843512934) (lf 62128917192781) (lf 62128917192781)) (lf 1859763)) (node (node (lf 7600842263877932630150) (lf 981886979388424197) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857885867424759972) (lf 7600977388355065577518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890977997) (lf 1859772) (lf 123709890977997) (lf 123709890977997)) (lf 3449251)) (node (node (lf 10268893333) (lf 139646433132551) (lf 10268893333) (lf 10268893333)) (node (lf 1441185969377509408) (lf 9372026952319524274228) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 131407143297191) (lf 14765113358) (lf 131407143297191) (lf 131407143297191)) (lf 3473723)) (node (node (lf 12013887651) (lf 1035923578652311580) (lf 12013887651) (lf 12013887651)) (node (lf 6107521091) (lf 981897974504915022) (lf 6107521091) (lf 6107521091)) (node (lf 16980484325) (lf 14765260832) (lf 16980484325) (lf 16980484325)) (lf 3482023))) (node (node (node (lf 335889) (lf 126450682658821) (lf 335889) (lf 335889)) (node (lf 8781505959783715651750) (lf 1008908577555300396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353737) (lf 1022435872064864268) (lf 132506252353737) (lf 132506252353737)) (lf 8523800679)) (node (node (lf 10805715085) (lf 981896877879017548) (lf 10805715085) (lf 10805715085)) (node (lf 101167016493206) (lf 1144009971320127534) (lf 101167016493206) (lf 101167016493206)) (node (lf 1040475) (lf 846758103201513484) (lf 1040475) (lf 1040475)) (lf 3244303)) (node (node (lf 50031738707979) (lf 1080987064797626464) (lf 50031738707979) (lf 50031738707979)) (node (lf 55531042054213) (lf 9371873833230728282170) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175145189) (lf 7305703368091958116372) (lf 16175145189) (lf 16175145189)) (lf 3457357)) (node (node (lf 127004935774371) (lf 927843783054671900) (lf 127004935774371) (lf 127004935774371)) (node (lf 42336231399437) (lf 8855464089352839921742) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114734831) (lf 104465416306736) (lf 17114734831) (lf 17114734831)) (lf 3473789))) (node (node (node (lf 1646761) (lf 981880385204600878) (lf 1646761) (lf 1646761)) (node (lf 131953275027624) (lf 139646433132588) (lf 131953275027624) (lf 131953275027624)) (node (lf 12544308436063486623812) (lf 15234973722) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2072827)) (node (node (lf 10403111059) (lf 981897977524863054) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 9372026949020989390894) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709823778976) (lf 990888684440387596) (lf 123709823778976) (lf 123709823778976)) (lf 3440925)) (node (node (lf 1279039888305635340) (lf 1135033558861054054) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 127007486173379) (lf 8486529196882861523002) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 87970996813846) (lf 811051) (lf 811051)) (lf 3359067)) (node (node (lf 3825606697) (lf 1008919572671741980) (lf 3825606697) (lf 3825606697)) (node (lf 130305886822541) (lf 1080987063388209236) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510795824) (lf 13289095238) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 95666571690012)))) (node (node (node (node (lf 1204359) (lf 126450682527749) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 1035951066443415580) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416656582) (lf 9298185957018279116896) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 974931)) (node (node (lf 112159649513604) (lf 1080962874132037637) (lf 112159649513604) (lf 112159649513604)) (node (lf 29140480991253) (lf 8043591159733843034158) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272217) (lf 11811971120) (lf 15101272217) (lf 15101272217)) (lf 14093884496544902529086)) (node (node (lf 1237015) (lf 119855827861588) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 1026919677798547508) (lf 1564859) (lf 1564859)) (node (lf 9003074085041039229124) (lf 7674638246268285353998) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457325)) (node (node (lf 2214830105) (lf 125351036813340) (lf 2214830105) (lf 2214830105)) (node (lf 15638012103) (lf 1144026463994544204) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 127553684439066) (lf 8389533805) (lf 8389533805)) (lf 3178857))) (node (node (node (lf 1351813) (lf 102263507337260) (lf 1351813) (lf 1351813)) (node (lf 34637770743823) (lf 981880382318559276) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085573325) (lf 1022399588180606988) (lf 123709085573325) (lf 123709085573325)) (lf 8389566565)) (node (node (lf 3288473615) (lf 1080966172666970117) (lf 3288473615) (lf 3288473615)) (node (lf 12819308723) (lf 8855355985369596788782) (lf 12819308723) (lf 12819308723)) (node (lf 1135030266232520908) (lf 1022431477910601798) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3178761)) (node (node (lf 10805780629) (lf 1026940568519524357) (lf 10805780629) (lf 10805780629)) (node (lf 4765294659) (lf 8265060181606887161914) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 990876590349172756) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375425)) (node (node (lf 55528894341157) (lf 837768490630152220) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 1135020364117213262) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 855787294299766820) (lf 1957999) (lf 1957999)) (lf 3424627))) (node (node (node (lf 1253511) (lf 138546786959365) (lf 1253511) (lf 1253511)) (node (lf 8781505959233624260750) (lf 1135009369000722476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855378520966094717072) (lf 1022425976594284558) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16443580601)) (node (node (lf 14027071633) (lf 1035940071326973957) (lf 14027071633) (lf 14027071633)) (node (lf 12416622745) (lf 9298140893534214635566) (lf 12416622745) (lf 12416622745)) (node (lf 6510288977) (lf 846761401736445964) (lf 6510288977) (lf 6510288977)) (lf 3424531)) (node (node (lf 14698111123) (lf 1144037459110920199) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311491) (lf 1080966172667183162) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241449) (lf 855787293226024980) (lf 15638241449) (lf 15638241449)) (lf 3178833)) (node (node (lf 11745419427) (lf 1026922976333217820) (lf 11745419427) (lf 11745419427)) (node (lf 100344827885064449117683724) (lf 9371981930616901648462) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911055) (lf 114361021104176) (lf 16040911055) (lf 16040911055)) (lf 3383707))) (node (node (node (lf 1812045835) (lf 1080959577006932014) (lf 1812045835) (lf 1812045835)) (node (lf 131953274978448) (lf 1135026961187029036) (lf 131953274978448) (lf 131953274978448)) (node (lf 12544308434414017740820) (lf 1022424878290599968) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2072701)) (node (node (lf 14161240211) (lf 1026933973664432206) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 8264979113515059462196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 936852085981970444) (lf 843875) (lf 843875)) (lf 3211553)) (node (node (lf 10805797007) (lf 1135039055815114757) (lf 10805797007) (lf 10805797007)) (node (lf 1035941177416278150) (lf 8855473085556978401338) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958125) (lf 990899680227917846) (lf 1958125) (lf 1958125)) (lf 3490139)) (node (node (lf 11879653543) (lf 1135020364117164060) (lf 11879653543) (lf 11879653543)) (node (lf 8707800064226900869260) (lf 1144040757645852756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507191877809) (lf 15570796648) (lf 132507191877809) (lf 132507191877809)) (lf 102263641554972))))) (node (node (node (node (node (lf 155655) (lf 113258757996572) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 126450682986524) (lf 15637749925) (lf 15637749925)) (node (lf 44535523139599) (lf 8855446081551400173658) (lf 44535523139599) (lf 44535523139599)) (node (lf 1085498367919587504) (lf 990900782826569796) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13624254603) (lf 837768495663366196) (lf 13624254603) (lf 13624254603)) (node (lf 3959840787) (lf 1135030259721961516) (lf 3959840787) (lf 3959840787)) (node (lf 729111) (lf 1022424878559035428) (lf 729111) (lf 729111)) (lf 1711436586065756268)) (node (node (lf 46731190542357) (lf 1080977169327194190) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685099188) (lf 8265060178308352278580) (lf 12685099188) (lf 12685099188)) (node (lf 1859779) (lf 990899679556829196) (lf 1859779) (lf 1859779)) (lf 3424547)) (node (node (lf 10403111055) (lf 1144052852273938437) (lf 10403111055) (lf 10403111055)) (node (lf 5973286983) (lf 9372080998813587701818) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 990879889286758426) (lf 1958115) (lf 1958115)) (lf 3514795))) (node (node (node (lf 1335443) (lf 131950455947292) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 1080989262411497500) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071970524325265550) (lf 9298240000213807661152) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 111830139851395718072385586)) (node (node (lf 9961593105863934074886) (lf 1144013269854748679) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11363716797751741415444) (lf 837765193840148526) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 121510733439131) (lf 124807321976894) (lf 121510733439131) (lf 121510733439131)) (lf 3162371)) (node (node (lf 1677910037) (lf 131948912214021) (lf 1677910037) (lf 1677910037)) (node (lf 1564847) (lf 9371927873127721943092) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 7674701296663068655630) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 123156108083344) (lf 837765192095219740) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638077641) (lf 8855446073854818779212) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 96767761055776) (lf 7315693613) (lf 7315693613)) (lf 3506539))) (node (node (node (lf 581639) (lf 5637505029) (lf 581639) (lf 581639)) (node (lf 105015240155307) (lf 927840484519739436) (lf 105015240155307) (lf 105015240155307)) (node (lf 132506252353743) (lf 792710506875322380) (lf 132506252353743) (lf 132506252353743)) (lf 7852433461)) (node (node (lf 3288604689) (lf 1135009369605242938) (lf 3288604689) (lf 3288604689)) (node (lf 12416508055) (lf 8486430111093989425198) (lf 12416508055) (lf 12416508055)) (node (lf 138553499295948) (lf 15235416144) (lf 138553499295948) (lf 138553499295948)) (lf 3178765)) (node (node (lf 14564139161) (lf 1080983766262743130) (lf 14564139161) (lf 14564139161)) (node (lf 13624729795) (lf 927843783457488954) (lf 13624729795) (lf 13624729795)) (node (lf 13282128667113555558440) (lf 990879888884105236) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490115)) (node (node (lf 8412526037914533249156) (lf 1008905279020367900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893197963) (lf 9298140911126400680014) (lf 13893197963) (lf 13893197963)) (node (lf 8523735143) (lf 96768163708966) (lf 8523735143) (lf 8523735143)) (lf 3449251))) (node (node (node (lf 1384581) (lf 810743599364210734) (lf 1384581) (lf 1384581)) (node (lf 7583703087) (lf 1008919572671741996) (lf 7583703087) (lf 7583703087)) (node (lf 696403) (lf 124807187431444) (lf 696403) (lf 696403)) (lf 16376332472)) (node (node (lf 1812127763) (lf 1144026463994478597) (lf 1812127763) (lf 1812127763)) (node (lf 12416622745) (lf 9371954891426951331886) (lf 12416622745) (lf 12416622745)) (node (lf 123709890961617) (lf 990879888347234316) (lf 123709890961617) (lf 123709890961617)) (lf 3162391)) (node (node (lf 120409073868939) (lf 1080989263820882020) (lf 120409073868939) (lf 120409073868939)) (node (lf 1026932878448541828) (lf 9298140900131284402234) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893027) (lf 104463537258516) (lf 893027) (lf 893027)) (lf 3391829)) (node (node (lf 1384489) (lf 981896874993221660) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 1026940568519524436) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 104465953177656) (lf 1974385) (lf 1974385)) (lf 95666437472263)))) (node (node (node (node (lf 548883) (lf 119852807454725) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1008926169741606940) (lf 1400875) (lf 1400875)) (node (lf 5436465167) (lf 9371972930014716657754) (lf 5436465167) (lf 5436465167)) (node (lf 1085497268139327664) (lf 127556503011396) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 24740957921293) (lf 98964972666932) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 1144039658134208556) (lf 12148170899) (lf 12148170899)) (node (lf 581655) (lf 1022425978204897318) (lf 581655) (lf 581655)) (lf 1139548161054703836)) (node (node (lf 83418980732527781374738436) (lf 1144027563506122757) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16912982196) (lf 8265069185507607035956) (lf 16912982196) (lf 16912982196)) (node (lf 107598678076773038304280644) (lf 127552744914956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162407)) (node (node (lf 855771900466610318) (lf 98959536521244) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7047028805) (lf 8412643151291691417676) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 96767358402586) (lf 1859787) (lf 1859787)) (lf 3457381))) (node (node (node (lf 1089541) (lf 139646903238684) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 1144040757645852700) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412361) (lf 9372026978707803340900) (lf 53331750412361) (lf 53331750412361)) (lf 2056419)) (node (node (lf 11745222795) (lf 927843786745823290) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 8855274920576303972398) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126020867820175514) (lf 15235514556) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3293443)) (node (node (lf 5972893717) (lf 138547391594580) (lf 5972893717) (lf 5972893717)) (node (lf 4228325409) (lf 9371954894725486215220) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563847118798886) (lf 108861181181966) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 11208532131) (lf 981880382318559260) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 9371981929517390020684) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 104464342564896) (lf 16175177957) (lf 16175177957)) (lf 3408241))) (node (node (node (lf 1630343) (lf 123154228576300) (lf 1630343) (lf 1630343)) (node (lf 131404458762415) (lf 918836583665713196) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353741) (lf 1022424876948422668) (lf 132506252353741) (lf 132506252353741)) (lf 16980549861)) (node (node (lf 10805715087) (lf 112155823800325) (lf 10805715087) (lf 10805715087)) (node (lf 12819161239) (lf 981880382318870574) (lf 12819161239) (lf 12819161239)) (node (lf 794703) (lf 7010402336126691033100) (lf 794703) (lf 794703)) (lf 3326221)) (node (node (lf 32437539397643) (lf 1144034160575987719) (lf 32437539397643) (lf 32437539397643)) (node (lf 46734412128323) (lf 8486430117691059191866) (lf 46734412128323) (lf 46734412128323)) (node (lf 132506789404841) (lf 90169885884436) (lf 132506789404841) (lf 132506789404841)) (lf 3244363)) (node (node (lf 10847144904496058220550) (lf 1135006070465789980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 9298167932724164952142) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 972880885416919088) (lf 8523735087) (lf 8523735087)) (lf 3391869))) (node (node (node (lf 1646737) (lf 927837189676056622) (lf 1646737) (lf 1646737)) (node (lf 132503030849705) (lf 119852807913516) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 1022435872735952918) (lf 14698569875) (lf 14698569875)) (lf 1040507)) (node (node (lf 10403094675) (lf 113255335444485) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 9298194936729743179822) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709823844560) (lf 846773496364531724) (lf 123709823844560) (lf 123709823844560)) (lf 3244315)) (node (node (lf 15944730714125) (lf 1144039658604183652) (lf 15944730714125) (lf 15944730714125)) (node (lf 6912860231) (lf 8855446063959214129210) (lf 6912860231) (lf 6912860231)) (node (lf 909387) (lf 114359142055956) (lf 909387) (lf 909387)) (lf 3539285)) (node (node (lf 3288670245) (lf 1135019264605519900) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301325) (lf 1144034160575987796) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510992464) (lf 12752224318) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 9060057116)))) (node (node (node (node (lf 1335429) (lf 125351036682245) (lf 1335429) (lf 1335429)) (node (lf 3020251147) (lf 1135026961187029020) (lf 3020251147) (lf 3020251147)) (node (lf 131405666967751) (lf 9372026973210245202010) (lf 131405666967751) (lf 131405666967751)) (node (lf 958547) (lf 14765572166) (lf 958547) (lf 958547))) (node (node (lf 81000833945388945089052676) (lf 1026919680013271092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 1144052852273938476) (lf 12550824099) (lf 12550824099)) (node (lf 5973385241) (lf 936845486160740400) (lf 5973385241) (lf 5973385241)) (lf 9335178535360133824700)) (node (node (lf 810731505810817156) (lf 119852807913477) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341871) (lf 9371873829932193398836) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 90169483231246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375405)) (node (node (lf 104464343285902) (lf 5637505052) (lf 104464343285902) (lf 104464343285902)) (node (lf 13490512069) (lf 9371873843126332932172) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 104463939911706) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408231))) (node (node (node (lf 565253) (lf 98959536521221) (lf 565253) (lf 565253)) (node (lf 34637904994343) (lf 918829986595848236) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418129) (lf 9372081028500401651824) (lf 62127843418129) (lf 62127843418129)) (lf 1728691)) (node (node (lf 1187857) (lf 1008908580172857402) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 918829987132964910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218715) (lf 2056380) (lf 139103322218715) (lf 139103322218715)) (lf 3514795)) (node (node (lf 10805780631) (lf 139647037456468) (lf 10805780631) (lf 10805780631)) (node (lf 175926021652528) (lf 9372080995515052818484) (lf 175926021652528) (lf 175926021652528)) (node (lf 1071984270166999238) (lf 127552879132686) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3506491)) (node (node (lf 8338730055520019054755) (lf 1080959575597105180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107521035) (lf 1008919572671791182) (lf 6107521035) (lf 6107521035)) (node (lf 15906676941) (lf 127554087092256) (lf 15906676941) (lf 15906676941)) (lf 3539313))) (node (node (node (lf 598033) (lf 126452763508780) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 1026922976333217836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353681) (lf 1044959917515800588) (lf 132506252353681) (lf 132506252353681)) (lf 1040503)) (node (node (lf 11879456909) (lf 1008918475643289676) (lf 11879456909) (lf 11879456909)) (node (lf 104465954029718) (lf 8265123225404600696878) (lf 104465954029718) (lf 104465954029718)) (node (lf 8523571279) (lf 990873291277369356) (lf 8523571279) (lf 8523571279)) (lf 3260687)) (node (node (lf 10404224881745549475850) (lf 1080987064931844192) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 55531042086981) (lf 981886979388637242) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388489) (lf 990888684977258516) (lf 132506789388489) (lf 132506789388489)) (lf 3490125)) (node (node (lf 11745435815) (lf 102260219002908) (lf 11745435815) (lf 11745435815)) (node (lf 44535388872717) (lf 9298185947122674466894) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 7305793455477668479024) (lf 16175194319) (lf 16175194319)) (lf 3506557))) (node (node (node (lf 7379454317793767374980) (lf 981880382318559239) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1080961229026295952) (lf 1008926169741606956) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544182333624451366932) (lf 1022407286104293408) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2089211)) (node (node (lf 12013723795) (lf 1008919575154917454) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 9372080992216517935150) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709555343520) (lf 96766418878476) (lf 123709555343520) (lf 123709555343520)) (lf 3490077)) (node (node (lf 1279038238836817932) (lf 1144040757645852677) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 927851487757353094) (lf 8855464078357723643962) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007659) (lf 846773497035620374) (lf 1007659) (lf 1007659)) (lf 3391835)) (node (node (lf 7046832169) (lf 1026933971449659420) (lf 7046832169) (lf 7046832169)) (node (lf 130306960629901) (lf 1135030259721961556) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488242360368) (lf 13960183888) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 98964972404764)))) (node (node (node (node (lf 1597575) (lf 126450682527751) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 1080987063388209180) (lf 11745452171) (lf 11745452171)) (node (lf 936862535504150670) (lf 9371972933313251541088) (lf 936862535504150670) (lf 936862535504150670)) (lf 974899)) (node (node (lf 112159850864772) (lf 1080962875541815348) (lf 112159850864772) (lf 112159850864772)) (node (lf 31339638464533) (lf 8264952088618760306734) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159866572952) (lf 15235153968) (lf 123159866572952) (lf 123159866572952)) (lf 17114808558)) (node (node (lf 1252013892092182534) (lf 125351037140997) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 17114325179) (lf 1080962874132299828) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 96766553096206) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506477)) (node (node (lf 6509830173) (lf 131948911886364) (lf 6509830173) (lf 6509830173)) (node (lf 14027399365) (lf 8265123241897275113548) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 90170691190816) (lf 7584194637) (lf 7584194637)) (lf 3342697))) (node (node (node (lf 1613957) (lf 112155286667269) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 1008901980485435436) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595533) (lf 1022401787203895308) (lf 132505178595533) (lf 132505178595533)) (lf 8389566549)) (node (node (lf 5435957263) (lf 1080966174076698682) (lf 5435957263) (lf 5435957263)) (node (lf 12416606375) (lf 9371864819434403758126) (lf 12416606375) (lf 12416606375)) (node (lf 123160135155916) (lf 1022435875957178438) (lf 123160135155916) (lf 123160135155916)) (lf 3211529)) (node (node (lf 12416393365) (lf 1026940570734198874) (lf 12416393365) (lf 12416393365)) (node (lf 97322144410151951708749891) (lf 8486421110491804434490) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1908841) (lf 84672327663636) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 88255274414891845003001860) (lf 918833285130780700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698520779) (lf 1144027563506171982) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 12617809956) (lf 7584211047) (lf 7584211047)) (lf 3473779))) (node (node (node (lf 1384583) (lf 138547391594540) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 1144016568389681196) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 936826794463068174) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16443449529)) (node (node (lf 14027202705) (lf 1080976068271767557) (lf 14027202705) (lf 14027202705)) (node (lf 1515701) (lf 9371927869829187059758) (lf 1515701) (lf 1515701)) (node (lf 6510288929) (lf 990876589812301836) (lf 6510288929) (lf 6510288929)) (lf 3178773)) (node (node (lf 12550627467) (lf 1144037459715145824) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 1144016568389894202) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145161) (lf 891816090245054484) (lf 16175145161) (lf 16175145161)) (lf 3244369)) (node (node (lf 127005338427555) (lf 1035930175722176540) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531386380) (lf 9298239990318203011150) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 118759067680816) (lf 16040911023) (lf 16040911023)) (lf 3408255))) (node (node (node (lf 1812062219) (lf 1135002772535476270) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 1144034160575987756) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486509076) (lf 1022435873407041568) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1711436586065756268)) (node (node (lf 7748434236364146507923) (lf 1035941170838618117) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 8855274923874838855732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811075) (lf 120958896668684) (lf 811075) (lf 811075)) (lf 3244321)) (node (node (lf 12819112091) (lf 1135039056419192944) (lf 12819112091) (lf 12819112091)) (node (lf 1035941177349128326) (lf 9298194943326812946490) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941731) (lf 107762206408726) (lf 1941731) (lf 1941731)) (lf 3539291)) (node (node (lf 12416524455) (lf 1144027563506122780) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132620) (lf 1144046255204073556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856689) (lf 7305793463174249873470) (lf 132507057856689) (lf 132507057856689)) (lf 112155286536197))))) (node (node (node (node (node (lf 155659) (lf 5637373957) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 131948912214044) (lf 12416589993) (lf 12416589993)) (node (lf 5436465223) (lf 9298167939321234718810) (lf 5436465223) (lf 5436465223)) (node (lf 8892402629997261095088) (lf 114362363281476) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403045515) (lf 918833285130780677) (lf 10403045515) (lf 10403045515)) (node (lf 1482931) (lf 1144037459110920236) (lf 1482931) (lf 1482931)) (node (lf 5973270551) (lf 1022431475628900388) (lf 5973270551) (lf 5973270551)) (lf 208915598835820)) (node (node (lf 46732801155093) (lf 1135020364117164037) (lf 46732801155093) (lf 46732801155093)) (node (lf 138551150198964) (lf 9371864822732938641460) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859747) (lf 114358605185036) (lf 1859747) (lf 1859747)) (lf 3178789)) (node (node (lf 12819062935) (lf 1144052852743716988) (lf 12819062935) (lf 12819062935)) (node (lf 7047028807) (lf 927853679062138956) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 87971265249306) (lf 2056431) (lf 2056431)) (lf 3375461))) (node (node (node (lf 1597587) (lf 138547391594524) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 1135032458745249820) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 9372026976508780085344) (lf 1712209) (lf 1712209)) (lf 2007267)) (node (node (lf 11745239183) (lf 1144013270459334708) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740197) (lf 8043618181331607306286) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 124807724630084) (lf 121510733373595) (lf 121510733373595)) (lf 3187075)) (node (node (lf 2214797335) (lf 131950321729620) (lf 2214797335) (lf 2214797335)) (node (lf 17114325167) (lf 8486511179185817124916) (lf 17114325167) (lf 17114325167)) (node (lf 65427989127207) (lf 7305793436785970806798) (lf 65427989127207) (lf 65427989127207)) (lf 3375413)) (node (node (lf 2617548835) (lf 918829986595848220) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 9298167931624653324364) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 101165807632416) (lf 8389501005) (lf 8389501005)) (lf 3539307))) (node (node (node (lf 1171591) (lf 8926167084) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 1008905279020367916) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573265) (lf 1022413881831981068) (lf 123709085573265) (lf 123709085573265)) (lf 2072821)) (node (node (lf 5436088337) (lf 1144016568860000314) (lf 5436088337) (lf 5436088337)) (node (lf 12819259559) (lf 8855364992568851546158) (lf 12819259559) (lf 12819259559)) (node (lf 794715) (lf 15235481688) (lf 794715) (lf 794715)) (lf 3195149)) (node (node (lf 7969822190145161576596) (lf 1135026961187028997) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161600707) (lf 8043708259921224646714) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404901) (lf 87970862596116) (lf 132506789404901) (lf 132506789404901)) (lf 3195205)) (node (node (lf 1026919682362613892) (lf 1026919677798285340) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698504387) (lf 9371927887421373104206) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 12617826342) (lf 7449927759) (lf 7449927759)) (lf 3187075))) (node (node (node (lf 1646725) (lf 837765197128482862) (lf 1646725) (lf 1646725)) (node (lf 7583703085) (lf 1080977167783411756) (lf 7583703085) (lf 7583703085)) (node (lf 6107603027) (lf 1022424877485293588) (lf 6107603027) (lf 6107603027)) (lf 134155989614776)) (node (node (lf 3422773267) (lf 1144026464464650316) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 8486529190285791756334) (lf 1531963) (lf 1531963)) (node (lf 123709890961569) (lf 87970325725196) (lf 123709890961569) (lf 123709890961569)) (lf 3227927)) (node (node (lf 981886983751221386) (lf 1135032458745249797) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026932878649892996) (lf 9371927876426256826426) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893003) (lf 990899680093700116) (lf 893003) (lf 893003)) (lf 3424597)) (node (node (lf 2751782949) (lf 1008918473160097820) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 1035947767908483156) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 114361557975096) (lf 62129856913489) (lf 62129856913489)) (lf 138547525812229)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855827861532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1026940568519524380) (lf 3154485291) (lf 3154485291)) (node (lf 5302214671) (lf 9298194960918998990938) (lf 5302214671) (lf 5302214671)) (node (lf 974965) (lf 8560226107782356140102) (lf 974965) (lf 974965))) (node (node (lf 42334217707533) (lf 98961684070407) (lf 42334217707533) (lf 42334217707533)) (node (lf 1532083) (lf 1144040757645852716) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 124809335062566) (lf 1777753) (lf 1777753)) (lf 1139548161054703804)) (node (node (lf 83418980840616371656237060) (lf 1144027563976278094) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564735) (lf 8486430114392524308532) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 81373390077966) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227943)) (node (node (lf 87971266216078) (lf 102258474057756) (lf 87971266216078) (lf 87971266216078)) (node (lf 5973352521) (lf 8486430127586663841868) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 101165404979226) (lf 1859755) (lf 1859755)) (lf 3506533))) (node (node (node (lf 106501) (lf 139646432673799) (lf 106501) (lf 106501)) (node (lf 11068532859376786243596) (lf 1135039055815114780) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62128917192783) (lf 9372081021903331885156) (lf 62128917192783) (lf 62128917192783)) (lf 2056403)) (node (node (lf 13892706443) (lf 927843786880041018) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025301) (lf 9297996778346138517550) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224362949183415074970) (lf 16846127292) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326211)) (node (node (lf 3825475609) (lf 139646433132549) (lf 3825475609) (lf 3825475609)) (node (lf 4228259873) (lf 9371972909123995729972) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563297027211302) (lf 114358739402766) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803)) (node (node (lf 11476967587) (lf 1008901980485435420) (lf 11476967587) (lf 11476967587)) (node (lf 5167996939) (lf 9372026965513663807564) (lf 5167996939) (lf 5167996939)) (node (lf 16980517101) (lf 114359947362336) (lf 16980517101) (lf 16980517101)) (lf 3441009))) (node (node (node (lf 139271) (lf 125351036813317) (lf 139271) (lf 139271)) (node (lf 131403519221903) (lf 927843783054671916) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556881) (lf 1022425976460066828) (lf 123709085556881) (lf 123709085556881)) (lf 16980549813)) (node (node (lf 11879456911) (lf 112159112200268) (lf 11879456911) (lf 11879456911)) (node (lf 104465954128038) (lf 1008901980485746734) (lf 104465954128038) (lf 104465954128038)) (node (lf 1040481) (lf 7305550241306580729868) (lf 1040481) (lf 1040481)) (lf 3162383)) (node (node (lf 50031738724379) (lf 1144034161180262490) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 8855364999165921312826) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638257865) (lf 846773496901402644) (lf 15638257865) (lf 15638257865)) (lf 3375437)) (node (node (lf 10847144907794660253702) (lf 1144013269854748700) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535388921925) (lf 9371954909019137376334) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 120958896963632) (lf 7449731119) (lf 7449731119)) (lf 3416479))) (node (node (node (lf 1384601) (lf 95663149137925) (lf 1384601) (lf 1384601)) (node (lf 132503030849681) (lf 123151745450028) (lf 132503030849681) (lf 132503030849681)) (node (lf 119860928987282) (lf 124809334931478) (lf 119860928987282) (lf 119860928987282)) (lf 1007707)) (node (node (lf 12013707411) (lf 113258623828046) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 9371981913024715604014) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1013430876934635680) (lf 7010555458514021908492) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277083)) (node (node (lf 18143888187405) (lf 1144039658738401380) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 9298167921729048674362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 14765162516) (lf 909355) (lf 909355)) (lf 3211609)) (node (node (lf 3825541157) (lf 1144026463994478620) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323533) (lf 1026943867054456916) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992432) (lf 13154877508) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 95660598853637)))) (node (node (node (node (lf 1597573) (lf 125353251864604) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 1144034160575987740) (lf 3959808043) (lf 3959808043)) (node (lf 114912858267791) (lf 9372081016405773746266) (lf 114912858267791) (lf 114912858267791)) (node (lf 958515) (lf 118761215164496) (lf 958515) (lf 958515))) (node (node (lf 79174300680324) (lf 1026919677798285319) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824083) (lf 6862999539014284247086) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210304249880) (lf 1022431476434206768) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 2089087)) (node (node (lf 98966046916740) (lf 119855693643860) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823216705583) (lf 981883680853753908) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644005) (lf 91268994875406) (lf 134705812644005) (lf 134705812644005)) (lf 3391789)) (node (node (lf 104463940632718) (lf 119852807585820) (lf 104463940632718) (lf 104463940632718)) (node (lf 14027399367) (lf 981896874993287244) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 114359544709146) (lf 1941613) (lf 1941613)) (lf 3424615))) (node (node (node (lf 1155205) (lf 98964972404780) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 927837185984806956) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 1022395190134030348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1126034062429536434)) (node (node (lf 1140973581) (lf 1026922976333217797) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 8043699246124900122670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053766861) (lf 1022425980218163268) (lf 139103053766861) (lf 139103053766861)) (lf 3547567)) (node (node (lf 12416393367) (lf 1008926172224684122) (lf 12416393367) (lf 12416393367)) (node (lf 175926021586976) (lf 7600977394952135344186) (lf 175926021586976) (lf 175926021586976)) (node (lf 1071984270166999206) (lf 6493947549655459119124) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3522875)) (node (node (lf 1351717) (lf 1135002771930857500) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1035941170838667342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980484301) (lf 846773497975144484) (lf 16980484301) (lf 16980484301)) (lf 3359091))) (node (node (node (lf 79791760605869320014184452) (lf 131948911886341) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651726) (lf 1035930175722176556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609906966728) (lf 15234859020) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 974951)) (node (node (lf 14026940557) (lf 1026932871938015237) (lf 14026940557) (lf 14026940557)) (node (lf 104465551376534) (lf 8486484154289517969454) (lf 104465551376534) (lf 104465551376534)) (node (lf 1040463) (lf 81373255860236) (lf 1040463) (lf 1040463)) (lf 3293455)) (node (node (lf 10404368996933625331722) (lf 1144037459110920197) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 97926090784102505085681668) (lf 1008908577555513402) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789388457) (lf 96766955749396) (lf 132506789388457) (lf 132506789388457)) (lf 3539277)) (node (node (lf 127005338443943) (lf 981886979388424220) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124497688531386436) (lf 9371972923417646891086) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194287) (lf 107763951239216) (lf 16175194287) (lf 16175194287)) (lf 3539325))) (node (node (node (lf 1138699) (lf 1026916381478387758) (lf 1138699) (lf 1138699)) (node (lf 131953275027600) (lf 1026940568519524396) (lf 131953275027600) (lf 131953275027600)) (node (lf 12544308436063486623764) (lf 1022413883174158368) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2056411)) (node (node (lf 14161207443) (lf 1008919575289135182) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 7600896326860307644468) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013430876934635680) (lf 101164465455116) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3522845)) (node (node (lf 1279039888305586188) (lf 1144040758115811430) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8486430125394151096454) (lf 9298185936127558189114) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 96767089967126) (lf 614443) (lf 614443)) (lf 3440987)) (node (node (lf 7046897705) (lf 1035941170838618140) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132676) (lf 1144037459110920276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312604388730732592) (lf 14497054808) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 98965106622492)))) (node (node (node (node (lf 1204363) (lf 126452897726492) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 1135030259721961500) (lf 12550758563) (lf 12550758563)) (node (lf 8781587041621250719886) (lf 8855473106447699329120) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 811091)) (node (node (lf 1171471) (lf 1135006070465789957) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530148) (lf 8855247898978539700270) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1794139) (lf 11812167728) (lf 1794139) (lf 1794139)) (lf 140204511707326)) (node (node (lf 1253527) (lf 125353251864660) (lf 1253527) (lf 1253527)) (node (lf 12819325103) (lf 1144013269855010868) (lf 12819325103) (lf 12819325103)) (node (lf 8707908163813707907236) (lf 101164599672846) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522861)) (node (node (lf 10625756950164750401552) (lf 138546786959388) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270277) (lf 8855419052257054507084) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 91270202834976) (lf 7584194605) (lf 7584194605)) (lf 3359083))) (node (node (node (lf 122887) (lf 112159112134700) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169894) (lf 1026916379263352876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858316945) (lf 1022405085738827788) (lf 114912858316945) (lf 114912858316945)) (lf 8389566517)) (node (node (lf 2214731789) (lf 1080966172666970119) (lf 2214731789) (lf 2214731789)) (node (lf 12416606359) (lf 927837186387722286) (lf 12416606359) (lf 12416606359)) (node (lf 138553499295962) (lf 124809335324742) (lf 138553499295962) (lf 138553499295962)) (lf 3227913)) (node (node (lf 14563877013) (lf 1035947767908483077) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 8855355991966666555450) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 6051252713483388846100) (lf 62129454243941) (lf 62129454243941)) (lf 3473729)) (node (node (lf 125906229436579) (lf 927840484519739420) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980235) (lf 8265123242996786741326) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 990899681167441956) (lf 8523751535) (lf 8523751535)) (lf 3506547))) (node (node (node (lf 1646727) (lf 139646432804869) (lf 1646727) (lf 1646727)) (node (lf 26941189365801) (lf 1008918473160097836) (lf 26941189365801) (lf 26941189365801)) (node (lf 8855446076609906933904) (lf 1022431474152505358) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 15638143161)) (node (node (lf 1204243) (lf 1080976069681348684) (lf 1204243) (lf 1204243)) (node (lf 1515689) (lf 8486511175887282241582) (lf 1515689) (lf 1515689)) (node (lf 6510223393) (lf 84671790792716) (lf 6510223393) (lf 6510223393)) (lf 3195157)) (node (node (lf 14698111115) (lf 1035953265466703877) (lf 14698111115) (lf 14698111115)) (node (lf 918844288368394372) (lf 8265123232001670463546) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175145129) (lf 972880883537870868) (lf 16175145129) (lf 16175145129)) (lf 3260753)) (node (node (lf 15503515811) (lf 1080966172666970140) (lf 15503515811) (lf 15503515811)) (node (lf 12249124496039062568972) (lf 9372026966613175435342) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 14765391920) (lf 17114718415) (lf 17114718415)) (lf 3441023))) (node (node (node (lf 9597722763) (lf 1144009971319816197) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 1026943867054456876) (lf 3959857203) (lf 3959857203)) (node (lf 729171) (lf 1044959918857977888) (lf 729171) (lf 729171)) (lf 1711436586065756268)) (node (node (lf 1220629) (lf 1035941172919189582) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 9371783757939645825076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811043) (lf 12617613324) (lf 811043) (lf 811043)) (lf 3277089)) (node (node (lf 10805764239) (lf 1135039056553410672) (lf 10805764239) (lf 10805764239)) (node (lf 1646665) (lf 9371981919621785370682) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 14765178902) (lf 2056429) (lf 2056429)) (lf 3318163)) (node (node (lf 15637749927) (lf 119852807913500) (lf 15637749927) (lf 15637749927)) (node (lf 8707854107422429315212) (lf 1144052852273938516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057660081) (lf 114361960628286) (lf 132507057660081) (lf 132507057660081)) (lf 112155286536199))))) (node (node (node (node (node (lf 286731) (lf 5637373959) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 138546787287068) (lf 15637815465) (lf 15637815465)) (node (lf 44535523106831) (lf 9371954915616207143002) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367919390896) (lf 118760409858116) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7453250302387237781643) (lf 918833288956182580) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 1080989262411497516) (lf 12550840499) (lf 12550840499)) (node (lf 7986683927) (lf 124809335046180) (lf 7986683927) (lf 7986683927)) (lf 139104664395965)) (node (node (lf 46732801187861) (lf 1135020364721520718) (lf 46732801187861) (lf 46732801187861)) (node (lf 138551150198964) (lf 927840484922605620) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 1044956069225103372) (lf 1876069) (lf 1876069)) (lf 3227941)) (node (node (lf 12819062927) (lf 1144052852877934716) (lf 12819062927) (lf 12819062927)) (node (lf 5436416069) (lf 8043708269816829296716) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 7010555466210603302938) (lf 1958091) (lf 1958091)) (lf 3391845))) (node (node (node (lf 1597603) (lf 138547525812252) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 1144039658134208540) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750412365) (lf 9372081019704308629600) (lf 53331750412365) (lf 53331750412365)) (lf 2007251)) (node (node (lf 13892722831) (lf 918836583665713157) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447589) (lf 8264979110216524578862) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126020867820241098) (lf 124808529936464) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3227907)) (node (node (lf 2214797333) (lf 131950455947348) (lf 2214797333) (lf 2214797333)) (node (lf 2089151) (lf 8855446060660679245876) (lf 2089151) (lf 2089151)) (node (lf 57731273252903) (lf 7674728318260832927758) (lf 57731273252903) (lf 57731273252903)) (lf 3424565)) (node (node (lf 3422855203) (lf 927837185984806940) (lf 3422855203) (lf 3422855203)) (node (lf 1663051) (lf 9371954907919625748556) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 120958896832544) (lf 8389500973) (lf 8389500973)) (lf 3285391))) (node (node (node (lf 1237127) (lf 119852807585797) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 1026919677798285356) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178595473) (lf 124807187365900) (lf 132505178595473) (lf 132505178595473)) (lf 2007269)) (node (node (lf 5436219409) (lf 1144016568994218042) (lf 5436219409) (lf 5436219409)) (node (lf 12819259543) (lf 9298086850338686091310) (lf 12819259543) (lf 12819259543)) (node (lf 6510305359) (lf 1859804) (lf 6510305359) (lf 6510305359)) (lf 3244301)) (node (node (lf 1269787) (lf 1144034160575987717) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8265069188806141919290) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257893) (lf 6493992585651732906004) (lf 15638257893) (lf 15638257893)) (lf 3342661)) (node (node (lf 1368103) (lf 1035926877187244060) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 8486511193479468286030) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 101166881374256) (lf 7449927727) (lf 7449927727)) (lf 3219847))) (node (node (node (lf 1253521) (lf 837765197262700590) (lf 1253521) (lf 1253521)) (node (lf 7583703081) (lf 1135020364117164076) (lf 7583703081) (lf 7583703081)) (node (lf 745555) (lf 15234924564) (lf 745555) (lf 745555)) (lf 15571026104)) (node (node (lf 82814444134824463330082835) (lf 1144026463994478599) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638576115755) (lf 9371972905825460846638) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709890896033) (lf 6493992581253686394892) (lf 123709890896033) (lf 123709890896033)) (lf 3277079)) (node (node (lf 18143888236565) (lf 1135032459349426276) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 8412724206189379584058) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 7674737328758622568468) (lf 892971) (lf 892971)) (lf 3473749)) (node (node (lf 3288670247) (lf 1026932871938015260) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849485) (lf 1080983764853276756) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856716849) (lf 882809993186279486) (lf 62129856716849) (lf 62129856716849)) (lf 2953019397)))) (node (node (node (node (lf 1138821) (lf 123151744991239) (lf 1138821) (lf 1138821)) (node (lf 3020251171) (lf 1035947767908483100) (lf 3020251171) (lf 3020251171)) (node (lf 5302181903) (lf 9371981937213971415130) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 114362497499206) (lf 1007733) (lf 1007733))) (node (node (lf 42334217805837) (lf 981883680853491717) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 1135039055815114796) (lf 1466531) (lf 1466531)) (node (lf 6510288981) (lf 15235072038) (lf 6510288981) (lf 6510288981)) (lf 1139548161054572732)) (node (node (lf 810731505810817156) (lf 1144027563506122759) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228341807) (lf 8855364995867386429492) (lf 4228341807) (lf 4228341807)) (node (lf 107598382910851810972958756) (lf 82472901722126) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3260711)) (node (node (lf 104464343318678) (lf 112155286667292) (lf 104464343318678) (lf 104464343318678)) (node (lf 7047094345) (lf 8855365009061525962828) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 120958896783386) (lf 2056395) (lf 2056395)) (lf 3539301))) (node (node (node (lf 172037) (lf 139647037456412) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 1144046255204073500) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 9372026979807314968678) (lf 62127843418185) (lf 62127843418185)) (lf 1859795)) (node (node (lf 13892968591) (lf 102263507550266) (lf 13892968591) (lf 13892968591)) (node (lf 103915996881045) (lf 9371783754641110941742) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126020317460381850) (lf 1540195) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3416479)) (node (node (lf 5972959257) (lf 139646903238740) (lf 5972959257) (lf 5972959257)) (node (lf 3825606689) (lf 9371981916323250487348) (lf 3825606689) (lf 3825606689)) (node (lf 128108608413863) (lf 118756785979406) (lf 128108608413863) (lf 128108608413863)) (lf 3440955)) (node (node (lf 12013838499) (lf 1026916379263352860) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 9372081008709192351820) (lf 6107553867) (lf 6107553867)) (node (lf 16175177933) (lf 118757993938976) (lf 16175177933) (lf 16175177933)) (lf 3457393))) (node (node (node (lf 204817) (lf 125353251864620) (lf 204817) (lf 204817)) (node (lf 7010555477762724118670) (lf 981886979388424236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579089) (lf 1022431474018287628) (lf 132505178579089) (lf 132505178579089)) (lf 16443547829)) (node (node (lf 14026940559) (lf 981896874993221637) (lf 14026940559) (lf 14026940559)) (node (lf 104465954128022) (lf 1080959575597416494) (lf 104465954128022) (lf 104465954128022)) (node (lf 745551) (lf 6493920523659648335884) (lf 745551) (lf 745551)) (lf 3211535)) (node (node (lf 50031738707987) (lf 1035951066443415557) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412161093) (lf 9298086856935755857978) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257833) (lf 7010555462912068419604) (lf 15638257833) (lf 15638257833)) (lf 3440973)) (node (node (lf 11342766243) (lf 918836583665713180) (lf 11342766243) (lf 11342766243)) (node (lf 44535388921869) (lf 8486529207877977800782) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 12617908272) (lf 16175194343) (lf 16175194343)) (lf 3441021))) (node (node (node (lf 1646745) (lf 95666437783598) (lf 1646745) (lf 1646745)) (node (lf 97318457376912) (lf 125351037141036) (lf 97318457376912) (lf 97318457376912)) (node (lf 48933972254741) (lf 124807187480602) (lf 48933972254741) (lf 48933972254741)) (lf 1007675)) (node (node (lf 14161191059) (lf 981897977390645326) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 9298239972726016966702) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709823844512) (lf 7231916387398939181068) (lf 123709823844512) (lf 123709823844512)) (lf 3375389)) (node (node (lf 1279039888305635348) (lf 1135033558256893957) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 127007486189767) (lf 9371954898024021098554) (lf 127007486189767) (lf 127007486189767)) (node (lf 811083) (lf 127553281785876) (lf 811083) (lf 811083)) (lf 3277145)) (node (node (lf 7046766629) (lf 981897974504865820) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 1035951066443415636) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225344864161882050265136) (lf 120959568150598) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 95666437472284)))) (node (node (node (node (lf 1138823) (lf 125353386082332) (lf 1138823) (lf 1138823)) (node (lf 11745452195) (lf 1026943867054456860) (lf 11745452195) (lf 11745452195)) (node (lf 113813078204559) (lf 8855464099248444571744) (lf 113813078204559) (lf 113813078204559)) (node (lf 974947) (lf 14765654096) (lf 974947) (lf 974947))) (node (node (lf 918813498284261508) (lf 1035926879268028468) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 7600869301964008489006) (lf 1482805) (lf 1482805)) (node (lf 15101272265) (lf 124809335144496) (lf 15101272265) (lf 15101272265)) (lf 8523800639)) (node (node (lf 98966248267908) (lf 119852807913479) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819325103) (lf 1008905279020630068) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 7231916388498450808846) (lf 128108474179749) (lf 128108474179749)) (lf 3440941)) (node (node (lf 1318945) (lf 123151745122332) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 1008918473160163404) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 14765211674) (lf 7584194661) (lf 7584194661)) (lf 3457383))) (node (node (node (lf 1220741) (lf 102258474057733) (lf 1220741) (lf 1220741)) (node (lf 34637904994319) (lf 95663149137964) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461298454544) (lf 1022398488668962828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007157)) (node (node (lf 2214731791) (lf 1026922978548154426) (lf 2214731791) (lf 2214731791)) (node (lf 9002857884217955877012) (lf 8265060175009817395246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218701) (lf 15235317828) (lf 139103322218701) (lf 139103322218701)) (lf 3383707)) (node (node (lf 14563877015) (lf 1008926172358901850) (lf 14563877015) (lf 14563877015)) (node (lf 175925618933792) (lf 8043699252721969889338) (lf 175925618933792) (lf 175925618933792)) (node (lf 1044962122311188646) (lf 846761402273316884) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3350935)) (node (node (lf 55528894308389) (lf 1144009971319816220) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893214411) (lf 1080977167783460942) (lf 13893214411) (lf 13893214411)) (node (lf 1135039063399366860) (lf 96768029491236) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3391859))) (node (node (node (lf 1187975) (lf 131950321729580) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715618958) (lf 1080966172666970156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8265082710607389065360) (lf 1022413881966198798) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16443580633)) (node (node (lf 11879587985) (lf 1026932874152804428) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 8855419035764380090414) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 6493947545257412608012) (lf 1843297) (lf 1843297)) (lf 3326223)) (node (node (lf 12550627475) (lf 1144037459580928096) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 1035930175722389562) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241481) (lf 101165002326036) (lf 15638241481) (lf 15638241481)) (lf 3457359)) (node (node (lf 15503532199) (lf 1008908577555300380) (lf 15503532199) (lf 15503532199)) (node (lf 12248998395249496195084) (lf 8855473096552094679118) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718439) (lf 108863462883376) (lf 17114718439) (lf 17114718439)) (lf 3359103))) (node (node (node (lf 1006739467) (lf 1035923578652311557) (lf 1006739467) (lf 1006739467)) (node (lf 1080961229026295952) (lf 1080983764853276716) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974708232082422267924) (lf 124807187529760) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2056379)) (node (node (lf 12013756563) (lf 1026933971449659397) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 837768492375031860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 855787292689154060) (lf 827491) (lf 827491)) (lf 3178785)) (node (node (lf 10805797015) (lf 1144040758250029158) (lf 10805797015) (lf 10805797015)) (node (lf 1035937878814244998) (lf 9371972912422530613306) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133264657432618) (lf 12617695254) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755)) (node (node (lf 11342766245) (lf 1080977167783411740) (lf 11342766245) (lf 11342766245)) (node (lf 8117504253868195217548) (lf 1144039658134208596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192074417) (lf 1802428) (lf 132507192074417) (lf 132507192074417)) (lf 102258473926661)))) (node (node (node (node (lf 1335435) (lf 131948911755269) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 1144037459110920220) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416656526) (lf 9298194964217533874272) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 811059)) (node (node (lf 9961448974183116652550) (lf 1135006071070359604) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11363716797751741530132) (lf 9371756733043346669614) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12765696388194831515674) (lf 16845766704) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17114808510)) (node (node (lf 1237139) (lf 126450682986501) (lf 1237139) (lf 1237139)) (node (lf 140200551866543) (lf 8265123228703135580212) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 12617629710) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359023)) (node (node (lf 15100813465) (lf 139646432804892) (lf 15100813465) (lf 15100813465)) (node (lf 15638012101) (lf 9371927886321861476428) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 846773497706709024) (lf 8389501029) (lf 8389501029)) (lf 3391851))) (node (node (node (lf 188423) (lf 113258623778860) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169870) (lf 1135002771930857516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085573321) (lf 1022407284762116108) (lf 123709085573321) (lf 123709085573321)) (lf 7852564565)) (node (node (lf 3288473613) (lf 1080966174210916410) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 8043708253324154880046) (lf 12819308711) (lf 12819308711)) (node (lf 1135030266232520908) (lf 15235334214) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3260681)) (node (node (lf 12416458905) (lf 1035947769988956250) (lf 12416458905) (lf 12416458905)) (node (lf 13624713411) (lf 9298077849736501100602) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 6493974571253223391252) (lf 62129454243913) (lf 62129454243913)) (lf 3522881)) (node (node (lf 810740302977712260) (lf 98961684070428) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893198019) (lf 8412697195586731589710) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 107763145932836) (lf 7584211023) (lf 7584211023)) (lf 3539315))) (node (node (node (lf 1187973) (lf 139646903238700) (lf 1187973) (lf 1187973)) (node (lf 3288719405) (lf 1144026463994478636) (lf 3288719405) (lf 3288719405)) (node (lf 8855446076609772716176) (lf 15234875406) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16376463576)) (node (node (lf 1543675923) (lf 1135019264605519877) (lf 1543675923) (lf 1543675923)) (node (lf 1515673) (lf 8855446057362144362542) (lf 1515673) (lf 1515673)) (node (lf 53332287299617) (lf 6493974566855176880140) (lf 53332287299617) (lf 53332287299617)) (lf 3227925)) (node (node (lf 14698373275) (lf 1035953267547095140) (lf 14698373275) (lf 14698373275)) (node (lf 8412634141899923931268) (lf 8486484160886587736122) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 120958896734228) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342673)) (node (node (lf 15503581351) (lf 1135009369000722460) (lf 15503581351) (lf 15503581351)) (node (lf 12249124497688531337228) (lf 9372081009808703979598) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718383) (lf 127555160834096) (lf 17114718383) (lf 17114718383)) (lf 3473791))) (node (node (node (lf 10403029131) (lf 1144009971790233646) (lf 10403029131) (lf 10403029131)) (node (lf 3557187619) (lf 1035951066443415596) (lf 3557187619) (lf 3557187619)) (node (lf 729159) (lf 15235022880) (lf 729159) (lf 729159)) (lf 208915598884980)) (node (node (lf 46731190509587) (lf 1035941173053407310) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227823600260169882) (lf 7600977391653600460852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 104463000387596) (lf 1876195) (lf 1876195)) (lf 3326241)) (node (node (lf 12819112087) (lf 1144046255673950320) (lf 12819112087) (lf 12819112087)) (node (lf 4899528773) (lf 9298239979323086733370) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 6493974574551758274586) (lf 1941707) (lf 1941707)) (lf 3440993)) (node (node (lf 11879653541) (lf 123151745450012) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898083468) (lf 8412724223781565628506) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789224625) (lf 14765506622) (lf 132506789224625) (lf 132506789224625)) (lf 112159246352412))))))
set_option maxRecDepth 524288 in
private def p25757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19442e1852b038e3d7c128820b043239044614f5f861a3b0a7aec4e51cf53d4614e878b8f161ec4394465990b6168c29d84f70cb23d4444f86410a1a1e243e18717044e082c10888c31eb70a3418b82f786160bda32cc5a30a7613dc31486370cb214343c287890fb21f0c3c88717044e15b410888c3063e0c5c4c282cd0ca2071c2954f599ea600ec79e8967104a14ec43d8f4710b63d5e32084f70b46097c106850d044e3d563c487c30e2d3d4e44f8f498c923d427a0c25f1e81395672a86229e8f3d247a8889f00763cf47a389669ea300dc01c82851ea11c7e3ec871e9ea30b6c15a4f4980763cf44b386491e913cfe0dc8c8092571424664482580763cf44b38f3f0c9224ac44f8f4910493d3e2e984430c013d3610c831704b13d2e02f806304dd20966a488249e93227c7a3c1b910b51a762e8869c9a9300dc01c8107061635227a2c5cf0a693cfe7848f3f1dae26127a1c45b0e713d06106823c9e7f135448385d30c02110c32f806100ca126a79ec4ff0c8e154428c4f3b85b60c2a79cc7b10f151a9601e86a49e6f0c8c1374f358b8614a235ec7c10d7a015237fc75f033a1cdc37f475b886e1d6c02a4f338c72167c27b82b5036a143433e8f318f121f0c3e74f2f826a01ca796c24703c13cae7898f110cc51b8e3e286e29e5312640394f11827e3c423dbc7cd0f6e188a78bc19d1e2e1b92793c49502161db436ec7c70db912561c484949e4b131426884cf17992ef626a8bbc9cf3132c5e24c05984e134460246c59cf21b12791c4991e43114c0394f1f86220c3c5794f1d808e012416a4f1b8c821ee63e187b90c453c6637b86cd8f8a1b3278bc7c10df52f0e26884d517853c563e386c49e270504788c0d700e53c3e023804905a13c361d0865e9e1703640394f099e1232ca35fc49500aa1afc3b7475b8d7a1f043ad4f098cee0c22783c04504b11c1e3e087069e0b25ac4b680729e07033c0394f01828601ca77fc21105d93bf61a28372877b169c3404293852a0a4c1de431f8ce6177c18f47358e6a1d043bd4efb8ce6175c34e4ef98286081477bc0db00e53976337814d1cb93bd63a087348f2f1ec43cb4e878aee3a1c3984ef384be08fa34cc7d70e56186e33586990c360ba2778c45b0f913bbe2f6825b04a115f62be8579064e1a82776c0db08be01c413c4e998b3a3a62744c4f91d113bae2c5862f09593ba61b585289dcf14f42f64ee5811e0d4c1ee4ee388761072770c25f06693b7e1db83f48dd31f143744edd8d7e015276dc11d00e51ade35b87129db316bc30047a18f4215da76bc5d10d353b56259868f0c4e129a75bc6770c660a4c14a8eb7095d1f2e33b84a90c660bfa357c6af0f953b4e21485f09d6708647594ed18432164a767c0af083d1dc63ec87709d9b19a42d3825f0d020cd43c0c7cb0f9a1cea359c6b30f0138be33b8e2e9d97087c0ad8ec986323aaa13ac677051a0c6417c427184ea01a41384ec78cee0c6c3504ec587860efc014467b8cd619ec7478ec38cd619442e186988a5b13e42964ec18b4a1a1631d8684863f0c7c34e4325864a1a7275fc1fd03ee146a75ec5010a0a07823cec6b70f3a15da341c6831d7715dc3e487d90f393ae63a987830e351de635987789d670a340a386771d651dce3e687729d6f0f140144e858cee0a3474243bd877a0ee40144eb584ca17b2759c31d05fd3ac629e852a9d5f1e543ee4ead8a0614140144eab8cee0a3417f4ea98fa21d463d887509d4f12dc2da86909d4b167421483a9011e0f6a751c5ed1d431f2c3e687aa8d4b1a9436680a09d3f38843d44e8b8b3a3a2c2f6871f0fb21ea274ec5bd1d3719ac34c4e9984ca17c274bc5b30b253a5627f864b0b62146a749cdab1ac605b467f4e91815e086418e82549d1f39fc3eb47958f861e52746c21504793a2e106826104791e7e3cf85769d130dac2964e878f621e82742c31905ed3a0e10a826304793a063b88e7f8fb21f22391c7b10e451afe3d386be9cfb00e40fb81ab038539ee06b81a29cf31f1c37c40ed81de03b431a4e77850e0bda73ac285059d39ce01b8649022d39c60d581c09cdf19241594e6d80960d0c1db83729cd70e4c1ca83f49cd31764733c3b70b25043e075813b021d39961dd85929cc7012c1cc80729b6736cc2f48dac9cc314043398634812b00d404a4e5f8d6e1f243414e5d85de188424f4e5b83721ac272cc6710b62192c3464e57874601ca2b1c5630d061f2435b872b0f6a0ba42b886228ac7158c2b3862305d239563dc87c30e5d394e07481149c7319d471c46b186a618fc04784f70a261e243588e518e2e1d3c719857507b9393e033849a9c9b1d4c2bb86b30f45392e2f084229c9305640ae802888b71f64395445588aa01ac22d4e1d9c3a12ba723c3091bd538ce2d48e329c5b13dc32085a31c59391614382b69c8713fc28c4e41862238c239fc7e1066a1ad635a873e9c7f0e7432f4e3d851a18d271dc6810ace0ba271cc3c1094d38de31e85a70cf938ae17586151c5538d63ed872d8f9a1cb2719c08f045538c613e82e89c5f0a3410c82f69c5b06e42894e2b85da159c33e4e298cd6172c10686990aee1f6c3cfc7cd0f3d389e19e83930c8e0d82712c25f0b960c4c19986991c471ce4710c7d90fad387e04781709c3b11a423580289c3714042ed81df0a713866033806d04f1) (q (ReplayFast.packedGroup 6 0x13e47c347a38cde38c23d0c4f91e691e6e0248f2c8f23081478847898cde3bfa1dec66907791e1e069827885db19bc176450b89ee142a084c02f021114a627c8528837700c40dd435780660d5a1aac03306a902460168090812700b4049411b807e046a04fc03d013d028601e80a0814700f405141cb8082072a0e4c04103910436017810c839b01040e6410b805e042a1b6c04306d914ae27c852a8e2b1f3438a47638f9a1d8a3c1c7cd0f0d1b663ec86d88d771f6435d475d8fb21e42354c7a70d511c3e3d3870e8d931e9c36446d38f4e1b4a3a0c7a70eb91a9e3e086a68e1b1f0438646e58f821b9236fc7c10dbd1c763a0871c8deb1d0437a433b8f060cea3b4c7830ed11d4e3c187528de71e0c379477d8f621e823b2c7b10f5d06a63e181a881cf1f0c07347278f861c9a3afc7c30ec91d1e3e187888e6f1cdc3a3474b8e6e1e6a3a4c7370ebd1d1639b87488e231df438847098efa1c223a1c7c70e891a8e3e286a28e171f1438546238f7e188a381c7bd0c451c063dd86228db31ed431145778f4a15da360c7a30aed0ed63a583b486771d0c19d41a98e0606a235dc7010351039e36c80e680ab1b0402a46b98d760152356c6b900a90036356800c8d531aa400646ab8d560032353c6a700193ac62dd84f91d610ba633782e885d719bc17542ef8cde0bba340c6690d01127e336849e8a1b13dc286451189ee1442287c4f70a1d144e27b85129cb716a472d4f758a063dd234ec6730d393d162808f449edf10ec7b74de98b5e37a2784c6711e113bf60258efc9daf19cc76b4f8381a6025275fc4ff1d7d3a462f08e909d4f19c47534e778cee39da738c1f71ce1043e01b810e9e7b01fc04a41e1809207821bbc04b06ed0dee025837a86eb012c1ba437380960dca1bcc04b06f11a7e339869e8d3719cc34d46a18ce61a820e0c039038112ae33a84aa895319d425442ff8cee0bfa257c675095d129e33a84a6895b19d4256468f8ce21a3a04cc035013106ce28281b2868f140c1a34115806e0452088c037022102c602280b08a73140429c4e53806e394a04bc035012d026e01a809a822700dc0894117806e045a28dc4ff0a35147e27f851e8a6f140429b45358a0214d2299c5010a6506fe01c81be838b00e40e241c38072070a1afc03b06bd0d7601d835c86c700ec1b1436180760d821b2c03b06c90be633b82f885f719dc17d42fd8cee0bf271bc6691c6d147627f851c8a4313fc29046938ce21a4a348c6710d211a36338868c8d1719c43454eeb8cd23e0a75ec5ab1e79389e33a8eea95df012475e4a8f8076389a351c6a3001928fe547826304ca28fa547caef04be2a3a7c6c3770a060d1431a40878c6a03ec2c68086904b04ac0198824810f162c0438eac9f1736a47c4cde1065e373a7c3c5c30a553e16312865e9cff14040ef8e7e9f0719b43378b629f03191c2a8865e9eff168c0dc82269ecf0b7c7b34e3f899a13545e545198c8e38fc28c4f7b9ef60cbc7becd8b02d233ca7bdcd5702ce36327bcc6270cc52bae2e585c315d53dde0a081a29eeb0e5c1ce83469e53125c7944cdb82ce05b466d4f73826e04d43314f71893213ca7b7c5d3076e107a7b3c2dd00e5397e2ae82dd0cc137a62e9843b0c0d36ee16f811d059d35fe2e9855b088218023ebc6691cbd1cae10a86b7862a172c33ec6691bd10c9635b872a860b18e42cf82f78cd219f2128c5011cfd091e6dd803b1e7a091c7a48892848f0944334859f0c7219f43e487d91e921f5c1928d7f05ee36ec44183050622091c6f543259afe36ec7848f490baa0c9445042f79e9209447848d7f1b760c7c7b382190cd200ec79e88930c72167c33e87c90fb21f5c123828d05ed091e1868ec3112e14041234f679e9222827adc5490cc136ee14b8dbb1eb63d8e1828cb09b77094414b8d7f1e123d6c18285d500763cf41928f671b7625ac45b83111bd536ee01c8f631b7637ac0dc831110713db639487198f621c627b3c63d00763cf418682471ece18f401c859f1ec619ec6dd81b910a53d8e01c8f6310bd3d9e4b58f67109d091e2ea85490a6a091c7ac4f6b9b76358414d8de09eb735fc10c82971e123d6a6c0c4cf121935fe1288f091b0235fa7b4c037007219247224d7f80be018c7a48d7f112e09bc7ac4d7f9ed23d24431831300763cf44498d3f8c72167c33d4cdf9afe34fc0b58cde9ed33d2476b88a09ebf174c22184208cff19a433f4e31842a38c27a3cd4502d6339273fc5491e8936066c082510c7a00ec79e805f00c609bc7ac8e7f10ea213c4af83130b4e19ea73fc59f1ebe06e414b8039061636ea6c0cf091dae00ec79e896b1e123b5c1288f091b02017c01c80631cfe21fc1378f469ecf169c33d895e9ecb3514672816b1b093d8e0dc8dba9ec3174c22186069ebf18f44188853062619ea7acc5491eaf173c3014f4790be097c0dc8db69cff0c6c34e4de98cfa1a6673f869899c333846f447578f621d5a6f3c313062221926c0c87f118a0c3c7a34ce18a12379a438c4d110e1336666c8ce102d6360266cc16702da33627a3c59f0c7a19a4462887f042a09f41748e5f9cbe1caa793c7d51c831ad4199482588de3c9a32cc1b91ead094601d8f3d12ce3d642ea88250a9225c47848f471ea6216c2d1853b09ee19042868785064a19643ec898504b61cac3c887d70cd6) (ReplayFast.packedGroup 6 0xc047f4508786421a72740c5ad0c17191434646098c1615e430449a78b5e112c30047af89f21eba2eed0ab136e0c6c84385dd135618cc85589b70d4216240af82fe8bbb42cc843863308c242ac4db860f0b1217744d383af098e26b4190898905fe26d40a3859905ee3a0424f50b78d5e4132856cf871d423ad2843d0ad210d42d63228e5ca15b42cc2c390aca16742ac76389b6a1631f443b285ea9d6f12bc1e38eb6a15716f426689ad131226d42cc90ab09a226ac1e08653216218cc85650b1878226244da860f05ee1f247108e9b061a42b43f787f1215f11a4235815f05fe087410f80289f6f3edc74d50ad82be12ba855c4d5134d42a63228e3c9cd3140473450a79dea1f8474d50a58c361f2433f50a382be40aa84ec7972139428616b8e24a13f0f0420c509d8fa20c1284dc53d0b763ad284cc9891369425e0af8274931319144c4509581b609ba849ce9b0ada0ba2848c265044d423607c846c9d6b167475a50898f3a1c4a4c4c9890966421e7ec89aa9f2f06847cb4fd989a2133c4db87d9134d36f679c8776935f142c1ea89a98ea61e324c4cfa50d1616c42d68989136636f41388265135226944d7835305b63e641b28dd49b7b26a44d289af06a626cc4c489a1037236f424b836504e209946ea4dbd8cbe36f473ac39f06c936f632f8663041207146de460fa11a422430789a51cea26b431b8fa48c1f18dc84389b50b62183c4d98e591352190c4d085510a360a9c712460fa10e26d42d88e75135a18dc2cd8e590d1626a42598643135626841d5830113462624108860f211e26da307c60f0b721a6a307c6150c22183c3be87311fb20ba2847c5bd062240ca842c5470cc939d684484cd136e15f473a4fe785ae12343314e758c6e1a3473a89a30602421273ac2e5099a26dc31b830305b63f9c7cc84d7093604dc1938e74a11b26bc31f89a8a10b42144d0508b84220ba2844c9b5210f18ec4d450858c8626a276fc4391dbd39161438e45056204ec08847838f061eaa841ce211d3542062d983f507fa390c06a85590aae01ca83fc53d0a1541f62cc8680a0f70b6c73a50798aba091c039507788ba15241bc50758cae18d2839d06d0d5941c62bc858707f10ffe1ff857f07ed0f9e1f983e70b251bfe06286ff086941be09c81109ccf0d841ae85b31ccd41b6371811aa0d700b406086aca0d316042c883faa0cf05b4085506581c2059c085506389c6181a210c64f0a410d56237833906a9106e20d84208d970d5439b86caa0c301c4036849aa00301b48004009823600240e4505f84ee08141038666a0bb04fc0d1505b80d6068a82cc5790b0e0fea352c07b0d49415e0748110a0ab0c9c34f505381a23dda828d019022219240764ea38b323a8a827c3850d7941362cc8fd6a0970a1416650498bb6077c29a504787c60fb42c950458f2e1c0207bc0f70c69410e1428634a08306bc0e1503f81d6044215ec2bd0c6940f61f4835ca07701fc04b5039867a1f342a38360a06f01dc05080931e2a1b3a148c2910051186e710845b0c351cee39d87390e5a388430d50358c620b42819c66f20621df439887df0c3540c630b861f205f3a6c816ce3505d140ae1e084ae9d473a8c17b502988da18d2813c4cd09a22ffa72ace550f454096071811aa04701ec050502188ce118c5f54fb18c7a3ec280fc215047d1f361c987cca03b390c7cd87cca03700ec01a83f89c7b19dc71e5019827a045a80bce8f0d0140560478174a0270a347ff50119d1e19fa807c48f020e118c23a500d81a2026a805c5d903ba14e2804c0c90135401e3268301050e1a342c082fc853f041c14f50058c763e1a7efc5a11fbd400e36486e0a003019c13b4fff862e086417f4ffd87560f727fdc10708f13fe62e58ade9fef077c16a4ff58b4a1a027f6c2db1fd93fce3248fe69fe306d41a485209fdf06e4320850c9fdb0a147374feb8c7619fa7f4c64d0d193f9e16d86629fcb0a1416d82b09fc7193c31a4fe183720a727efc3530a253f766d582f31b093f6e76285929fb30c3434f4ae98b962ba27ebc63d05ed3f562d382269fa70a1c17c4fd18a7614d27e7c63d0cfd3f3636c87c89f971af43684fc98aca0bda7e3c5e10b253f1623184709f87020404a4fc1827e01ca715c3bb1c553efe21c8fbd896213c27ddc34106b93ee62eb869a9f6f3a3c17b4fb58bb614ca7d9c1af037d3ec608384791f5f0bdc7d6c7690fa53eae19e83729f530d4c23883d51f4f1d443b34fa5896e3cb27d1c4970a9a197a7d0c3550e6e01527cfc5b10c961a2a7cec3970732197a28cc5570a313e6e2d9835b1c853cce2d88f329f33191471283a50cc51a0e1d486829f2f11142794f958412157a7c9c1e90d793e4609d81129f1f09f41754d498b4235227c3c5a705ed3cd61a98e089e67192c7214f2d8b6a1a2a791c57f0d153c4621c83b70831177e2ef869a9dff142c774c4711dab1da43c64e8b8b4a0bda72ec5b5096a1a2a71dc3c10966129a718c5b50d1938ae25884a68d0719a410a86829c4b19143304e1d840e157a6a4c3530a151f662ee869a8837161c20d47cd867a0dda3e3c6691e651f1614b8d488ac719a42b147c38cd238ea3e0c4511e451efe1d58e5c8f7b098474547bb8cea38723dac6691c551ec63358e248a3313fc28c47af8caa3ba23d3c6751da91ac62d486b08f4b))) (q (q (ReplayFast.packedGroup 6 0x40e20d4c4fd035113ee27e86ba867713ec19d5131819244c2892c39d2249449e2749126a0af05a482b504b85b6412a3d7c5c50f5d463e0ff81c08f4b19443d247a18ca21e823cdc1f90f351e1e1028786934717744d1511b80fa446a164c03d059131861c98c60a1f7032487d4fab87263eaa738c0391ce146362f080af04b12fb65f68bf10b3a29b28c5c7330ef2127a8c4cef50faa19fa853c45b05d1429630a90a4a023404474d4fe38622053485382ec97db46245fa85d114da16a45cb85a317da169c5f9864b1cba2f8472c85df159a3f8c7638b549fc727fc53685a317da13fc2d38bf30ce215942b382e5029a0c3c18182ed0e661de424f84611fc5462653691891766169c5f985a9172e168c5f6864b1cba134c5f0518994da16a45cb85a317da169c5f9864b1cba2f844ff918916aa13fc33885950ba637a421d83b71e16180410c855504de033420f51898ac2159c188814d05da1cc439184d317663dbc6f4809d015e096c11f8acca30f15842b3902ea30b0c4c2e582150c361f2474d87db0e5a0ba430a867e9e030814780518383fe06fa156c13b0559460606a809a855b0ab4155517f80e201ac13785d504f145f6323851a8c0b174c302917b8afe107a8bcc5e1083945de0698f3c8b1316242c88422a0ef019c83b517581b2068a8b9c0d507d640ea8a7c13d229e044219fc33f06b945c606c8f769caf081c72b503d867a40f28b7c0cf08ad3c2e2e983b70b5e164a0b0c7bb02c200a2145c1331e150a26144828b1d8945b61d483d4a2d709947c391699d4217c28b3c2630bd945963228fa4a2c70e541ba42578d9a1b8c05080050235093e12b8589049d45862e0823ea2bf30c45798c2d22bb151c82443f787ee0fec2d98c60a0ff1f4479c8512895b165c83f40ef8272044481f80ef0959456e0688f3ca15f18cc8574e3f9c7e309a8acc09507fd36d60dc8db4a2af05ec2554e6d88361f348a28e6d0bb2107a733cfab067a399a8aac37322420dda686c06d1a19454e0d281c8a2a300cc1c38edca29f0064008813d074201ca880c39700e541ce01680c5024a41ca362c6c5012541ce01f9072a0db03548805067a09e1b4481140f9a0da042207bc0f901ed014e03b816d00a63c5436e8093069e419a78bc1671e2d45361cf8360a2970e641bb514987de025a836d06d0db5451e06880949fc70a147f15145867a0e4c1ae5143873a126a8a0c0c107a6024a89fc079012544f61048072a27702d41e9840b206d44e603b80b5014144de2a885ab0c0544d61cb8372a2670ae431a5131863a43ea897c387086944b60759112a09f010c827512b802200640395129801e005c03942ab81da0442152c2ab054a18d2893c3a101b2115a739c1131ce603b2892c3ef06b93e8602183391f41448e2228f28a243176429a5065824e4192040c0810106164a88fc1370935447620580a0a18f07dc863505b805e416a1b6c3390a4e0db288dc0c90129446618787a2a22f0c44108861aa22b0d041b1424d8b563d3a122c245049a164a116c0e105360422112c2250ace08b228ac5151cf93c5e09280e31e2e046a889c13d0221393e0358e4ea22307940d281ba9caf036c72b503d873640f2887c07b013d0ab615689daa21b0b6c4ed510b810a3ab2884c04500ae096413b4c5d816e3172883c2db1a39441609180df0235416e76e86e10215415e05e8079012101be037905a85670acc16781318262415a881c11f1d5944061f58096a1ff00cc0188c82989f02f40628c4ea1fb007408850fb80fa02c287cc32304b143de76e90f58dfa0672879cb8f06a62eda878c16701c22092877c4e70d1543b60bd8177059d43ae09c8116a1d3189433050e781d60452362c6c50339347627f85051a39439622d8724a1c7029c20f50e185de15d424f41c389fe141410181c29dff16841a98efea1bf32dc2378cc498f731e42378c7aa1bb13fc2818360a1b713fc2808f951c3a344a86cc5010a060dda3fac7f30fea01ca3f7c7ef0fe201ca86bccc51986137c63f50d58a7a3322787c6311e1d434e0d1806d0266434631885010a0a0b3c168832303c1276e09d811693b3276c29e89d8a19f05f416750cd89fe140c864c39d06c13e7606a84569e1b18941d18f0c9a6718947ce4d2f82ba05647564d298b06162c022804b0846135447a4d1d8402070a68ac11718cd2ef634a8f251779344e63f8ca1065e326a687c4ff0a0201bc036855e9a1b01a40d14a8f820e2fd244ac4cd16b90b2601f82c91a1d22362bc858104a90b261648649008234541618d1d0592010c6958e531a1a22346978a8f0c8e195c6948e7d112a34ca446ce531a1a010468a82c31a3a0b24446846f219234a2446c0411a2a223414d8d130c8e39f2864c2c900862a3c6954c61867a0d8244acd130536142444a42c9808234540218d2b18c243241cb804705920b0c330852f1f19432e1e0841ea193010468a82c30cc5431e0d581bea18b14841018e42a183034c06d83f88bfb17f42fc8592832b011c0228194a17b057c75b90bc8bbb177486089b6a1870eec25884aaa1831fbc3f8828d063242f426889aaa17f13344d650bd82be087417f4eb78c663ada10ec591043a087c3dd50bb86a626ba85cc4c109e117762ee9087136542561288f59216607e484a50b38b9e152430046d38da61bb2855c5ad1fd3) (ReplayFast.packedGroup 6 0x4ad622d8784a56717341d4879c9de33bc480252b18c660a441e284aea55f1f3c3af8474a55b0c2c71751bb8b8614b235bc2110b4e1ada7e4cfc923754aae13e924aa55309f47e68fd6a54f165c3be4291851e0a42952c3231bd54a8e0478cf2a543445c389529f86a6285a778cef10f114a5e2d49296884346f4210529d8736106294dc62108f14a667108712a52f17241d49032a52b1934821529388b6422a948c31325053b2604c91a9043e3b22947c32315bd49ae9358a8104be2b7a946c5a522394a2e0af8ffe8d2712d434945718cd615c2944c3bb02be12d4255528782be494a3dbc66f0e5a1eda942c0af1edd4a0e2e58e9aa127172c9414317851a0c5c7688f1d1d59188e2de85991f6d15c62b486230f723bd43ee90928ad315c42b4527da4fa2dbc1898aa6a50717245605189a3121e8a808c5cb06264042768c5d51da14a066fa8ded08de358293fc5a71f6d49f6188830f15c549ee0fc826ea4f3041c6b0527784e2373a93acdb11ada05b46844e5d8c9a3972939c7a315c11efe21d87be8f6f49243db5271887649be1db83f8a4db0e6c1b2526b84ca098c51d40f981be048c07c52699c3239ea156c2b1055a0ada933d1e309c21acc38d52658bae14ca8e4c2632391498e1ce83649c9b39348b6526184c617042f851bd807600e42904421a37a108292fc30f24921a0a92ec2f123a147ee2d38f8704be08348fd87d0a4b70a3418c8ec902b63c740ab8eaca4b3083412f91e28103020404c51d9860e439c8ec52578b1618d292ac3192179494e18582749ddf0c8c77751e5a3ca0bba8fcc4b123f14946246923ea49f1764299524b8c7619a4925524d866a04b4362524b88c647c2924c5710c3e0ba2923c53b247d491635186c2a48712043dc5241826241ea91fc64905b6199291ec50906ad48ee32390c4a473189c3325237871e1af2671c16b19c548d61a9916ca467041c4505231843247460af8ec88eb310e48e846a5951614f45464435817610d435287588483010401e8240a45f0ea43be46838b4a17343414fcba04604b47e551eb829a47aa8cec21104ca1e248ce91aea45b116c3b88465029a481a915c53b20911c3e024804b0a711b9e0e4870f0dcd48a60da81b2a44f1f3c33f522594ee097c56b522386a611e2342c5990d093c6678c819c8d8b01e405e81690d8948860708108a43f00bc0198478a43b16cc28e4fcb871e3f2a8f8c4f923e1486e195816ea43303b408a46ab8e221aaa90bc3c109554856214916ca4270f0476752119daa144a8eac63f0b3647546a4520f83b2412a2f2c3530c7e13dc1d5859b1e721d443be8d490bca0f527f2c6491fc948360a6920a9fef0c8c7fb520b861e085417641718422478c0478789065a05c276dc191031e029476d49a993523ff239ac30f042a1cd2381c4710ed21c0a904c4f90b8a1df239ac14d23fa1cd41764359804e0d6486247738ee61cb4903c49f0aea0bb2902c5e10782164a901c36107fd48060ef82cca3ff412451550e18ee2116c87051fd829a476a8fdc719045147e686191991c9147de6a691cf19a137366e691cf19f547d624f856f0f7147ce8738131031d47c632a87b89fa31c8c3b2823d0bda071c7e847098e121aaa8f7c39d06b947ae23283af093d47761db91dc8a370f3c2f84421884247ac28d51ed868247ae1cf835ca3d310e48f3c3b707f5479630f877c9ccb16bc73251e3811e16a41144d8787520f72676cd4f1b0e05ac6764da79abe33ec0b68da6a3c316a43be51df840a09ba769c5bf1da5477621c841e9d6f087475b82fc87e312a425586330b220bf21f2c3e507e2164a6dec63f06a636f48edc46523ad47660838d5ea3af0eac24f40978102025a8eac7830bd9474e36c87849b7b36f428951d1876e3b3a8e7c0d3013547362bc858707e9472e2da8edea39317042f651c7820e356217dc219063a0bea8dec1bd0051468e18c8dc89c5f0c5c7174da1863a468a6c4c0550e9210d2678c08f19e1354e6d08d5302ce36228d8d1bd23622a428e2c1fb03c1470e09882b4a383165c29e909b0f063fba8dfc75d0f5146f6132825f15e146ee232849ea373011c0228192a36f036c13c51b59d6a29ea3e5c7cb0b2212aa8d9c41b073a05e427651b184c6290275fcebf03c146be2ce8228a35b06d428f50c58a4243140df51ab8b5e174c1db8f6f0832446c63083f89d9f178476747bf876e16bc7b7911b07f515de1d585770efa3bd43bb87bea35301fc04c51a79d6a1e743d451a58a7617b28d1c2191ced4686053841a8a1b167c31c850ca33f0eec255519d82d20cd281cc5c12071466e25484ab08d60f1c014519988d20f1425351978b5e0eec715862f0b2546562e9841ea327097c1068f7ea14f06e410890909ddf176c82481df0a763bba2b6c7c90ada429a8c8ce1b20923b9e1cc83728f4f098c77346918d2215fc3d3516b84c208348448228a2cf08341308e371efe1c743ea4f2188a23c8288ecfd71de21e8a845c27d211541e62ad9078a103191c8405077874241da029c12700a5399e1c98e669f430dfc7d0510980b644227c6c04b1f193f1631d8fc4a0e716648b550398b32459a818c0e320e522562688894a03b16cc80e45698ad240c23dec5c10f790a2e023828a845b04a41165037817644721b6c38b06d91aee05a903686ab0e0c1aa44fd873e)) (q (ReplayFast.packedGroup 6 0x6d416b82a29acb0d6c5bf842109622cf44ee8afb26b21f4c3798b59020e051c0b9808f14ad22fe29d85470f422952210d055170210842dbc4d5169910861ad921716b2277421091d915f5108690b88bf117646647248e390c5e18cc33a8421037a0c24156442196b2485c4ee919902ba38e41e0867516e616dc52b84211dbe46ca2dbc62f0b6e16042bc8439087a1064733915886b722fc82a8b8126de12cc8cc84d5169a485c5ac815d1aca0d6c5b9935506c616d4210535594ae27748e591b3967a46a471dc353266d10861b18c61087247a488d841a86b712cc71d846b0c4e46642d8842126aa10e48f4835b223639b26b2c9dd16b22bec87381071f3e2d645b98d6506c631841b08439236535968e58b3d06a6359297ec35325f94dbe82a8b8126db13345b5536b970226044bf90bca6d3102c35d5367865a37aa880c04b22010c9688c832523254d96108831526c7172c30653618c860a7a97ec1071ac94a9e166818505a11b063a986c09d5f3b0c75787a4a4af0e541bb47d784fa18f43eb51a78a761eba744c6551d113aee33a9257095d15c623186530ae10f0e1e180ad0845187e27b92a68c3b16748d3461189ee167c75d830487bf187430886170c3e158a1ebc3df0aca0f5a816d11925fa472233ec2110622183633e860d0c2a40b2306ce9b0c1a19f298ed2e5263a4632360c4f70cde08443604ee78a7214d41a18ee6a6bf080c0e05083811e33923c0c5cb1dc21e0439c860d21053a262e28e88a6bb184417b535b878a0d1a9acc5a51fad01fe03f8028a593188430c8613230f0c442b6d187259215b417b53578c9200e401b82b4887b10f48714e799e4a39e2156c64905594bbe0a382ec9f0f0edc9774ed98ba23b6217ac2f504391e067c387811dc114a62e38528a58f19bc963535589620eec9a883fd089a3cf29a9c5af08964d461dd84b107e94d069a08d48a69f1d948e4534d884a13829a5cdd50a1236da9a4d04915a14d1e26589faa68b0334124927aa6870c447db4fad86a63b047d68fc4a6833cc4760533f845602fc113533d818e0304114533b8b92172c55051958782465299cc0d320754cde0478d02882f164420b8258a44711949114ce199c236e299ac3c12056060c8ca8f6f26614cce221921293530d4c4d48fdea663130c71c4ea98b2e0d4c7548ec0a65f14f43d74b3b96763a2a996c0db08b13aa67549214a45748ac6a4532b891e376a994c5d51cc94c9e1dd84aea40318a490053258b96085418a86998d323faa991c043008246ea990c02f006611ea98fc5af1da13a3e74d8e8f1fd54c761b381c723754c2e9488e35241544f6190869e9df316fc2e08ac89d431f443b2903896e3191c5b84b7d8aa218225b8c5d116ad2da620c8b5f872e0dda5abc5ab0aa244dc7c085190c023be43304b4b81ae09e259dcea124c12aa61d1913c94ab2d5c5548b6914aa2d2c8b28b3a96972dc45af8b4b09a22df25a5c7d9099e2d2a5bdc3c125c92dc65548b6914aa12cc8cc83cb1f3e2dc41b18f3496f309947694a5596f629545b48aa9a0aa13345be4a5594aa41545be4a5594aa13445af4a55a6162cec5ab8ec109aa2d2c1e087d10eca169498e8aa9015e3b3c8ca842516f216f42f8826514a94c765ab8ec126371f2498cce21262f194c9485315815e3b3c725843f06ed4c2e5ab863b0ca61354808930aa62716b43455311842e4812987c3a108354c36131820d235d4c2e554875916950026372870d001103de31a80f709460592984c6450d1540366ed8d5508de37526f1c32d1bc5044e04c809b2352473c806801d00ce044c6a953079a920d4c4d44e51811e16a472842fd876e10ec1fa421f813246a410f82fca60b1aa43768152a6071f4474542938b5e3ffc31882931da14c0621d85d31db13f1e10c8fc68a1b14347988304a5ff14ec74a52fd8eca1cc2978c5af25e1431e74a90c70a693b4633b8ed0a52b19c494a523d871648f21acc5b306b1481633a92049ccb19d47325195888646527efc63f1fbd46ee32891baa4e316bc938525b8b1a496a6a4c63f1a913fbe2d18feea5f7398c039804508353d462d18fef03723d4297cc5af0c054bde259857d1c8a161c34d52f58742115a979c44b07f60ffc82c83b9229a269a978c44b0c0d4bbe21d84188c9b193479652ed8c9a3e92975cfa707b94ba62d891bca5cf023c67e52e5815e392a726c3a91c990ba610a82e89da7166c76952e39e620bda1afc33d06bd4b862619216a5bf16f42f54fdb8ba63f6a917c5a5245d3fc67f88e32971710b42188b8aa5bb110c278469189661a4296dc5ad1ec14b660a691d6a3c3478439851f5829a47d296bc5c9161d3c8e25484ab0c4e3c8a968c4b125a14b562bf85870c054b4e2258608a5a3112c278470389ee0d4c38152cf89aa2742966c20d04c2478a327c64f08414b268c38fb6a573116c3d14b6793ae4ae45b34e45a5921a2a3ebc7d705d10ade2cc82f681d70a1c15b80eb1c894b2e023804503154b2631384a6a58f085495952c5a1ce045414a82f8a5870c0473b85811fd14b06337821123c30ea48f046c18b461b028d5c43b23554796108859d23c94afe73882d0a57b3d547bf52bb83723fbc3c582a0a573294472d8b388d2716d434950e584fa08440dc82ef21ca0a82817c3150b96085481752b7815e1784767859104a9) (ReplayFast.packedGroup 6 0x2cbc5828cb51625231632c81b919062aea1cfc58b0c6213fc2bd803526ae25ac42f88a1203606e464188e4862f30f428284ff0eda02a43128e5f038215ec34585830b1618ac16d82df12da31543008f851e1a036c2718f05225244ac1378e7b18ca0e7c18b88a1105606e4972439f85be02a42bd85830c023c3427f86251cbe036c782896d05b60b5c12d8c75073e231479f88a098eb31d44524c6581521db42bd85830c0218943458f8509c6255c4ad839e98ab30f416d89db0152156c86e85ff0c4a397c16f8c4b0cba3152625c0d3225202524b6c2df05b602a4312876d1cbe13fc42f886115160e7c2ff855b0cba31ec79590dd21ae034c542896d022e267c6258c6502da31e261ec0a90eda15ec2c186030c0e141427f86251cbe07043458c3d1f4a114c831809b0cc60b7c9b88c7b90be21845b94c3d81521db42bd85830c0e18943468c3d00be036468982db24b60c0a61ec0a90eda15ec2c186030ab6189472f868d190a344c16d82df060644a489580951f2230f44ab895b16e530f6054857b0b06180c68986250a76141427f8e5f0382319c61e819b1056496a61ecc7b187a29c268ac501151a297c5348cb586d632d2642d05d21a5320e6428c3f07a6320a652c5830af6181a63acf3f118d31ce6238ca507a6329a62ac58b0af60fe46618c55196e31cc3b7d0df18cd1db63b7876d05b63d8a3ebc30f042a167c3eb4c7387a62e6261ecc3d18ea0884639476f815215ec123925a8edb1dbc3b68d12997307f40f0476d99620df43b686310c4a470c185476f8a0214143b7837d197207e40f08cb1061205dc8094cb98ede0df4318933c8edf02a4280850521d232e40fe876e9973160c2bd86028edf43440f0476d8c4a198427f850526bd142e3128662892b3c9c182439f8b0615ec3008f0d01b63d9a1bec6310a021414167879b20690d56971850a81af16ec2df8bd88153347427f850121b6035c26b80a91a1e3e5432e82db220e0df41d18399073e43fc68a8c89198a330c65f8cb70086045c633812b08de125458e876d0ede06dc3a18edd08660d5265accb9196a0f4c6264d158152436c27f85011f2a0e7c16d865d1a1e13fc5fb8cc5196e11bc68a496da2ca29c41a98a5e8153436c06b86250152197c9ba8cc881530b742c1858b0c6218ac27f85010c4a25ac4b68c2919923e1424b8f291f1a32fc293836b191e2f54577844501521072352c27d0539035e86d84ff0a02035c7ca865d26de0e8c9b990db0a0213fc16d8d1d1836308459591c11509035e68e84ff0a02035c60d90d51841035e86d8d1d19920b74352826519361e1c13c80cd18aa036c06b8c5f198631fc218842d03361aea9bad107191214248668cb6a6e7417486b50db8c62189486d53719912326c1108c54a6df13fc280936d80d601a42af536b88622a129aac4ff0a064532352c4ff0a021a9299ec17f0599433e0c090cea607131460552e5833631ca92ec5e91935494629e91d4a4672eec2678beaa35b13fc282918ea1a3160c2c6832321a205f412a50e98c6248ca68ec97f1a3a496c5c04d1d8c62189468e90dba1d246b433182cd05a20e940bf90daa4670b348ecc17f05a13cfe13e8641042206e47bf8f6d0539347668e82e505b60c0a68ec2db09fe30ac68e8b311e7e2a428d9c663074a3872885c0f1221546b627f85010c4a07f4331919b874a157a63ec3a108b931ee27f850318fa19748a68c7aa2f748cc4154fc5966628c40838bfc9e07035c8ef4d9b87423c0a672cd9b19ca08846d14f2d8626098c6e84ef39bba3bcc6ff42f986160be2384c7091bba3bce1968db09dc712e46ee4edf84c637726a5c57922f533a601b80350072352c674816d1b35399e01b8039109224ec48a88911c6706e40838d4a9c1f189c32f4d6584be099443c4d2d861612f46fb4b738ab615740394b4d9b6205b40b48d6d207e365a59ec43908352bee696840f1c1d25f602e80590935254e2e9804b008a0edc77149038c8a3cb245fc3970742106245ececf24ae4b923e5d1991c92466a299c5490a651c2625f8dfe884313342688c0287e3083477941eb8b4e0c4c80b9282834f41540d381eb08420fc44bd897d24a90fc6384815f07e212cc266895112a63ada384c709099a25444a992548e1312cc0af925d0f9512460af8f22884326044bf9254875b240c480802886b718ec808434f8a763524615425d896210e41ff41eb834e41540f5831926d507ae0d3825d02be065485e865303d640ac3198925251618ec808887884bb0c640d341eb89aa24020d3d05517024db41ad8b7f08422d6431d84b1167a169457d81a716e60d4c0f58f391a9214ec17b87cf0ebe49447e241eb8c764c0a0d3c35b16fe10842588b3d16b218ec981905517020d6c5bf84d7084227742588b3d16b22bec32484d50ca6169433587510e321e5c76087cf034e124423f8493117e295c047825d07b60f5c2ba8349235a38ca0d3c7190ea2141c23182970c76169445e88b90ebe3f1423a834b069e03fc0818a57011e09741ed85750ade0eb471982290f7207ac0d38709037509765a688bd117210949098aab041a08a499e825d0eb52bee6b2835b16fe10842588b3d13ba2bec9ac87cf0e4e1d7c3e8879716b2041c31d85a520aa2e0426a8463169a3ec423a902b06920d4c246847f0c4e2dcc45f851f0cca)))) (q (q (ReplayFast.packedGroup 6 0x234e030805f00c6019417348d186a6023c67748c986023da23a2ccd11a8205a469b4589815e16248c6437d916e0cc446142e78bbe0b9c039837d125e1d141be82e700e623242688914919302bc191801524262dec1bb904903be26ba3a2c74506fa0b9c03984d511d91d161be82e700e6177c497450d8c7e3bfa20bc10723ed0df61738073006a00ec2ef837d082e1434938893f0e8a24344a484cb26a6255a3a2c035007649c426684d511de4d4c479450d91ca133426884d511a6234499988c8882f0b9c039837d082e0c8c00a85df0a1a239446b84d109aa23444648b7b015e0ddc82481df0a7646341278f490416096c4438545107914361738073082e00542ef874523220dcc49f855f11f2143448384d511fa14f4480490792fe14f44ba450d8a1a24344ba894909960dac4ab84b11c21143631f80350076133426a88ef11e623f448083bb0962170c1fe85b5120e20fc2868ea30442341a47ccf0509aa23e23a2c32305ce01cc00a80af076e22f40ef87449157217c266884a8a8b4af47f7441785ce01cc1be8323002a105c26a88ab2092077c8c88545015e1d12455c015007200ec32385210afe16cc45e88c8882f177c47283ad8b66105a1bec32305ce01cc00a912922560df449a83ad015e0f0445e904903be15143a2c279049d0eb600a837323220f2c01b85df075a24344ba836b0e8a11644bf84291ace3d248bd474580763af21d6c3310026005401d84d511fa241c3a28ebd07591d1631d87451d821f3c925827b25160c4445549358bbe24d449f894909aa23ba49fc4d11b0124d68ae8015117a15fc20bc64723790df619182e700e600542ef841706ee0df461a8ae50bc202bc2c4825504b613342688935127624fc7af85c324a2250a61ac2e700e6105c00a837716f62b962ef82e700e6105c1be84d511f20d4c41f803900763d2444481b91b7d0df600a8377006a00ec4ba896b06a60df44a48b7b121a0dac680885f011e20aa1bec63f0b420d4c1d584cf098a24344ab80af0836110c212837d12fd105e19180152092176c70d81df2322105c0578ecf135f093c2ff827884bb00d401d825c92ef0d4c71647458b3219ea198c64b25d10b9e2ef804500961d1417389111c960c8c47842e78096386c2ef874512ee13e40248045008e1714191824f05a6064c0ca825b05ae065c26584cf12b625340af88c70cde23c4499846311fe38ac25388e90966261c2d2863b05ee1f443e787d5245e47c435a82e7066123fe02480470c660b52478c049008a16442c382588e8b012c70d8049008a011c3a28323049e064c0ca825b032e135447f84d111e2057c45683110e7d1d160258049008a17842c490f88d4307f41cc852f0abd0d7e1c9835e852b055c14a8ffe86fb14f44d7436d8b4242ea17fc4c3264e12f2059c40f08163802027c4e720b9013602780bd009a30e462780b7186a31146528c4100a2314c62b8c4d0a4e0bfc02280b3090a31441d0837c809b02f40278c45189e014462980b7186a32946208c57189a149c17f80452216013217fc71109fe140401c895f0a1230fa026c04d006e39ec02780bd188a02dc61a8ca51882313c0288c5318ae31342938711235a30fc28481890b06163431884ff0a02312417f8a5501561a8465d8ae4809b02f40278c3b188a02dc61a8ca51882313c0288c5318ae313429380450e2213fc28091ad187e1424026895f2205013602780bd188a02dc61a8ca5188230fc0d28711189e01446298c3701c2059c62b8c4d067201340198075001a1aa43a286ed06da133c0aa404f988a013c6428c5c809f02dc0278c5e86fb3c041be4c57882a01f2027c04f00fe31143188ca5196d01f6280850322c5013e03e804f18da062462b4c6da0da31b262bc07d008a00d47568197023e063a028c3a31c39013e622807d008a00d4756850509fe463c06e906d188a329402780510166321c64681a518ae02c411786e78dce046a62bc119082a32f2622c0c3018a315c6228c9500fa41b464b4f5d817a41948018f269e571ae478a8f2782d244fa787c0e120b539ee0238e7a988b030c05e8c449917010c0208c8a98bb031462e4cb7830e0b52388ccb7219a32dc9aa8f848dab1c4436a4e1d89fe14042ff8e1c88f3118c23c4cc9999249746614f0780b2068a65eccbd091631b265dc315015131ae2749170977b13345de43558c72167c1aa4c6998d611fc2418c6898d732ec2458c6a80ff011c078807e8da71b4c0aa4e7b81d23ab268ec57b0c4a25b43464d1587d6460265fd0fd012904e609c9174996b1404281925680ff1414281803500fd32960fc824915dd323e2d089ae990b01f47c1473f8e7e3b0a62bc0b70186315a641c0450092096263cc4ff0a0218948d98660965f2cbc02485830b1a0c747838b2f8c622cba63ac1411eb9319609f8e7a987b30f46644c558b3e18e483f8304987b323c2938cbe965f056c7ff496d8552276a462ccc9196e1424644415b82ae056c756476d98ce43c4638439f841213fc28086251f2a3cac65243179fde4ad484540a98a0a13fc3b680a90c4a397c0e0857b0b06162c3188c3d062e3c3c1be8f990cc2198c09b90d921ba17fc1cf8b732182034c066826d083a470c054876d1f32437431290d90a0a13fc72f81c10a0223146148bd5196a2ea2462c6250cc214ec2808d15118a) (q (ReplayFast.packedGroup 6 0x17c031801110fe23944bf882b10be09cc130829a802319141988011002a018c03292f7092a157c23683ce892b1f64008801500ca175c77d846d06e639841628538879f389432286710d361a7c2c1913286fb0cc4009806100be018c03290551e090a6e01a803b11a109763368576821b004c30185d110bd00de00988e506a624ba015c5d30886427a009c495006e097413188d300be018c0158277002600e401d8f49021a313c41a8597269640b2086c495006e0854172825d04c60a6c19885cb0b3a445c84787130f520e9c8d79261079e10941be810d11ad0df601a803b0b6a0fe201bcf49006e125412e82630626234c02f8063005609dc14d80130076313c41c837d22ca211461d883c86fb14248d1403784ba125413188d300be018c01582771b9e125412e826311a6017c031802b04ee0a6c1988013006e00d435b851f06fa186440a46b7892a097413188d300be018c0158277006e00d444187f30c3335546798f2d02d60bcc6c5451f84ba125413188d300be018c0158277007200ec9a5865884bb234c02f8063005609dc14d8331092a00e401d896304ba22ec464889b10ae19641fecd652695097614d83310056258c32284951e92226c320911904fa1cc439782231e721d7c393861910422494624829f05420b5c12e8d4911ba0ff48b289430992254228ec5970626172c3d38e9f1d850a6e14d802b11a6017c01c80630a3a09dc6db451d802600ac4bd826309290a6e009802b12f6125413180131e92227c14d885a86a305ac6c5429b802600ac4bd84950b9619ac469805f006a00ec031820d0b3a06e413989671baa33cc64c8647053631343d588e107a21e7a14dc039007646f428f85952349088e13e902e821b125410685cb110e22a47bf83150c361c4a015c49505360c4c28e820d0b96097c35b92910fbe1c8c11e824107e21f8435a88d31e9600dc01a802b007200ec6db8d551baa33cc64c87b1066a07b411180b500ee04a40b68e2907a2024c36386df0e0e1af4086835122211ade14d80131ea6194414d88d30b5a42547a488968537147424a825f0626172c009829b0ca21adc2d6833111a63d2c01c90951b6e06e44af46b78bc625c449f82512326071c389871f1e810a6e24a851d11a63d2c12f83130bc6004c3d892910fbe1f8438c86b523260cd449f83310536205228ec51d00263a0442d451d8026147442d429b806e065c1978ce90536355228ecf49106a16b4198849511a63d2c1899309212a214c76187db0e5a1e8c41c87e90a1212cc96d8e6709a620fa284c7e900c2017c01b80351096068c0cd8f471fb912567a488d310c6004c43d806100be018c03288310fde21bc4698331187e21d212ec53b0a12199424684768027234c24a85bd002621c412e886f1e92218c46988311c6e1f443b287191e721f8c02f85e300c609cc2cc8679006e00d4015803904ca42b483986b70a76084c107886510ea06e471687c519ce351c1a691410202491212ec51d051a1254009887104ba4d5c16b82b70faa0c4c1318e4084bb004c43884950b7a09741308ea30a7621248b3872b10ca134449d4865807200ec90e472b84ba12542cc85bd04c2004c438851d056e1f443b285f1084a00d401d872a909312542cc85bd04ba098400988710a3a0adc3e887650be2109401a803b09a22244395c3bb07f216048e8425d80261a54268884909aa22ac12e883e8a3b004c43884950b321474432872b1071219646988310a3b12542cc85bd11a6147443282111bce183235bc8d3007200ec2f68f7f0a76487443a451d802621c424a85990b7a00e401d86b704c23d2444182f722ce1f4445b87650b66469428e48718c6e18ec31c8c4d1239004e0098313092a3d24438888711161f6c643488ba16e1252438cf4910e21f6c3578ec126b2222a438cc870929004e7a488d310d222bc4698863092a21bc2cc806100be004c01d806300ca21c423191d10fde16047d8923b06a621d2457c8d3115e21a44328f4910c6379c469886f1d821f2422d8c6c915f12542cc8c5f190a0c4c24a88af1d8232363e48e21190f194c74e4c85892a16644548c5f862a3212438c8d310e131762d284f70372317c7168e370fa21c6462e877c98bf1d1c3e78e3698bb0f4411544959e92317464a8c8d0b96321c24a85a518bd325631e888a991b3174469886e990f3174469831310dd14ce2e78532892b125462e8844990b08549b1449598ba321432488cd189a247431c88d310de097c18986b7092a22bc16b828726ad32162d38c5d11a621bc44585cb0c7a0c4c62fc6531f6d317662f8c5c98db422c4184c5f91a600d401d8ebd1e923fac3e48e21262e21d443184d510d649c443489af10613176469887918af4c6c7f549af86a626ba629c6470a3d31464b183ad11b9313e42d8331109d313601c803b0b661482624c89b020e2082622c5bd0bd931062d69308987f00dc01c8e3298770d4c6ea4c398c860c4461bc27d0ae130d66ea83d319e52b962de8eb4935f38dc7988e2c92eb16a47724957a092077c32e8323059924fe01d89671d7a25ea49ac5490cbd24562d5851c87fb16d401a803b077612d41fe4907811e041c66948fd89ee3c6a47ccd4319c6360a479c85f125e45ec415833112d62284030805f006e00e40dc8e5b11ca45944ab81a3033634f2477c14d21c9) (ReplayFast.packedGroup 6 0x1e7a316c62d063520e633b8fc6906b161c773443d876e10f2418c63f244520ae2d09306904316844d4429f8c860a7a40ac5a11b7916ae09185aa8fe707948a947ef816e443a3f4c4b723951f8e2de8ef885631924158413b827604f433347038c7e1c0a3e3c66f23c90ace14282b28f8b16748b547a78b5e4bca3cfc5bb0f4d1e6e32487c681d71924075429f84fa0a7a395c64121c91ae631e91888d6f167484845e58cda1792352c675232d1a7624c90768cb300cc7d0461980924422308c59b242917f600783a5040e3c4a2ebd03709ba3c622d5c0df021115de1a0914c8a2b192428a456587a60c822a2cda90656378228fc653230d14267f99007060244b47f64495860238ba23dc643201d11ce71590c31f563bf41ca839707fe456c27642b58c920ad21fec07b016e1b6c36e86cd0dd21be48118155098e06721e8c54b1ead0f3e0078aa8879300b479543ad870e00cc062812d0d710df616e82cc86eb003c32f8f7904123f021a1c0af0bc23d32198d0c320110c8605e8f26863704f482842618b3a0834130822683e32fdc0dc86410b4609f410881f11fde4aec3c2878f08b61c74177822b02d628220f8c21117ee06e42d1853b03e20c94568831b0e521c6411390a704b62fec2d685d50c050c6e13e8bf70c82428414e41f197ee168c5fe89311fae084413e81b90c82168c3e887cf0f923ce438c872708b638b4113933f04561a9415082ef071607c40b581291e1d0c5e32082110a8a3d44194831684e735840b68cfc848f00840128164847308e46d583291b4908e61978de2846f37748e78d08846311ec309847281671ccc77a87790faa127c2b2868080cb003c0398f01040e1982031c00f01b6395c780866080c316ac2a8917c80bf0d0c8a5403b859e1e6c1684039801e011c797403582d608b200ad2590e321f447fa40138e3200463e88680801f3d24008801500ca01841988013001e02cc29d803512f6238443289670a7a25c41b99264806b02cc29d800f007200ec01a805f18a6235a02fc00f006a018446e88d310d2098c059805f00c609dc1394035816614ec469805f00c6018413b80390076219401a88571062213c131934a806b02cc29d886511a6017c031806104ee00e401d803507fa21d201ac0b30a76219412382310b8218f400980350076413483987c922ce109422d907122323b1c45b4231816614ec43288d300be018c0308277048e004401c89631aca0c2c6da40b380c2003c12380b30462215c32c8c50846302cc0078247002208c4470885b0cb20eb44b342319d424132059c8d300c20cc4123801110f621e4435863d0b7e42b4418400f80c2234c02f80350076018c059800f04ee30d2007c331001e018448088d304c621aa059c331001e018448088d310d6098c02f806111a6018c13b833100c2017c03283cb08b23762007c00f11a6018443c85bf048e004443d863d085241cc418400f846208dc186840b00be0194030833107961164009800f11a602c401a801500763bec1ba80b307a61014666423786fa0184118801112f61694123911d1176102c007805f11a60cc405882370642004a11bc035007634841e98cca84630184008837d12f61694123863d0cd2173402f806506620f2c22c8013001e234c0588063046e316c74587d10f9248bc96382771176346418d82311a4508de1be8061002225ec2d282470c7a19a402f806506620f2c22c83c9046e08e41e792b30f920bda1e7c06111a6017c031827719250f26030801112f6169402f806506620f2c22c8013048e447445d83211bf90df602f806500c20cc41e5845908520184469805f00c609dc1318dd886631f64009c01300c225fc008898511a621fc123904d0fa21d9481c853b00be018c13b803900760cc4629896a8663004c469887f0022261482687d10eca40e41318273807200ec9a54247802622843ec8889001e017c46980b100c2226c431826300c609dc00988a1002a019468d8fb9081e0dd46eb406184e60044030889f0cd2234c431803b1d7a15244498247112e18e42d785fb0b8e221c41a820d04be47ec30883d11ba909ce030827311a6218c7a5883504be377a139c06111a6218c01c803b0a7609cc4498f4b106a097c9a5429b88ce127a139c03900762452030c0110026234c01d8ebd00c2261443d89670d3a216c192831b1185018600880131dae24bc03088e50b5e091a030c01300c6018402f806500763af478289af10bd0046469805f00c6004414d82768023234c139829b1aca00446e7429b80223a02139c01104e63a0442b42738022234c41882631b9d00467a48010806f05b40b38cd680230c0c01b864500220cc4030806300ca0c8434e8efb0abe126c32f410d8c823f8201bcf49002623ca008c6710026234c007801522ca0df427b80110b5a4c24259829b015221fc47280371292168433682731e9e24341e485cd079e1094726820b041a17f408643cfa1660f3a139c37d22ca004c14d88e50b4200442d6930909662524415827300c2017c29d9307011e31ea1e7c01311a6017c007801500760194058890d06ea02ce0598d27080a349214dced7002109ce00880131dae24ba008c37d22ca1914198801300be00540318065002224bc466892525ee1f6424a88ed08b224841ba855f085214f41b58e0c80230df48b2801311a6))) (q (q (ReplayFast.packedGroup 6 0x1a043e887c90faa1c8c3b2877d08b61ad48b0823d24c247249058335066602ec20181e91f9500c61db90c1019a1f3420e4011822600441518477006223244b0403188ee3b5c2688031006631544b4447788ee23344914477849a233426788ea8547166401680310546099400982248547210c31d82a311b90f761888e9b0fb61cb4357867f0c2a1f0a008c1130de20044402880b0c760f7440087d9078220a432885c31fd61f443e787c90f2e1d7c710921f25223a6c96487ed061a1fdc10c931c87bb18ec33c8033005e235c3fd84ad103e11e4151c5991f5d004608986790de20a8c48983dd124611dc4758011119612b625893530de200c4017836b0f9a37046b48def055e0c2a008c5a50022234223bc0310066093462a891a87bb00b4019802f0b321a043e887c90fa61d4471086f302e6051c86188cb07ba23441eb83a711d610943ec8ecf125a21b432a929085473fac3e7875f0c7600cc017847882271bc408982a282eb00b401983ab0b364bac46e4113822605d48b2802d006200cc01784770b5a16c442a883b109a18fc4108fdf0a7a211c3c2878d25ee1d743b4885d10a21e8223bd1650c8a00cc388802d00624c2434684b310761f9c42388210462213441b83011066190c288859b10aa38f475e85191f7508c6016802f029a184c377817282eb210c089c477022605d4491802d0062099411287170e8e143c48d4175822645947cf84b302e9044e23b823122ca00b401880330226236c13282250d621c5c4678747096612b47cf88d48d63459401680310066089438b87470ebe12b446a85b111ba1fec3218613110a3fa44534113805a00c401985a9022620847fe874f0eaa1d7c38e88dd0c861ac4112822b04ca084445c830111311ac601680311cb2258413282248227191401881131cb21a3c25989390d62202a089c02d00621f940898fdf0d621e3c38e822504ca207a089c8191f3e45940168961116a099418088130226342240cc031006600bc259880b11623944180875f0e4e223c321929b05411f9617285979fe60c0a23bc23122ca31042598175188212cc8b28031006611dc46784651f02235431f85a30a263b5490f4477988212cc018847710161ac47c0893888ef16a4016803100663ff441087550e3a089412d825f1dae4b6c23b84d31f0223da23bc96910fa175489b4175805a00c4019802f1196201448985a91ffa1d343aa8e210dea1c740ba822524b20cb44368ec30bbe24b2118c23108ee248c62084b312263b5c268892c88ef459446585a9005a00c401982650b2e246c7cf84b31226089475c8ffc846312340188033005e11dc31f85a30a261e343b4823088ef459423b848d006200cc01788d50462204c339c75f1ca111de2469165005a00c4019802f1f3e12cc27182310ece1d4438c822504b62df4132802d0066236c4a085a91ff90a8e3f282a308ee25e442c867312ca093445488c3120919ce4948031006618fc2d185131daa206223bc4970932123442c85e31252118c37880330e2200bc132889d120a0de41b588c10e2e1d7c23b863709aa23944c182710ce60aac6a848c184ca00b40188224913b09940168031113a2302151c6f111b20a8c494489d8fbe1c6411245978a1e1e0c84d450f8b2e143a288c02d00663ff47d388dc85471f644c185c3006623043ef87dd1e721d94393851112f212b44b282a30a763ad442c42a38c8e00c4017923f0cca227416b82a2895b18fc2564511806200cc12685d312ca18fc7ef851111be14ec4d348c18fb2260c3f284d11d86251418888891181239626a85df13050a8e32182a287b300b401983a90b3610a41ec48e1833e068403948d9920a4154461c4d5130509362a8824c90ef0b5c333485188fe122423b4819806600bc246846308ed143e01880330a7a143a378c03110ee25bc461893d10321bc44a784b322ca23647cf895d10a21ac448f46f18de213344b946f19032230c49e887712de00b4019802f25ee253c85a88d90fb223ec21383d70eaa1bd40cd81748ddf1bc4232875f243d184e30a8613005a00bc0a6817321c21bba46ec465243d230e26788fb09a2230a45dc2a11eda08aa43bc8510b4e2064016803111760bdc3e887190456083443b821114aa1f4c379802f1d6605ca46bc5a505ee1f443a888d091a7184c33f48c98b3e0c1479888c891a300b40198d8680231d4400848cd8c76119490f875f244d232601880330c72144a461c7d912e522ee31d891e801f003c6cd48b7801e2cba0adc00f02b50e7e007839e915f003c5b948ab801e44023e5c00f0f950bd600782f49153003c5b848a1801e2d5a149c00f0525227e00792fa9137003c7ed4897801e3ada148c00f0521224e0078e489123003c958488b801e47e2444c00f24a9221e007925a9107003c85e487f801e3b6a43dc00f1e410a2e007828a8513003c1444161801e058243cc00f1e0121d6007912290e3003c857421d801e0872437c00f1cad21ae0078d2e90d3003c8404087801e021a432c00f1ecd218e0078f288f23003c3c847c1801e1f0242fc00f1d89216e0078eac8f77003c3dd4857801e398a014c00f005101ce007807290a7067c7b8437b88d20dea427c00f07423bda425c5a516750ace32482b28f8b17043e248498c8223ba422c66918b920fe2d09234907b135c73c479f8b2e) (ReplayFast.packedGroup 6 0x24bc46e4ae9a2ee369a55cc6530445033e1d080ce955325ac6d1491f923e2bea51ec62905a1031e05d80c71a3526161d0932c817f02fc0608dd884e709cc6d442d3930a0b4a365cf650d9628f469d40cf819e1162545c5990b3627aa544ce4f18f926662718454930b26640b68984950f050c24d4a7d8c4a343c3304a7582da33ca003cda31a2235c40038d9c94df36b4682816d1ad525e62f48e0492df059c6c84037806e337a293c5271bbd2276169889d12de059c4bc4a639b460cac6e340878c4a18c4317808694a705ac67d4a4782d633f251ec16d19b9149e6e185271bad1a3e322868e9353034c032499999e6342c2f48d04930b35546b785e91ad5260e1d0845e92ff178c28084ff233633224bdc0cd00c925e66aa85e91add258e6a2832f1aad23e64b188f892e736b46b581671b2925c66b68db102ce365a4b7c89d05a6059c6b5496b9aaa059c6c542d39b66368a124c24905a525a629782d092cf367c4b38d4c89730f041db84b892cf05b46754961850e087a01bc961006e05a4667496585e60c2207dc6310c5e03ea4b1ccdb1a7205a46694961806e34d2469c20711a5257e1cb8378929313dc27c8c2881af16f406b41af84c606ba42dc5992162413215dc1bf2082252212ac2bb0c6a163412a8aee81f703ec42d495d818a00fc092915121e9254620f894f88360efc1bb49498a0a18d24a2c04903f201ca469c04511a515966c58cf30aca37524a1c045019201ca2fac1ff040a0ad22f9c5f50ac217ca4a0c26504c628e249fc5db0e1d24f66f2832f1b590e4e025839300e50886110883a9277035422f49398dba0eb217ec5af05f924c63238e42925f133445cc4c5142922c645c88b0925b1b8c882442781821ab435e86cd0d8e44e42138092925307d491b4825834e10823a2c027218908d666c8744800f08d400346cb82d2059c66a400b9c9e3dda002c82508de001400586ca8bf717ec13c4925a3da18d2491ce171a120f4c7044921868e0a42203cd1b080e375a48fc40b080a34aa1a8c35119e524761cd845e923705949ad8028922b39fc84a48a18c8e228241cc8b7107124363218ffa920b19242809042879f13bc275813f01b20f3a306c2110c1924062d39364801f011400748fd835a06fa290c1f5005e04a482741418282126a28fc6692551107613e863d0a3d06be187841c804713fc290923b004606bc81448fb918213c247bc53b0a1923ce0dc8f7f1eaa3f7a477c4630a1923b62598f2291d715ec34548e58d2a236446fc4d114e523762688a0a91b7134456948d9899a131453d48d7898a304a1e1c3c300511e2e218878a91ab13145b2489fa342227a469c0cd00e523462de92d68f8f023c2ce8211075647f40a685e78eee1dec3a887191dea0f6c8f185e70f8d233e02481fd00e5233613e8465029a438414f48cb86be4a741b248c9a43247da461c1071a6d2306222843f00e522fe2bf8579008a012c21148b9899a22d62688b1e91632cac2628b22915318fc3218b2c914f2d9c5aa478b8852298a086c10d0f1638b244ecd8b1b2a17a46cc41f1963a29c40f88b5a913322fc424488f89ba136c70a48858b0215e46414877a40a085c8a2923a90db151c863485d8a7621da424cf251091213636c829e90932ef441e8c069087041c424483b9076294c18c8842908f174c865483ba0aa2a2c41d884722ca415454582e5108626642688a7509661a44791830302f646a47f98d0909322d32423ca6f1512210c82a8a8b06464c9451e48439086294c4cc90551516211c54486710c8a0c445378885148e0c0c0838ca324323562423c84314a641545458311108619e47234843851a211c426923114ea4154421484d911e2a244268a7520aa2a2c436883a909b4154545884d10ba2a1a447c9990cf22214523830b14de4b148e34885a0f604c443e4847a0aa2a2c1898a3d2516211a43ed04b1ce220da42ec5e320aa2174545486d896637fa42eca3d04e23cb242cc64905b6198242ac63b1f91214610a831505d9213642684c914f9213662084b3108f134453a484389a22a2a41dc4cd14f920de14282db05690c5e13e831690672a449b58a5e903f11941d583531fbe20643c684d90ea60f5240cc3531dd23f7a409c5b519fa46046f9451b8b7a08441328311222e184c81987a90a35202e3218c36900b080c10482b4900322f42c8c3230b22217c0ec918c8fef170c1ee47ed84fa23f23d2c53b038e1e9210dc1df04351f9e1888e9b1c6a3e3a3f2c5c30b7a2ba23e1c2a7037d1b2e8a083d30d951d76132825f15711bc627f86470c691bbe16b81c7254d1b9e9b08107243500263bb877b1dea1f1a003c1e700121b4404f8005000e1b9a358c13d2285086e2ec853906e202bc19182590436085c1488029023e3fda355c395082a45ba031c6450a923d64859870f1c4a197c1d0814300c5188631082ea8063174c21d93011bd2081c018826e8cff3a0425e429f8ec21c943218107053e3f9c23a4613842216f413292a1235d152e0a685108a6b08542e082630b323f4439887d105d2185415b4113861e044a0dec1bd1d7d14469058ef501661f54469450f8a9e14d2223c44721c512b60eb854b1e8911de10381f91e89107619a8f430f45100e1d1845e87af010435587f28547023c3a887191fe20f5a089c3df042a19a42cc85c104c6)) (q (ReplayFast.packedGroup 6 0x4a7a381ca1f0ca602e466f830d2056484c74e8ce1135a1f7c29d934e88c312d48cf40978cea0c6c0d880070016393c85a8983091a025c230846923de180c32e889d1e6630945f88ba3182e194c335863f0e0620640da882504fa20dc59346039f32126c09b818d201230ea04bce4f0362002c00390b5095e40ac04b8d290cba30ea255c8f9012e12aa169c62f1a4906c64be81b1143e27fc50d8a1d0b7a194c2cc863b2686275c441830d1f6d06c6003897d001606c417f862f0c5a2224261800b06123e2c11a865d07d622746128bf1184631ec329835b251e37aa0d8c971198e18b4254400780160b4c00381b1058b31040b6c16d097506c6674912d1c9e2da40b6cde91091001e1698147091a19d40af815d10d6001c50f89ff13ae118c0908a1d188216b485a84a3094a279449085d3226e180c47b8a1682430c4465e400790d605740ac815f0cea0b4c8968e4f12fa002c46e8c410b5a42d462d84a3094a40ec24d828f024204dc49085d3226e181c3018593119641d40d8891b0d56064c1628d3702da001a490cf591c9e25f497a895f0c122df483a926312412376169800b02be316c24d81430fcf0c247c542eb82be19d468342d3828e0b4c50f8a1b0ca60bac4eb878b82be2372175c3111d3a1f6c3968789132d0b4e169912d1c9e002c79e8d351a6d0a3e322867120c2393c4be8143093622ac07b839d051e246a169c965225a393c00590b5207649d472790b5130621ac0af814709460bac90982d3034e2e8c56f920b0e621c6492c8a8085a721ac33882d3074a197483a849b024204dc909886b02be051c05c818721964a5416285b90fce001c1318a7485d7393c4c18671179234a429d865d20ea09ec53780b9177a0c342de82eb0f523ad43c547e7954e2a6c3f38ae294174a0c71a885092cb259450f89ff143a286c2de865309a2166431d8a0b2686057c4eb496580162a2425e8df712ca3bca544c15f15122b061848df69513002c0af8e4f225a2da4435815d20c225f454481870172050c32d849b001e2fba544c4a30016057c4358675028e2a24629906119ed2a268308e4f00162a245e48e3f016241f43e4845b24162b044558c538286341c7c54ac1923e2ecc5e68ac118da386c1888c5296d3130c5b44709897e34bc19187089a6f29d46d14d2f9dc634bc6774d2988aa0b4c5e4486b815234a44354d3596ce09946774d2f84c6236a695cde920110bae22d82eb0161349e21e807299ef393c24d88ab261d021604281928493009c8c140b199ee2dba042c085019a060c12480b097df0e7433a83bb22b203dc2518f7505212b765f78c21264a2b72692c63110d63aea691c94f1d9d34860eb91209a0f336418345878afe161c300458f8b0a163c20f4cf789aa2d1a5e4cc2509aa2f22670c6270cc108861108dc8911f166480b40978cea15fc2c383bb012d1d164478ce080471d14011488f911e341a670c88f1b5d08866708db9044233da68cc5550aa601ca688cc5d0a923e32673c8ff10c90cfe1cd833e8c0b344467386049a23174c20f86050a92253a65cc5491971100e51e866281b7036c2ff84029a17432c815841b0bb211a48a592389a0f13646d64d0582560422680d3671b9d33fe7358e6c99bf337c50f4cef8842309246dc8db15c533a646e8a1e99cf0e6420d4ce397ea13445f04cdf89aa27c23c5ca5d0f162a0266ec54d06de3ed201dc0270075035606a91811f86411a66dc0d520752c762478b1c99b31924821425784ae1bda66bc48f17f92c6631d86390c7a2c62496c92d0ded26be4d78a0884a7076c1294cd384ca37323f3c6530fcd334627b866f04fa474c7164ccfa5222a923dbc27d0f6d1fb633787ec999b0a1416d92bf1fc919f62cc85bd0cf9332e7f98b2a997f169c33e4cbd9de2265a566cbed15990b8e7d3847885c30b8c1704cbb915e197a65bc1b500c1328e05b8f192045325e7c6889e912b22545b74c958afe161c3034c93a23602648c08083083d3216527808f166d320e5d3808f15092b3662f8acc98fb49cc5944c7b96d60c446124c6d8b8617248498e1b178d0d566138355183531762e9842298b70e941d0860884db0114025841a80530774014426b84d609b40394c55861e1ae2629cbc70ca23a3a58bc63d162d31460cd89fc85e7064c179818c889f16b422742e9861e0ba2170c2e100e5313e18883131555113e97c8607089e22ba4d7c99f139a27b44d78a26987f22845bb424b84960fea4bdc04512f52ef661f8bbd085a2e4a125c3b92405090e121824b0b2531362cc916920f9312631482cc987f10c45de49639ac633fc0b58d9286a30d446aa45d780f6175a0b6c963065e05b467a4a7594ea355261dcf7b1ec930de0af8308859f0a4416745d7818a175a2fdc2070bf5111e2e9844680c716b4031451b8b36146a239c4b108e51e061898780986b174c7c347c384021f0a43fc32310fd0f2605e83c8977b2f342148ba696e704f465f48eb8c4a23aa5b8c6810c764aba531c6470ab219820d9c203036502e611c8a631ba1001e6d18d110172001a4bcce0b12f237525b4d03b24e92d9e47288d915092236191888c969b2d342688b5789aa27ba5a6ca15099e27ea59dd0272606306a597ce9d1d3e311257dc5030a02162c2c18b6895df2e9c2688b9a858f0644163818c925f2bbc4978a1e95df) (ReplayFast.packedGroup 6 0x2cac1819219082d0a7e25a8c40806f00dc00380a50487165c7404037806e02940038645048612d41dd8693060609661918285247e41ec6dd8f1d026220dc43e851710d1090e01b800704860c44191923f209614ec0e381df1d5e307453f851b1741090e12c8c3916062c9c28d8a4482db118c17f40378ca649f412180a5006e3a6c3ef87db0fc21c6439686b502da194c121927d1d361f6c3968851028e118212ccbf1172e146c536416d95be467451d4037806e2b7c51d851b156d00de935827109aa0294322865324fa090c338800702da096414282db247e3a6c3ef87231d1a407c0e3809d20964a9c1688d0b02fe04c41d1893b006d096600383031b9232446e59219090635cc0c2817f03120b0411a91811a15088e95c829e82db2f245c482630b36088c59792471615052e10d88008293119c96c40d586061a3a052c0a501aa2dbc459814909a22d7433a84d5168e02bc1e08b7b24263dbc22093310986189c31984690f9634447c681db22a9052606a816d16dd0356052800701aa309c5f984630ca605241918e7f183e170c1888e9b0fbe1f6c3cb82ff165248fc3d2904a8293194c570831525061f7c3ed8f390f2e1cb463e923f0a7615442a48c19183e352426a8529174a2f2c1b38c3481ab19bc052800701aa25544ac8259061a2fd47f583df0fa21f243cb845b245a0c8c571920b042a0ba435c814b02920a04595923f0a7615442a48355183630841a9834d0b3e171c3d786a7076a1df212cc0d5014a001c12c8c2109f219545fa83e704f609f4595907b247e0b6c098853b0aa21e6c60d425981aa02940038e7f0a922b8c93e923f0d722caa06ac25901aa194c19187f715b9035612c80a5000e0c342b48323159a152491f80d484b3001c7f980a50abe39fc329831104b217dc2b385610d322fb22fbc56d1f6e09f42e18b248abf157c05280070bee41ec825923f197206ac09888368bef2b7456684f901a9157e05280070a9249f491f8569159a0356329932507ce09f454d40a5800e029406a8b6f064630946138599061a2b8c88e8cca81ab029418680d516d62db42de86531d361f6c35782b70c762d5206ac0a5061a035461186531d3a1f6c396800706460c347f98c7c81ab157c0528323000e3fcc06a455f814a0c3428acc8d20f902c62319044814b02940038ff3060e37ac6fa8caf18f602c45b78c27165611f42408599095102c60038ff3060e37ac93e8cb3196202c416f8e731ac20c4457c810716a912ae23e84a98c7a147a058c0071fe6199c331853b0c520b346dd80b1022e14547b58b2887cf19a431d84631f9a3faa1f2d36d0abe215c1d1841a816302c412cc63b162d02c62cc82b70fa21f3c3b28c4525be096c21292b7016213545d98b0b25562f1a052c3e505b60b7c16e83071bd649f48248e1b03be24fc2ed821b10ae20d48c88fab109202948cc824f04b2130c2c090c087cb001c3318649060e37ac900927c81ab30945b58adf15722c9a04ac6472109020e04d809501aa0f9c1f285af01060fd2250c3df0d050f1e44d81d906850bfe32187b685fb35844b78da885d73df46d1428fa33a237a121c5bd1ff106c613e86e71f1d05b65aa8b6d18ae2a9a090cc83235233ea04bc7790fa641f2003d05520c2393c0b68121000e025c62084bb04de4a14090884882db025c090848d097a338c4248c0508c618ec7f587cf0ebe11c41a48ebd05fa2cec1a98aee8243001c04b8e4f20c205b409081b10486337a0d8c12102da025c66f921709864c042a891aa824305b44ff8a1f012e19d4003800b028e057c0ac815d10d6275c090828f143905b68308e4f12fa025c003800b03620bfc175816d0487174c81583c100c611a445e826e82db025c005800712fa393c83081b105fe0bac2d6846125ea19141698675078e1284137824302d90f1e33a84af078e161c448907485ff12a4713862d09550bae26182ff0b5e0eec317862d05d617e42e985d50bee338443c839d07f243ec252c19105820632175ce65043a0c247e182348363025c33a80070016057c0ac815d10d606c4147cc410946129414785ad20c2393c7cc849b026e09bc1218245032506c68968007001606c461b8ae8836319d443584a30362050c04b84c30b5e12948308e4f000e002c17585451bd6090c13741b1812e130c2d790611c9e25f4003849b115e213c8bf860082db09140c84097800e0076727906104f1001e0058007003a025c62d849b026e06344978c5b093604f40b688f91a56212204bc01d000e002c2468c5b093604dc0a1818f031a025c2308e250a7615440d889ff13ca23bc50b41b18016001c00e8c5b093604dc0c6818f012e118409e81430c05025e0d88097242e337a0d8cc5b093604f472781b10957389c25541b198b6126c09e8143098637a47c58c3b22620c2204bc4c31bd2337a00ec097125e025c003800b003a06c448186b1074a126c687800b003a1ac41d2849b026e06343388e4f063621240568d35012a00da358c01d0b6a4184727800b0e061ac48a78b7324de2122381ccef113a0fac69a80368363191425d81b10d1604f42bc857f1132126a00ed0611c9e002c25e870912e21ac409e8111229e00748ac41b1897634d46a94097800e393c4be800b03621914169809713fe286c230898313ca166c38181430cba126c1ce89791e66))))) (q (q (q (ReplayFast.packedGroup 6 0x48ca044c46d011226045fd863b04ce2eb42d282f70fa21f2479c845b0205099e71584b1218611cc445863303ba14dc953865d079d040e31d925f15e241248ae834e811316fc0448515013f12c486184731c26122c2078d7d030634c2044cff50fa21d4430885bf0b3210a43b285eb071614ec1d483db01120f64626826904c6099c3ab85232692118c75485430f321d2c366809f0822010c23f805502062dc228acb9911ce238c34281130fa22aec3b290490a763ad452f446d97762f74487890b02262b24824915d1c3614ec5ea847326822e4a17dc2fb08da12fe26a8b4e88db0bfc230c4d517b50bfe26a865306223a743ef87190fc21ad43ed872d233a299a17dc2fb0b6e1454230830d0626135417f8aa088c316f426a82f106262a84824853b215a29321e3d04d0d0a2bda1aac4d109aa2d1217dc2fb0ca60c442688355078e2f9c5e085c91d1d0f1e2cc85bd1f6e183431d8a6a86ab194c15984d50cea14045db932519b22b14234919085ff077c82542fb8622194c26a82f10ada09f44688e8f160d0bc631d863d160d0ace4478e9c853f1abc83e42938f921dc43e7866908ce47d212cc30f0a69001e82a8006846f49c43e68c3482431884903403785b600c618482b2802b46fc2f54007802a00c40038417125d001e01b80071fe500de018803701d70c0c7404037802a275c00a8a1f0ca6286c1888e9d0fc21ad43ed872d132e0994309851b0f1249341994031802a33a40758031006e0a1c00a8a1d143e194c94589ad132e172c948831304be08342d387df1f6e1c6431c8227196e285a075c015125e005450e8a1b0b32287c003803700620a1c329928b135a49ac1aa8996806f005450e89970b4e275c4088a1f0622183448085c30b9226b450c821b13e100c601b9253006100de00a8a1f0f1600c600a8a1d1386287c20e89d6802b00dc01882ff002a16d47f4403181d600dc17f801512b600c42308121052608762cf8848824303ac01b801505fe00c42308b2b0b6a30945fa810710920edc41c82710c8a2a1413280a90cee48646aa4031806e0bfc00a800702be04843228935006104860758037002a0bfc5428c2504ca057c59585b517ea439c0838849076e20e41388d54802b048410e8015043f12ec6204121806e105c00ac0eb174e00dc6138a85046e301c2338121050e087c7ff801515c5087e6138ba7028e475c3bc87d31fe9048611b84bf174e0c2c090821e846f309c5428ba70b4a19a40af92e1179a0ea410f828725162b8c10692590b9a1c4c38c879d0fa24d7210fca85184e2cac185935905f61f44571871924b108760758037184a08746038467046e2a146418265043e2cac12c821d180e19b45d383ab1906404c6128a8504ca2b8c1388c990f89096610e8147053d087e14383011b42087c12c429f99062e9c60391d70ef61bd45478172846f03ac01b821d184a12fc5428c8304ca08da10ec417043909661388cea843b057c6128ba7184e4b845e68a851d4a1d443e8907c806316b44249285006103ae0758037053e42ac10e825901d6194c4249285078d087612c829f0c9200dc10e83010d25087601b825901d6194c26a815f077612bc3178243061a19dc23682f1043a158447a446d9cca3c2c2dc8bcb1d1e2eca12cc0eb053e194c01b825908da0c046d088e515de236c28b925888db00dc14f80eb04b212fc1438653078e3ffc8d488e515de023c68443c7980a23940f588da84b3194c143928b2156057c97082590fbe1f6c38c86af078e0ef42af43c795063fd452e429f81d611b41e3829f0b2d167e2d690950061165e4248f6f186a174c88d91ab24e221b43e643c781d611b401b85970b3e16b418e88b71da223c414a82190cee0f1c424459f91ca2bbc46d925926321c4a2cbc037082e11b62cb803701d64a1c2364597806e4a1c18584bf1bed15860af8953112d157e5d2925915c1096684982591d3511b642484bd0f7d09d635783bc82b722dc10c932881d700dc1728825006e0bfc0ad846d0602368413a865301d6134446f81b515a6098428bd299252111b6180909682b700dc172815b10490d661db883882b7145c17f80371162056c2688be114e6041c1328319051a404c6dd827115a6045c1898d4e82b722d446f90e702ae194c2b084d1126e056c32290a908da0d141ac855f17fe386c8e08c008ac312ec46f91a909a22f844838b9a8abf29cc5698bff25224a648c94517806e0bfc20bc319110e42a41dac8ff10e10bfe0038ff305fd0d5618987b110ba2cba17fc0371a5a0a3e18c824284b30c34121c15f032a220a052cdf5090635da01bc007014a090c01b8895006e02945b580071fe62d5452882650c8a19c457c8303020e1a4c59c88a7011e13fc464403784b200dc05280071fe62fd46038645119a2caa12cc037014a001c12c8645126a194c2688be1180213e47f984630cde0bfc58f4259806e0c446778c8706221f7c3ed87e10e321cb435a828e806f0294003803717ea19142318259126a308427c8655199619bc17fc27d0c86213212cc037014a19140038c2505fe12d41dd8693150a0c0c12c859d24fa2b8c1aa924723910d563d587b30e5a1c5435a919c85ff30943228671174e166c5428c8304220994114871b0e3a1d4c3d98ea5179a0bfc91f853b0be64724212921315c50bfe6418bf50152) (q (ReplayFast.packedGroup 6 0xc4003800d006e2f0c04fc26717bd00c6003800d006e00c404f828196ca133c5a8409f80624cec01b84d10ca62a941898e8f16a502262688b44806300dc0448281099e02a4784894d15b60c3c8108beb0c7612841ef8b9f0b5e027c6078655027600c45914281978a2b24906814d0e663bd43bc87d510aa2eea044c0370ca602242e48311083a3a6c2698e8f0fb62c543578859060a15445f140898ca64614044426989a22e1a01bc037053e0a04134803705be2ebc5ef8bfd0752261c2ea8e7f186222842e28c2d15261b044ba42df850200dc16f42fb884a323a16fc2690646135473f86530baa24245dc8b9111420c442318bd30c7e0d4c16f853b0ab639d4286837908fe37ea16fc5d5121222845e98859162233445334281806e0a0414fc4bf17050a0601b829f15e60c3c1408bfd175e118c16f8b3310b23fcc29d8551091a143461642df8f46088c39786470ebe30b41a9890c853f1354140867512122b1c5c88a6706124964389845b22320bec588413b8cde09f43218e54813f12b42a490b310f61f0416f811d033e04ec0a24037806e027c134829f16a22d6c5a084630752231c2ea8357187d0a7e13485d505fe13542d288ad16860a7c45084631f622d2457a82f126810bfe26a8b34853f0d241a98ebd1691027e01b829f155e2d445ad82ff013e2d0217fc63b0b4a0bdc3e8871924b2296a17dc649050a3fcc7f682d30c5a18d214fc65309aa2a841ad8b4283bf0c8c1888e46806f00dc13481df0baa39fc14f85a505f618ec23182f70fa21f3c17f83a906ae0da475e8f811142006c8f74369929230a42e292c110750d5e2d2863b05ee1f443a88353268225d47d8853b10b2292217fc46312222f64450865517aa1fb49a082f116250bee2ea8bbb12662fe445084f90b8a2fdc18287d1258229c214fcb93173223a45d58463114219545d483050fa21f3c3cb87ed0f5e0bc458241df83be00da134c5d50b5e0eec258844b0d4a0fec10b8fc300ae222a0efc28104d2077c2d28653053e18ec188841d0cf615c413d85d51cfe0c8c78e8b0d114221645e7853b26810bc629d8858853f0f742e18e7f176909a632983db0ca62e141888e8f0b8639fc5c64037806e09a4564888115a20a7c55d8e2b0962112c968862709d6068472f8862853f118c31d85a505ee1f443e78797053e2bb492587af04fa14ec42c8a9e853f169444085cf0a92228442c8ae7153e0d4c7d84269806e077c044c653157a0c4420e8e8f152e170c42c8549158500de13480370502022417d85a507520bc431d829e85e3085433482f117f21854904873105d10bee5cc8bab0c76118c32a830f0ac609f458288590a7615443d7909d175100de01b82819c560eec258844b25a2189c31984eb0342455c72f8f1d10c500de01b8b9317760c3c2d2911d1626216429d855126822f52134c5cf0a661524387847311420a0442c8b1904d20a7c5d487d716090bc65cc829f861e1282134cb1904d10a0629984730a9221641408b9316260c3c946428185e209a6329901083bf194c1ed40898b9a08543298315214a40ba01bc2150ca6172c18a932518be4a0c30d85a50fb61f2439687b5028e0bea006d0550019005697790c2801b00dc0068bdf099e305401b800d0112005400341218cea00c200acbfd08c62e0c3378bdf18620dac2e2865509f230cc0ef809f175e166c21481210e0218dc230853b002a1eba090c675170602a413e8b3300630c241ec400d800e022401b800d17ba09a433a8c2f0caa13e45c08bdd01522fec7f583e70fa209f43cb8b310f5e0b6c66c853b19c100360068b5114aa0dac2cc8b5b0c760bdc3e88797265e1ebc2888b76801b00c42cc800d099e303c27c865520422fac2548feb16461f443cb80d7a34e2162006c0110b32035c5ec890f178a13e432a8467029a12a483e80b316261f443e787c90e321e5c3af877125b2127c090857507660ec418682ef0c2a0a04141800d0d46412c39b8705038e14b42958eb106d211fc2a08357037611c435b8a70806300c417f836b0caa13e42cc829f08c63fac25487d10f2e4cbc3d7853b08c221643238b2c853f0dac14f8793265e1ebc5fb85118a76191c230c8590cbe0c1c4af8df085ff2fe47f5809f0fa22eac3b28b79151900c65ec865509f2243c0088599177618ec231851f02262c4c56482db064600c201bc03708c200dc17f84be88db13445b143d99fe60c6c7f6403787b200dc1aa437b89a22d8201bc08907b216dc26a8a550b86194c5a1863b1fd63a3c3e887cf061a1e5c3af924b04f636ec1bd803715e90dee5a184630cea295414b8107060e045c23a847f0f42356c29e837b0de22d221ecc08907b110462688bc087b3040c329831107b20f6e2e483dc87b32edc5eb85c31d1d0bee8618b848207194c18882b28113001c17d808917be040c133c4cf1829040e0448c3317fa261c5c182670206166c5d74103930e2f7c2918267175e040c3a7874d0e8e0d3c579922b22bd0d3e22d830f24924b1a0efcbdf013e2ebc3a881039d4a2a4a044c08916a22e042678b6516b618ec4638b5104ce2d042148ea910962ddc8ae8aae8113022408181df04d3133c60941df8b7e133c4a3894b17d61a1408987d115b61d94824853b2369040e0448bc5029a144456483232322077c8258025048e0c1c08a8b131186) (ReplayFast.packedGroup 6 0xc600687d9006107566d48cfd02d236420e7c21704a502ce32480b2828b178466e81d511c100c60068031000e05143ac809f0366130407884e91fe60c1c6fb41b3887e1114221809f06460f045bd93150096466443284e30cc6199c31486470d420b320a2c007001a00c404f8759015e3b3c909841b077e13045af84ea827741641ff87cd1e21019e25890c31e7a0fda018c007001a00c421c813b000e0034018843f088a0f0403384e718d638e48ab8ce71ef1019e003800d006200440334121888a126421f88cf09c638e431987cb036621d2033c43f0872111422180671fe60c1c090902b1ef2219402284a48243417c7f98cdb21ce28fc4b340678872138c24c92171c7240fc66d862f1b4e04841834031800e00340088067039e068413680310076088427584c1028a08d44328557052508d63318647052505160a282928443073c01d81a104da00c424b886310ca298c14941cf84da00c401d885309e213cc2608497044208d432b81cf10c615641494235898221641838117046a0fcc1f789310525088624b826d048e2d7c59e91a1015a061c0c18865059d073e21e80a7234216141638f8c828b191c1368665203a3e6c8d0886480cf0034003801100ce3c7c0cf81a1078209b4018803b028a13ac82f84b1039e3fcc875822110ae452c16e81fd0042009c20181770f75088620d818102f2402451f8cec839f09b40a284eb0962068442c83070cce197c31386290c8e40ac0bd817702f240ec16a841b238a06ac3e68220828b06841e084e5092e218c71c915719ce0512033c00d000e0044018803b09e62bec090830700ce01a416e81cf040e3e2a0e7c4f3092e214c3308ce10c5240ac95389451f15019e2798fbf04da019c4314145a42e38e43e58633039e4a9a033c06b00ce468408b8377004228fc138809912cd00c61708145006210e426084ef0bb21c3c1598874828b0514170c5d90e1e0acc470829186de1534927414589e600c42ec870f0566218c21e90b88063176438782e1087e05144708030828b07442a7912103f6199a018c2e1088a10e421f81d1078217643878865056602540398365023a051401880ad082a402c3dd87cb05da128c1a34031878219d42ec870f084606341b8815902ba439c148803083a3176438784e310ea07443e542e18782176438790cb083202b41b8836f05da074447082e083a3153c0e8912085db224c3dd42e18bb2432c053870f05660b7e43184f28567153c6904193928a4632078c323015e46e40c880f1032507560ea850e85270a4c57984d115b10a4e14982b3186248346168c330e621d943cf42b3842a2bac3298fe2852730546048c110a3a3032008c00d0fb200420c7c11d033e063a008c00d000e0044032803b850200ea032c443015e352c13688530c0a35fc135403b8076130496e819f0342110c275826d115e125c7a7860910ca01946a58629219d00ee8ca80a70056110c1368853115e18248ef826f24f61984670807108ee4554314933500750a062e9843d0b5e110c136885320f24c020ebcf4f02f2352a059c2e10cc500de431865e802300340038011016602a45c08b5b0b323fac3e88765050200dc557903924c214ec212885910a62bf418381d685032d6c5c0809f04b22abc57e830704c6041c6e78d612002045a059c0b316b218ec268865320222d84555809f16f6484c65a8036816702cc83e87c91c42134410d87590982293c1848c8519a502ce2cc8681078202cc52a86510fa21f3c3e487971c423a741869291050200dc2c6931c850329544338aa3249609ec6dd828115460c1c08b92791529075e08b92788167194c04f80b3111e086a059c5010cea02cc1e3828519b211ac234803081670f042de85990fa21f243b28e2104b2075c183809f0b7a4a445518a95020e02cc6b0841510a6045a10dc65309a2333a0efc1c706ce1622078c24701e22002059c5d9249e106429d842510b5004600680070166077c0548011006f1d6401b813b89822b0201bc32307822dec9098121262a012c2228395060e46644328deb09ce1512008c1df0152004409d8859024200dc578854b182500de29d803715a22bb431d85bb23623a8a01bc03704c6170431d8ea282770c1c657821b15e230bc5fd8b31061e1954231813a8437166410d8ad115da2a7c23186550951086e2cc830f223a228c08941df86220a4c10d40b3800e00342ec809f0166077c12cc5d90e1e192442c8ff31f46153c24c807311c221d421e80a709e2432c26041df860e32bc0ef8af118aa2cc20efc59904b22b4454f8463020e12a42408b708167140432980b30242077a14fc55707c90a0632482d30241075e1e085d90e1e432c2118425088a0e542f588650a76448433381d710c500de10a830f006e2faa10dc6530fca0f720efc3110566134456b81eb14ed00c62ec870f0a020b6c018831b026248fc168852f03ba0f0a059c311083a0acc58d93251539027e49f821a806f119c0a680b305d900c61848fec801b003476b800d000e00dc0188281013e13440ef8b6285270c8c7234281806e0a4c1aa828085270a7c0ef84cf1222175473f826717b22284589865517aa18f413e829306090a7e0ef8037178a25342ea8e7f04ce303c4508b230b8a302c53d8211062e211429d89a7173d099e191907b10b204c42a8887c8063))) (q (q (ReplayFast.packedGroup 6 0x3fc073863f0f72121c23a42c7960a191446641498242001c006801117f6076c0338a7117321674108814d02920eac04785e684d3027c5d5422385e22b920edd2ed06063a9a090c007001a0044268806780ce09a4090894d0446304a090c12100bf110c2d692db1e9e09b402f41cf90a622ba090c269039e019c188880b164204845ce8a77011e076c56b85e1192603c46844269839e019c2598e390c4e4c4c1348fa51f3e2eb488a8f35185509a62598e390c4e4c4c1e09165261203bc2bc88bf1926051493a8c4f22ae37fa0e7c067039e2f9c48c82238b5a4b6c7a7805f840e3d3c22180651afe425442988af113e017c22341db8b964a8492c41cf89660f0471c92172332189c317814726262fec49387cb0ca64c2c56780af0bc22dec909931526220e5422281cf03b617ec8aa41218b6a0edc25b84390fd247a488d8cff1679019e8b280670ce2048411180af0bc609a49848d4b088a10fc0c94269a2ca019c3388121044603c67f9809f09ca03c2123c2472119088e2f1894104e2377464d8ff319b213943168aa9235234da090c4b3242e38e48b293091f3e44548d48581117e051409041d1887e13a41ba41218bc609c409081b3a3623772077c62f01de18b427741218ca604820a2d19907820512090d217028e4c2c2de83111d361f7c3ed87e10e321cb435a919d14663fcc42c81211245035672d8c0a80cf06cc12984630c8a45940338b9f1646035456d85e119260c0c9738a7a81ab0c3c111406781aa459432286710606019c3058cb1015e178490c8d4b1926139c13940678ca616f4188880b1d362c0454c87df0fba1f842cd8263141640bc3b2875f0d6a019c30a9261066a0f340b3847883670b1c976826909660f0490b91992612051c8d488bf0366051690988bd03a2051427741b38bc609c40d991b117324a8c53841b38ca64c2c0d942c7a2ca0354259826997d62e5428d8a6a84bb027c07841b39566146c51b4193815e160444683231c32064a008d055002105665ad84b3233242d479193131f3e0d8c5a081590c922ddc08a92fd15f9057642c8302811312cc620401180220034003808916a205742678b6482bb2d6c8b28b41096646647918f9f06c605745bb809906a64cdc52d408989aa02248b28b35168612cc8cc8f9f06c63cd45a44011a0aa00420b6d08924b100460068007036609740b6801122ca09a416382cd059e05348f587770ef61c6437a8ef505c605c41338bac85c7099c54842cf84ce304a166c26717f50b1e1338bdc84d309a42678a7b173e0844132813a84d32f145dd8b930f8e29a20d9c25d02da00440d984d504ce10420d9c25d22ca135426881b284bb05b42599199002245947cf8c411e460d8c8d4826904ba2a446158bfb1c762eb212ed19906c60b1c16682cf0422099412e813b8276478a12ec8e904b90b3e430825c859b2e4c5348e3b17a90b1e499825c84d309a48cc8363188213545e88a65171e43cc99b42698ca613541888e9d0fbe1f6c3f087190e5a1ad48ce884104bb1f2c191920e82db05b4129825d04d203ac598426984ba191413488cd01d6304a134c0eb17f5097626a80eb082105b60b6825322ca48cc12e8b23160a1f1c524425d8c8a09740838643119a2e7c214826918160a4e1818e5884d30d4c171883e84bb2f144668b1282db094c26a83110ca6134474e8bb1161205b43ed42538966035211ace1b23220d1448241b3970e146c530401184ba00440d98ac915b62b448f5814d0eee1dd43bd87190e4e1bd477a81b1153e4bb45208171157506ce0d984d3046906ce26a8abe8023097400891652466094c0d98735052629ea129c253172500468b2801104ba13541344293a4b216a41a7871284d30a4c18a826908c61044268864504462c247f98859091a14ec2a8850d177d0a4e26a84d1176109768b284b3002209741498c4115e10a4e12e84b30022310426a8ac484bb004412e8215096619bc6208f9f1e462eb45ee8c2b028e482c2e684f723c22a4212ec4b318823c8c0a388510e621c6426a8b8f24b22992008d1650021085e966813b9d723a92008c13b0fc6004410b8ac9099e2b6a10bc1b30b36098c1298429069e1ea42f7853b069e1d3410a916d06923ccc10b8735107e302a10bcbeb042e2fda129cbc50e6a2eea008c01104a6146c2688a3884a7134455a423589a22afa008c7e3042a0c54131873b0c360cd43d48197046a094c7698010846b098c2f1867104e2326c7f98285063608d455442538ad200442cd825d1762202c584413ba16a04ea11ac14704c60c3c905873108b61c8c39c8e830dde0cca09dc13b09661f8c2f18f9f26123c8c2bf8581028e09c48d891a9094e18cc11a8abb19e2290211ac66f042a0c3c90587310e321c8c74181c7046a094c1d492cd0c3e20ea129c8e914be1f2c9148260846b29a492c8b92827745942f184b304e23b7c26a813b1561085e27b825c83672e4c2678b9e8277146c51a4067842a0c54819401189aa09a2006c00d0fb20042018c41b0732161a008c011006200340038b8300ce11b40d9921280cf00440188b83000e0034556821700ce0a045bf40678062001c006801100ce295428e8b7508da16cc21c84b126a204ec110c7cd22362cf2033c439076e176421e8f1106de019c236421797062ab459f865325221f7c38c925914b1) (ReplayFast.packedGroup 6 0x486406a84d10021035606a84cf01ff2f545898b9314d2396c5dd40e580ce1a2400384b7001a05b401b80e5122a043c0068067000e05b425b84d109aa2e1c5848a611762396c23180ff177d043e08784cf0cda02a45898b9314d22eec5ec8e5b075605245ea8ac91d7a1544768833f0b0d043e53d8b23173e2fac06a902101ff3af40308349036a19cc48640e58d0e12dc0b68677021e039426884b702da004626a8b0914c22f040088bb1020e09946aa91cf19a9039633b810f01ca133c5898b9314d22eec0478ec901fd039653d8bc51646304c4a38b9f17d60354132808f0c86041c10b8ea5204204ec56d874f0eaa15cc107821322ba1d7c3ca86f50e3a303c4868173044a3a248f8834b01ca0f5a087c11713b629f490c403780ce0034284803680bf3a142c0860a806f001c00680670632017c0cc812900be063c01b818f00be09c433b81931d96026418c81710172043c69b819f1d25063e02f82710cee064c7658099063205c40c7811712c60d440cfc31309a206c20ccc319025219dc0c98199036600de0bc819f03420a3444383190c8a43b485482e105ba23fc673829f006d06ce33b81930332439c33b819304e246c476580991a6d035653d8b23173e03545f5419984e246c476580990632063c08b83508327064c0cc41b192822b5a0ccc5b5096e10e43f4822123cd064e2ec85b5096e10e48ee8e69223641a20b8c4b302be485a0b6c4b30921019e04587d900cd05262d484f9041a171c0b6412984323a442f0861901cf09c414a834303a607648db80e6811700ec003806701160032073c85f1d9d022e18c82870cee36ec8258f1d0c9221647f9825903fa0e944608c968077022c0038067001a0524073831904864ab401d812881cf001c0068067011605242f180e68293261c0a48c3301e2064a0a4d2ad0bc60482094c4d11821039e18c82430616134407340d7892e21e2045c00700ce00340b88149001a04a404592ad01ad022e00692ad011504a60038067001a176438788890251064e22185d3050209b442984c1022e4b741858c930342357c52981cf03ae363a0a4c007001a019c0a481718886174c1408853022e0c2c6498d61148e36446fb815f09810526956812082531764387829106320a346dd82b31a4e04a20a2d3450c1104a62ec870f06320a341708dbb0566130447d4121861609c48d88dce81e3057c185889681af13443f28319051a3c74444865315ae0c4c7478be68117003432983190486134406b8ad520fa1f4c37987d10f2e134454c87cf10e60a3417c81471596166431e867b0b7a118c083924b16e205bc0b9827f092611fc196808b0f4246ec38585410391035e2de83130c463a3c31e8b1481173a8c626853f0a8241aa014d24f22420dc40144067801a44f4045806701ae133c5ef40d7893a2f0a045c067001a035c07884d1050e3ffc0a388b7099e242c4878a6901162f7409087790fa640145dd412188ce0a6c8eb83a7263e2e4a045c5a708ce09941de87d10f921f4c3ea87190eca1dc437986b50536475c2ba856b0d6e08a475a85f103de022c1c78d89033205bc094833681e3003495680d780ce003406b84d1099e29a41de87d1159229a4106825f0241035e03380d701e205240a2415984be08341134149899e2b2453485a71c6e097c10687d10e32089c8c981b500c22f52078c06701ae03c20a2c4cf162503c62678ac917ba098c18592768047191c01140d789a2019e0068067051e2f0c60a4067801a019c078828f028a29ec5f590050fa21e5c5e28677046a035c6074145851e29ec56d825f041a2fac80287d102431c647ea8319036a490441b4115889616bc1fd40f1801a019c26a828f17623fac31d86530fa240445308765157e088c1338bc080cf019c006828f06320a3417c815716462fac08a810706163582033c00d09aa0c2c84b806681df0c4c77040e794f2304413283191c5e2b6413883131b91019e530865303d638bc55f4065865a3132008cb87011e2982006c0110fb200260048011001a001c0ed806500ce296c5a0808f00be2d943368b410756039c2f08c9316b603bc7cf930916ee15fc1a988cb1a0503be5b2866d16820eac07385e1192633f4078830281cf296c5c08265155e09c43e284f9188629542ec8c9280cf231c2598159024209c40d94065800e0034008800903b603bc0a480650022001c006800901de0dec0ed80ef029202bc2f081451926039c132808f19fa33cc181864900cd05260a280e704361f7c38c84d124b22a920a2c4d1166d03be0ed84b3078238e490b8f9f1c8a44548d485ad117e04840a284b30782391445f8e3901de189c4919275088a07420a2c27114961d746ee41218966051207fc10719a9019e07f809f00ce0972073c4d1149d019e76780e7129d002600887d900220034003805f0242001c006801100ce053424e814900121cd48fe87770eea1dec38c87270dea3bd40d881711492290404f825d0646192405780ff1d9e253c95b80e780e22d2a004c06703b6119c0a6849d0802297c1638bad11ce0a5c0738abb0326127c00485bb04d1064e32483a71d9e03fe21f844504ba064c87740e784ca08441188467029a19bc2e0830f241648b43b9872f0e661c4c3b087210ef209848d791611d1a0a6c0d28077227207942b783b10da21c1c35381bb0506)) (q (ReplayFast.packedGroup 6 0x3ea01cc625020e198408380fb00fe00e400284e518ea414c054410781f600142c184ff0af614042fe86072336041c663407f80fa160c34d807e820f00142728d0c81f73fcc0b940878e220d2427f88c5144500160028cb080ff2bec2c5862f00a3129c5a64005998e00143128051027a25b4896807f000a160c2c5862f09c61a6c57d84af020d01fe24d83a50cc10146312808700fe03ec028866080ff01fc31280870cc101fe0028087074a18c408b82b500fe03ec38883490b1615ec8bb83f902520c0c4be813b097504a663c80050b06162c28085030c4a126434d8b5f12f6317408384b30615045e2c184ff0af614048d682030c0e466a03fc07d010e001407d85010a062d7c03f871118fe330c6448c6718e232840f689390459041e03e8b4c81f7344c043c0050286021c055c4e30742126a054c711069213fc0834087810e001432e803900fa1c441a485830b1613fc2bd85010a0a140c30080a901562d7c07d8a21144630f466491c5194a45dc8bc83f91716330a07dc71112563222054c0050cba160c2bd86010072050c03e8711069213fc28085030c4a125c34d8b5f15f602a407d8cc912f6247c46289f281f713544fb4087800a021c27183a1150d02ae32e803900fa03ea043c5010a0600145af865d0b0615ec300803900fa1c441a484ff01561e1c0438c3d118a288207dc711069213fc4628a168157001432e85830af6180403e862f0c5614042828625199228a44118c3d058607ec8e28193015603ea03fc163194a322a002c50b221a001201cc62f0c5613fc3128201054e0aea002ccc700720014312865f0a0a13fc8b9805126be01f40c74005998e15ec31280050d1a00e468a807d0a0a18943e1865f00a2063a002c00509860f2c01c8d151e761c4463b8ca918c631bc623846f1eb900e686b800500fa1c441a4876f13fd0016285800509fe15ec28086250072197a002c625000a198a026c7110692162c2bd83f909fe31cc64089e7137606e44c74005825201fc26b804d022e01f43888ca9194e311c0028c6280ff3e142c184ff0af614040cc807f22ee181c0b88f948333135c63f87110eda33120c9c2bf04a9058e021803d18b1045e388838707123302043c62b009232941618086809b1894331804d1a3a058a026cff3022e135c8d6807d0e2200cc1a484ff198a1dbc63f8c8918ce0e2409589bf100e280402681b70d7d045e7f986250cc6276c2c1857b0c0e045a0b9c8870605045e312865f03864dbc03e8173022e063e38883490ede4dc44c941738e220d242c184ff0a020c1c76380a90ede31fc64d8a031402281c1968d3e82e334cc634407d80fa05be2c1869b02c202a20b1c2a906150586266800682b73fcc005413b8b161414281816302c101f626b857b0276002c7f4800c80733c3402882091f2a3d84229807d007231a20a4c4d7011504ee26b85830d36022a094cff313b5045e8b2809a8223135c006410f803201640884107918a4dc441d40ff872a0fac7ce40f19d2a3ccc0df802706b9039e47e8e97038903966d28d8d02d233d2040d17304e5017e4b4866480770e5422e400ba0aa002a008c47d2485002e008803b00be002c040800b00be039c00883070076066c26b80e5166236a4524826524d2045a072c0f10016017c0738afd002200ec599819b087603949098a9f061e3b3452440f1802200ec02f800b0102004401d805f00162ccc5828ff50fa61bcc2628b230336135c97081471c3e2922073c0110076017c00588a509ae03c4458408189962c4a005c0110076017c00584c5182a043c7e7400b851e004401d84cb00163f3c3e7875f08f61f4c35987c908b6017c0cd830717762d6c88c8ad1242629c421285a709c232bc094400b80be004401d84cb17be261c33a80a90336135c5fe8fc519ae11ec3b586f502de051c8158627243222241838d410016357202fc011099a00ea008c0810022017c004408f80ae3c1a040c081011e039c26b8417043d03561e090a30ba6090c06a862f05ea164a073c08109ae023c07392890439039e0ad80ff1091023e07580818102023c072c4d711610206266808f11ae131404084cd011e2b6c26b8b6701ce1d9c07240e78b3a098c2e087190eca09848c985ed036a4bfc6054081899a023c04084c5129a039c41e40ff8b6a0d62073c0e71d2103be18980ef1c464a0a047c4170103135c04088b101020c0c322819b0d2613345988afd163a2924582843104ca0844933408181fe0c0c0838081076e133446a819b011e11ec24787610ebe131422d877f09c2109488c8ecf15b5023e2628bea8103133409d88d511ae02a40cd84d70ce206bc2188b67098a023c1328adb102617840408ceb1dda33e209dc4c5173d041e07f830309ae19140cd8693099a04ec0a4847b091e041c3b5875f0dea1dfc80a883309c1052605481f117f62d6c2d881af15a221dc5bd413b83362d045d68b99035e11ec2478abb0ebe484c3bf934c81ff135c07f88490606191434984cb15ea2c3c5898a430a362bfa07fc4d710920c0c26b86450d26132c09d84cd17762f7407f8b5114d211ec5de85b104220a8c3b3413b899a2e4a031c5cf00c504a624084aa822f0c2c6e7410f8f9e1d7c072c47b17d50356022804b18b900de1d2849a8023019c072800d000e00dc4758f9f02da19dc32291651882) (ReplayFast.packedGroup 6 0x1de010844b01ae157416f84f30cae034c97885511e12197403b91cd0aee075c07d83031f1501de01091650896035c2ae82df01a64bc42e88de90962019403b40d78042156c2ae88e1002e451a010c44b25a6161c0b881150326112c2c38171022a4b4c01080d30b5e18042ea80d70c5209bc8ef927b23b20df206bc65f01ae19820c9c05900b601746254021a5a6112c2c38171022a13d424c84970042016c6254021a5a6112c0b884f5092e161c08a85af07ea034c43181ff22fa0d840108f82831f20bc268880c82e34c0422584b11db2459426b808b169901de26b808b009f28c44fc84d3142500f603b803d017a00b402790f682df035427741638ca62cba0adc1cf1cdd04a628d8128827b0c040054029a49e012c01441298b7a1674108861304ca1e2435b83330be20cd40f6838f025a0f22011c5191f76008a090cebd0de23e041a091ee816303542764037850a3fcc42c8dbb006d02a627c865501621eba00ad055136e42fc84c89891346183c82a89b70ca602a418886230c9226cc7ec89ab002a26c416d8f5a802b42644d183110c1e19ec76185670b4a1f6c4d2872d0029041e865841b0bb22d7a066c09f015e348a032c679019a019c82a80651112130407381290bba17041318107141218ec751853b10b20482083c4d1020d04a633c806720aa040e3ac8b4c80cb19e4066806720aa0194073813d0252134408189d4827b09745a640658cf2033406a806720aa138c24684d70cea12c40e7813d00ca056c094c8290251056e83e87d50d6a1f3c3af87d10eca1c8c0b1819f02b618ec990415b8b7a19d433c815b03b235846f98da9015210cc21781270626098c120903921ee07d4199415b8cf20c22032c3232426056c4f689fb0b7e10a46fe80651b59056e2de92cf0ca60f7209ec18f13ba281451789e91f5a0c4462f863b144619ec09e4129936e27844168112820f06cc4fe40e7945e134450840cd819a15242e789a701ce19e40c940e7819a09440e385cf0a92269c45085331e1219e406a84c109c6125c24c869b216618242ca825b04d64d1442391351dfa009c0a38067120a05bc4d787d10f9202a42e5872308b60c4c428823d041a2632066c67901aa138c24b84991dae019c07380cd0292056c33c819301aa125c073849909c619e40338ed702510336066897b268a041c0c48865147904a61358f090cf20c2426081d902523af4030824923dd04a60b88679135e2c6405483130cf604a2073c67901aa019c76b849909c6182464a88af088e056c0c980e682b712c45a640e781aa138c304865d01cd05262e98950820f03344bd934510ca3122073c6790fcd035682a80b381ce02cc25980d5029228540838b56829302cc06a84d7001642ac00440d581ce02cc259815b142a27f406a89d51fe630e44e040d58966284414684b3132a16f44fe84b713c619c4322865f1fe614ec0e9826523aa0354506411792824892073d05501cd041e22184f281cf134405984b702b627b425986451fe6039c32f86630aae21947cb8b4c81cf0eac32f853b141222a4513835305f613ca06ac6710b62008a040c08105f902ce82a80d5029202cc4fc84d5146102ce0a480d50166284c2588a3109e6110c5168445087e2a2c2de89eb140e109443286630cce191c29d8a250bd61e0c6a440d589e60354228845301ce3fcc43288890cce0c1c2ff8f8a81cf13cc07380d5816613cc26b80d5096210e40458b571429035627981490332130406a89e9140a194c08387d10f921e5c710929109aa045c4d989f70a762dec9a0836714461e842a38a2881ab063c2128ff301aa1f443b292df0a76199c32f89db0c8e49b4444819f060e4a020ccc1490cd202cc279842513da28545178a090c7606c442587cf136e076c19189e11412118c0cc91f11fe628ac8f9830722ba49b494041db863a220a073c44b098102ce059849d09e6130421c8b4c800b00140734083800a020a0ecc00507b1075e0028cd883a7001449241d1800a0af20e7c0050635071600282ac81ef001407b41c3800a09120dfc005055506ee00282a481db001407641b7800a164a059c4f3036e112422680b3001506de24e84c083673fac3e48e21262e17743ac8b5682d30b6c0b441b1856e28ba0d7c5af2165067e502810313a5066613e8ff31399064e44484c0831f16642d289e882c7058c4f44173a0261772083cff5020d009e0108027078a1eea0b8c5a70b4a263a0b7c30505ee18f44e24169850a0b420b1c7fb0ffa273c08989a4827b26cc8ae8a2880cf135c033413b89a2284a094ca5509aa317c4fa92131361045e91f89c9083a22244ee4107a0fa27a207dc0051c79035615b904d0c7626fa054c9a3134210744da40878cee035203fc1690d7501f61f0833e809f00f4213404d8c7e207a01cc63f103100160268005007213a40b74039807201fc026403980720014635804c8073013401c805b000a01f42c1857b18ea181c4bf8822809b00e4025804718d100e607d8005009a31ac01c404d8a16001401c80d9009d00e607d803901520014272808700fa18c427f850520a634340e082b10099021e0028c650cba160c2bd86011992001403e84ff0a0a34340e0808681531894054866281f700e465540a98c4a197c2c1869b0b1600141cf8d330832189403e82d3169900e6002803918d6)))) (q (q (q (ReplayFast.packedGroup 6 0x9c003407f806a368c01380538336001a021c0350086051c04e818c808704c40a380351b463554554812701c20ff40218d751aaa00d46d18127028e2aa405b802700a6408c36686f7033a043c26d8dd91bb6034488f4053806a368c6aa8127028e2aa40218d75016e009c029819d021e103c26d8dd91bae376c1ca911e80a7355401a8da3024e051c5549221013a014c186819080a700d40a38aa900f6355407086f70dd205541d7805302a6085437c8f150b9a10046d18027193a3264087840f1bb2375c6ee80ff19e60c8482b85a91d0e422a021c0351b4601fc37b86e3008501fe6aa80e1006a368c0938147155201ec05b819d00da1b4437580a1098e0552036c0351b4601a6372804280a700d46d187ef0da21b9402980431ae9014e029803500d20b0c05c40698596014e04e80530646093a029cdc3006a368c3f786d10e1a1fcc6db8015028e00d46d1800b12d60abc6e74043824a409201ec00b002900d601a8ddb018e35d4013848b1bae0e5c0a0403b8916375a01ac0c7007500ce013806900da068c0d880351bb600cc6c581850077120c6ba4035804e4182019c035006600f401d83eb1bb900ee0138192806700f41e5814702e20b5c6798079006604846d182eb025a0c8436286c30dd202e40c48d7501c613140aa4033806a346c1648cf3007a0f2c019817103c601a40388027025a01fc36283c9080210ac6ec803b0b5e0f441bc403d828e00cc0b881e300d201c40138c9f00a60b2468d81211b4604b405b803d08ae026c2008cf305d644e40168ca30da21b3c26d86bd1bba376c0e78042807b368c096814703c601a46ec80bf0136368c67982eb007902fe1c3818e80a701b4034802700a6068c6d140538066009c3558dd902e2078c036806900b6137480481471efa04b401386ab19e602fc0168dd90d8a067440783d30df643dc4948dd5085e377c1af8d191435010e81e8d551baa03840294033806600d60908da28067067c6c580331bae05c416b81e300da01a402d8071032e06cc6798f7d038e346c01a8dd9070240c40cc8d74806b01c402d806900da078c0b88dd70066067c6c581b319e63df405e802d0086009c22f812f1bbe080c68c8db7006a0e0c1bf8ddb24c6375201ac0bd005a04b464f90f71dba136c3708ddb006a03b2097c04303c601b40388027025e126c6ed41c7817a00b409680270392376422b81c70802419c6ef41c9870200f20e3c027115e117a0d9cddd004e34540c9cdd9000e137c0c9419f833e06be0d78dd6836305c416b80b8833f05c416b80c7030a02e20ccc189017100ce6ee80331b46031c6ba8dd7004e12140c9d0611bb500ce0198cf30796375c021817103c601b4013812d017a064c6ec83e91baa0dfc32c83c91b1640fc830900c832702f40168dd700860e040cf84dd1b1100ce1e58dd7008605c40f183eb07de37646ea8387006606c46d1812d018a064c0cc86ad1b6e1004203870b040607dc87d8dc30a4e08bc0e641b19bae031c0d7c48b1ae9067e2028dd68327375c19c8033070e010c0b881e300da01a4038812d018a0eb435687430e1648f46ef88cf1b8606940cc8401080e43ec11781928333010c1c3803303c619640368071004e362424d932a8327078c0e441719b8e01a402d807110c904be097839109b643da090c0271a1903b60e78d5481a30e841ca8ddb08fe375a063c02702fa346c09981a301d235540bb8d8b01c2009c06880d919e60d446ec80c726d212746ee83cb097503a6074906e818f05f468d80c700f6102c054c6d30141029e0988d54804f37740548d7501da376c27284e31bb204c46aa81211a3606240c18aa909ae368c0628d8b01c2049c0ce86f91e2a009c37e87410dee1ba434f80a71699009e2718dd909ca368c0548d75008e009c19884b123de1592053cdd11b16368c6ec80c508024adc05680a7002a05c46798079061e054a0b8d00922920f2c8978dd48243368c0548d7509ae043c6c5818520aa04840b5c00d01164b0c00541218152035e6ba818501ae02e2087c12702ce175a076c0a91aea011c24680d509ce11fc6eb8131015235d40bb8d8b1bb20e3426b8d55025603b467980d102fa346c20584350796026a076c02f015235d40bb8d8b1bb204cc05f816b034205f41648d1b0816408c89d86d11baa1af40f18392815337740548dd909c60482054c0ed015205c46ee810f01a903b605490190c92327c0769112815305c46d180c5024a135c6aa80a914ea0326496819c815335540b88da3018a135c0548ddb1e2e05c46ee8da309ae362c2458dd703264024064818707de12dc6e88dd50656371c0a188ab03c6019c4ae419382e2368c062812509ae346c205819304ae06720c9c1710232135c6e782f3001902a60b88ddd091a035402580a8831f45146ea41719bba1394090c4831bb5045606280b71bb2003c68d40d785820b0c0c18dd11b86346c127823b002902a62428dd68063110401840778baa21ec1358606809f018432380211e12048472f8fb2804300842ad855d0aa2112c0d7916500ee02a476b88e11f7a019c3d38065046e013a054c0770042156c2a8844b0b5e092c8b284b11dae019c0c7407781ae112c279807712a6012400d80470042154429d844b035e459432e90c905a24d4c13d828d1dd6019c413881d102e202440186390151) (ReplayFast.packedGroup 6 0x2782016c9770f1a1da441881010c8204942d083ab06a61d4c1ea8465037200e41c88821011a205403c802d0f0a396c27b906b00aa1ba43a480c1086e17a4479821102a50436005899e809b0134542849d11b101362d081b9009a04345b740ff8252002c50489ed133e06e44bb88150f1e051c38e919302e5024609780910252190427b866d075603fc232817506a620ac6a4850d0f0a1e343b8876923b620c44868079020211fc240833b0db209f413f882d2609024607f8091025f002c4f64091825235243c687691062040441587850ee2476c03c835308ca243428683ab0c820db426c838d0b4213dc336882d01221bb40a98317133d03063b891db075619b40974091818200b43a086c9086e024420484050f3a0cec10786a8825f10240a982110f3904a600589cc824b11941a98831025611c2090c5ad0c01006e27784f1091a109400d410d842209f41a9897711e604343c2832925250456232821104fa462c1774113a646206a087c1311fd903fe0058a08801341545578009099a2a9a020c5e304ca0102004d05509ae002400a40f78bca1d9c41840ef8c7e484423840c789ae108446b40198b7a0062009c0c701ee004c18440c78026043c06384d7001227f2063c007021e2fac0098b5313fa066c0058a6b018e2e5425d851b18822f9a063ca6b021e2fac0098b53062203fc5f3806317ca194439f80ef04b62b2c2ea8323050a36ec06340ff821e04545f540f781fe2fa407b868e81ff004c5a9811314d63b5c5f5890101fe32fa089cbe700262d4c489891714d619f40898bea81ef004c5a9905517d6048407b8be9096e2e54535851b024903de03284e51fe603da090d05517d619fc5f3800700262d4c18892a51596098c2de801316a60c4462883350e7e1cf439d8be50eca082c2b382151dde2b2a08ac5bd00262d4c188821104ca1cec62883348227044c2ef8aca821f177c76b810e802727f408a8acb0242004c740806917cd004e08a8acb14d6097c5f48a6b0b4e0454565820d00160a1c0908677038a06d40098fd4824b3a045f3412193fa002c0908beb022a2b2c1808be914d61e040cd808a82430454843810e8233045c0204115822a0c7c5f5411593fa1a540058da10602133404540ff81fe2b2a087cbe700d22b2a07fc5c30b922f9404f8bb081ef002c4fe4017802e05ba058c017016101de00b807681db005c2c840b3802e02ca032c01700c9035600b80d481c7005c47040d7802e32ea068c01704d5031e00b844e811f005c4d44089802e2282040c017079d01ce00b814a80db005c457405d802e193a02dc01710fd016600b828880af005c437404b802e2192024c0170f21011e00b885e808b005c0394035810237da00bc017006a002a00dc5a100d9006688b87a915c9005e047882700b2015c00b81a3003205ec476880d008a3e7c40b804b0036011c02e880906c201243ff83531af2122c7014049802e015c02c808f104e45940d14045802e015c02c81a300960114273841b099e200a00bc01906460054193882f01121fe4047882700b2015c0258049008e016c02e80c7104614cc40e8651002e0b44712827b050a14ec2a882e90fea205c398872f0f2e1fb42448528802f00640638823011e209c6208645011219c400b8045008e0ae407b818c818f02243fc80190646005410a8327105e172c1868049008e098c39d833305ae0b4413d8653205d022618c8018806b012402381688033031c047882700b2015c00c80172372068c0ca8165096602244119309006a22143f84089811e209c02c80572372068c00c80c7002e06540448164818f023c413864511fe03ea047c08f1046031c01a8014818f031c06b87f902be2034068882f00920d0c269880281af023c411859901a220bc02c805700b6017406b40c781a220bc04788230b32016402b805b00ba031c3fc80d798be0b9c3f840c781a220bc18c9013259600540cb80e2811f031c04780d1105e2044022804701ae06348dc881d028e0c3432885c309923a6c40687db02be1cb435787b50ff1038e3c087ea818f012c0228f5f1006012402380c70ff20c6414682d4818f034441780c70fd5035e02580490b9e14e2068c0d11dae208a068c0350bbe1fc201ac5e300ae016c11782630069031e2e48cbe817f09c48d8800e814f097c4cd407f84c60052036c46507563ea2034c263008309c4007403b8b7a0c440948eb4806b09dc007403380823e4a013c0690d8d003e06380351b4602fc00784dd1bb1003e01a803b1a3600cc0078143017201fc6ba803b1a3600d46d18027030e362c6ee80a70d560f2c1f58cf3064201b436340a7835e01fe05380351b46009c03f80d11bb6136c00340d1806a368c0198137022901fe03f803b1a36060c6c580351b46059c09381890066067405c84db09ba04d46ed800f1bb101fe01a8da3024e03f401d8d1b0306362c37c86dd20ca01fc6ed900d09b6377423f8dd7228a0f2c1f786c519e501fe01d8d1b006a368c0198027026e003c6ec804389ba001a01dc0351b46010c6c5807f007635d40c28d00807701fc063802701a2050c24d8397007501fe03f80431b1600d406b8119004e001c0218d8b018e00d46d18ddd225a355403f809d09ba0bcc6ec917319e6132c89c86d10dbe0c0c14b85aa81a300d47c540c7806a368c6ed84db017f)) (q (ReplayFast.packedGroup 6 0x37c2002c1411b5200140218df2800b00146358da8800b001401480b71b2200046bb8df71a2a33f403c8e4f004e024c1e584c31d02260a014cd91002e35840708df6800b005c01480050c8a3a047188e4f130500a68b88034800b31ac6fb80251be240f46f6917319fa36a405e83a1002e35840008d77196602ac8308a871bc200a46fc869d065e03e425c8413001e0a5c7b5800501b500a66f080171ac200046bb803f071607d406f40258002122c6bb40178202000e0528001807636a400084dd09b637cc6fb8df5026e02aa000c007002e37d40618137015200ec6d480bb072e000432e84fd0cae015c6f08ded1be604b419783870dfe373c1e9808f19f9000600b8df5007636a403e80bb072e030c09b8df910b201ec7298d61005e049c0ce86f70df21bec3668f150dba0094014833d1bda0e2c6fb90f70066138c0008003059237146f9914102120b0c67e8f6b03ee250a014c0a9226a2d7c0148075015a028468f4025807636a46b0812710b20e5c659802501ba03cc07a915502121bc405a8e7d1ed502ee00b8df51be2033c6f98df1070202ea03dc1f503d201ea05dc03b1b5201f40618137092e031432e86571bc204b4197819d1b9e1bdc469808f0d9a02ec67e40c5807636a442c8e531ac2049c0ce80c50df5033e01d8da900fa005c6fa80571bf20e1406781271ac221647294057826e00ec02b8da8819f005c6fa80c3007636a40ce86fb026e00ec6d480c500af197402b8f88818b37e442c8e531ac200bc290803300f501f6062807d1be5030e01d80ff030a41540b540178076123400b8006817702a407640b7817a03bc67e407d817a02dc03e8cfd1a3e10e480440a9815200ec05d80f11bed02ee01d80a9080232cc6f984f3080a102c6f88d1f226a06241a28deb016a1512054c4cb000d01f665980c3017a02dc6e78cfd1a3e402487d83e307da070a03dc0cf1bc100ee0bb8d91015237d40be817f1a3e03a46b08df7007602ec6f980d900fa01ec070cd15148d01ee6b080e11bea04ac03d810b0db61ba4082407da50201f41cd83e9123a115c8a28c5c81771364003403b9bee139c26b8d911ac203846fa812b1a3e37cc1c680bb0816408c21a86d10dae0f2c36f8749086e044c005810b00764a048a2841a82270a5c7e9800d1a0902a6054810d89ca37da05ac65b03a102a608f817702fa02a48378d608153414c6c880e11a3e01ec67e8a47016a001c26584c5015104160aa84c5000d040665981ce81ff04c417e40f189c60352077c0b72236347a06fcda91bc204b401786ad0dc604dc6bb80df1aee36a46f0812d023503b689c8d1e819f0b0c6e240b3835a4d7a04fc5f504f1024682a809109aa00ea020c0411d81024600d8091007616fc5188a090c7641cc4cf401b813e191400d868a813f415404f84b31699027e00384cb0075006e2bc869b00361a2404883cb0bc637cc22a89990071006e32283cb0bc6027c00d912701b211641d1865e803702cc04f85e3079615f42d8803b01da125c067898524da006c26a899e803700ec00c8265144e282431f83530036345c060840f23320dcc6e940ed89de02ca060c99500322852059c3cb0bc6115404fce17012310a401dd055007627ea020c7c91c420104048808d0ca60302048c04100322644269804d851e2652020c0190b7a194c74d8311131900ee4c880198b7a00ec3d587db1d3210942de8019197e013201dc27500330584020803b003214ec918904902761254268853b141e4594322853d0cbe3894506849705ba03c201dc09f0fbe1f6c38c87970eca1cb40208091003214ec82480b3022600ea059c53b13be27640ae8e58813f194c00c853b0b7a134474d9291062200544ef89d5209212cc7cf89d8812316f439e87390eca388488b8e99084a013632984d109aa4a4400a804d13a2484c4ea401989aa02442ce8265188a1ea471087ad0f2a0064059809f13a208648e884d113dd027e18685bd013e1a5c0608a550f42077c29540c18bc60d0c74881f9236e0132059c59d04ca058a048c59d04ca31143d48e210e3e1eac38a85bd0cd600541899291041a1ef411f8ec30c2e18742068261261a06940f291390daa072a046d3170029020e7e1878723be1754041402d944e00b450a40698bc601a400a40558622084494b404d8d2a4a4400a90132462055c5a685e1015e03b420f403989ce02ca016c00b093a00e4016850723562d3201cc0bf007204a40058a2f145647044cf4039805a01542da803906b2086433885db036e0ee48c84039809a00e202ac04d255a00e2026c00b139a28bc4cf8325062e470400a853b23fd00e600589e0805b024409486410a0e13dc33680ff03e2119401688e711c6297c5a085a3037209f41088843009a02347bf933f045607cc02a80390126041436382a10e561c343948725029e3ce422d86d90a26422c1a686a709f608cc060408d84fa06e429d86410e2e1c6439387d1053a0b5c71b8e25175d0156421821104fa06e42d184650c821af435686c70e160154080808d04561c5c38987470fda116c1778151064a030428981a9069a1a8a060c52503990236421803901250156108827d0372168c320872b11760544049404d88ca0e441c580ee807301e41d98114805b141c07f81f1012204a402684d7021a396c01c882d005900e60f981f51e7e) (ReplayFast.packedGroup 6 0x2e4072832f1b0a053419181188063006c0128005006209945b5819b03aa00b401286cb055e3392018c02d0036009452b826300121b2c0ea82a9064608e2017c01b001a293c1328b60803b006c006800514e609946014003803619c470c80d30006020c00e8666803741540068005058a00b401786491cbe3cdc00d402f805a00147278ff2805b002c01240279dae009a012c005000e003449787d900910076002801c803719c442c8551002d004e0068671048e075a006c00d099a0042006c005000e004c82a800d0095004e82a800b1cba0014009801b0136460472787448037004c006819b0036420c2658a688037132c5c94013800a01bc00581411fe5003600680130066192425a83c1000a19c40eb828505b611ac23480730036008c3448ff31f32393c4c181cf0936041c41b8f73015a0b4402e8e7080470b6c14286490ce23f94087815b199a0b442d880950379006e33885ad0ba602240db88591fe602cc0e788368027003400f8032801b0a5c005800d004a0a5c2d6808701d5003614b9231001900460038005a0aa0012006c3030001001600880050026127400d800d005900460058005800a00362688012800b007c00292ed0026006c0068a27133e27b4504863f06a611940088025145e008c13280af1d9e003c6a580591fd2278410885e501ee1d9c07e8471013e12347cb400d806a135c006801f25da4b0c180900712c20c740bd80d504e246c489689668047024401f4013802605b42598691003e0c0a009c01309ae008c0068a148027004c0b680238046002c00880c11421008e0b6801f25da4b0c180900712c242ac002831d02ae05ec058802504e2045c88989668027135c009801f0966008c00689948047004c00f84b325da008c26b8011005e00344f1402f803e12cc26b851b001a2842009c02304a6002c18889c11016004a011c02304a6002c4ea402389ae007c259800d13a9006e00d80230b623fa4088401b9f3e006c017802480373e7c011801b0b623fa400284b70646011c0578ecf019a4adc0358071006209e2023c323008e175430085550c0e154c071807700b60b6408e8084808f277402389e880373e7c00284b700d200fc00d80af083645147998399019900fe4f68019131d008e1498f9f096612dc32585b10ce2008c07d402f8aa200bc01f40518836163c32482db050a3e340a0805e808b1924099817d02fe0a2c20d858f050a047c8258f8d03ba14c40224047945e266c02a89f6808b0acc02380450196107a025c4cd268d012626584c513dd00466208645005e00443314043863239da01cc4cd007101061848000807f0044333403b899613145e04039898a2b6a019c00b0051004601d80110342110c09f806d0b0e3b3c0194011807604fc01c803f00da383c008804309aa04fc01a84e700da161c01080408087191406b4041898227e4257815f13a20b6c20e8028802300d476b89fb007600e476b813f007e00d4273806d0b0e383c0088179095e133c50a4011807600e476b813f007e00d401089ed09ce01b43048049040a01041c98ebd144e282427b84630c7e0d4c02184b314620c1433487d10f9e3ce43af82db1fbe11e4238802905320042021c4c122fe0482020c03b0072139c48f403589ae019c01a8e80807f068401d40398076068401d813f1dae3104033806d1c1e00e4028403b8162114c228804a807313ac22884ef0102012496a40339e061822017c4d71dae00bc74084b3007200bc01992da80732d3401ac13d001900ce01780630b5a138c24b84990292234c7a7402f8066019c272806509c6125c24c848d0042130450389eb08c6135401789f901a209344238015133a289404e85cb062618fc1a983f108e21d8c390403380ce13940328ed7146100be5be860911ee2892015c103125d00a601489c120aa13444e64029a0aa27340158029007e272a014d055139a00e433c8029005e26fa015d055139a00cc0b08035139600e401591950042019412689bf18c226ec27289c502fa0d4c70384831af500ce01a89cb20aa27344e48033096226fc02089ba8067001c82a8032806b41544e684b3006a00ea01fcc410077272400c898a807341544e684d5137900d60038ed7006713344e64029861a090c014402f8ca6272c31d802f0c462722017c9cb006600bc4e340338a92094426684d1000e27042218145232900be329863b0b8649fc4c54029862226e2013c5df0049007e01382850c921a2c2d6864d1f3e19c416d88591fe6073c402919b106e0704738801f05a202644ab817f24ea00961388025001d009e7cf8671002d009600a807f014d005e7f981cf10f9001627180388007081c03682788003000c0008d77002e3584091800509ae00946d4807d0192005c01282fd04e645dc01380251b52003c6808f8b03ce0afc6e24027800a00946d4807d09ae00046bb80171ac2048c017803f004e347c019803504e60bf46f980290d7a102c3688d890eb6028c1e582632672373a019c005004a36a403e84d7000235dc00b8d61024600bc01f803321ed009e0028027006700a46f984e31bed00a600280251b5201f426b80011aee005c6b0812307020e1c6f88ded067a0324012801704e644946fb4027800a00946d4807d09ae00046bb80171ac2048c017803f21ee446c1394025821a00160028397004a))) (q (q (ReplayFast.packedGroup 4 0x31c01887d9007500c682a800301ce00be1478004804b19dc044801680470094011402d89ae000a012c035000a134402640239dae00d44cf400f801e32b2010c64700423c2475e80610aa23e041ce8661009e3eec0dd401f9c6e3fac4c940018012000200ec3ab012e0a6a001c0030115006e00183088027000c509401180062672007c003097900360018a308013000c18540058082000e0018005043200b41808022800b00b400183010085000e006800f00060024002806f005a05fc0c08051001b001482a800d1091003e00180051a1a01bc016804520f50026001800501b24174686806f051604e4635802d050a20dc83d82d1035639c4191809503c1000e00180130059000e0078009004a000c365400f8012006c70c802d0c9219c40df4009801e009400280530022009400d8009001a36140a681170bbe006c0068c130622007a004c0050022006c52b825f001200945b5819b003a007e1918daa803b001401880110036295c12f8009004a2dac0cd911b061a0ca4127818b05863692008c01d004a00440cd8d84803b00c400e802d1a2a007a00ec02d004a00744b9893d0552000200ec265000a00740178a51085a29343ec84c914b500761328025001a053400e842d14c21f642668a7a806300c4012802d0036003436581d50552) (ReplayFast.packedGroup 3 0x1f247108319000602340028011002a0092001c005002200d400280090006001c01c88b88013004400280030cee0c640108016800700140088035001200a44cf85a7000a004400f87d10e3200645138033036a056400140198fa21c6400291930005004600283190022001489e806904323aac0a3815f01820074015803e8023001489e80110019000e7178002802300640084023804600c2012c025006100860108030806b421c018403380c200c200ac5d50061000e0199087006a000c00a4035806a00f401cc67706320ed40eb40358066421c01c4033a27a02fc89e8015099a000a018c03105ca0012018c1a70062)) (q (ReplayFast.packedGroup 1 0xc002d0550059000e0018675001d000e00581cf1fe500060008027001a00bc26880128003000400384cd0005000600080110045000600283bd0002) (ReplayFast.packedGroup 0 0x1000a000c18c80370015000e00d800b1fda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25757 : (runProg 6 (evenMask 217) (s25757,get4 s25757 0) p25757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h47 h64 h78 h79 h86 h91 h96 h106 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u107 := (R u43 Z2189 43)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25757 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4005 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R (R Z4862 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1977,Z5818,Z1977,Z1977⟩,⟨(R Z2906 u128 128),Z7797,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z4252,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1253 57),(R Z5174 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u47 (R u43 Z2195 43) 47),(R Z6362 u30 30),(R u47 (R u43 Z2195 43) 47),(R u47 (R u43 Z2195 43) 47)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨Z450,Z4538,Z450,Z450⟩,⟨Z1533,Z5355,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6856,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3477⟩,⟨⟨(R u79 Z739 79),Z4720,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u4 Z1825 4),Z5583,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z7297 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4034 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z4889 u78 78),Z1088,Z1088⟩,⟨(R Z2028 u111 111),Z5846,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z303 u15 15),Z4310,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1313 u30 30),Z5224,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2326,(R (R Z6530 u64 64) u128 128),Z2326,Z2326⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z546,(R Z4570 u106 106),Z546,Z546⟩,⟨(R u79 Z1595 79),Z5393,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2611,Z7001,Z2611,Z2611⟩,Z3538⟩,⟨⟨(R u79 Z793 79),(R Z4768 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u68 Z1862 68),Z5688,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),(R Z7430 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4148 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1154,(R Z5072 u86 86),Z1154,Z1154⟩,⟨Z2062,Z5978,Z2062,Z2062⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z347 4),Z4413,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1373 91),Z5261,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6654,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3359⟩,⟨⟨(R u68 Z590 68),Z4633,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1694 65),Z5531,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2673,(R Z7072 u30 30),Z2673,Z2673⟩,Z3620⟩,⟨⟨(R Z913 u86 86),(R Z4791 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1911 117),Z5728,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2810 53),(R Z7548 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4188 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1186,(R Z5140 u86 86),Z1186,Z1186⟩,⟨Z2083,(R (R Z6100 u64 64) u128 128),Z2083,Z2083⟩,(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u124 Z1435 124),Z5296,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6783 u30 30),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3417⟩,⟨⟨Z644,Z4677,Z644,Z644⟩,⟨(R Z1762 u106 106),Z5562,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2721 53),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3707⟩,⟨⟨Z966,(R Z4825 u78 78),Z966,Z966⟩,⟨Z1951,(R Z5761 u106 106),Z1951,Z1951⟩,⟨(R u117 Z2848 117),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4012 u78 78) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R (R Z4867 u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u47 Z1985 47),Z5826,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R Z2910 u128 128),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z237,Z4270,Z237,Z237⟩,⟨(R u121 Z1270 121),(R Z5181 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 (R u43 Z2200 43) 47),(R (R Z6398 u64 64) u128 128),(R u47 (R u43 Z2200 43) 47),(R u47 (R u43 Z2200 43) 47)⟩,Z3204⟩,⟨⟨Z461,Z4548,Z461,Z461⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5365,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2576,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2576,Z2576⟩,Z3495⟩,⟨⟨(R u79 Z748 79),(R (R Z4751 u78 78) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1833 4),Z5656,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z7339 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4045 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1100 u30 30),(R Z4894 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2033,Z5856,Z2033,Z2033⟩,(R u121 Z2934 121)⟩,⟨⟨Z317,Z4374,Z317,Z317⟩,⟨Z1326,Z5230,Z1326,Z1326⟩,⟨(R Z2344 u111 111),(R Z6550 u30 30),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3323⟩,⟨⟨(R u4 Z560 4),(R Z4581 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1611 32),Z5401,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2634,(R (R Z7015 u64 64) u128 128),Z2634,Z2634⟩,Z3568⟩,⟨⟨Z833,(R (R Z4774 u78 78) u106 106),Z833,Z833⟩,⟨(R u53 Z1874 53),Z5697,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4158 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,(R Z5087 u86 86),Z1161,Z1161⟩,⟨Z2067,Z5994,Z2067,Z2067⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u68 Z361 68),Z4470,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1381 91),Z5267,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2404 47),(R (R Z6710 u64 64) u128 128),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3376⟩,⟨⟨Z605,Z4646,Z605,Z605⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u124 Z2697 124),(R Z7085 u30 30),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3651⟩,⟨⟨(R Z938 u27 27),(R Z4795 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1919,Z5734,Z1919,Z1919⟩,⟨(R u53 Z2820 53),(R Z7643 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4206,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1202 32),(R Z5147 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2126 121),Z6206,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z415 65),Z4512,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),Z5303,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2498,(R (R Z6805 u64 64) u128 128),Z2498,Z2498⟩,Z3441⟩,⟨⟨Z654,Z4689,Z654,Z654⟩,⟨(R u43 Z1773 43),Z5567,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u53 Z2726 53),(R Z7154 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3713⟩,⟨⟨(R u4 Z980 4),(R Z4845 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1961,(R Z5766 u106 106),Z1961,Z1961⟩,⟨Z2878,(R Z7739 u30 30),Z2878,Z2878⟩,(R (R Z3978 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4024 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z4879 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2000,Z5833,Z2000,Z2000⟩,⟨(R u57 Z2916 57),(R Z7828 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z249,Z4282,Z249,Z249⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5189 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u43 Z2244 43),(R Z6454 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4552,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1557 32),Z5371,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2584,(R (R Z6945 u64 64) u128 128),Z2584,Z2584⟩,Z3505⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4757 u78 78) u86 86),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u4 Z1838 4),Z5661,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4122 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1131,(R Z4903 u78 78),Z1131,Z1131⟩,⟨Z2044,Z5868,Z2044,Z2044⟩,(R u121 Z2943 121)⟩,⟨⟨Z330,Z4389,Z330,Z330⟩,⟨Z1336,Z5247,Z1336,Z1336⟩,⟨Z2376,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2376,Z2376⟩,Z3333⟩,⟨⟨(R u68 Z574 68),(R Z4587 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5414,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2658,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2658,Z2658⟩,Z3594⟩,⟨⟨(R u65 Z854 65),(R Z4779 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1888 53),(R Z5709 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2784 117),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4169 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1177,(R Z5108 u86 86),Z1177,Z1177⟩,⟨Z2073,Z6010,Z2073,Z2073⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z371 68),Z4482,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5276 u106 106),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u47 (R u43 Z2413 43) 47),(R Z6738 u30 30),(R u47 (R u43 Z2413 43) 47),(R u47 (R u43 Z2413 43) 47)⟩,Z3385⟩,⟨⟨Z619,Z4658,Z619,Z619⟩,⟨Z1726,Z5541,Z1726,Z1726⟩,⟨(R u124 Z2703 124),Z7111,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3675⟩,⟨⟨Z947,(R Z4815 u78 78),Z947,Z947⟩,⟨Z1931,Z5739,Z1931,Z1931⟩,⟨(R u117 Z2834 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4222,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5156 u86 86) u106 106),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R Z2157 u46 46),(R (R Z6290 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z424 65),Z4524,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,Z5309,Z1475,Z1475⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z6825 u46 46),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3454⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4702,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1803,Z5572,Z1803,Z1803⟩,⟨(R u53 Z2732 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3733⟩,⟨⟨(R u4 Z987 4),(R Z4852 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1969,(R Z5770 u106 106),Z1969,Z1969⟩,⟨(R Z2883 u64 64),(R (R (R Z7753 u30 30) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4029 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R Z4884 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2024 u111 111),Z5841,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4297,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1296,Z5200,Z1296,Z1296⟩,⟨(R u124 Z2287 124),(R (R Z6489 u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R Z3233 u64 64)⟩,⟨⟨Z493,(R Z4560 u106 106),Z493,Z493⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5376 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2607,Z6976,Z2607,Z2607⟩,Z3531⟩,⟨⟨(R u32 Z770 32),(R (R Z4762 u78 78) u86 86),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u68 Z1854 68),(R Z5671 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4134 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1143,(R Z5065 u86 86),Z1143,Z1143⟩,⟨Z2058,Z5962,Z2058,Z2058⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z340 4),Z4405,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1368 91),Z5254,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2395 u106 106),Z6630,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3351⟩,⟨⟨(R u68 Z583 68),Z4625,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u1 Z1663 1),Z5525,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u123 123),(R Z7064 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3614⟩,⟨⟨Z882,(R Z4785 u78 78),Z882,Z882⟩,⟨(R u117 Z1903 117),(R Z5715 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R Z7522 u30 30),Z2806,Z2806⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4181 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1181,(R Z5113 u86 86),Z1181,Z1181⟩,⟨Z2079,Z6074,Z2079,Z2079⟩,(R u124 Z3093 124)⟩,⟨⟨(R u68 Z378 68),Z4493,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1423 91),Z5290,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2459 47),(R Z6769 u30 30),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3405⟩,⟨⟨(R u79 Z638 79),Z4671,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1744,(R Z5547 u106 106),Z1744,Z1744⟩,⟨(R u124 Z2707 124),(R Z7128 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3689⟩,⟨⟨(R u91 Z954 91),(R Z4820 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1947,Z5746,Z1947,Z1947⟩,⟨(R u117 Z2844 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4238,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5170 u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2161 u46 46),Z6318,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3158⟩,⟨⟨(R u65 Z431 65),Z4530,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,Z5333,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6842 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3470⟩,⟨⟨(R u79 Z733 79),Z4713,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1816 u107 107),Z5577,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2737 117),(R Z7268 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩,⟨⟨(R u68 Z1002 68),(R Z4857 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1973,(R Z5782 u106 106),Z1973,Z1973⟩,⟨Z2895,(R (R (R Z7768 u30 30) u64 64) u128 128),Z2895,Z2895⟩,(R Z3996 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4008 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R (R Z4863 u78 78) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1981,Z5819,Z1981,Z1981⟩,⟨(R Z2907 u128 128),(R Z7799 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z4258,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1254 57),(R Z5176 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 (R u43 Z2196 43) 47),Z6370,(R u47 (R u43 Z2196 43) 47),(R u47 (R u43 Z2196 43) 47)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z453,Z4540,Z453,Z453⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5356,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6859 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3481⟩,⟨⟨(R u79 Z742 79),Z4729,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1827 4),Z5586,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z7303 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4036 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R Z4890 u78 78),Z1095,Z1095⟩,⟨(R Z2029 u111 111),Z5848,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z306 u15 15),Z4311,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1314 u30 30),(R Z5225 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2328,(R Z6534 u30 30),Z2328,Z2328⟩,Z3317⟩,⟨⟨(R u4 Z548 4),(R Z4573 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5396,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2613,Z7003,Z2613,Z2613⟩,Z3540⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4770 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1863 68),Z5689,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4149 u86 86) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1157,(R Z5077 u86 86),Z1157,Z1157⟩,⟨Z2064,Z5981,Z2064,Z2064⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z351 4),Z4414,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1375 91),Z5263,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6670 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3372⟩,⟨⟨(R u68 Z592 68),Z4634,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),(R Z5532 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2690 u60 60),(R Z7078 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3629⟩,⟨⟨Z914,(R Z4792 u78 78),Z914,Z914⟩,⟨(R u117 Z1913 117),Z5730,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2817 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4190,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1191 32),(R Z5141 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6130 u30 30),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4509,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u124 Z1436 124),Z5297,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2491,(R Z6789 u46 46),Z2491,Z2491⟩,Z3422⟩,⟨⟨Z645,Z4678,Z645,Z645⟩,⟨(R Z1763 u106 106),Z5564,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2722 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3708⟩,⟨⟨Z970,(R Z4841 u78 78),Z970,Z970⟩,⟨Z1954,(R Z5762 u106 106),Z1954,Z1954⟩,⟨Z2859,(R (R Z7704 u64 64) u128 128),Z2859,Z2859⟩,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4017 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z4876 u78 78),Z1023,Z1023⟩,⟨(R u47 Z1986 47),Z5827,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2911 u128 128),(R (R Z7817 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z242,(R Z4274 u106 106),Z242,Z242⟩,⟨(R u121 Z1271 121),(R Z5182 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 (R u43 Z2207 43) 47),Z6422,(R u47 (R u43 Z2207 43) 47),(R u47 (R u43 Z2207 43) 47)⟩,(R Z3205 u128 128)⟩,⟨⟨Z462,Z4549,Z462,Z462⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5366,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2581,(R (R Z6883 u64 64) u128 128),Z2581,Z2581⟩,Z3498⟩,⟨⟨(R u79 Z752 79),(R (R Z4752 u78 78) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1834 4),Z5657,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3780⟩⟩,⟨⟨⟨Z35,(R Z4046 u78 78),Z35,Z35⟩,⟨(R Z1101 u30 30),(R Z4897 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2035,Z5859,Z2035,Z2035⟩,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z321 79),Z4378,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1329,Z5231,Z1329,Z1329⟩,⟨(R Z2345 u111 111),(R (R Z6554 u30 30) u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3325⟩,⟨⟨(R u4 Z561 4),(R Z4582 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1612 32),Z5402,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2635,(R (R Z7021 u64 64) u128 128),Z2635,Z2635⟩,Z3589⟩,⟨⟨(R u65 Z840 65),(R Z4776 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),Z5701,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4162 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1164,(R Z5103 u86 86),Z1164,Z1164⟩,⟨Z2070,Z5998,Z2070,Z2070⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z365 68),(R Z4473 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1384 91),(R Z5269 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 (R u43 Z2406 43) 47),Z6722,(R u47 (R u43 Z2406 43) 47),(R u47 (R u43 Z2406 43) 47)⟩,Z3380⟩,⟨⟨Z607,Z4647,Z607,Z607⟩,⟨Z1717,Z5537,Z1717,Z1717⟩,⟨Z2699,(R (R Z7094 u64 64) u128 128),Z2699,Z2699⟩,Z3665⟩,⟨⟨(R Z941 u27 27),(R Z4797 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1924,Z5736,Z1924,Z1924⟩,⟨(R u53 Z2821 53),(R Z7647 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4210,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1215,(R (R Z5149 u86 86) u106 106),Z1215,Z1215⟩,⟨(R u121 Z2128 121),Z6214,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z418 65),(R Z4513 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),Z5305,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6819 u30 30),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3445⟩,⟨⟨Z657,Z4690,Z657,Z657⟩,⟨(R u43 Z1782 43),Z5568,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u53 Z2728 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3715⟩,⟨⟨(R u4 Z982 4),(R Z4847 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1965,(R Z5767 u106 106),Z1965,Z1965⟩,⟨(R Z2880 u64 64),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z3980 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4025 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1033 53),(R Z4881 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2009,Z5834,Z2009,Z2009⟩,⟨(R u57 Z2917 57),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z250,Z4290,Z250,Z250⟩,⟨(R u121 Z1279 121),(R Z5192 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2246 43),Z6469,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3209⟩,⟨⟨(R Z490 u106 106),(R Z4557 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1562 32),Z5372,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2585,(R (R Z6958 u64 64) u128 128),Z2585,Z2585⟩,Z3527⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R (R Z4758 u78 78) u86 86) u106 106),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u68 Z1848 68),Z5662,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4125 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,(R Z5061 u86 86),Z1134,Z1134⟩,⟨Z2046,Z5871,Z2046,Z2046⟩,(R u121 Z2944 121)⟩,⟨⟨Z334,Z4396,Z334,Z334⟩,⟨Z1337,(R Z5248 u106 106),Z1337,Z1337⟩,⟨Z2377,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2377,Z2377⟩,Z3337⟩,⟨⟨(R u68 Z577 68),(R Z4588 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5417,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2660 u123 123),(R (R Z7036 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3595⟩,⟨⟨Z859,(R Z4780 u78 78),Z859,Z859⟩,⟨(R u53 Z1891 53),(R Z5710 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2785 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4170 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,(R Z5109 u86 86),Z1178,Z1178⟩,⟨Z2076,Z6022,Z2076,Z2076⟩,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u68 Z372 68),Z4486,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5285,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u47 Z2415 47),(R Z6744 u46 46),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3386⟩,⟨⟨(R Z620 u15 15),Z4660,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1729,(R Z5543 u106 106),Z1729,Z1729⟩,⟨Z2704,(R Z7114 u46 46),Z2704,Z2704⟩,Z3677⟩,⟨⟨(R u91 Z948 91),(R (R Z4816 u78 78) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1937,Z5741,Z1937,Z1937⟩,⟨(R u117 Z2835 117),Z7660,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4223,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1231 u86 86),(R Z5165 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2158 u46 46),Z6294,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z427 65),Z4526,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,Z5312,Z1476,Z1476⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z6828 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3456⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4705,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1813 u107 107),Z5573,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2734 53),(R Z7228 u30 30),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3735⟩,⟨⟨(R u4 Z989 4),(R Z4853 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1970,(R Z5772 u106 106),Z1970,Z1970⟩,⟨(R Z2884 u64 64),(R (R (R Z7758 u30 30) u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4031 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R Z4885 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2025 u111 111),Z5842,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4298,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1302,Z5201,Z1302,Z1302⟩,⟨(R (R Z2290 u106 106) u107 107),(R (R Z6490 u64 64) u128 128),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4565 u106 106),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1592 91),(R Z5378 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2608,(R (R Z6981 u64 64) u128 128),Z2608,Z2608⟩,Z3533⟩,⟨⟨(R u32 Z774 32),(R (R Z4764 u78 78) u86 86),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u68 Z1857 68),Z5680,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4141 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R Z5066 u86 86),Z1146,Z1146⟩,⟨Z2059,Z5966,Z2059,Z2059⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z341 4),Z4406,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1369 91),Z5257,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6634,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3352⟩,⟨⟨(R u68 Z586 68),Z4626,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1680,Z5527,Z1680,Z1680⟩,⟨Z2666,(R (R Z7067 u64 64) u128 128),Z2666,Z2666⟩,Z3615⟩,⟨⟨Z888,(R Z4787 u78 78),Z888,Z888⟩,⟨(R u117 Z1905 117),(R Z5716 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2807 53),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4182 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,(R Z5114 u86 86),Z1182,Z1182⟩,⟨Z2080,Z6077,Z2080,Z2080⟩,(R u124 Z3094 124)⟩,⟨⟨(R u68 Z379 68),Z4497,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5291,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u47 Z2461 47),(R Z6775 u46 46),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3412⟩,⟨⟨(R u79 Z639 79),Z4672,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1750,(R Z5550 u106 106),Z1750,Z1750⟩,⟨(R u124 Z2709 124),(R Z7130 u30 30),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3691⟩,⟨⟨Z956,(R Z4821 u78 78),Z956,Z956⟩,⟨(R Z1948 u46 46),Z5748,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4246,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,(R Z5171 u86 86),Z1235,Z1235⟩,⟨(R Z2162 u46 46),Z6330,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z436,Z4533,Z436,Z436⟩,⟨Z1497,Z5336,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6844 u30 30) u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3471⟩,⟨⟨(R u79 Z734 79),Z4714,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1817 u107 107),Z5579,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2738 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3741⟩,⟨⟨(R u68 Z1004 68),(R Z4858 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1974,(R Z5785 u106 106),Z1974,Z1974⟩,⟨Z2898,Z7769,Z2898,Z2898⟩,(R Z4001 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4009 u78 78) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R (R Z4864 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u47 Z1982 47),Z5821,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2908,(R (R Z7807 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z212 65),Z4265,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5177 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u43 Z2198 43),Z6378,(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨Z456,Z4545,Z456,Z456⟩,⟨(R (R Z1548 u86 86) u96 96),Z5362,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3488⟩,⟨⟨(R u79 Z743 79),Z4730,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1828 4),(R Z5653 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),(R Z4892 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,Z5849,Z2030,Z2030⟩,(R u121 Z2932 121)⟩,⟨⟨(R u79 Z315 79),Z4312,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1316,Z5227,Z1316,Z1316⟩,⟨Z2330,(R Z6538 u30 30),Z2330,Z2330⟩,Z3318⟩,⟨⟨(R u4 Z551 4),(R Z4574 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1597 91),Z5398,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2622,Z7009,Z2622,Z2622⟩,Z3563⟩,⟨⟨(R u1 Z814 1),(R Z4772 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),Z5691,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4150 u86 86) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,(R Z5081 u86 86),Z1158,Z1158⟩,⟨Z2065,Z5982,Z2065,Z2065⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u4 Z352 4),Z4418,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1378 91),Z5264,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 (R u43 Z2402 43) 47),(R (R Z6686 u64 64) u128 128),(R u47 (R u43 Z2402 43) 47),(R u47 (R u43 Z2402 43) 47)⟩,Z3373⟩,⟨⟨Z595,Z4641,Z595,Z595⟩,⟨(R u65 Z1700 65),Z5534,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2693,(R (R Z7081 u64 64) u128 128),Z2693,Z2693⟩,Z3633⟩,⟨⟨(R Z916 u86 86),(R Z4793 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1914 117),Z5731,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2818 53),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4198,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1197 32),(R Z5144 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2089 57),Z6138,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u1 Z404 1),Z4510,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1447,Z5298,Z1447,Z1447⟩,⟨Z2493,(R (R Z6792 u64 64) u128 128),Z2493,Z2493⟩,Z3425⟩,⟨⟨(R Z650 u78 78),Z4685,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1764 u106 106),Z5565,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2724 53),(R Z7148 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3710⟩,⟨⟨(R u4 Z973 4),(R Z4842 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1957,(R Z5763 u106 106),Z1957,Z1957⟩,⟨Z2865,(R (R Z7722 u64 64) u128 128),Z2865,Z2865⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4020 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R Z4877 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u47 Z1992 47),Z5830,(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u57 Z2914 57),Z7821,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z244,(R Z4275 u106 106),Z244,Z244⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5186 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2242,(R Z6434 u46 46),Z2242,Z2242⟩,(R Z3206 u128 128)⟩,⟨⟨Z466,Z4550,Z466,Z466⟩,⟨Z1553,Z5368,Z1553,Z1553⟩,⟨Z2582,(R (R Z6900 u64 64) u128 128),Z2582,Z2582⟩,Z3501⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4754 u78 78) u86 86),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u4 Z1836 4),Z5658,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4047 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1102 u30 30),(R Z4899 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2038,Z5862,Z2038,Z2038⟩,(R u121 Z2940 121)⟩,⟨⟨(R u79 Z322 79),Z4380,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1330,Z5233,Z1330,Z1330⟩,⟨Z2346,(R (R Z6556 u30 30) u46 46),Z2346,Z2346⟩,Z3327⟩,⟨⟨(R u4 Z563 4),(R Z4585 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1614 32),Z5407,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2639,(R (R Z7026 u64 64) u128 128),Z2639,Z2639⟩,Z3591⟩,⟨⟨(R u65 Z843 65),(R Z4777 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1881 53),Z5704,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2781 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4165 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1165,(R Z5104 u86 86),Z1165,Z1165⟩,⟨Z2071,Z6002,Z2071,Z2071⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z366 68),(R Z4474 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5270 u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u47 (R u43 Z2407 43) 47),Z6724,(R u47 (R u43 Z2407 43) 47),(R u47 (R u43 Z2407 43) 47)⟩,Z3382⟩,⟨⟨Z609,Z4648,Z609,Z609⟩,⟨Z1720,Z5538,Z1720,Z1720⟩,⟨(R u124 Z2700 124),(R Z7108 u30 30),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3671⟩,⟨⟨(R Z942 u27 27),(R Z4798 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1925,Z5737,Z1925,Z1925⟩,⟨(R u53 Z2822 53),(R (R Z7648 u30 30) u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4213 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1218,(R (R Z5150 u86 86) u106 106),Z1218,Z1218⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6218 u46 46),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z421 65),(R Z4514 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),Z5306,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2502 u111 111),Z6820,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3446⟩,⟨⟨Z663,Z4692,Z663,Z663⟩,⟨Z1788,Z5570,Z1788,Z1788⟩,⟨(R u53 Z2729 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3726⟩,⟨⟨(R u4 Z984 4),(R Z4848 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1966,(R Z5768 u106 106),Z1966,Z1966⟩,⟨(R Z2881 u64 64),(R (R (R Z7747 u30 30) u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z3981 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4026 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R Z4882 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2010,Z5837,Z2010,Z2010⟩,⟨(R u57 Z2918 57),(R (R Z7836 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4291,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1280 121),Z5194,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u60 60),Z6470,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3211⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4558 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1568,(R Z5374 u106 106),Z1568,Z1568⟩,⟨Z2601,(R (R Z6970 u64 64) u128 128),Z2601,Z2601⟩,Z3528⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4760 u78 78) u86 86),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u68 Z1851 68),(R Z5664 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R (R Z7387 u64 64) u128 128),Z2753,Z2753⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4126 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R Z5062 u86 86),Z1135,Z1135⟩,⟨Z2052,Z5954,Z2052,Z2052⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u4 Z335 4),Z4397,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1338,Z5250,Z1338,Z1338⟩,⟨Z2382,Z6602,Z2382,Z2382⟩,Z3339⟩,⟨⟨(R u68 Z580 68),Z4622,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5521,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2661 u123 123),Z7056,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3596⟩,⟨⟨Z864,(R Z4782 u78 78),Z864,Z864⟩,⟨Z1893,(R Z5712 u106 106),Z1893,Z1893⟩,⟨(R u117 Z2787 117),(R Z7502 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4173 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1179,(R Z5110 u86 86),Z1179,Z1179⟩,⟨Z2077,(R (R Z6026 u64 64) u128 128),Z2077,Z2077⟩,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R u68 Z373 68),Z4489,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5287,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u47 (R u43 Z2418 43) 47),(R (R Z6747 u64 64) u128 128),(R u47 (R u43 Z2418 43) 47),(R u47 (R u43 Z2418 43) 47)⟩,Z3388⟩,⟨⟨(R Z621 u15 15),Z4669,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1734,(R Z5544 u106 106),Z1734,Z1734⟩,⟨Z2705,(R (R Z7117 u64 64) u128 128),Z2705,Z2705⟩,Z3679⟩,⟨⟨Z950,(R Z4818 u78 78),Z950,Z950⟩,⟨(R Z1945 u46 46),Z5742,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2836 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3879⟩⟩,⟨⟨⟨Z175,Z4230,Z175,Z175⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5166 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2159 u46 46),Z6302,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z428 65),Z4528,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,Z5329,Z1487,Z1487⟩,⟨(R Z2506 u128 128),(R (R Z6838 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3458⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4706,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1814,Z5575,Z1814,Z1814⟩,⟨(R u53 Z2735 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩,⟨⟨(R u4 Z990 4),(R Z4854 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1971,(R Z5773 u106 106),Z1971,Z1971⟩,⟨(R Z2885 u64 64),(R (R (R Z7762 u30 30) u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4032 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R Z4887 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2026,Z5843,Z2026,Z2026⟩,(R u57 Z2926 57)⟩,⟨⟨Z281,Z4305,Z281,Z281⟩,⟨(R Z1310 u30 30),Z5204,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2295,(R (R Z6491 u64 64) u128 128),Z2295,Z2295⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4566 u106 106),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u79 Z1593 79),(R Z5381 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2609,(R (R Z6991 u64 64) u128 128),Z2609,Z2609⟩,Z3534⟩,⟨⟨(R Z780 u15 15),(R (R Z4766 u78 78) u86 86),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1859 68),Z5683,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4142 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,(R Z5067 u86 86),Z1151,Z1151⟩,⟨Z2060,Z5970,Z2060,Z2060⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z345 4),Z4407,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1370 91),(R Z5258 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6638 u46 46),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3353⟩,⟨⟨(R u68 Z587 68),Z4629,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),Z5528,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z7068,Z2667,Z2667⟩,Z3617⟩,⟨⟨Z899,(R Z4788 u78 78),Z899,Z899⟩,⟨(R u117 Z1907 117),Z5725,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),(R Z7542 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4185 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1183,(R Z5131 u86 86),Z1183,Z1183⟩,⟨Z2081,Z6078,Z2081,Z2081⟩,(R u124 Z3098 124)⟩,⟨⟨Z387,Z4498,Z387,Z387⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5293,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u47 Z2463 47),(R (R Z6778 u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3413⟩,⟨⟨(R u79 Z640 79),Z4673,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1760 u106 106),Z5559,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2710 124),(R Z7132 u30 30),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3692⟩,⟨⟨(R u91 Z958 91),(R Z4822 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1949 u46 46),Z5749,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2846 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4249,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5172 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 (R u43 Z2190 43) 47),Z6342,(R u47 (R u43 Z2190 43) 47),(R u47 (R u43 Z2190 43) 47)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z440,Z4534,Z440,Z440⟩,⟨Z1498,Z5339,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3472⟩,⟨⟨(R u79 Z736 79),Z4716,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1818,Z5580,Z1818,Z1818⟩,⟨(R u117 Z2739 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3756⟩,⟨⟨(R u68 Z1006 68),(R (R Z4860 u78 78) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1975,(R Z5788 u106 106),Z1975,Z1975⟩,⟨Z2901,(R (R Z7786 u64 64) u128 128),Z2901,Z2901⟩,(R Z4003 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4011 u78 78) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R (R Z4866 u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1984,Z5822,Z1984,Z1984⟩,⟨(R Z2909 u128 128),(R (R Z7811 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z225,Z4266,Z225,Z225⟩,⟨(R u121 Z1268 121),(R Z5179 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2199 43),(R Z6386 u46 46),(R u43 Z2199 43),(R u43 Z2199 43)⟩,Z3203⟩,⟨⟨Z459,Z4546,Z459,Z459⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5363 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2560,(R Z6879 u46 46),Z2560,Z2560⟩,Z3491⟩,⟨⟨(R u79 Z745 79),Z4732,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1831 4),Z5655,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z7334,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4044 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),(R Z4893 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2032,Z5852,Z2032,Z2032⟩,(R u121 Z2933 121)⟩,⟨⟨(R u79 Z316 79),Z4373,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1325,Z5228,Z1325,Z1325⟩,⟨(R Z2342 u111 111),(R Z6546 u30 30),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3321⟩,⟨⟨(R u4 Z557 4),(R Z4576 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5399,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2623,Z7010,Z2623,Z2623⟩,Z3566⟩,⟨⟨(R u1 Z819 1),(R Z4773 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R (R Z7449 u30 30) u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4157 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,(R Z5082 u86 86),Z1160,Z1160⟩,⟨Z2066,(R Z5990 u30 30),Z2066,Z2066⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u4 Z353 4),Z4420,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1379 91),Z5266,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2403 47),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3375⟩,⟨⟨Z599,Z4645,Z599,Z599⟩,⟨Z1706,Z5535,Z1706,Z1706⟩,⟨(R u124 Z2694 124),Z7083,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3641⟩,⟨⟨Z917,(R Z4794 u78 78),Z917,Z917⟩,⟨(R u117 Z1917 117),Z5733,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2819 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4200,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1200 32),(R Z5146 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z6166 u64 64) u128 128),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z410,Z4511,Z410,Z410⟩,⟨Z1458,Z5302,Z1458,Z1458⟩,⟨Z2495,Z6794,Z2495,Z2495⟩,Z3427⟩,⟨⟨Z653,Z4686,Z653,Z653⟩,⟨Z1765,Z5566,Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z7152,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3712⟩,⟨⟨(R u4 Z976 4),(R Z4843 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1959,(R Z5764 u106 106),Z1959,Z1959⟩,⟨Z2869,(R Z7733 u30 30),Z2869,Z2869⟩,(R (R Z3977 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4023 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1030 53),(R Z4878 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u47 Z1995 47),Z5831,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2915 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z248,Z4281,Z248,Z248⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5188 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u43 Z2243 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z487 u78 78),Z4551,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1555 32),Z5369,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2583,(R (R Z6916 u64 64) u128 128),Z2583,Z2583⟩,Z3503⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4756 u78 78) u86 86),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u4 Z1837 4),Z5659,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R (R Z7358 u30 30) u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4048 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R Z4900 u78 78),Z1129,Z1129⟩,⟨Z2042,Z5865,Z2042,Z2042⟩,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z327 79),(R Z4382 u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1331,Z5234,Z1331,Z1331⟩,⟨(R Z2347 u111 111),(R (R (R Z6565 u30 30) u64 64) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3331⟩,⟨⟨(R u4 Z564 4),(R Z4586 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1623 32),Z5411,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2649,(R (R Z7030 u64 64) u128 128),Z2649,Z2649⟩,Z3593⟩,⟨⟨(R u65 Z845 65),(R Z4778 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),Z5707,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2782 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4166 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1176,(R Z5107 u86 86),Z1176,Z1176⟩,⟨Z2072,Z6006,Z2072,Z2072⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z367 68),Z4481,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5273 u106 106),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u47 (R u43 Z2412 43) 47),Z6736,(R u47 (R u43 Z2412 43) 47),(R u47 (R u43 Z2412 43) 47)⟩,Z3384⟩,⟨⟨Z618,Z4653,Z618,Z618⟩,⟨Z1723,Z5540,Z1723,Z1723⟩,⟨(R u124 Z2701 124),Z7109,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3674⟩,⟨⟨(R u91 Z945 91),(R Z4814 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1928,Z5738,Z1928,Z1928⟩,⟨(R u117 Z2833 117),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4214 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5151 u86 86) u106 106),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2151,(R Z6254 u30 30),Z2151,Z2151⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z422 65),Z4522,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z5308,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6821,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3451⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4701,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1797,Z5571,Z1797,Z1797⟩,⟨(R u53 Z2731 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3729⟩,⟨⟨(R u4 Z986 4),(R Z4851 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,(R Z5769 u106 106),Z1968,Z1968⟩,⟨Z2882,(R (R Z7750 u30 30) u46 46),Z2882,Z2882⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4028 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R Z4883 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2016,Z5839,Z2016,Z2016⟩,⟨(R u57 Z2920 57),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4294,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1288,Z5197,Z1288,Z1288⟩,⟨(R u124 Z2285 124),(R Z6478 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u47 Z3230 47)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4559 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1590 91),(R Z5375 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2602,Z6974,Z2602,Z2602⟩,Z3530⟩,⟨⟨Z758,(R (R Z4761 u78 78) u86 86),Z758,Z758⟩,⟨(R u68 Z1853 68),(R Z5665 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4133 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,(R (R Z5063 u86 86) u106 106),Z1137,Z1137⟩,⟨Z2055,Z5958,Z2055,Z2055⟩,Z2946⟩,⟨⟨(R u4 Z339 4),Z4398,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1339,Z5251,Z1339,Z1339⟩,⟨Z2388,(R (R Z6626 u64 64) u128 128),Z2388,Z2388⟩,Z3341⟩,⟨⟨(R u68 Z581 68),Z4624,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5524,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2663 u123 123),(R Z7058 u30 30),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3613⟩,⟨⟨Z879,(R Z4783 u78 78),Z879,Z879⟩,⟨(R u117 Z1900 117),(R Z5713 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2805 u86 86),(R (R Z7511 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4174 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1180,(R Z5111 u86 86),Z1180,Z1180⟩,⟨Z2078,Z6054,Z2078,Z2078⟩,(R u124 Z3092 124)⟩,⟨⟨(R u68 Z377 68),Z4490,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,Z5288,Z1394,Z1394⟩,⟨Z2454,Z6767,Z2454,Z2454⟩,Z3390⟩,⟨⟨(R u79 Z637 79),Z4670,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1735,(R Z5546 u106 106),Z1735,Z1735⟩,⟨(R u124 Z2706 124),(R (R Z7127 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3684⟩,⟨⟨(R u91 Z952 91),(R Z4819 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1946 u46 46),Z5743,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2843 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4233,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1233 u96 96),(R Z5168 u86 86),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2160,(R Z6310 u30 30),Z2160,Z2160⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z430 65),Z4529,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,(R Z5330 u106 106),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6839 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3469⟩,⟨⟨(R u79 Z732 79),Z4708,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1815 u107 107),Z5576,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2736 53),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩,⟨⟨(R u68 Z999 68),(R Z4855 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1972,(R Z5778 u106 106),Z1972,Z1972⟩,⟨Z2892,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),Z2892,Z2892⟩,(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4033 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R Z4888 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2027 u111 111),Z5845,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z302 u15 15),Z4306,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1311 u30 30),Z5207,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2320 u46 46),(R (R Z6492 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4569 u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1594,Z5390,Z1594,Z1594⟩,⟨Z2610,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2610,Z2610⟩,Z3536⟩,⟨⟨(R u79 Z791 79),(R (R Z4767 u78 78) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1860 68),Z5686,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),(R Z7424 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4146 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1153,(R Z5071 u86 86),Z1153,Z1153⟩,⟨Z2061,Z5974,Z2061,Z2061⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z346 4),Z4408,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1372 91),Z5260,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2398 u78 78),(R (R Z6650 u64 64) u128 128),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3355⟩,⟨⟨(R u68 Z589 68),Z4630,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1692 65),Z5530,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,Z7070,Z2672,Z2672⟩,Z3619⟩,⟨⟨(R Z911 u86 86),(R (R Z4789 u78 78) u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1909 117),Z5726,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4186 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1184 32),(R Z5137 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2082,(R (R Z6098 u64 64) u128 128),Z2082,Z2082⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4505,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5294,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2472,Z6781,Z2472,Z2472⟩,Z3415⟩,⟨⟨(R u79 Z641 79),Z4674,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1761,Z5561,Z1761,Z1761⟩,⟨Z2715,(R (R Z7133 u30 30) u46 46),Z2715,Z2715⟩,Z3696⟩,⟨⟨(R u91 Z961 91),(R Z4824 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1950 u46 46),Z5752,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2847 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4250,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1244 57),(R Z5173 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u47 (R u43 Z2194 43) 47),(R (R Z6346 u64 64) u128 128),(R u47 (R u43 Z2194 43) 47),(R u47 (R u43 Z2194 43) 47)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨Z447,Z4536,Z447,Z447⟩,⟨Z1499,Z5352,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6855 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3475⟩,⟨⟨(R u79 Z737 79),Z4718,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u4 Z1822 4),Z5582,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z7295,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3760⟩,⟨⟨(R u68 Z1008 68),(R (R Z4861 u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1976,Z5817,Z1976,Z1976⟩,⟨Z2904,(R (R (R Z7793 u46 46) u64 64) u128 128),Z2904,Z2904⟩,(R Z4004 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25757 ok25757)
