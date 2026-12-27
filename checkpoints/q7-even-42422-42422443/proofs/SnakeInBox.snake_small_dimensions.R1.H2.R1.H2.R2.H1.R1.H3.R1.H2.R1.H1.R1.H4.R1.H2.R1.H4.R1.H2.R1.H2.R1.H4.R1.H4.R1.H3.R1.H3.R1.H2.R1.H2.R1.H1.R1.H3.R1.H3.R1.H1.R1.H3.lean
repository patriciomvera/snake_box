import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37490 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304359002353) (lf 7674674281662374150170) (lf 90117)) (node (lf 8412526040113757855876) (lf 981886979388424197) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228259873) (lf 12483231802) (lf 4228259873) (lf 4228259873)) (node (lf 64328477483045) (lf 1022435874480783408) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1646761) (lf 3326247) (lf 140751984590880) (lf 1646761)) (node (lf 95119232770189) (lf 125353386082390) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 15301640278) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 1022439175700070488) (lf 909421) (lf 909421))) (node (node (lf 12013707411) (lf 3473755) (lf 7674737344151785357360) (lf 12013707411)) (node (lf 12282388627) (lf 131952938975276) (lf 12282388627) (lf 12282388627)) (node (lf 131405532684431) (lf 1022401787203895308) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958095) (lf 936826793187606542) (lf 1958095) (lf 1958095))) (node (node (lf 10403094669) (lf 837764097751072812) (lf 1153040264614051902) (lf 10403094669)) (node (lf 66524279136309) (lf 9371981916323250487348) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 1044959918186889238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549813) (lf 855787293226024980) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1204359) (lf 3211529) (lf 972868784883023904) (lf 1204359)) (node (lf 3288670247) (lf 1035940073541779532) (lf 3288670247) (lf 3288670247)) (node (lf 55530505150531) (lf 9371972912422530613306) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 140752723574840) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 1153022670682914852) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 125352379449351) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8043708269824413548682) (lf 139653278580836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941707) (lf 6493947545257412608012) (lf 1941707) (lf 1941707))) (node (node (lf 12147957909) (lf 3457383) (lf 990895284463304760) (lf 12147957909)) (node (lf 103916265447589) (lf 1144008871808794668) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027448521) (lf 1044959917515800588) (lf 14027448521) (lf 14027448521)) (node (lf 141303419347121) (lf 8117396132835138928654) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10403111055) (lf 1135001673158066220) (lf 1153035867104346182) (lf 10403111055)) (node (lf 101717040857256) (lf 918834387595395126) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810651) (lf 124806381305888) (lf 1810651) (lf 1810651)) (node (lf 16577781943) (lf 140747554947094) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1220741) (lf 3195157) (lf 972878680487821344) (lf 1220741)) (node (lf 12416589993) (lf 1144027564110495822) (lf 12416589993) (lf 12416589993)) (node (lf 56630151028807) (lf 981896877006602316) (lf 56630151028807) (lf 56630151028807)) (node (lf 8781695141208057757862) (lf 124809469460574) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1216014781350232070) (lf 3178821) (lf 1153022670817132582) (lf 1216014781350232070)) (node (lf 1071961176731369638) (lf 6862999537914772619308) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912724033677) (lf 1035953265466703958) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 7010591487311040937996) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797333) (lf 3391859) (lf 8191327247407931654200) (lf 2214797333)) (node (lf 31339772796951) (lf 112162266251316) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698569923) (lf 1022439170734014478) (lf 14698569923) (lf 14698569923)) (node (lf 1007735) (lf 1153035863346249742) (lf 1007735) (lf 1007735))) (node (node (lf 158331889188880) (lf 1035926879402246196) (lf 158331889188880) (lf 158331889188880)) (node (lf 9224227824150619963546) (lf 1144014369366655030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587343) (lf 1022418281489170468) (lf 17114587343) (lf 17114587343)) (node (lf 2056379) (lf 891816090379272214) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335897) (lf 3211553) (lf 140750239547424) (lf 335897)) (node (lf 1400971) (lf 16107217008) (lf 1400971) (lf 1400971)) (node (lf 5973286983) (lf 1035941170838683726) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642313) (lf 1044959921273897028) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731956877) (lf 3244369) (lf 882808892869345328) (lf 9731956877)) (node (lf 16174686353) (lf 102266124582956) (lf 16174686353) (lf 16174686353)) (node (lf 100949364644900102929465414) (lf 1144034160576233562) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 666610812324053006) (lf 1957999) (lf 1957999))) (node (node (lf 1270046982567772170) (lf 3506557) (lf 999907981544636486) (lf 1270046982567772170)) (node (lf 135802102669463) (lf 138550545711156) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1022438071625023508) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 6789140490831622602772) (lf 2023603) (lf 2023603))) (node (node (lf 55528357437477) (lf 981884783385329718) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 8043699252721969889338) (lf 8523341883) (lf 8523341883)) (node (lf 17248755921) (lf 1022425978204897318) (lf 17248755921) (lf 17248755921)) (node (lf 69826438225983) (lf 1153049058022850582) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 548871) (lf 141304291885296) (lf 1153022670011826202) (lf 548871)) (node (lf 88859811120682653817520134) (lf 102262634921989) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926021586976) (lf 1026922976333447226) (lf 175926021586976) (lf 175926021586976)) (node (lf 107598678076771388835266596) (lf 1044959919931719728) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812045835) (lf 3522861) (lf 140752387293216) (lf 1812045835)) (node (lf 130304007577765) (lf 9060679766) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 16912449622) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 1044959922884509788) (lf 892971) (lf 892971))) (node (node (lf 14161207443) (lf 3162463) (lf 7969930285327948841008) (lf 14161207443)) (node (lf 1482805) (lf 1080958476085805100) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 1022413881831981068) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510992464) (lf 1153011674090078222) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14832328845) (lf 11543085063) (lf 8560181070686570725444) (lf 14832328845)) (node (lf 66524279136297) (lf 1144013269855305780) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610245066955) (lf 1022413882771505178) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523817079) (lf 1153030366190682132) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1335435) (lf 3326217) (lf 882802288551657504) (lf 1335435)) (node (lf 3825541157) (lf 1144026464598868044) (lf 3825541157) (lf 3825541157)) (node (lf 11953940559313576148996) (lf 113263388508236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 107764756799556) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797105876965343236) (lf 3473723) (lf 1153025969217847332) (lf 9887797105876965343236)) (node (lf 12819243175) (lf 1144039658604183652) (lf 12819243175) (lf 12819243175)) (node (lf 51132727140421) (lf 139653412798566) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958059) (lf 936825693675978764) (lf 1958059) (lf 1958059))) (node (node (lf 10256777027746147745798) (lf 3359083) (lf 7674701319752812838968) (lf 10256777027746147745798)) (node (lf 134702591025317) (lf 7600878312461798129716) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 124804099473422) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 140750105985038) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14966546575) (lf 819754097288069172) (lf 1153049061244076102) (lf 14966546575)) (node (lf 101716906541208) (lf 9298086854736732602422) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810637) (lf 124807320944672) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164312) (lf 1153012774138593302) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 122887) (lf 3326229) (lf 140749836845088) (lf 122887)) (node (lf 1400875) (lf 14630469637) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 9298185946023162839116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 17181728956) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695887) (lf 3293509) (lf 1153025969352065062) (lf 1695887)) (node (lf 1071961176328683662) (lf 8043591158634331406380) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8707854109071898132676) (lf 1144040757645852758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 140750105968652) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972959257) (lf 3375481) (lf 882809993186279486) (lf 5972959257)) (node (lf 30239992635415) (lf 113261777895476) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 1022399588717477908) (lf 48934106587207) (lf 48934106587207)) (node (lf 811091) (lf 1153049057485979662) (lf 811091) (lf 811091))) (node (node (lf 3422855203) (lf 1144013269854748677) (lf 3422855203) (lf 3422855203)) (node (lf 12685107381) (lf 9298140897932261146678) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 1022424878559035428) (lf 14967070927) (lf 14967070927)) (node (lf 1711436586065756252) (lf 1153025968278323222) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1253511) (lf 3326241) (lf 1044942872669356064) (lf 1253511)) (node (lf 26941055131685) (lf 1089656) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028805) (lf 8855419053356566134862) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205353373736) (lf 1022438074980466758) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14026940557) (lf 3424599) (lf 990895283926433840) (lf 14026940557)) (node (lf 1466419) (lf 9371783753541599313964) (lf 1466419) (lf 1466419)) (node (lf 114912858300615) (lf 9371981942711529554020) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735143) (lf 675618011578810382) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269907) (lf 3408255) (lf 990910677894529112) (lf 1269907)) (node (lf 135802505322663) (lf 1144013269855027252) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900403601495359512) (lf 1022401787874983958) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1859795) (lf 846773496901402644) (lf 1859795) (lf 1859795))) (node (node (lf 88255274378863047984037892) (lf 1080963975053443126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325111) (lf 113262180548666) (lf 12819325111) (lf 12819325111)) (node (lf 140752388292816) (lf 140752723427366) (lf 140752388292816) (lf 140752388292816)) (node (lf 14093884496544365527102) (lf 882790193923620890) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 286739) (lf 3260675) (lf 1153030366593335322) (lf 286739)) (node (lf 127005875314855) (lf 1144016568994218042) (lf 127005875314855) (lf 127005875314855)) (node (lf 97322144410151951708749891) (lf 8412697184591615311930) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 134705812644005) (lf 124807187726392) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2885902347) (lf 3375413) (lf 846773497975144484) (lf 2885902347)) (node (lf 103915460010125) (lf 1035947770123173978) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980291) (lf 131956025983066) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 140754334580840) (lf 909355) (lf 909355))) (node (node (lf 1220629) (lf 3375461) (lf 8191327243009885143088) (lf 1220629)) (node (lf 11363716797751741530132) (lf 9371927868729675431980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 62127843434573) (lf 124807187365900) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363561) (lf 1153012773601722382) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14832607381) (lf 1035922481355735084) (lf 1153035866970128452) (lf 14832607381)) (node (lf 8120639541) (lf 837769592020877366) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029609626) (lf 1022424877887946778) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800679) (lf 828744798566613014) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597603) (lf 3260685) (lf 990888681219162144) (lf 1597603)) (node (lf 7046897705) (lf 113258758062158) (lf 7046897705) (lf 7046897705)) (node (lf 125907840344261) (lf 119860458373196) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 114361826566224) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13758472331) (lf 3350935) (lf 1153049058962374692) (lf 13758472331)) (node (lf 16040583345) (lf 1080990363466727526) (lf 16040583345) (lf 16040583345)) (node (lf 100344827939109294114947140) (lf 16912449656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056363) (lf 6789194529629104635916) (lf 2056363) (lf 2056363))) (node (node (lf 12282175639) (lf 3539307) (lf 1153025970560024632) (lf 12282175639)) (node (lf 6936804533563976614036) (lf 9297978767246163886132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16174948553) (lf 1022418280012775438) (lf 16174948553) (lf 16174948553)) (node (lf 8892402629997261095088) (lf 8191237152325639897102) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966841495) (lf 927840488345157684) (lf 1153043564356943952) (lf 14966841495)) (node (lf 11585104751532957909034) (lf 126456051843126) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909938767) (lf 124808529051680) (lf 52232909938767) (lf 52232909938767)) (node (lf 13872496542763149099064) (lf 846777895082197014) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1171591) (lf 3277079) (lf 122058407919648) (lf 1171591)) (node (lf 3959775267) (lf 15301910628) (lf 3959775267) (lf 3959775267)) (node (lf 927851487757353094) (lf 119860592590926) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129454243881) (lf 1022435875420307518) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288473615) (lf 3227975) (lf 8191291208715307974694) (lf 3288473615)) (node (lf 7583703085) (lf 6863008545114027376684) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 1144052852273938518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 8560172032700990390284) (lf 16175177933) (lf 16175177933))) (node (node (lf 14563877015) (lf 3473785) (lf 990896384243367998) (lf 14563877015)) (node (lf 93696104703966975552176150) (lf 8486430114392524308532) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232775720983) (lf 1022408384810631188) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023669) (lf 792714901499150356) (lf 2023669) (lf 2023669))) (node (node (lf 11476967587) (lf 837769595174993974) (lf 11476967587) (lf 11476967587)) (node (lf 16980091067) (lf 1035927977907241014) (lf 16980091067) (lf 16980091067)) (node (lf 14967087313) (lf 1044959919126413348) (lf 14967087313) (lf 14967087313)) (node (lf 141304224653501) (lf 8560181045397803286550) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1253509) (lf 3195173) (lf 999907975236206624) (lf 1253509)) (node (lf 11068532859376786292772) (lf 16912523388) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13490512069) (lf 8855464089352839921742) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 140752723689542) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1543675923) (lf 3211609) (lf 7674701315354766327856) (lf 1543675923)) (node (lf 3691405347) (lf 9371864818334892130348) (lf 3691405347) (lf 3691405347)) (node (lf 131405666967751) (lf 9372081021903331885156) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114734831) (lf 7969669057857863204878) (lf 17114734831) (lf 17114734831))) (node (node (lf 12550627475) (lf 3539327) (lf 1044956072446328924) (lf 12550627475)) (node (lf 9076653869361651925158) (lf 9371927873127721943092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1022413882503069718) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 7969786154746709934100) (lf 2007157) (lf 2007157))) (node (node (lf 125906229436579) (lf 1144014369970962486) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 8855364999165921312826) (lf 17114325179) (lf 17114325179)) (node (lf 811075) (lf 124807187660848) (lf 811075) (lf 811075)) (node (lf 141304358953151) (lf 7231916395095520575514) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 891802890870751264) (lf 1138821)) (node (lf 15503646887) (lf 13691314252) (lf 15503646887) (lf 15503646887)) (node (lf 13624729795) (lf 9371927876426256826426) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1022435875017654328) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624254603) (lf 3522869) (lf 7010591500505180471332) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1144034161180262490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 126459138850916) (lf 14698537163) (lf 14698537163)) (node (lf 109412288176133264657432618) (lf 6051198665889813790732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1243022086067363844) (lf 3539301) (lf 1153049059767681072) (lf 1243022086067363844)) (node (lf 101716973740197) (lf 1035922480349102124) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716465226540187664) (lf 1022431474018287628) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507191877809) (lf 8191147080333092323342) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120958896783508) (lf 94566926450732) (lf 1153043563551637572) (lf 120958896783508)) (node (lf 94300641405253634983526424) (lf 9371783759039157452854) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725718605901) (lf 1044959918455324698) (lf 68725718605901) (lf 68725718605901)) (node (lf 7986798647) (lf 891795194289324054) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 172037) (lf 3244303) (lf 103366441500704) (lf 172037)) (node (lf 15637749927) (lf 1080977169192976462) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878448541828) (lf 13691191372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 120958896332892) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3522881) (lf 8560081975002093977638) (lf 1171471)) (node (lf 12819161231) (lf 138547525812344) (lf 12819161231) (lf 12819161231)) (node (lf 114912724082829) (lf 1080983764853276758) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 7674638245168773726220) (lf 7584194661) (lf 7584194661))) (node (node (lf 1677910037) (lf 3441009) (lf 1153030368606601272) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 837768492509249588) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 1022425976594284558) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 8191246159524894654478) (lf 974965) (lf 974965))) (node (node (lf 122058542629014) (lf 98965106901044) (lf 1153049062720471132) (lf 122058542629014)) (node (lf 94905178124557991190806554) (lf 139650191573046) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1576329145188302926) (lf 127558583386144) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 1007675) (lf 8191183113528157863958) (lf 1007675) (lf 1007675)))) (node (node (node (lf 139271) (lf 3195163) (lf 936853181466918944) (lf 139271)) (node (lf 12550774955) (lf 15436128358) (lf 12550774955) (lf 12550774955)) (node (lf 1035941177349128326) (lf 13825409102) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227529) (lf 1022431477776384068) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957261) (lf 3457357) (lf 8117396151526836600880) (lf 5435957261)) (node (lf 11879686313) (lf 9297978762848117375020) (lf 11879686313) (lf 11879686313)) (node (lf 44535523106831) (lf 8855473103149164445786) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 1153035863212032012) (lf 15906676909) (lf 15906676909))) (node (node (lf 972878684850667668) (lf 3391869) (lf 990899682778251332) (lf 972878684850667668)) (node (lf 105015777091751) (lf 119858847760436) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 124807187431444) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 936830091722489876) (lf 2007219) (lf 2007219))) (node (node (lf 8338730055520019054755) (lf 12214902838) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980091053) (lf 1144014369366933558) (lf 16980091053) (lf 16980091053)) (node (lf 17248805073) (lf 103365233893414) (lf 17248805073) (lf 17248805073)) (node (lf 9445872513900345000124) (lf 1153035863883120662) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1384593) (lf 3162407) (lf 999913472794427424) (lf 1384593)) (node (lf 97318390292645) (lf 17046741118) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 1135020364117508174) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 1022439175163199568) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3422773267) (lf 3342681) (lf 1153025970023153712) (lf 3422773267)) (node (lf 12148170915) (lf 11543429164) (lf 12148170915) (lf 12148170915)) (node (lf 122609439695047) (lf 16845865059) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911055) (lf 792711602964267022) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698111123) (lf 138547525812229) (lf 1153029269497610302) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 9298185932829023305780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 1022425977131155478) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389566565) (lf 7969822183543728963604) (lf 8389566565) (lf 8389566565))) (node (node (lf 6641602578041397330052) (lf 12482723845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325175) (lf 119859250413626) (lf 17114325175) (lf 17114325175)) (node (lf 1859779) (lf 1130511270421233712) (lf 1859779) (lf 1859779)) (node (lf 9445881521099734106302) (lf 8191147086930162090010) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 155653) (lf 17249067261) (lf 8117396139432208695322) (lf 155653)) (node (lf 1368103) (lf 981886979388424199) (lf 1368103) (lf 1368103)) (node (lf 3825606689) (lf 138550948364346) (lf 3825606689) (lf 3825606689)) (node (lf 57731139018789) (lf 1022438073504071728) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7379454317793767374980) (lf 3375405) (lf 1044956066809085984) (lf 7379454317793767374980)) (node (lf 103915460059277) (lf 126452897726550) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638143177) (lf 15435874390) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 1044959922616074328) (lf 893027) (lf 893027))) (node (node (lf 14161191059) (lf 3490139) (lf 7969885249331675054128) (lf 14161191059)) (node (lf 12550824099) (lf 11543707692) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297862) (lf 124803965255692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 1044913185855111182) (lf 1974385) (lf 1974385))) (node (node (lf 12684845205) (lf 927836090298646572) (lf 1153042463637340222) (lf 12684845205)) (node (lf 3825655849) (lf 1080962874669400116) (lf 3825655849) (lf 3825655849)) (node (lf 104576584816600607743361050) (lf 124804904779802) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443547829) (lf 972880883537870868) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335431) (lf 3227913) (lf 828759092217905184) (lf 1335431)) (node (lf 3825541159) (lf 112159112495180) (lf 3825541159) (lf 3825541159)) (node (lf 55530505183301) (lf 9372026955618059157562) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391796839) (lf 104466221916222) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1155085) (lf 3359035) (lf 855787294299766820) (lf 1155085)) (node (lf 8707709976289488437388) (lf 125353386246244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 131956831289446) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 792710503452639244) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 3260777) (lf 999902483718062136) (lf 810731505810817156)) (node (lf 103916265447573) (lf 9372080991117006307372) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948559) (lf 140752723214348) (lf 16174948559) (lf 16174948559)) (node (lf 132507057660081) (lf 8191183109130111352846) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12819062935) (lf 1144008872278605868) (lf 1153042464174211142) (lf 12819062935)) (node (lf 101717040857240) (lf 113261912113206) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832853197) (lf 124806918242336) (lf 14832853197) (lf 14832853197)) (node (lf 139654554501302) (lf 846767999477399574) (lf 139654554501302) (lf 139654554501302)))) (node (node (node (lf 1351813) (lf 3227925) (lf 990893079265738784) (lf 1351813)) (node (lf 15637815465) (lf 704517) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 8486529206778466173004) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 127555966140515) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187983) (lf 3195205) (lf 855787294433984550) (lf 1187983)) (node (lf 1071953479747289230) (lf 7527082324569524437036) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306155323533) (lf 125352379449430) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 7231952416195958210572) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410069) (lf 3424627) (lf 1153040264211398712) (lf 3825410069)) (node (lf 34638441930791) (lf 8412634130898297126964) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569875) (lf 1044959917650018318) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 1153040261392826382) (lf 974947) (lf 974947))) (node (node (lf 1335331) (lf 1080962875676033076) (lf 1335331) (lf 1335331)) (node (lf 9224218816401005428890) (lf 8412697182392592056374) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827023) (lf 103365099675684) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 972880883672088598) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598057) (lf 3244321) (lf 936856480001851424) (lf 598057)) (node (lf 12550758563) (lf 16107044871) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 1080977167783477326) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 140752723673156) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456911) (lf 3260753) (lf 891816092124102704) (lf 11879456911)) (node (lf 132503030833321) (lf 837764094462738476) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929465358) (lf 9372081016405773746266) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 6789068429939049660430) (lf 7584211047) (lf 7584211047))) (node (node (lf 1270064574753816586) (lf 3539325) (lf 140750777450566) (lf 1270064574753816586)) (node (lf 105015642841239) (lf 139650057355316) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882121) (lf 1022439171136667668) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056419) (lf 7231862348601457147924) (lf 2056419) (lf 2056419))) (node (node (lf 55528894308389) (lf 1026920779524898870) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341879) (lf 8412634134196832010298) (lf 8523341879) (lf 8523341879)) (node (lf 122060556402896) (lf 1022435873809694758) (lf 122060556402896) (lf 122060556402896)) (node (lf 14093884496544902529118) (lf 792718200034033690) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 855787293628678170) (lf 155659)) (node (lf 10847144912192706764806) (lf 102262634921991) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1441185969377509408) (lf 1080966172667199546) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 130307766132933) (lf 140752723509296) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 2885787659) (lf 3211569) (lf 140753058463776) (lf 2885787659)) (node (lf 103915728511117) (lf 138547525812310) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107537483) (lf 17046683734) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 140752723869788) (lf 909411) (lf 909411))) (node (node (lf 12013756563) (lf 3277151) (lf 8191291214212866113584) (lf 12013756563)) (node (lf 31339638464533) (lf 94566053756972) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 1130500272888872972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992432) (lf 6494001589552452780046) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14832607387) (lf 11543830572) (lf 1153030369411907652) (lf 14832607387)) (node (lf 66524279136281) (lf 9372080995515052818484) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245066907) (lf 1022418280818081818) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147495) (lf 8560226080294565445652) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597579) (lf 3178765) (lf 891809487940616224) (lf 1597579)) (node (lf 7046766629) (lf 13825515598) (lf 7046766629) (lf 7046766629)) (node (lf 11953940561512800755716) (lf 927853681478058060) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798918) (lf 124807724630084) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017446539126980612) (lf 3506491) (lf 1153030367264423972) (lf 81000834017446539126980612)) (node (lf 11879637135) (lf 1144039658738401380) (lf 11879637135) (lf 11879637135)) (node (lf 44535388872717) (lf 16107110512) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 1044912086343483404) (lf 1859787) (lf 1859787))) (node (node (lf 84023517546404981246148614) (lf 3391851) (lf 7969849224932702535736) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 100067638165556) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 1022407284896333838) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419117745) (lf 1153025967741452302) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14966841499) (lf 837768495663366196) (lf 1153040265822011472) (lf 14966841499)) (node (lf 1531963) (lf 12214517814) (lf 1531963) (lf 1531963)) (node (lf 2072797) (lf 138001460477984) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466164280) (lf 6789194535126662774806) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 188423) (lf 3162391) (lf 104466221613088) (lf 188423)) (node (lf 3020251171) (lf 14630821978) (lf 3020251171) (lf 3020251171)) (node (lf 98531217821735768226848774) (lf 8855473095452583051340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 17181925564) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187857) (lf 3342661) (lf 8191246172719034187814) (lf 1187857)) (node (lf 1450033) (lf 8855247897879028072492) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 1144046255204073558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 1153025967607234572) (lf 7315497005) (lf 7315497005))) (node (node (lf 5973155865) (lf 3408249) (lf 891817192441036862) (lf 5973155865)) (node (lf 34638307581975) (lf 927840485056823348) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 1022401787740766228) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 675621310113693716) (lf 811059) (lf 811059))) (node (node (lf 3422871587) (lf 1144013270325116980) (lf 3422871587) (lf 3422871587)) (node (lf 139100906021045) (lf 9371927874227233570870) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587355) (lf 1022425978070679588) (lf 17114587355) (lf 17114587355)) (node (lf 1711436586065690716) (lf 7674737329858134196246) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1384583) (lf 3359011) (lf 140750642249760) (lf 1384583)) (node (lf 24741897609229) (lf 983047) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973352521) (lf 981897976518230094) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404901) (lf 1022439174492110918) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14027202705) (lf 3473751) (lf 999902483181191216) (lf 14027202705)) (node (lf 3691421747) (lf 112161729380396) (lf 3691421747) (lf 3691421747)) (node (lf 122609573945547) (lf 9372026978707803340900) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449927759) (lf 6789077437138304417806) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269899) (lf 3441023) (lf 999917877149286488) (lf 1269899)) (node (lf 135802505322647) (lf 8412697181293080428596) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900403601495359512) (lf 124804636344342) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1859763) (lf 7010555462912068419604) (lf 1859763) (lf 1859763))) (node (node (lf 88255274414891845003001860) (lf 1080963975187660854) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325111) (lf 927843783591706682) (lf 12819325111) (lf 12819325111)) (node (lf 140752254075088) (lf 140754334040102) (lf 140752254075088) (lf 140752254075088)) (node (lf 115457101795695841518534718) (lf 936833390257373210) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548883) (lf 3293443) (lf 1153035864151556122) (lf 548883)) (node (lf 12282290339) (lf 927853682484691020) (lf 12282290339) (lf 12282290339)) (node (lf 13356277955) (lf 8855419042361449857082) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1022421581366280248) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9597722763) (lf 3391797) (lf 8560081973902582349860) (lf 9597722763)) (node (lf 130304812884133) (lf 1080983766396960858) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698520779) (lf 14630715482) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 639588115048153100) (lf 811083) (lf 811083))) (node (node (lf 10182836929063844724740) (lf 3391845) (lf 1153040263674527792) (lf 10182836929063844724740)) (node (lf 93091568007182266614972436) (lf 8855464070661142249516) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 62127843418129) (lf 1022421578413490188) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 846773496498749454) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832607373) (lf 1080958476085460997) (lf 8560262135479863541828) (lf 14832607373)) (node (lf 66524279119913) (lf 8043618185729653817398) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224362949183415074970) (lf 1022435873004388378) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800663) (lf 103364159602710) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 999895880608120864) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 981897977524863054) (lf 11342766245) (lf 11342766245)) (node (lf 918844288368394372) (lf 125358016593996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805324288199) (lf 124808529936464) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11611021453) (lf 3375425) (lf 6789194543922755797030) (lf 11611021453)) (node (lf 16040468623) (lf 126452897874022) (lf 16040468623) (lf 16040468623)) (node (lf 100344827939109294114947084) (lf 17046683768) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1663147) (lf 846773496364531724) (lf 1663147) (lf 1663147))) (node (node (lf 12282159251) (lf 3285391) (lf 1153029269094957112) (lf 12282159251)) (node (lf 9002857885867424759972) (lf 9371765743541136310324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948497) (lf 103363623280654) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107209818288) (lf 1153029266276384782) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14966841487) (lf 12080021509) (lf 1153049061915164752) (lf 14966841487)) (node (lf 11585104751532957909018) (lf 131953610063926) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451415) (lf 124809065988128) (lf 69825364451415) (lf 69825364451415)) (node (lf 1024123) (lf 7305739397988488773654) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1237127) (lf 3293463) (lf 127555966140448) (lf 1237127)) (node (lf 3959775243) (lf 15301640199) (lf 3959775243) (lf 3959775243)) (node (lf 8486430125394151096454) (lf 125358150811726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 1044959920871243838) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957263) (lf 3260743) (lf 1153035864956862502) (lf 5435957263)) (node (lf 62125695672337) (lf 100067101294636) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854109071898083468) (lf 8486529214475047567450) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177901) (lf 1153029266142167052) (lf 16175177901) (lf 16175177901))) (node (node (lf 12416393365) (lf 3187075) (lf 999903583498125374) (lf 12416393365)) (node (lf 93696104730989123407757334) (lf 927840487338524724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 1022413882368851988) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 828743699054985236) (lf 2056437) (lf 2056437))) (node (node (lf 12013838499) (lf 837769595309211702) (lf 12013838499) (lf 12013838499)) (node (lf 12685058221) (lf 9298194941127789690934) (lf 12685058221) (lf 12685058221)) (node (lf 17248805085) (lf 140752723410980) (lf 17248805085) (lf 17248805085)) (node (lf 141304224522429) (lf 1153030366324899862) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1384581) (lf 3227941) (lf 1044943972181000224) (lf 1384581)) (node (lf 11068532859376786292748) (lf 16912449543) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027399367) (lf 1026933972792016974) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 140754334302278) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812111379) (lf 3227993) (lf 8117423173124600873008) (lf 1812111379)) (node (lf 3959840803) (lf 113261241024556) (lf 3959840803) (lf 3959840803)) (node (lf 114912858267791) (lf 1135033558257041510) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 1153003977508569102) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550627467) (lf 100064618266629) (lf 140752253845596) (lf 12550627467)) (node (lf 9076653869361651925142) (lf 8486529193584326639668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52233044189267) (lf 103364160151574) (lf 52233044189267) (lf 52233044189267)) (node (lf 8389599349) (lf 1153018271562596372) (lf 8389599349) (lf 8389599349))) (node (node (lf 99517413531813) (lf 918836587491065914) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 927843785873408058) (lf 17114325179) (lf 17114325179)) (node (lf 811043) (lf 138001327194160) (lf 811043) (lf 811043)) (node (lf 141304358887615) (lf 7305703371390492999706) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 936838887815544864) (lf 1204357)) (node (lf 8486322021408760414342) (lf 981896878013235276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161600707) (lf 8855464078357723643962) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 1022438074040942648) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10403045515) (lf 3408183) (lf 7231952429390097743908) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 1035953267547095140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 131956697071716) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 7231790286609372577804) (lf 1958125) (lf 1958125))) (node (node (lf 10268876947) (lf 3359079) (lf 855787295641944120) (lf 10268876947)) (node (lf 101716973740181) (lf 9371981911925203976236) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716465226405969936) (lf 1022435872064864268) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347177) (lf 1153018271159943182) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 120958896783500) (lf 94566053412871) (lf 7969930297422576746566) (lf 120958896783500)) (node (lf 101717107974313) (lf 7600977392753112088630) (lf 101717107974313) (lf 101717107974313)) (node (lf 191323345494092) (lf 140752723329050) (lf 191323345494092) (lf 191323345494092)) (node (lf 7986667575) (lf 936831191234117654) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 303109) (lf 3260687) (lf 855785088431357984) (lf 303109)) (node (lf 11879653541) (lf 1080977169327194190) (lf 11879653541) (lf 11879653541)) (node (lf 1026932878649892996) (lf 138552156323916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805189808295) (lf 124809335242844) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1215980696489771014) (lf 3547567) (lf 1153018272770555942) (lf 1215980696489771014)) (node (lf 16040386703) (lf 139647037456504) (lf 16040386703) (lf 16040386703)) (node (lf 112713566560397) (lf 119854821228630) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533805) (lf 7969786150348663422988) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214797335) (lf 3457393) (lf 8117504242315940200504) (lf 2214797335)) (node (lf 9002857885867424645268) (lf 8043618184630142189620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151123) (lf 1022431474152505358) (lf 5839151123) (lf 5839151123)) (node (lf 958563) (lf 8560181040999756775438) (lf 958563) (lf 958563))) (node (node (lf 122058542629006) (lf 981883683873701940) (lf 122058542629006) (lf 122058542629006)) (node (lf 103916399648939) (lf 1035927976699150390) (lf 103916399648939) (lf 103916399648939)) (node (lf 14967070927) (lf 17181728800) (lf 14967070927) (lf 14967070927)) (node (lf 2072827) (lf 8560117995003019984918) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204817) (lf 3244315) (lf 972881979022753824) (lf 204817)) (node (lf 11611234443) (lf 15435874311) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 138552290541646) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 1022435875822960708) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288604689) (lf 3457359) (lf 8560118009296671146032) (lf 3288604689)) (node (lf 11879686289) (lf 9371765739143089799212) (lf 11879686289) (lf 11879686289)) (node (lf 61029271347279) (lf 1035947769116541018) (lf 61029271347279) (lf 61029271347279)) (node (lf 16980484301) (lf 1153040261258608652) (lf 16980484301) (lf 16980484301))) (node (node (lf 1269787) (lf 3416479) (lf 140750643232836) (lf 1269787)) (node (lf 105015777091735) (lf 125356405981236) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 1022424877485293588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 972858889278324756) (lf 2056439) (lf 2056439))) (node (node (lf 1351717) (lf 12214255623) (lf 1351717) (lf 1351717)) (node (lf 1135011022429913260) (lf 9372080996614564446262) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832836817) (lf 124807187578918) (lf 14832836817) (lf 14832836817)) (node (lf 9445872513899808129212) (lf 8560280124589605617686) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1646737) (lf 3211559) (lf 1044949469739221024) (lf 1646737)) (node (lf 103915728511147) (lf 17046683655) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270277) (lf 1144027563506466894) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 1044959922079203408) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5570256915) (lf 3359067) (lf 7969876242132420296752) (lf 5570256915)) (node (lf 12148170899) (lf 119858310889516) (lf 12148170899) (lf 12148170899)) (node (lf 113813078204559) (lf 1022395190134030348) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958119) (lf 828740400520101902) (lf 1958119) (lf 1958119))) (node (node (lf 12550627467) (lf 810742499986800684) (lf 8191246185913173721150) (lf 12550627467)) (node (lf 1515577) (lf 9371972909123995729972) (lf 1515577) (lf 1515577)) (node (lf 52232909905947) (lf 1022435872735952918) (lf 52232909905947) (lf 52232909905947)) (node (lf 8389566517) (lf 8191183112428646236180) (lf 8389566517) (lf 8389566517))) (node (node (lf 8412490009117514285188) (lf 12483338298) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 2089151) (lf 125356808634426) (lf 2089151) (lf 2089151)) (node (lf 1859747) (lf 1022425978875985968) (lf 1859747) (lf 1859747)) (node (lf 9445881521099733975230) (lf 1153018271965249562) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 548869) (lf 17249067249) (lf 8191183115727181119514) (lf 548869)) (node (lf 10846928731713944436742) (lf 981886982408585274) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 175926021652528) (lf 139650460008506) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076773038304280644) (lf 1022439173015715888) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3440941) (lf 140752253059104) (lf 1138699)) (node (lf 103915728511141) (lf 131950455947350) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 16107044950) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1007725) (lf 140752723837016) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 3539291) (lf 8191246178216592326704) (lf 10403111059)) (node (lf 12550824083) (lf 138550008840236) (lf 12550824083) (lf 12550824083)) (node (lf 8191291231262545068174) (lf 1022407284762116108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856716849) (lf 140747018076174) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14832328853) (lf 11543085061) (lf 7674737355146901635140) (lf 14832328853)) (node (lf 3825655833) (lf 9372026952319524274228) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825607806998102042) (lf 1022407285701640218) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 138554908639412) (lf 140750106034196) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1597575) (lf 3260681) (lf 103365904564256) (lf 1597575)) (node (lf 7046766631) (lf 112158239719431) (lf 7046766631) (lf 7046766631)) (node (lf 11953832472922519257092) (lf 1144016568390189114) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029942616103) (lf 124807321976894) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42334217707533) (lf 3391803) (lf 990895283121127460) (lf 42334217707533)) (node (lf 12819243179) (lf 1135032458745249799) (lf 12819243179) (lf 12819243179)) (node (lf 44535388921925) (lf 15436021862) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958115) (lf 103363488514060) (lf 1958115) (lf 1958115))) (node (node (lf 1237015) (lf 3309929) (lf 1044938479991849016) (lf 1237015)) (node (lf 134702859493557) (lf 6863008549512073887796) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027448465) (lf 1022398488803180558) (lf 14027448465) (lf 14027448465)) (node (lf 141303419314385) (lf 1153022669206519822) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14966546583) (lf 1144008872412823596) (lf 8560289158177139441734) (lf 14966546583)) (node (lf 833265998702641304) (lf 8855364996966898057270) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353243) (lf 12617277472) (lf 16980353243) (lf 16980353243)) (node (lf 66528440295513) (lf 7305658333195195957270) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1613957) (lf 3277077) (lf 999900278654697504) (lf 1613957)) (node (lf 15637881001) (lf 1089622) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 8855464088253328293964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 127558584074344) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171595) (lf 3227973) (lf 990895283255345190) (lf 1171595)) (node (lf 1071961176731369614) (lf 7600869300864496861228) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 121509793800333) (lf 1144039658134208598) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 1153022669072302092) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893717) (lf 3539315) (lf 1153042463234687032) (lf 5972893717)) (node (lf 34638441930775) (lf 8855355988668131672116) (lf 34638441930775) (lf 34638441930775)) (node (lf 119860928987282) (lf 140752723230734) (lf 119860928987282) (lf 119860928987282)) (node (lf 974931) (lf 8560289127390813863950) (lf 974931) (lf 974931))) (node (node (lf 2617548835) (lf 98964972961844) (lf 2617548835) (lf 2617548835)) (node (lf 9224227823600260169882) (lf 8855419040162426601526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2089183) (lf 124807187562532) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 999902481436360726) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 79791760605869320014184452) (lf 3277089) (lf 990899676335603744) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 16107233392) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 113257751429198) (lf 5436416069) (lf 5436416069)) (node (lf 108807456308923179341512744) (lf 1022431477910601798) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026940559) (lf 3342673) (lf 936852088397889584) (lf 14026940559)) (node (lf 132503030833297) (lf 8855274919476792344620) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644900102929432590) (lf 1035953266674679908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523751535) (lf 8559955861018387841038) (lf 8523751535) (lf 8523751535))) (node (node (lf 1270064576834265106) (lf 3359103) (lf 990906279848018000) (lf 1270064576834265106)) (node (lf 100617327796375) (lf 1026919677798563892) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882073) (lf 1044959918052671508) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056403) (lf 8560027921910960783380) (lf 2056403) (lf 2056403))) (node (node (lf 55528894341157) (lf 1026920779659116598) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705591) (lf 8855355991966666555450) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752388325592) (lf 1022438072832983078) (lf 140752388325592) (lf 140752388325592)) (node (lf 14093884496544902529086) (lf 828746997589868570) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286731) (lf 3195139) (lf 140750106083354) (lf 286731)) (node (lf 10847144912192639614982) (lf 102263642062906) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175925618933792) (lf 102262635151418) (lf 175925618933792) (lf 175925618933792)) (node (lf 130307766132901) (lf 140754334122032) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5033271307) (lf 3244337) (lf 1153012775078117412) (lf 5033271307)) (node (lf 130304812916909) (lf 139647037456470) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107553867) (lf 125358956118106) (lf 6107553867) (lf 6107553867)) (node (lf 1007727) (lf 1044959923018727518) (lf 1007727) (lf 1007727))) (node (node (lf 14161240211) (lf 3318163) (lf 8560226095687728234544) (lf 14161240211)) (node (lf 11363446580124630417428) (lf 8855419034664868462636) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8781650092016033906830) (lf 1022418279878557708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510795824) (lf 7674593210272011567118) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12684796045) (lf 94567060389932) (lf 8191291225207982391364) (lf 12684796045)) (node (lf 3825639465) (lf 7600896327959819272246) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675210) (lf 103364428587034) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147479) (lf 1153042460818767892) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335443) (lf 3195149) (lf 936845484885409824) (lf 1335443)) (node (lf 3825606697) (lf 13825064967) (lf 3825606697) (lf 3825606697)) (node (lf 125907571876035) (lf 9371873843126332932172) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 108864268427334) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797121270329483268) (lf 3522875) (lf 1153035864822644772) (lf 9887797121270329483268)) (node (lf 16040468647) (lf 1080990363332509798) (lf 16040468647) (lf 16040468647)) (node (lf 51132727140365) (lf 138554572243056) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859755) (lf 140746883858444) (lf 1859755) (lf 1859755))) (node (node (lf 10256777044238889312262) (lf 3457387) (lf 8117423177522647384120) (lf 10256777044238889312262)) (node (lf 103915996881045) (lf 8043600170231632674868) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948557) (lf 1022408384407977998) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014928) (lf 7305793436785970806798) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12819030159) (lf 918833288956182580) (lf 1153042464845299792) (lf 12819030159)) (node (lf 34638576115739) (lf 119858981978166) (lf 34638576115739) (lf 34638576115739)) (node (lf 16980353229) (lf 124807723647008) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466033208) (lf 846773497035620374) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 319495) (lf 3211543) (lf 118759872987168) (lf 319495)) (node (lf 3959791659) (lf 14630838362) (lf 3959791659) (lf 3959791659)) (node (lf 127007486189767) (lf 1035940072535146572) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 1022424880303865918) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140973581) (lf 3162439) (lf 8560181054193896308774) (lf 1140973581)) (node (lf 3288703017) (lf 810742498980167724) (lf 3288703017) (lf 3288703017)) (node (lf 8707800064226900869260) (lf 138546787582038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 7674728317161321299980) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893333) (lf 3424633) (lf 936853188714823742) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 8043708256622689763380) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721031) (lf 124804502126612) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 6789077440436839301140) (lf 679987) (lf 679987))) (node (node (lf 87650737709102135901454371) (lf 1144013269854748679) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12685107373) (lf 8486529194683838267446) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 1022431475628900388) (lf 17114587343) (lf 17114587343)) (node (lf 14020088513050675347548) (lf 7969885235038023893014) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1646727) (lf 3457315) (lf 936857579513495584) (lf 1646727)) (node (lf 26941055082509) (lf 1106040) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 9298140911126400680014) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 1044959921408114758) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 936845489248256140) (lf 3490135) (lf 1044938479454978096) (lf 936845489248256140)) (node (lf 3959857203) (lf 8043699245025388494892) (lf 3959857203) (lf 3959857203)) (node (lf 114912858300559) (lf 1135032458745413732) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735119) (lf 7305586271203111387150) (lf 8523735119) (lf 8523735119))) (node (node (lf 1532059) (lf 3473791) (lf 140751985410136) (lf 1532059)) (node (lf 135801968320663) (lf 8486484157588052852788) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549304248486395928) (lf 1022407285433204758) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1728691) (lf 7305703368091958116372) (lf 1728691) (lf 1728691))) (node (node (lf 99517413499043) (lf 100064618807350) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866551) (lf 8043708259921224646714) (lf 140200551866551) (lf 140200551866551)) (node (lf 827491) (lf 1022418282294476848) (lf 827491) (lf 827491)) (node (lf 141304358953199) (lf 1044919782924877850) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 548899) (lf 3326211) (lf 1153049058291286042) (lf 548899)) (node (lf 15503515811) (lf 13690830853) (lf 15503515811) (lf 15503515811)) (node (lf 13624713411) (lf 981886981401952314) (lf 13624713411) (lf 13624713411)) (node (lf 134705543946405) (lf 1022424879901212728) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10403029131) (lf 3424565) (lf 1153018272636338212) (lf 10403029131)) (node (lf 130303739076749) (lf 119855828107354) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 138553095848026) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 7674485122781442850828) (lf 811051) (lf 811051))) (node (node (lf 1243006692703223812) (lf 3424613) (lf 1153042462697816112) (lf 1243006692703223812)) (node (lf 11363716796102272647188) (lf 9371972904725949218860) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12396576851988690042896) (lf 1022424876948422668) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303419363537) (lf 7231916388498450808846) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 103364428988556) (lf 1080958476085460999) (lf 8560280149878373056580) (lf 103364428988556)) (node (lf 66524279119897) (lf 837769594302578742) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 1022438072027676698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800631) (lf 855766396733489174) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1089541) (lf 3162383) (lf 1044931877552914464) (lf 1089541)) (node (lf 11879653543) (lf 1026933973798649934) (lf 11879653543) (lf 11879653543)) (node (lf 8412634141899923931268) (lf 126457528238156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 118759873077336) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13758734477) (lf 3408193) (lf 846773498109362214) (lf 13758734477)) (node (lf 11476983951) (lf 1135033558995271782) (lf 11476983951) (lf 11476983951)) (node (lf 100344827939107644646129676) (lf 139654889193596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023323630321834) (lf 7010555458514021908492) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 819738705199775878) (lf 3375473) (lf 7969885253729721565240) (lf 819738705199775878)) (node (lf 9002857885867424759956) (lf 7600896326860307644468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8855378520966094717072) (lf 124807187382286) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464106941382832) (lf 7674737325460087685134) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 104463940632718) (lf 12080685108) (lf 1153042465382170712) (lf 104463940632718)) (node (lf 11585104751532957843482) (lf 12214796342) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451407) (lf 124809334456352) (lf 69825364451407) (lf 69825364451407)) (node (lf 1040507) (lf 7674674279463350894614) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1368199) (lf 3326231) (lf 17181409312) (lf 1368199)) (node (lf 1417387) (lf 15301927012) (lf 1417387) (lf 1417387)) (node (lf 1035937878814244998) (lf 126457662455886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500754985) (lf 140752723623998) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 3293511) (lf 846777896827027504) (lf 2214731789)) (node (lf 7583703057) (lf 8855256905078282829868) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 1026940569861783642) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 1153030365653811212) (lf 16980484325) (lf 16980484325))) (node (node (lf 14563877013) (lf 3219847) (lf 1044939579771912254) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 9371873829932193398836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641470487) (lf 1022418280415428628) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007267) (lf 103364025384980) (lf 2007267) (lf 2007267))) (node (node (lf 11476983971) (lf 918834388467810358) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 9372026953419035902006) (lf 139100905971885) (lf 139100905971885)) (node (lf 14967054545) (lf 1022413883576811558) (lf 14967054545) (lf 14967054545)) (node (lf 9445872513900345131228) (lf 7969930271034297679894) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1646725) (lf 3260709) (lf 140750776483872) (lf 1646725)) (node (lf 11068532857727317475340) (lf 16912539772) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564270279) (lf 9371972923417646891086) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 1022435876628267088) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5570207763) (lf 3277145) (lf 8191210149419573297200) (lf 5570207763)) (node (lf 12282405043) (lf 927836089292013612) (lf 12282405043) (lf 12282405043)) (node (lf 122609573945487) (lf 1144040757646000230) (lf 122609573945487) (lf 122609573945487)) (node (lf 1974511) (lf 6789095451536813932558) (lf 1974511) (lf 1974511))) (node (node (lf 14698373275) (lf 125353386082309) (lf 140752388063326) (lf 14698373275)) (node (lf 9076626847213796245654) (lf 8855464075059188760628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189211) (lf 124807187447830) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121131109) (lf 7010591491709087449108) (lf 8121131109) (lf 8121131109))) (node (node (lf 125905692598437) (lf 918836587625283642) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564855) (lf 9298086856935755857978) (lf 1564855) (lf 1564855)) (node (lf 1876195) (lf 1022421580829409328) (lf 1876195) (lf 1876195)) (node (lf 141304358756543) (lf 7674638252865355120666) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 792724797103849504) (lf 1597573)) (node (lf 1384489) (lf 1026932871938015239) (lf 1384489) (lf 1384489)) (node (lf 14161633475) (lf 1026922977675739194) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 1044959920468590648) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624270987) (lf 3424567) (lf 8117396144929766834212) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1035953267681312868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 15301804132) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 8559964867118130970636) (lf 1941731) (lf 1941731))) (node (node (lf 99516071190675) (lf 3408231) (lf 936852088934760504) (lf 99516071190675)) (node (lf 103915996995749) (lf 9372026947921477763116) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448525) (lf 1022438071088152588) (lf 14027448525) (lf 14027448525)) (node (lf 132507057856721) (lf 846777894545326094) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 990895282450497676) (lf 94567060668460) (lf 8191291226307494019142) (lf 990895282450497676)) (node (lf 101717107974297) (lf 112162400469046) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 124805575901216) (lf 14832853197) (lf 14832853197)) (node (lf 17114783975) (lf 972859988789952534) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 565253) (lf 3293455) (lf 891813885987192864) (lf 565253)) (node (lf 12416524453) (lf 113258758340686) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 139651667968076) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 138003474776156) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9961593089371192508422) (lf 3359043) (lf 846777896155938854) (lf 9961593089371192508422)) (node (lf 16040583311) (lf 1144052852877934716) (lf 16040583311) (lf 16040583311)) (node (lf 121510062301381) (lf 1135026961187029078) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 1153018271025725452) (lf 7584194637) (lf 7584194637))) (node (node (lf 3825410071) (lf 3482023) (lf 8191291218610912624696) (lf 3825410071)) (node (lf 1499191) (lf 8412553066105004310580) (lf 1499191) (lf 1499191)) (node (lf 6107586627) (lf 1022435872199081998) (lf 6107586627) (lf 6107586627)) (node (lf 958547) (lf 1153030365788028942) (lf 958547) (lf 958547))) (node (node (lf 122058542596238) (lf 1026919677798285317) (lf 122058542596238) (lf 122058542596238)) (node (lf 9224227824150620029098) (lf 1080963973643943990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587355) (lf 1022408385884373028) (lf 17114587355) (lf 17114587355)) (node (lf 2089211) (lf 1153022669743390742) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335889) (lf 3277083) (lf 990896377800671264) (lf 335889)) (node (lf 1400995) (lf 15436144742) (lf 1400995) (lf 1400995)) (node (lf 4899528773) (lf 139651802185806) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 1022438074846249028) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 3178833) (lf 1153022671488221232) (lf 5436088337)) (node (lf 16174686381) (lf 7527109346167288709164) (lf 16174686381) (lf 16174686381)) (node (lf 52232238784527) (lf 9372026973210245202010) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484269) (lf 1153042460281896972) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707987) (lf 3441021) (lf 972886383780364358) (lf 50031738707987)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1022425976996937748) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023651) (lf 1044916484389994516) (lf 2023651) (lf 2023651))) (node (node (lf 55528894275619) (lf 12214919222) (lf 55528894275619) (lf 55528894275619)) (node (lf 1564735) (lf 7600977394952135344186) (lf 1564735) (lf 1564735)) (node (lf 17248788697) (lf 1022421580158320678) (lf 17248788697) (lf 17248788697)) (node (lf 9335178535360133824700) (lf 1153042460952985622) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384601) (lf 3227943) (lf 140751447654432) (lf 1384601)) (node (lf 97318390292621) (lf 17046757502) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 9372081009808703979598) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 140752723771472) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10134659219) (lf 3391835) (lf 8191237171017337569328) (lf 10134659219)) (node (lf 12550856883) (lf 125355869110316) (lf 12550856883) (lf 12550856883)) (node (lf 131406606491847) (lf 1022398488668962828) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114718415) (lf 103363622731790) (lf 17114718415) (lf 17114718415))) (node (node (lf 14698111115) (lf 819749699241558060) (lf 1153030369009254462) (lf 14698111115)) (node (lf 3825655861) (lf 8855473082258443518004) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357961290) (lf 1022438071759241238) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7852564533) (lf 8560117993903508357140) (lf 7852564533) (lf 7852564533))) (node (node (lf 8412526037914533249156) (lf 12482723847) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228325425) (lf 126456320278586) (lf 4228325425) (lf 4228325425)) (node (lf 1876069) (lf 1022431476434206768) (lf 1876069) (lf 1876069)) (node (lf 9445881521099197104318) (lf 846777895350632474) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 90119) (lf 17249050865) (lf 8560117997202043240474) (lf 90119)) (node (lf 10847144904496058220550) (lf 1080966174210916410) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 175926021652512) (lf 981886979388653626) (lf 175926021652512) (lf 175926021652512)) (node (lf 107598678076773038304280612) (lf 1130525564072607792) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1006739467) (lf 3457325) (lf 1044957166320730144) (lf 1006739467)) (node (lf 97318390243469) (lf 8053768197) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 983126) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 1022439175968505948) (lf 893003) (lf 893003))) (node (node (lf 12013723795) (lf 3277149) (lf 1153030368069730352) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 139649520484396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781587041621250719886) (lf 1022408384273760268) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129454063665) (lf 8560027918612425900046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684845197) (lf 11543814188) (lf 8191246189211708604484) (lf 12684845197)) (node (lf 8120639543) (lf 1135006070466347060) (lf 8120639543) (lf 8120639543)) (node (lf 122610379350227) (lf 1022408385213284378) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023543) (lf 1153025968144105492) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204363) (lf 3293449) (lf 855780690384781344) (lf 1204363)) (node (lf 3288670245) (lf 1135019265344110668) (lf 3288670245) (lf 3288670245)) (node (lf 97926681079912863791333380) (lf 9372080998813587701818) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427989127239) (lf 138001461510206) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 9887652990688889487364) (lf 3440955) (lf 140750106165284) (lf 9887652990688889487364)) (node (lf 11879669903) (lf 1135032459483644004) (lf 11879669903) (lf 11879669903)) (node (lf 44535388921869) (lf 138553901154406) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958091) (lf 882782497342226444) (lf 1958091) (lf 1958091))) (node (node (lf 10256632912558071889926) (lf 3342697) (lf 140750106329144) (lf 10256632912558071889926)) (node (lf 101716973625493) (lf 7527091336166825705524) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178595473) (lf 1022399588314824718) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314353) (lf 855787292823371790) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12819062927) (lf 819754097153851444) (lf 1153043563685855302) (lf 12819062927)) (node (lf 101717040758936) (lf 927841586850152502) (lf 101717040758936) (lf 101717040758936)) (node (lf 16980353229) (lf 15235252256) (lf 16980353229) (lf 16980353229)) (node (lf 66527500640313) (lf 8191102048734865047574) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1105927) (lf 3293461) (lf 1044936275599491104) (lf 1105927)) (node (lf 8560118009301034123428) (lf 1106006) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217785703672605851654) (lf 1026932873280389196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 17181409379) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 3260741) (lf 140750106181670) (lf 13892706443)) (node (lf 1071961176731336846) (lf 98967589650476) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130305886822541) (lf 1080990361923141718) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 855787292689154060) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825475609) (lf 3252619) (lf 1153043562746331192) (lf 3825475609)) (node (lf 31339772698647) (lf 9371864822732938641460) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721043) (lf 140754333843470) (lf 52232775721043) (lf 52232775721043)) (node (lf 974899) (lf 1153043559927758862) (lf 974899) (lf 974899))) (node (node (lf 2885984291) (lf 1135006071204577332) (lf 2885984291) (lf 2885984291)) (node (lf 103916399665325) (lf 981884782378696758) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612367) (lf 1022421580024102948) (lf 140202699612367) (lf 140202699612367)) (node (lf 1711436586065756268) (lf 140750106050582) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1187975) (lf 3293473) (lf 999906875724562464) (lf 1187975)) (node (lf 1417261) (lf 983045) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 1135020364117229646) (lf 5973286981) (lf 5973286981)) (node (lf 108807751456828358694338600) (lf 1022435875957178438) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456909) (lf 3408215) (lf 972880885416919088) (lf 11879456909)) (node (lf 1080961228892078224) (lf 9297996777246626889772) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100949364644899552838074382) (lf 9298194966416557129828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211023) (lf 1153002877996924942) (lf 7584211023) (lf 7584211023))) (node (node (lf 1270064576834265098) (lf 3383707) (lf 140751448539216) (lf 1270064576834265098)) (node (lf 105015642742935) (lf 1135006070466068532) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549287205854838808) (lf 140752723279892) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2056371) (lf 6789194534027151147028) (lf 2056371) (lf 2056371))) (node (node (lf 88253503491431971867082756) (lf 1035927978913873974) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1432213954964701238) (lf 918836586618650682) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 140752388325584) (lf 1044959919260631078) (lf 140752388325584) (lf 140752388325584)) (node (lf 14093884496544902398014) (lf 103364428038170) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548875) (lf 3227907) (lf 1153025968546758682) (lf 548875)) (node (lf 12282306727) (lf 1135009369739460666) (lf 12282306727) (lf 12282306727)) (node (lf 4765294659) (lf 1144016568389910586) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644037) (lf 103366441852984) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1812062219) (lf 3309873) (lf 6789194542823244169252) (lf 1812062219)) (node (lf 130304007577741) (lf 1026940570868416602) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 126458467762266) (lf 13893214411) (lf 13893214411)) (node (lf 909387) (lf 140753059471464) (lf 909387) (lf 909387))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 1153035865627951152) (lf 7748434236364146507923)) (node (lf 11363716797751741530148) (lf 981879284820557868) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1712209) (lf 103363489062924) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 8191102044336818536462) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832279693) (lf 981879285827190828) (lf 8560226106682844512324) (lf 14832279693)) (node (lf 3825639449) (lf 102266795671606) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 124807187480602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121147447) (lf 792716001010778134) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597587) (lf 3244301) (lf 972874282441244704) (lf 1597587)) (node (lf 7046832169) (lf 13825531982) (lf 7046832169) (lf 7046832169)) (node (lf 125907840311491) (lf 13690912844) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 124807858847814) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11610988683) (lf 3244351) (lf 1153040262869221412) (lf 11610988683)) (node (lf 12819243151) (lf 1080990361923141639) (lf 12819243151) (lf 12819243151)) (node (lf 51132458639373) (lf 139654083887216) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056395) (lf 6789140486433576091660) (lf 2056395) (lf 2056395))) (node (node (lf 10268893331) (lf 3506539) (lf 8560145035292481929272) (lf 10268893331)) (node (lf 134702322458773) (lf 8855256909476329340980) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432081) (lf 1022413881966198798) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014896) (lf 7674728318260832927758) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14966513807) (lf 927840484519739397) (lf 8560289163674697580624) (lf 14966513807)) (node (lf 32439015923739) (lf 125356540198966) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 124807857881120) (lf 1826911) (lf 1826911)) (node (lf 13872496543862660726840) (lf 1153018271696814102) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 581639) (lf 3227927) (lf 120958896275488) (lf 581639)) (node (lf 3020251147) (lf 15301640197) (lf 3020251147) (lf 3020251147)) (node (lf 127007486173379) (lf 13825130574) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243913) (lf 1022425979815510078) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731791) (lf 3211591) (lf 1153030367398641702) (lf 2214731791)) (node (lf 3288702993) (lf 9371756731943835041836) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 139646433427542) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980517101) (lf 7969876222341210996748) (lf 16980517101) (lf 16980517101))) (node (node (lf 12416393367) (lf 3449251) (lf 972881985733853246) (lf 12416393367)) (node (lf 93696104730989123407855638) (lf 8412643138097551884340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317923927) (lf 1022407285298987028) (lf 65427317923927) (lf 65427317923927)) (node (lf 111830139851395718072385586) (lf 6789095454835348815892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11208532131) (lf 1144013270459334708) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 9371972910223507357750) (lf 139100906021037) (lf 139100906021037)) (node (lf 14967087321) (lf 1022438072698765348) (lf 14967087321) (lf 14967087321)) (node (lf 141304224719037) (lf 8191246163922941165590) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1187973) (lf 3178789) (lf 972886377069330464) (lf 1187973)) (node (lf 11068262641749675245580) (lf 16912449541) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7047159881) (lf 8486529207877977800782) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 140750776721478) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1204243) (lf 3178841) (lf 140750106263600) (lf 1204243)) (node (lf 3959873587) (lf 918828890037256236) (lf 3959873587) (lf 3959873587)) (node (lf 122609573945543) (lf 1144039658134372452) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175194343) (lf 7674521152677973508110) (lf 16175194343) (lf 16175194343))) (node (node (lf 1794203) (lf 3506559) (lf 999920076172542044) (lf 1794203)) (node (lf 7010591510958326464662) (lf 981883682867068980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564262040) (lf 1022408384944848918) (lf 14564262040) (lf 14564262040)) (node (lf 9224480056518695862450) (lf 7674638249566820237332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 125905692565667) (lf 1135007170716205110) (lf 125905692565667) (lf 125905692565667)) (node (lf 1564859) (lf 8412643141396086767674) (lf 1564859) (lf 1564859)) (node (lf 843875) (lf 103365904982064) (lf 843875) (lf 843875)) (node (lf 141304358953183) (lf 846773497304055834) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 103365099159584) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 13690830855) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161584323) (lf 9298140900131284402234) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 1022431476971077688) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476770955) (lf 3473717) (lf 846777896021721124) (lf 11476770955)) (node (lf 130304812884109) (lf 1135026961925505114) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893198019) (lf 139652607492186) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 1152999579327774732) (lf 614443) (lf 614443))) (node (node (lf 10182836929063844724740) (lf 3457381) (lf 1153043562209460272) (lf 10182836929063844724740)) (node (lf 11363716797751741415444) (lf 8855473077860397006892) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 101553901283135817486237712) (lf 1022425976460066828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363505) (lf 7674638246268285353998) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 120956615032972) (lf 94566053412869) (lf 1153042464039993412) (lf 120956615032972)) (node (lf 8120639529) (lf 9297996782744185028662) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 1022439171539320858) (lf 1810525) (lf 1810525)) (node (lf 7986798679) (lf 882787994900365334) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 106501) (lf 3211535) (lf 140749299908640) (lf 106501)) (node (lf 12416524455) (lf 1035941173053407310) (lf 12416524455) (lf 12416524455)) (node (lf 1026930679425286276) (lf 131955086458956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 124809066807384) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3473729) (lf 7231916401692590342182) (lf 7527046280383705464964)) (node (lf 12819193999) (lf 1144040758250029158) (lf 12819193999) (lf 12819193999)) (node (lf 114912724082885) (lf 1035947767908483158) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 7231916387398939181068) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 3408241) (lf 8191246182614638837816) (lf 1253401)) (node (lf 9002839869819446395028) (lf 102266661453876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 1022424877082640398) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 7969885230639977381902) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 122056126677134) (lf 12080021511) (lf 1153043565162250332) (lf 122056126677134)) (node (lf 11585104749883086422042) (lf 138550679928886) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364418639) (lf 124809468690464) (lf 69825364418639) (lf 69825364418639)) (node (lf 1007707) (lf 7969822184643240591382) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1630343) (lf 3162395) (lf 891817184522125344) (lf 1630343)) (node (lf 11611234467) (lf 15435874309) (lf 11611234467) (lf 11611234467)) (node (lf 1035941177416278150) (lf 131955220676686) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66528037642341) (lf 1022425980218163268) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 3342663) (lf 7674674293757002055728) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 819749698234925100) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232238784583) (lf 9371972930014716657754) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676941) (lf 8560226075896518934540) (lf 15906676941) (lf 15906676941))) (node (node (lf 14564139161) (lf 3375485) (lf 140750240579646) (lf 14564139161)) (node (lf 101717107957911) (lf 12080300084) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 103364025933844) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007251) (lf 891794094777696276) (lf 2007251) (lf 2007251))) (node (node (lf 12013854883) (lf 927841587856785462) (lf 12013854883) (lf 12013854883)) (node (lf 16980091061) (lf 1135007169977974838) (lf 16980091061) (lf 16980091061)) (node (lf 17248805081) (lf 1022418281623388198) (lf 17248805081) (lf 17248805081)) (node (lf 9445872513900345131196) (lf 8560226081394077073430) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1253521) (lf 3309861) (lf 990906273405468704) (lf 1253521)) (node (lf 11068532859376786243596) (lf 17046683653) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15638012103) (lf 8855473096552094679118) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461608) (lf 1022438075651555408) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1812127763) (lf 3293529) (lf 8560145030894435418160) (lf 1812127763)) (node (lf 12550840499) (lf 9298086849239174463532) (lf 12550840499) (lf 12550840499)) (node (lf 131405666967695) (lf 9372081023002843512934) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 1153006176531857422) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627475) (lf 131950455947269) (lf 140753059151976) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 1026919679140855860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278171) (lf 1022424877619511318) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121131061) (lf 7674674278363839266836) (lf 8121131061) (lf 8121131061))) (node (node (lf 125906229502117) (lf 927843786880041018) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 12482953274) (lf 17114325175) (lf 17114325175)) (node (lf 1892579) (lf 1022424879364341808) (lf 1892579) (lf 1892579)) (node (lf 9445881521099734106334) (lf 7969786158045244817434) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 103365233393696) (lf 1138823)) (node (lf 2751782949) (lf 1035940073407561804) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 9298185936127558189114) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 140749837197368) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624369291) (lf 3178809) (lf 8560118002699601379364) (lf 13624369291)) (node (lf 8707709976289488486540) (lf 1080989263955099748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504331) (lf 138553766936676) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 1153003977374351372) (lf 2056429) (lf 2056429))) (node (node (lf 12147925139) (lf 3424615) (lf 972880885953790008) (lf 12147925139)) (node (lf 99517816152213) (lf 1135001672419835948) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595533) (lf 1022439170599796748) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347153) (lf 7674674275065304383502) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 120958896734348) (lf 1135001672419213319) (lf 8560226107782356140102) (lf 120958896734348)) (node (lf 833265998702641304) (lf 8855355989767643299894) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353243) (lf 124805710135328) (lf 16980353243) (lf 16980353243)) (node (lf 17114783927) (lf 1044917583901622294) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1155205) (lf 3178773) (lf 936849882931986464) (lf 1155205)) (node (lf 15637749925) (lf 1135020364855738446) (lf 15637749925) (lf 15637749925)) (node (lf 47834058006599) (lf 1035940071327055948) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394278) (lf 122058407960670) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1216014781417381894) (lf 3457347) (lf 8560118003799113007142) (lf 1216014781417381894)) (node (lf 855780697633505422) (lf 6715425585324827770924) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130306155323589) (lf 1144034160575987798) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 846777894411108364) (lf 7584194605) (lf 7584194605))) (node (node (lf 5972893719) (lf 3359091) (lf 1153035866164822072) (lf 5972893719)) (node (lf 31339772796967) (lf 9371783757939645825076) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107586579) (lf 1022438071222370318) (lf 6107586579) (lf 6107586579)) (node (lf 958515) (lf 8560226076996030562318) (lf 958515) (lf 958515))) (node (node (lf 999903581216882830) (lf 1026919677798285319) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 9224227824150620029082) (lf 1135007169977696310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 1022413883442593828) (lf 1827035) (lf 1827035)) (node (lf 2056411) (lf 855787293360242710) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598033) (lf 3178785) (lf 999903577189629984) (lf 598033)) (node (lf 1532075) (lf 16107044869) (lf 1532075) (lf 1532075)) (node (lf 5436416071) (lf 1026933971449725006) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738601) (lf 1022439174357893188) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219409) (lf 3211601) (lf 855787295105073200) (lf 5436219409)) (node (lf 16174686377) (lf 7600896322462261133356) (lf 16174686377) (lf 16174686377)) (node (lf 52232104501263) (lf 1135026961187274842) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906480301) (lf 1153043559793541132) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738707979) (lf 3473789) (lf 990900782289879110) (lf 50031738707979)) (node (lf 135802102669479) (lf 12080578612) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 1022435872601735188) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023635) (lf 140747420729364) (lf 2023635) (lf 2023635))) (node (node (lf 29140078370853) (lf 100064618528822) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341815) (lf 112162668904506) (lf 4228341815) (lf 4228341815)) (node (lf 17248788689) (lf 1022424878693253158) (lf 17248788689) (lf 17248788689)) (node (lf 2089087) (lf 8560289131788860375062) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646745) (lf 3309863) (lf 1044953867785797664) (lf 1646745)) (node (lf 103915460059301) (lf 119855827861590) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564335817) (lf 14630469718) (lf 14564335817) (lf 14564335817)) (node (lf 1080992018976014504) (lf 1022438076188426328) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10403094675) (lf 3440987) (lf 1153029268558086192) (lf 10403094675)) (node (lf 12282388643) (lf 126455380754476) (lf 12282388643) (lf 12282388643)) (node (lf 122609439662223) (lf 1022399588180606988) (lf 122609439662223) (lf 122609439662223)) (node (lf 2089199) (lf 855761998686978062) (lf 2089199) (lf 2089199))) (node (node (lf 14698373275) (lf 837764097616855084) (lf 1153035866567475262) (lf 14698373275)) (node (lf 31339772813353) (lf 1035926878395613236) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961242) (lf 1022439171270885398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549861) (lf 1153022669609173012) (lf 16980549861) (lf 16980549861))) (node (node (lf 8412526040113556504708) (lf 102263641784378) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228325409) (lf 131953878499386) (lf 4228325409) (lf 4228325409)) (node (lf 59930430971941) (lf 1130517867491098672) (lf 59930430971941) (lf 59930430971941)) (node (lf 9408965512754617893054) (lf 7010591495007622332442) (lf 9408965512754617893054) (lf 9408965512754617893054)))))))
set_option maxRecDepth 524288 in
private def p37490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7044588868a5d314649748064a5d7019497581e6a61b1de436085ed066e076c30387c7261724544a7895ca613053c04148ef91de212e4a9884a86930d244a0c95b12821d3a412c82500c94c1e0e08cbd997a213a982d301022a4c0e478884192aa2102980c4670ad94bfe03280a725fb39cc410482d81e204a20b3c16710594bee2998082a5f3014402a82c2a5ef0d3c4b592f5929e2272979c77d25e3253c4a1c9430e9d224e4ad889291e7251c47952ef90be20d64a98834a5bf23cc65ec94710c531b663692df197931b62d985b718d92e5e1f083e3172d23ae3cb855b11d618aa748c8df1ce725544164deb9d2237ac3148e72a5db02cc14f4c5f8b6616d462f52eb90e22082412c825022a24cc422522f80ca48bc47a52e99046251c47052e785ca020a972c051059121ce4a38872a5c7039404151cba3961012970c15701054b7e2da8c66a5bb09341da52db85ba4b6637a82c4a5af106c22852d5844e079a962c7bf0b22163c35392c4a5a705b48e9c3cd23a54b46182830324cd4b3e3dc83e5250923a64a788e8a59b03ac04152cb917622b2490c93d124148f63dc83e5247925964b288a30fcb1ed43f2874707614b268fa8956a58f1c2c16582c0a58b1d7c3ff52c38d3e1a6c1fc91baa5831ee41ef923ca48717bc92152bf8f221ba43f152bd8d561da42c95261888618aa3e2c7c524c14aee1e892b982da097c3e083ef07814ade33b92b584820ea2959c51f0a0d4ac624784c8a55f11f404151c58f82470c1e191c506060c1493552ad83820584955c85f10af254c42b52a9a45e01928e1c7c10d66098c13291c2a54f18dc33d52a58262020a951c6e50fc524b64968698a5431bc43fb529f8dea0b0294ec59f0fb21d5c2c6529b8f661e4c3f352698f821db4181830524d216524acc7c112b2163a94cc7c10b4205d42c8858f0d6625663b683c4902f205c4ac52978a221c3294ac52d099d49563db848b0d8e495240ec81d12ae1f1a949c25f0d694a0e3e0825f25054a460648508a51f1f0c40443bf82da0efa946c7c104be0fc437f83bd0ec21ffa945c6df016a0a7a47dc96711f549863db85810afe1a3c93047e98f6a1fa2944c6ed0fd14a1e4ac895b11694a163ca87e68f8b1ecc4b28969103a205c4ab88fd0b0215fc343873d0f894a0e1f983c50ec249f21dfc7c105fa0fac1df52818f820fcc3ff527f8f820fbc1e2527d8f820fcc37f87fe892f126c24b8032a4f7491493cc7b50f221ba43f2462f8bde18ba93bc3f70ff149d611c82330c3124a640e89290d31240e34c895712ce24a240cc819120549ce363859924e316d43da926f0f8a255c40e88fb12ca479a937c5b5091a1bb43da87390e7a1f8c8f8857ca4db256c47e526b893e49a624e8032a4cf12542488032a3e347c447e526585a21c2a931c91f12d549863a287e2a4bf17e42fd8032a4bb1e4c2db87e291b324f446c525b8b4e1b6c3ed525992b2256c49b5257a39224d292ac969102e23f44b2881d12ae16643e2873d0af9494e37292518f6a1f92927c2d10e1949362fa877f0daa186291bc7c1246d492e064825f07de0b12924c25f0589491e2fa86d9242949169198964923f253c48f43a387461a62921c4430c5d23ae490893d11d5490634c8901127a24b291fc0b5054148f617783b08fc71ed43f1523b8a1e1c2291cc157075148de0b683c4a46b23ec919c96712ad48c607e812291430194450922f92662092916c41308a50cee0218233039e07f2198c3310eb20cea915c84102cf2554430416582ce002c0b25229820604043b7522785ee0ef28dfc7a1237d48969129023046240d2912c22d045e411a911c04102a6020a906c63708ee483231cc5f70c721ad2910c1cf03f5487e19a83310f0608fc33d521d80ae10642478450a43708d4119829aa4334864834846520f513e627c841908a14866236846920c5485e2388473099148563e082590d69484e0ab84832421482e12a920a852b00fc14a84c3016d483602a920ca423015411b8082a41f095436f84930d69483610d803108a9482e37d82c2a413015c23b8082a117422c903c70720f9481614582e6a4071204392867c90e325544385201846601540e7821a919b254c46651ff8a52020a8fec7bb0daa1dfc3eb51fb8902020a8fcc6830f9a47de4ab881d114624fc1d886950e9d1a0e34186890e9e0ec44a1894f114d47863df85bb23c105f6380850c82f305e40be8032a3eb259c45151f38f6a0bbc3ca83b923ba1f928f8c81712d147068e08594a3df452476384ab229947b60dc82af036d185e2fa8616a3d70b2c13951e98f7e124c2c951e78f6a1bb424687e30e8a15f245cc9710812206e40d88b8a3cb1f2c34483b0a3c710bc01951e1893216328efc77b0d921f1a8ecc7b523bd22963da91d9103a255c8eb88a5102e25a48efc7e70fd21ce434087c6a3af0ecc39f91d6a3bb25a48edc95b114947663da88a312ca0ecc3a387e6a3af0ed434487c6a3ab1ed447d88fd103a205c4ab89690f8a1a043f151d384b20f028e8c83512a62372495c69912d20e8e4ad892a87430e8c03e83a0a39f1dcc36387c6a39b1ddc1c887aca39722cc8e4c96712c9471e36487caa38b164c3b683c2a387164c8e0c5410a8600ca8dfc5f70df6086432251bd883211628ddc79f0ffd19de03b807d05cd19d633a80810ced) (ReplayFast.packedGroup 6 0x4dc640b894aa6df091433c536d8eea192c3d5536b84b20f0a9b4c3c907850e7e120839ea6cf20849b2c87f04094d8e12f83bca0ff49842c05021a04218a483f449b8936445a9b0c1f7066546067e4855323014d362d485eaa64708c4111893ea627203441b530d8256212c40a52fd8db61f5296ec6a10fa94b5628e848f0a051ff637f87fca53b1b1c3e652858ee649de3638599240a498691a87cca47f236c48052058a7216648fcc48b0af947ce1218678a3cf12342be45058d4e14128f2c41308a9475e32587a8a38f013c9b051c1806e4bf24b3c7b32619256e3d991f892ab1ecc8f248eb8bde23aa342c7bf23811a0e342868292a71ecc8eb494f8f2e49824a6c7bf2539251e2da91e6928b0f948f9493f8bde4d3249ec7bd24ed24ee3e09322905b012c41649338bde4c4a2bfc7b50afd24c63dc92dc925f00ec96a492d8f66471a493c6df247d248e3da92849237039c90243b58f720ed2302c5ed0c0918ae2f7862a83d300ec0f441eb807607aa0f3c03b03cd109e01e8426884b00f42124429807a10a2055c0370155029e01b80a6815300dc05440ad806e02b2095c04b025504a60258128825b012c09641278096049a08bc039022d02ee02480ba817b012405e40c180920302103c04d040d08260268208840b0134102420d809a083208cc039023110ae01e842a84170134105411580720452223c04f088d11260278448888b013c222444b809e112a3f3c7b50fcd18b62f7862c9227256c489486d92ce21b2414c9671051209e4b38826921f259c48d481192662042463c933118d21d64998874906324cc41848e39266248a41dc9331075234e49988e291a324cc469480f928e203a462c947118921f64a3887c909f251c4274843928e210a45dc94711a1226645d8898911322ec44448ed921e23b2492c93d1259104649e8410839b24f40e64915927a24ea486c94f129922564a788949197253c48a48b19162232a484c8b1124d23e645888f891cb22c447248d79162235a461c90d1249223e486888e90ff243443f4877921a21da406c955101922fe4aa88c290b3255442c480b92a6202a45ec953121121e64a988788e9f25143a7486d927e1d3a34cc9310d3121ae4978698882322fc2084829917a10420e6c86d0399209e43581cc80cb20a40324821904e019240fc82100c9205640f8064802f205400b48119022005a409c813002d203e4078016901b203400b48fd92d2256c47e8584a5131ed494443b18f720ec21dcc7b907710ece3dc83b2876f1ee41db47cd8f661f323e5c7b30f95473e3d991ce8fd71ed43f545818f6e16022c2c7b70b0915f63db857c8b071edc2c146078bda181a304c5ed0c114d2e02b934aa63f1ef498f531d8bee4c7296bc05725ad474e3e091d2a5a71f0496952db84aa4b6a950c7bd254149d62fa9274a4630104918522d80ae48b2925c7012495496e3dd925aa4bb1bb492e52278f82489a27cc05709f148861199220a41b08e4906429581d20a52901c2452405086e02a821a88ab015c22a445980ae1162229c05708a5114602b845088af015c22b51bd80ae46f23fdc7bd0ff51fe63de87f88ffb1ef43fe47f78f7a1fda3ffc7bd0ffd46ee3de91ba83f7010c0fd45918f7e16422c7c7bf0b1d0f163e083c48b2b1efc2ca458d8f7e16322c9c7bf0b251f663dd87d883b317ec0ec46458bee191209ac053026902de01f80b68247010409146198bea186230ec5f50c39190e2fb86428c8317dc320463f8bee18fa31ec5f70c7907e602181f88403010c10041fd808607f20ffc04303fd10d60228434886701142194439808a10e221bc045086d10ee022843a877b1f041de43c18f820f021e1c7c10785477e3d991de8c3717d430d461f8bea187a3eec7bb0fb91f6e3dd87da8faf1eec3eb47d58f761f5260bc7b3182d4d163d99344a687010c9a1532b8da64caa95ec7bf2579202e4058016a6c3037c22f92e882270194089884110414d7e22a85f908361dba9aec76f021e4d6e356935aa60b051401e9304a6b71aac050925ea6b30dc40d88374a6af42d486a83471f594d5682a9127080643ba9a9c02f004e12829a8c0270a894d3e0cf8199012a02da9a6c6e90c594d2e274841908a54d268488401202d305e3db87b9182d4d1e36281e504e14d163db87b519c5339e2f685ef19cd126e8a384032111031e24d80c701413d5e0ab839e9dc33d6477084d91ead4d0e035802303f93bfe82b8eff09b2416248bc05300aa0de2456c8ad1176245a40ec7b3103925963d98964a6831de436087c78f661f1a44ec94f113a0d3a99fc64705961cba443c93d110d4cf68538f850616449a99dc04100864ce66ac8dc50616384299bc6f30a46142a99ac85702c11f263d987c8a6671bcc2918732a4671bbc397457f8a7216cc2bf49658f8e48cc4b248db927a236a451c5b30fc5207640e88a2a663258c40d8404a4f71ecc93d87c6a65f0bb4187491792e249e244bc30f122e24f444b532d849a4b02995c03f00860b74994c2550539221648a894f1109250e4a7853712854c9e1578e52a64b087c6f35323854e0abc1e252fd80ca4bf405653218de6148c396531f8de21fe298ec6ef0c7d4c6e8fa88b2a6330f341505317927a245a98ac5c30bd102fe02480bea6271ba4315531191c624cc4324823928e208c032530f91ca)) (q (ReplayFast.packedGroup 6 0xf8c92855538c921b8c9325551814e0b5c739888aaa9f0bec9148338aa9b4944aa5c691076155263d59547921a24e2aa2c2d104e1550e1c8932ea4cb1afc93255418cd61bbc396553f87220bb44a0894b0f554eeea3182eb277554f623e843aaa770bac4365539900e4bf2a9bc6e507c251c2a9ac3e1049a51b2a99c44324ba16dc4b688db09c154c61c383df265a4c6e98d8404aa5f1ef43cf952d85ea1dbaa95c2d1080954a612683b0aa4f191c165870aaa4b09141d3550b8dca1e2432b950b24a14ac628e92b0a6e725b44b59317121a181c3d581db26e55436165950caa471d841995513aa2625b2a90c1f70db20a6a489c913126d547ea2b896aaa3b195ca8dc6072a2e1eaaa8cc6570c09545e489894aa71b4e344a853f5a62e4fd2a8ac6472a2724543855511a3921f8aa87d2570fc554360ed829aa78f1b649e3550ba4ae1c22a84c3f90269541e18581e6aa0b04d4a81c109020e1dbaa63c48f0e02531aa80c6fb058153fe305881489a703c408b44cb89a61a84265530f81ba4c3c28a54fd8606098c1e154fb88ba103c08a94c3084953e63148206a9ef1b6430c54f581ba53ce43181c0a9e3053c11b835d0749182e4258126897f182c25f8434a9df18c42808452a9db18cc22a54eb81aa00dc02580f1104953a635186b3099d539e1938122a9cb078c21454e38d9a19eaa70c5dd0bb61ccaa6fc7830c3d537646b8854a9b7103c212450b82220c2c19b8b5a8a0b141428554d98dee1ffa447c821111e0b5aa57d4af10dd535e21288b1106553560409428a9a7049ca68c0110409533ea618114a99b20bc05454cb88ee115aa64c69b0d4e133aa63c6df27c520ae2ba882aa98b04f48e054c3916221223fec3fb0ff953064598406a97f118c41154bd8d7652ee3bd87c6a9731e8437d82190c7d52de36e94b58f021f72a59c4b909861ad21bbc4c30da614d21b7c3770ec20dbaa58c14501e2154c09554af90f2081aa2ec0e128b9523ea478432a95b042c3b754ab81e20452a54c1d303f90cbe11f802d24520cbca53c61103f95296309867ea94713cc22b54a1822e002c053549f86c20d5c3b7549d8c2610daa4dc4f308a112f625e8432a93303cc08a490b9076242aa4bc84d292b210408a54938aea216aa48c4530cd614d2a47c51d08a1523600580a8a91703c4a44c115107e212c416548783d65216104948390f221baa40c877108d51fe1a381c5041151de0439476a8fb39cc41b547b8db21ad41408618a837045ca0d8128a8ef02f4a3b883690b703dc0b18129109e216aa3cc60f086d51de73980a890570224053816310ae20aa3f2d1c923ea1f92a3ac8b51166476c8e487e4a8e71dac3ae8374a8e31ee4a378925115225b43f2546f8e861d2ca36d25128d747741d85469893217242ca5467847607f2a0cc4972831519611e81faa8c70bac1be830ea8c307140f582090bfa188433d52af808a4aba974c46b01ba4ba2a2fc6130875517604980b6a8b7123ca2cc5a9272d515e48687aaa74316cc9d054558efa1dd45af54538a723252a28c68124a1513e3c7878d177d51364368948a8970bbc4ad5449a6161812a23c7470761511607b8126a8870344067902ca883054c19183a8a87f023c05e543d81ba034c77c543b88d6119487d4f63807200f401d8f62a87311ac73d543782a60ce2334c821118619a2a1ac539192d50ce1ad814f074d50c6659877716c550be3c8927924c624caa16c10f006550ae2d484c8a85301fc1d351e588e24792a13c90d12d550960e281e6a8470a1c0fd54218bf21152a0fc43d0abd502e17e940aa83b045ca0dc8411099506637c86b4a82f2254188541584be4f62a09c22b255150463b987c8a81f20c4422540d85da0ecaa05c3e92813097c1e2540788361512a02c7890fcd500e17e83e92795500610c8378a7ff1b1c3e553fd86fa0bac1a753cb84be4f2a9fdc259079a0ef29fcc1db062d4fde17e876ea7eb076c30353f3890619fa9f8c1e50efa181a9f7c2eb25e14fb634b83b8a7d71e043eb493d8f3e1bfc49e53e98f164bc29f3c255053d4f9612a82c4a7c7095435a53e181aa02b29efc1e5061d4f760fb8338a7b70f2417b93a4a7b30f2491353d78bfa109a9eac3870f594f4e24b86b4a6c31e0c9b053d18f9a49143f353cf8f06185a349c6930af94f363bd86c90f994f2e1e2818b07794f260498032a4c31b1c93053c783ee18623ccc5ef0f324bc29e2c90d0f594f0e4368956a783208c41c53bf8d660a7a9dec2ef07654eee44c874ea773191c30c53b7a46a16029dac2f706694dae1e6936a85270a4c35a53b383ee1b6430f53b187961f728e2c17523894ebe12682ed076d4eb636e83d90fb94eae48688a6a753124c2d18592a74f0bdc3b753a584be0f0a9d1c81912de1f9a9d0c7890ee647529cfc6c10ef21f329cec1ed05354e6e20b8432a7331e7437b87f6a72f1b7c05a84cea72b1b243e351d5a3aa15f4343868f0f9a49143f15393917623829c8c6810fc54e3e8e4857d0d1e1f8a9c6d3170c094e2e323843d0c794e2689c85531f794e1e92287c6a70b1bec31e538383a607e29c0c41308a14dfe3e392c907654bf62d392fca6fb1bdc3ce8475090618f29bdd07d20ea13647825379a4da15f29bbc425116201929bac6d50efe1f52840c90f12913e8684090750aa63e829b9c37b0665) (q (ReplayFast.packedGroup 6 0x1ad2153c2a705661ad2b2ec0f329f5596e41f8114acb3154c094565781d212e404c80b684ef03cc1858116815709b4055426f84de1a2413b54a588fa529296fc1c125be159a308c6110675504e01d813f009611bca095655827603dc9838126aca70514b28c11526074c0c2b3564f89fe1142b26c21f038a07aab25c245047a1862b24c8d12552001422256478da21342b22c1c124560452b21c47109fe4e028fdc0eb23f54f5e24085350cf2128c9eb5641807a119c954563f88f212f2b1ec08f017558ee75f83ff1d8d58e61ff8e24ac6f154c6c05635880237c2b19cdf108063842b18c09b24bd0a8635682a0ac5f014c02a9472ac5b033c69d42a185422e0c14f562b8e0e36c2b14cd4d028a36cab13c2af26b55826b0483d91b4d58963268c98ac4712ac06c80acac4317d42fb8a6d14aa192c52e561f8272584e0788126ac131b743aa83d90fae5824b09561d855e34dab04c5f70bea586c72282dd2bd317d42fb8c4d96ea57a464c85f516ea193464d4b758bee2dd4af44b778c9231325bac6570c96328a5b9c5f50bee2dcc5bb864d16e95816b028e6108ca39ea992d609264a3742b0dc7270ce9584e2fa86dd0eaa0f643ee85ad0bf210e4356960f0d4a1da43b585f7053e0a6c0c480af031e5864b0995c9047e0cd433d806d00fe497c1d3810f06b60b02b0bc1490282357ab09d6132c2d5866356960f0ed21dac2fa85f70bf61d5402a921b04360cec92f833506ba043ab0bd5f90bee17ec7228df11c22363c6ac8e2b045e036c11e95b1028203cc2348309022e2114954804d0096376c6ba961586ba086ab09d5f90ed617d42fd875506f6051c19a81fd26860cec10e925f01de39146f88d591c56376c06d8469009a2092b08c8450229583e021803f0541583606a960b8112029a5c1c5f50bf6519a5bfcb8316fd50de1d09437074d582611582251b79581e01e803b1b91581623684691cb14bae0e292eaac0757f440f560181aa037468c55ff9046207c41794a190825282afec841023157ee2628438ab97572c64355f9807200f46ad55eb8d4a1aac2818db11b5e36ccaf58db6abef0c9cad855f5abea38241108de6abeb08bc1128dd4abe711d4a10536f8e524dba6a4cd5d0aa63522982c0f3260957c649288a9076d57be03c8077075157b603f80810751542e35c950aabd7135c2a68c4eabd317d42fb8cab2bcf32743248ca4abcb30e461a864b1865578e09f85512bc304a4477c8ef0acd2e0e3248b82abbf035404480a702cf059c0e055dd8bea17dcaedc2450cf601fc1d455b18bea17ecad855d9a3ea2242aebce171c2a12ac68655d59b1636141858d4aaba7180c6d655d1827604a2ae7c8c710a15736027804b1af1572e2fa85f71906192c6404e859d1e3a143d38e20ab9317d42fd823f03f9571e2fa85f9086d50862fb9420ab8b476c1d855c3868e35aaad4c0412b5157066e88d6506163872adfc5f50bee328465795bd8c9232a2addc96923b60ecaadcce1d08063822adbcdb51c36100c70155b586760b02ad9c879102956c611e81fcab5f1df4301830eab5b368c6ce830b1a9939ae6dd8e210806382a6bfce6b1d02154c6bf55ab85ba1cba8e3c4d9238d56a607f809524bd569e1ec95a58efe1f72ad1c6fd0b9a46eaad0c6e50f1249429e3c783278d4a9e23b92a69a8f012c6a38ef2a45f48bc2b3559f8d361a8c162559d91a223d2acdc33b2b0a565636c8616ab27054409a4d47809a3c440278f3d1a8e564c1ae8f252b36562c7a1959d08ee5652acec783009a3c440278f3d254e5652acdc04f1e7a566cac58f42ab3748c4773804d1e22564c1ae8f251a8e013478889b706163c2419d86112b2b56547a452a784724a9a550c7a70c062a82accc413086d565e46388f4ab270134788804f1e7a48347a495931e86565c03f808114d61e9c1d38f24ab2f564c7a1804f1e7a0134788920d1e92566409a814f2b2d56666a3802f2b321e0c21b8f3314d6294c3d386031e4a0ca47845599809a3c44a7895979e4a56563d38a6aab27013cac58f3c9a8f013c79e8d472b170544ac4c4750add3cae31d821a9a8f3c140268f112b12351c1b3835d1e560ffc7924d47809e3cf46a28d47009a3c4431d958b1e4a100c1ff8f1b05523caaac8cf1b08063c92ac7c8612b1b210408b558b829e53c409a82fb02121dbaac4c04d1e22013c79e8d471a8a4794799958924024834784861d1e92180c529558980a60db41b2876f26be106c239931508b1561e11b821aa46305349185585839e07e2ac1c61f047e185aac0c6d7085e187aabfc6df054154663ba95188e331c8c38c86b4837f014c02881beaafb05fc934957c8b3b124c2ce8590aafb05fcabe83c4a4d31db4934557d8d66098c1328684aaf7056cabcc5390b094f161f18923070e4f144b555778f2a4942a88d511129155d641d885caae7161440c896f24b955c69c387e28e6f07949dd47358e6e1a6c39a494f8da214b4396458b8bde253a2c3c76d0b0e162c8e183c4aadf48d42c1556da72a4964932556b8f9a55a69b887a8aacf0bac3cd886ca0b340b482c83fd207d55962398456aac74dc43d6490f921e255aab0c95f122a1c22934c595093e49a2451c7931145557e32b87a8aabb107c30253f78f824fdaaadd2cb12e24942aacc91d2aaf205c3e3551b8d8a0e440f2951aaaab) (ReplayFast.packedGroup 6 0x116c08a883f109600bc87396b108b600bc6f88df308ba438ca76950329223eb2319c4a308b617f4211843521c10a8ea7780ef023a209422d8115108a20c4010801b005e37c46f980a90112021c7f78f13020a04340858fad0ede0a8c87394ed21c6117c87280e5204a020c0ab90d507fe069c86f42a381de0474412845b022a00bcb3293d721ca438c279863308a50a6614c86a305450ca61949024ad7305140a190e72d6f5b0486a54ef805e013c02690e32d7e42d2194c3291f5a008400d94ef2d6e4394240812f825e020ab5bcf692d3b03740a080ef2c8953be7b4814101de032cb2243299ed20ca407794ef20495a060178450a9df017c09c9644a96321840e05491ad820da2306c15706d303bc0928127067a48349ab43298652438c7b4860d06d200b40fc813900960474077882508ee00bc6f88df30196409406a80dd019e3acc8728f13050213cca7794b329210da630685fd1ed20da48708139009600e408e8027061207dc2698845118e4aa421580cb094602dc759930381aa4092306c32921c63da409c804b0072047401681fd0612134c42292a908ee00bc81280dd019e4394a4d8f1286533da4017860d0652439c98196cea92b03648725303827203bc016840f27ae134c18481fd0bfa10a498188c0a7af03bc41f930390965962194c60d06523da42419495243f0494010801b0196020c0ab90d526ae40941a280cf2d39183622e836921c10ca67b48139009600e408e832921ce0da4870840f0c1a1564875930300ca22c490f85fd0851487e016921f03f94c0e81280dd0baa4392306c40f00960474077812b0c1a21344288621117e234495484450196135481280dd21ca4f5c39290eea43f0bec7b4832921ce0da4870840f090604e4077802d03f65b0490f86210cfe1b4c377860d0ab243ac2ea85d70e651836095837fa9ba11221b4c02f29390cbe3d0867a865300b401796cf29622134420813929ca134c2fe830903f90476016821d00c65ae47d6832921aa08a4118909121da047423b848308fa438c87390e1065e3da4981830906fe07f42fe94e4865f0ca486a823121da08a48488223216a08740168df11be60cbc31a821b06d25aec86f411d8652435411890ed0452424411190b52d723eb4031806100ba0874077802d005e37c46f996b701fe0cbc7f7863504360cf433d84550bfa183430990e321c2103c093884d10a222fc41d84272c7a3c4c15a95cf1d660a7c25581f921ca0474072967eab9f008400d80e10236020aa72c40f2962573c2145495ad2a40922b4c569292a23c2195c6130cf50ca61958f692d920c2419490e329ca5b1a195d6cb2d920beca72821d005a37c46f9810306565a043b790b50c6a086a981c55300c6018498184d2ad97539419490e32d920c24876822b21220c9c7b496c7ad8e439cb5c8fad00c203bcb2c884d1082134aacbd5970acd5b26a7283a0a3a3474428c4f2b8c6e086a194d4e500c2017407783291e563da41d090250612563eac781c09e57539410e802d1be237cc0a99229074a5a0479590b4865353941d087570ea237c46f983290f06424410f822b216a4a9c87656c7843a5a6aa72c02f2d8e424410f822b216a43b4a7296bf8c6e5b22aa7c1572d0d5396b639091045643b4b6090e321ce03bcb5c8fad067a01842a9812b109a22fc42096c72122087c85a835f045643b4aa796bf21c2103cb65806300c2539426956bf805e37c46f9847d086e183c91496beaa9f5b1c848821f216a0d7cb5c8fad00c237c46f983092a9e0cacb6856cd88fa10dab63c33d2d723eb403080ef005e5b1c3d0835f216a089487696c121ce5b2487185530256213442088bf2d9a0c2419396d189a63da2b67d49d21c15b36031821d005a07f42fe861321c2103c21456cb9ed2054cb4356c988ee1152b63cdf31be25b1c194833d2d723eb403080ef024e2134420806101de5b2408a8f68ad9308740a983a8ad8f0cf408196bfad7e3da2b62c1f92b2a07f2b61c47b0add5b060ab96bc8c17134c305883ead7f5ae47d680ef2c255af6241856ead770ffc812569dad3a3c4ab5cc0fd2d6f3da4030805d01de591481256b5843642d2b59c08701755ac621990e0ad5f104c23884329217034c26e8575017a242c2dc56ad81b212ac05456ab811202a2b4ac1412d295a0e47088df117639ccb41845f08895aa609d930702515a9e1228082ac2704e4a4b9612ad4b43942798f12ad4711ec04156a1810e5a7e06680bcad3b0ae486f569b82ae0e9ab4cc0cf03663c4ab4bc47508a15a560789644ad2712a4212569189aa13cc871840f2d1f1564222568d8bc243bab45c23f24115a2673988bf2d091fee3cf87faad0f09141d45685895e1094b41c00f01515a06111821f21aa0c9c84854bf809e52fab3fc01b0042020a00cc019003e020a194c32906321dbab3ec45f09ae1452a50ce73294159ee25780a8acf3105421a5677863207f2b3ac2450cf559ce37c863eace31304a2f40998282526204bc09701321ad2b37c613086959b626e80bcacd703740698efaa93b11f4a4e558584665612b34c4d90179599e03c8081016e00ac219482580722092b32c039028a11ac41244f7881e18a422344ed89da13dc35a56638dfa1ffab30c7730f8d597e1f0824d0fc952de3ca83e306fa472c928450187aa52da159c4fb0a02)))) (q (q (ReplayFast.packedGroup 6 0x4d5a08dc0cd015104069b28852802b409400a8fef01fe3da409d80ef292e574200ac13b01de056cae8885310a221fc46881011e26046c872801500be0da426a84f509e60aec87590e321c21114151800f292643a21b4c0d51d6604940028079010204746f88df306d25a6486f83ff21aa08dc11e90b521220d2c1bbc1c504090da601381b9057a0adca5980b706ee1ad49a985a10a86163a15dc4f52d2243aa151c005010200bc25e411b81de0374b544103807a11949544101819e005607796a8800b005400290e702aa046c2b74005823640940818f13002a03f47d680ff1fde001487180cf027600bc0e0885f106a15a2002d02502063c4c067800521ca005407e8fad0276012c08e80ef2cb2118442892a92c8200dc8708eb301d2040208dd02502063c4c067800521ca005407e8fad0276012c08e80ef08e611fc23c90e321ce4384b2c964110a1040e00290e5002a039408090e10036439c23381031d66046c42688bf0576438c20795cf09020a8c87642bb88e6573a08dc015000a4394072801b21ce03f47d69025027603bc01781292cb2154487190eb08e6593a081c01501fa3eb4812813b01aa040c0e0401b8042006c0aa847f0105040e08090e1007a005407e8fad204a04ec025811d10c62194411964108b6439c0aa967e82030014872801508f2046cb3f4005a04a005407e8fad0206040408e80ef005e0374a3094791d66487c01e90e1000a038415d90e70c1a5aa215dc02100360554b514005a43e0014a4490ed005e0054080810328c2409406e80fd1f5a04ec07f8fef01de00b4789836921c6535c26c88391176213c22382bb024d0da690f803d21c200bc2388433243e00f48708471002a03f47d69025005e040408194610276128c1b4930ea9db11d4041521f823a005407e8fad204a00bc080810328c2487aa6bc08f2cd1522601780150202040ca30902501ba03f47d6813b0096047407794d7102a212ca4490e32cb2439c0aa96bca9af00bc01e803b21c25274848548988ee03bc08e801501fe3fbc07e8fad204a00bc080810328c251e475980dd0276008401688351096049c19e8f2b08a24d5c26a9223287e0384789546188b611b422f90ed28c2438aa3cc037243f037409d921ea8c337c46f9846521c251e4a76876e8ad30da4a1f42bb867a5182151c015005a10a42fe86032122047c0fe40159ed2409400a969d21c904be0b380a8802b522408281951ed252242b4801521da0aec873846f054604740778021003603a4412804f21c611cc0974569a9ae438c0659489002a43b415d90e708de0a8c7b480ef0042006ca778083029e435481287a7019e15a4789854d035e43aaa77c60f29ae438ca44801521da0aec873846f05463da4077802d08f24384207965b119a53bc224813328c153be15d90e72912535c871854d21d653ae0d78f13019e4092a6bcf69005e4094b4e80cf21ca3c4ca4dc4732935522600a90ed0576439c23782a31ed20474077802f1f5a012c41294890aa2154c87590e326074c0c239860f8c1e4392a48c479098210caa30c6210c525ad29ebc4a301514c0e22884ef2c9e43940698f1285770054876968d21ca11b481280dd0576438c23a82a31ed200e408e802f08a213549eb8fad020a05447f7967f26063c4c02493c1287d4f5e06e811d01de012c412530381c2409406e8f690072047490f8fad020a065290fc04b0e3b4aa421fc86503810da626a845085770a8c00a90ed1ed200e408e836921ca11fc15d8fad02a259fc06594bf10c610fa15dc0271ed240941b490e508fe0a8c00a90ed023a03bc010801b005a37c46f9871d0196035490f80cf01063acc0938f1302ae214c42690d510fe210408b83090616424414a81f9050213b49eb82bb26054f5e23f94b30a6a1784397471d9ed200548768463009e0a8c01c811d0e390da600a90ed204a0a8c7b48039023a0374a5f886306d14c0e85a862904150da681280dd06d11c7640a884b01de049c19e804f023a0054876846305463da401c92a9108a03bc08b830906fa3d5c86a443fa04a0da60e082a385463da2194c4ab29ae5ab200acf69002a0a8e0a09024802b0ca48488f69002a439c241856f204a120ca778039023a03bc0a881571f5a43541858117107e211441a884b10f221d41b483ff21c6437c151871d243e4aa415c8f13017e10fc416471d81de045c41f884b025615649aa85d721d50a8e85a935728c100561518f69023a03bc08a883f108a21e4463871d09464f5c870846729b610ac21290e30bfa005423b92a70cf642d431082068e3b3da4a7780ef023a4c0c19482a31ed253bca488027016e1c74a4ac25505351c7624086d90e3a19faa48c11d01de032c074966521c94f5e07794ef023a1304981d0e52cca183e06e90248c1b15442a990eb2c86438a151cf6929de3acc151860d21ce05149eb80ef022a211408e802f26062094b32964108c2439487090e30c1e114433f851f08694f5e08e80ef08b61204a4a88248c1b03bc017848328f243849eb8fad0272045441f884b0ade04e408e860d204a438c22e94eaa7af120ca77811d01de008400d81510106032c9eb882508ba562c87153d782865ada151cf692d723acc9818eb301de3da4a77811d005e209422d82a309464f5c23396b0a7af3da475982a3094653bc077811d104a) (q (ReplayFast.packedGroup 6 0x519c14f507f8916166483f494d8fb61a844a65549aa921c2ab76d4272b415bae4448962a70f4e1c92852fb8a624beab74c2ed2a51589632b9624adcf0e043c787aaa83317dca0c492b8f6a24aab6bc6bb2dad525e2339496ace311fcb38410981b20422b24c04f2c914f163c493c4ac331a74b0c564582825912a47c473291d546e3be951aa8f717d4a3d52e982924ba29afc05726bd48f63ca923cab030f4cac0565188de59429abc6bb26ad5aa607b96a89217023c48554e588c25392123c789048d5a2606a9688adcb04ec0e055338dda54caa37c68b28dd5b6e17796daaaef1b94abb569d88c25a7290fc143243d15a61ec856884ef050c13b54d781a6535a055c0d7015559b6069966c89ef11a427b5659827e5962b71c14102295b860669476a9f30894a7c55078452541a9b6c78b26d920a62f88828839b17cc0e648278be6209a208c5f108215b4e36b96d2ad7b039cb5e432b847e0caab32c23f2cc912fe24084be89e311dc278546187ae5182274c3cb09d1529e11f94a6acef08f4b3b54a5847e52927abc2451ead59be23e966e9e5708e47955425843e5092a8cc6b92a31569e36a95a685431a7415056df82a6539a2c5c6eb0b1555063669540a84708eca11544381a6510aa1ec0df28794c8e3c89322927f1e4449f482d827220b2499c7911265246e120891a9a8f01246a3559988e25662ad1c3f92b455b7623d95c6a9b31e74a6c53b38f064eca9c0c47127014d2e239934aa45b11c4916522180864882aadc70101920b2291ec3e52ab648f2b6dc24d07ca0ec2495c5ef125649e2ad2c2fb2b495b6693392d102e20f0ab6bd3872aed5b561c387aaaa871ddcaa156d38b5a569a9f3c2dd27cd5b461ec87daad9f47d41d855818f0607dc493958104b6095c01982fb023e0ce29f5c3d527d55b2eb57863c8b0316d42c056c9a3e21faaa36c6810d1251b2b63c7a10c894b8612092e0ad7f1bec32056bd84760a1c17356bb848619fab5cc94111360d32b5bc35d02695ad623580df10295ac623f856ead4b1b6c3ee56a388e613bc22b432b88fa0caaaced59d0acd5a762a684d708895a66040807b050e508c01480b6ad23012c09f8822a79f07e49e781faad1b08943019683838a07a2b3fc6f30e6259ce3508508acd31c04283545f88fa517ab32c61303f9596e079814502295946118814b1045593e3698730ac7f00f4462882300121092b09c6a90d66143290fc30b023147ee074921e8c63090c8fd44f18c6213c422955cf89825abaad2c2f90065565e01881faa9df104cb1f54eb8de6123c36886b4a95b1b1c24585990961525eacb8424a74f1f049d347f98dfe0fec3fc549387224d049b8936ca9130be417d8496a8c316b4a5a5215a6d648549dec17326cb05c492f535785a24e543a0d2590e190b1e2398452857f0b1c35482be8d331d0c3a086989fdf17bc37189288c1f2f648df8cf48ad71b54ad24569a7f61b743ac87dc89d3489c3c084bd8d461f7215dc9710fd10a8e4b491db2779091e3b995708467110c32588ea823b03c4b09410d827252aa084d67d09ae5a0a083c8f50ad5030628291e52d5e487437c8508802b10ccb5784150a050016002808100fa0a8c00a84610212438a00ac569057600547d680fd1ed2047407780c121c6013c2a690eb29d62092060c0c1000a0aec00a8fad01fa3da408e80ef022a2094424804d11f242d42b68237047243543d390ec8183183c0178005010211449ab8eb3002a3eb422a86210df20aec07e8f69020e04740778027005a37c46f984e909e63c4c9b290ed018208f4119829521aa043408a86b50f4e1d444228281066a238c0ff85fd0ccd030601780151f5a4d940828fef011e0014040845109aa0aec07e8f6901de424412382370181091e0028081005e115400a8fad01fa041c123810d0ea21e8425e5365805e00547d681051fde023c002808108a2135415d80fd1ed203bc11f82452122030686a830b022e20fc41a80c0a6af036406696a48c1b39ccb5545698c1a439c2b490e302120aec00a8fad01fa3da40779650a6071b3430c46338f4e0c2c5af460d8ad218348714109802a3eb40838109000a0204017946121ca18cc8768469291e4382319c02f002a3eb4084810728c2439402f82bb01fa3da40828fef000a01e408e80ef004e08e411f8245216a424486a830b0c1a439c08b8845106221d4a12964d04ce18ccb5584671d66438490fc4c1016d183600a958b1f5915a6002807d010215a423082a28ad3013c15d80151f5a03f47b48039023a40942b4871d204a037487285df21dd15a600a8fad020a03f40cc44fd904620e405d42bb802a3eb407e8f69000a01f4040814505450056002807d0102005409f82a2802b0014040807d002a0a8e2b790e6821b1144b39845482170434a564015802a012c0028081023a03bc01785530aa2438c875845109fa115498184ef21ca11ac1518fef021603fc7b480392552214409382bb067a08dc11e82450c7e1d4425ec33907410da6256811b810e046a15dd0d5002a1544875855321c600bc002808108a213bc872846b023a012c98182a31fde03fc7b48039255221440778127068a06ac86f42a3802a1544875855321c600bc002808108a213bc872846b2c9e3c4c26a93030096049408e80ef287e20e44278823024e00ec848823d0466) (ReplayFast.packedGroup 6 0x4d82c04c1492bbd5c86b7897212e21601e34a874b07616016a31840503b60b2c14e4379824a080c1bc454f8a9e4bc2c01c8bf11bd436687990d8b003180c21357ff807e01040cb57fd88da1c729b4c2f726d15fee2368822aff311b428a57f785fa0fa49fd57758a3a5dd2bfac5b1261d5fce58a864916355fc61f7973aafdf1014204846d04625fb606e81470e395fae9649394afd30fec2de48a191420e62bf3c37d06215f960ed82cb04920a6abd6c05500ae1912b5ac6b30539072e0e597ad2d695dee371977aa8971e3ca2557e3859a1c72bf0c85902c15ef624584b2a1e75ef487957df9d221452beec5c52f1d5f6e371864d0f1618b2a95c6ff0ffd4a1e9ca92872a555f6636c861a86a70d3c1a982f1009a56cc10357d78d1e12cabeac0bd2fa74bbc0e057d190be0702097c08901aa04ba82ec3fd08064172be7c6d70c2d563e07981412b1d48ae91581c0ae9319343c587aa87db0fb4ba457cd87f61ffa476c6e70e1521ae3cb85ef091a16c422188ed10d55f2e0a3846d261d5e5e2f79796af9321fc409572385fe5c8abe3c4990b761642be2c26104ba00cabe1c49925215f061099718af7f0fd4a0057bd87fe40c2bddc5c325215ee60988158af6f1b1498b88872f6e09cc20f80a309955ede3628604ae274cb49d596d4a54b06ec0dc80c32549592e0b785bf0b1d57162f786eb1249552e3758928a7bb0f4c3c193b3278e07dc9ee93612c9611f414c80b3244522de20288b7116a1a24ae24301860200ca45bc405116e22d448a91db2a961c2ab85c701093216ecb89825d2e155ed63d08642af67160c34b83b4af631c0424c86b4af5f1e343d557ad90f20812bd5c43709955ea610c8370af4f056c2c849198cae2462b97d4b92e5e46faa30c6db28c1414e2019052af4b0374b2a57a380fe01f433f49198d7e181c48c88cb111224e413886910e151d1e35f81e50cae54743038747112d5e862888708a5170954945579f87ea5ceabcec5bf0b3b05bc2ce531ba6365ba2bcdd45d032d5e661fd94d8aa8f1b8c3269546af2f1e5c9785795ab161412962c20306f60dc22dec16f0b7914be2d480b5258a14babc9c5a92e4d095e17c8256aef31bdc3ce863eaee71bf4bbc570d88f610caabfd5812ee54b161e981212efd14be36f86a9299255fcb0781f30a5d095e12b970c8b7b16f42d092c4aef3123cbbc57738bea1b649d997732f195e461689530842b097410a81d8af1f1bfc8ddc3f72375129e253870c8a5314a421b578da7664f1c23e843298931af435c8c48af171474bc4c48f099d4f763c193dcaf0f0fbca0a53ef8f1e4fbabc2c0e7016d5e0e3658924af031054250577f8b5202d40cf52978dce4a5abbec07900ee0e9abbdc64d0e155de628e8508a3c71e0c8f144c7878a1aa435987ff0ebe165225dc4bb098e1ad2a04c3f12811547635c951c8ad316ac1f78568aeef021c053947d2d41447e2eb911eaeeb123c9485773882a1ad2bb8c69b2edf1a9c264576d84820e9a25ec4bd0785478e36b861723c61862bb5d7392e9a10cabb4c4150865489e1f79226aecf01944728514aecb186430e847108261b5c21957638c8e076c30c5753aea62e241be8bd8aec30554091575f810215babaec6a70b295d260b685c52e925cd2badd22105825d66164823b2e7d244e35c86492aa6244c9f8575784325402baac24305cd50063d09400ae175c2c2c65135a2823edc2ac913499d31934674575387220e1c599558380a601440de4ccfad5e185c23b95828a8b03ac173441d883a15124acc9590d66164263dcce118f616c46675275a4ea086aba8c05525c95d3e33e8618ab07560c33e8616ae9b5ce4040847d03f21862ba5c16d07815d2635491baae8f1e2c371864d0c5a42043d557458d7e09caba1c4cb099e01149335547a4ca551cb6a5741874e0cdab9fc0e305cd5cf60b6973491db23b42af573b8b8603240dd51e383e2478ab9cc61f2b0607e2b9bc16d28155cd617e83eb07895cce3c48793190d4a463809290ae630f8cabb527f84be49fa9bcc8a30a7216cc9bc8968ad4b169cb5253f58cae1dd435c95132b420b2c4b693f505355cbe12284770cfd5cb63698732aa471d44a91539d84ae4e72b95c2190f4252e41b8864706f61eaab94d72907c20f7c5dc5729980a0f8c5c755278df60b04a93863ea44f097c9135727816a066ab92c795239247d4928869125815c8e12e821303b15c86a5c91bf08ee4b5c27c8592ae3f4d044ab91f523921de4360937f076a1d1c3489250ae3b1e243ca8bb4ae371b043bc8606a4d7195cb6a42fb8eda0bec9358594ae3316fcb8bc5a12e255c563c48773116a22cc40b91c928a21f1ab89d71102f2163c2c88543093e00cab88c541093a1632b6ac78f2da95c3e0218073008201c41d38330a76f122c2cc93b7273d5c360f681d8ae171da435a570982da47fe17b936a8a5f14bc8ff57078d72195c98b89152a3212a438457058da6096414d57038cae5c06a8f95a0adff1dd43bc8cb0abe31ee4af856fdabda091433f55138dca1ae4ad086572a2557660f296e92bb2550ab7dc6e505a252dab7cc6cf0dba2c02b7bc37d07be446a963c6fb2972086432392c6adeb1f1c4ab91f507c21e549608691270d5b3e4ab86912d9d5bce12a86d30d695bc68df94b92ddf11dc228545b8a3a516aa33c6df2afe))) (q (ReplayFast.packedGroup 6 0xd56026804b06a90e2e5ad89b3136e0f94ad0896b121a25b498b878f05de1ee42f687752a265c0ca8595192abe4bc406f838b0712119c29c922ea7db4fb42c258a18d4e13429fac7810fb125163bb96e692874fd45ad43b987ca0bbc3dc83b9128a6284453868b1285557e3ba955eb1db2434c2558bd8f7662f2c75c5230b86179ac74c6d10a5a639e241847b2ede253ac26d8d70b6a6132c72c7750d86181a9f5c6dd27d525362cf894cb1b30714c6c58e3870e0d3ac6dc2550dea0b7416047eba59625c445588190a7216cc3f58a6f8d1e16121eac3d531b663745378cad0dca48f412683d3160929be1ea878f05de63745378a7307ca612c48f92f50e061bd41c39725069e0d344598203080a101c16582210276036cc718b0505ae223c12a888d058621f40648c5b0dda48f412882070882194c49958e387ca0e1cb9288b3080a0b2c177878f30964bd41a6820307aa637437a824d2db648f496586ed12e2316ca0285230b5e4a4406498e18d660b0ac6ec78f31b9636e1ea878f31b62d84c6ec77330b9636e3bb98da87ab0f5c1ea53338c9a162a1ead8dd049a48f4372933307aa1ddc1eb8b5ca95f0714a5781eaa6670f5c99998dd87aa1ddcc6e533387aa1dd4a9882cb049a48f437686e90dc26384c7186cf100e4ccac71cc550cd6314ac70c6cf100e1cbac6fc0db245d0f56c6d83d4b1b321fc43b820726da07a21eac78f07ca0bbc3a7984b121a4bd4c6c98df07aa63841c393d5069e152c57c58e18f1e0f94177874f3096243412696db247a4b2c3728971259e4f542a38c84b1bf1e3c1c393d5069e152c5ab58d987ae637cb6d91f51166093491e86e104ce1b3c1f282ef0f1e612c48698d90a46604ac6fc3d731bb0f6456358db8f1e0f94177874f3096243497a889507025b9c18887ad069e03c4237854b2ca563665a48ac7049a1bb491e58d78dda16d43f552dd8b1e16443ab92dcb1ab1bb42db87eab1a705540cb585d85de0f94c2e58cf8b42633ac68c2550585633e2df816f051217940aa819885131794b5885e684f309e414486b4b19b03fcbb058cb8dde1902c64c5a90a5a179ac63d231036d63160ad973ab18705ac06281ba85e317cc178886c892b02c424a84ceb183053409a58bfa8da4e1ac5ec70127c562c601098b0b1771b4c39752c987624b243e658b9824601f40fe58b7831e0a62b6bc6e52dad62d644a830eb1671aec3e658b180d2048ac57c24124454f0e2f693c3273d62b602980510369505ea0b895cb10f621cad058a187ca0bbc2c685930b5e056cc5087e6a717093491e448989121c249c584e0b15705bcbe358a9829e04d2c53d2010581629612a9520b147097cba5c3d12e955e0e2449782b14347741dc589f8c9a18aac4ec6ed0fc5626e3c492a2b13347c445158978dca228a349c7b70fc625ac3498968b12b17dc33a8e8e910b22149a35893ab321322a5ac3d72969624697888ff0af9623e064870125221acc162588da4420dbac45c0b9059124468fa8910b1131e041eb87d6b10f25a48ed96e8b10b03240de58838d520a7a30bc6cd0c2d6206369829ca8a351443e6554da39247d4aa6587f8c9624faaa5c5ef2a9518be374862eb0fb0924963587ba4620652ba7c6b912495d360fc974d2e9d61e6c0f8082b0ef1d542fa922106650c06068963c85ff0bfc1805875819e0702452c3e1114961ce8b691770f4e449ac38c5a50a0161beb2f8882acc71bb4c2346cb8d96598ac36c31d0edd61ae8ed9807074561a63598592b0cf010c0208338acc71bb424494708b8f171cb31492b8dd224aac32c3cb077d618e0b683ef23a55b2e377866b2d96185ac30c0c9057d617e0bf927e8d274bc493686928e9f1ed43a7585da8da5bd2927c6bf249d4e8e2d993a30afd616e486972aaf8b4af4be28592b0b30fd4b955857891e147c94858558f424c72c29c1752815614637286bb270d613e0f286c50c1161368f891e6b097229cc25474fa8de1d3c97892cb309725acaa6546f8d2a51bac24c835017d4a4e37a9292b08f1b249c3584582d2043ab79c6f52de5610e2f7848d2a95610636d85ad07a21f6ac1fc79f07f24c7a263c5cb07e605fc263583d8cd61cc2c1dc3d325155f162a085432f8a1ad2bc4c6d10a3e5e22945c2dd251560e628f848f272d48561e982f704b2485449381ed2db160de23c843a8feb06d43fa81b68c1703c409c860ab06b0fecc19c5cd2cc52c4e589864b162d60aec1593d4b0630f441df56fda2425bf48b8582f87221d1ac16c1db04aa249ac15c9492a771e3ca9d544d8f720bbc3c7944d27a960a617a8121073a0cd2c13c6f70c794f8e36e960927c5609623d843a8c3f1dfc36a861eb0470fecc10c5cd29b1607e02280430c3d5f361f99414af831bfcbe653d58f1e4f520dfc5a10b7e163c3af876d2ffe0fd40df97c106e16076221855aa6c30bd49b0581b82a6048ac0cc17527b5605e1fa9756ae6b19aca5c53e98bde4fa2a25c0a303354d961ef944a922f25749ca417b8eba0bf41f5973502f6245c9b25815829e4ad29eed3c70e4e4f72956c0f3011203549565813870e5b54202864705961cc2294c4cf0a5213428fbc7b307be0bbc3cd868323ee1f1ac08d1f5300d603e355876eb01b0f241df536387ba4d8ac05c3f5258d0bee17c82faae4f16a41e99726aeeb170cbba536187a6) (q (ReplayFast.packedGroup 6 0x4de20bec49902f90f5616883d4a3d305bc8f447fb82de51a21fcc3f90ff563d62d89276b1e716cc93b58d58f121f8aaaac7952aa94bae10f92eaa9a7213c43e94d2b16b11ec022805101c64b82977c0cf2dca4bbcb1e538da6da192c9c657638eee225448694632ec62512c0fc401226160460a280f302255fae07382e6afaf1b442968730af03123c28f84c8ad73204442e8160a5a31b4493f876b25a24a4aaaed3cd03ca5486c5a895ca89b5f5c38451eb8a7216c48f349c9ae364c2c9cf48b788ce11aca56489d8d8a123c28f97890de6557405191ea8d07076c323924c86a31b44c0f434f81e22092001c8b70ee6227438180fb05de1e3c1ef8387312a4cfca269877113622d44a5834f069a1014b6a822108de0d44203813b01b60b5c447888d0006272442786830a9604a2341c3df0ee60bbc3dc878f0d061f1c4ae895730224fbaa26c773267e62541c383df01f60bbc3dc878f160e60ec4a08c3d1942473c2f6895d19164bd4978854b069d4cfebf5932c9283095416e83d32a4122de07d88b728622502665c48b124922de44e80fb116e250644e80fb196a201c99f48b78eea32d465083d7100e47f244ec8b719961f0c1d58809070e0cf41d0912707b6099c70f989507be03ec177878f14ee29ec6578b63191652f44a0895d0a962272665c8b70f8620246659780a77714e48fb4ccbb12a0e1c1ef877301f60bbc3dc878f07a6391c6658caf0d761f1c4ae92f5121a4bc41a787ab0a96191c9e38cc4999762541c383df0ee603ec17787b90f1e4d044ae92f5121a4bc41a7926b0a96332a4a0c3df0eee0bbc3dc878f128251349dd96b9116a252c2b18565043e636420282d5104122dec6a80fb286222dc65a58d581f65e045248cb4b12b1dcc9ea894b30ef476c40b92c10d121f1a974d2e9080d52be10f94aeb08717d4c4a58018ed661dabe1c7b730854a4e3e09292af6311a4c0057138f7e5ec2af0c6cd2bc1592e2d0964aacef1e4cc6a462f8f2218ba9f1c7bb27c505ee356817a98931aec62455318b925f0a9f8c6c527e1074e0e99676aa3b0134a7f450b86f6142a9b9c77526e54cfe07d833d070e547458397812a625c4c37a86cf267d54761ec93eb0742449aa86c0790cfd22de07d83df070e1e3c1779781195e16ac1ec86dd04aa569c65086572a3a543445b48978d8a4fc40f28896b1e31b4437a80b505ba095414e84cb0656593aa8bc6c50c964fc4a8b936cb1df0504412578181f632bcbc88b06813b0274bc04c7598ea16c466252dd8b5605bc2df92dcada31b74b6858278f3a609ac6fc52d099e132ca6484912d9a253ac6ec6f5129d607e2968732afff1714c6457a78a1e133aa0dc07f28355be61eb96f8af2716ac9ba56f98b564fd2b73c6d5303d05f6064817ca83701dc29a53ed8d764dfa4e6c8c310250d463c7804d009627341c08350a59f04e4967539d82de06da967c0f128354a5e2e287fc87ab1af494b43b982b65e4a07dc3b9273a0f9407d92cf2b420f542cf894d8d9e201c2d587da8b3f32442d98c8487734e7407d92cf0b5e0f943c792510d2256841ea93ed0932167c4a6856b0772201c3ba8c9aa7db4e7407d92cf0b5e0f943c792510dda56841ea894d100e315a1dcd7a707714e76c6e93ed0b4263749ce93ed81f61504967539db156637407d83e50f1e49443768c5a8a8332542d98c8886270b74b2740fb92d2476c99683130a820f542d5856b01f61dd457e40fb81f615041ea85ab0fba15ac4b5896923b64cb4189890d15fa49acb7c40fb92d64bd41f282ef0f1e0e1c1a6834f12d2476c99683130a820d544b8881b121a22543b887812daa4f54563846f044a04fc07d43138a820c4c524c5ab0a010c4e2a086dd07aa0c4c3b8838b8b561f72189d39d149215042d5831281f7503420284070e9e0c4407d80db10490c4e2a086dd07aa1f6c403831307162d72189c2ef0f1e0f944b592f5070e0d3c4868312a73b15041ea85ab0ad529269f6896b121a5b5497a83e505de1e3c1c3834d044a0d3c9ea813f08de0d544b8881b16b229249ce840531be101a9f6c5410dba0f542d287dd0eae592a189d39d06251506c6e896923b649b44b5890d25ea0f541f287df0f1e0bbc2a096e7070e4cb41a78125191214e42d993ed14ea2c140ad97931876122c2be85970332066c09080b32ffe1dd464f93c72766191c95796af0f5e0914339880927115ffe486878f05de1ee4b6a92f10c8e17b49e38c9eadcf25ac48692f507ca1e3c1778387069e5b9c9ce8b60a7db476c93693ecadcf2d9c189c96923b625ac48692f5112a0f943c782ef07021ddcb7496e7069e0d343d6846f044a04fc2b388f711e2210408698d9062515062a08c94a73b0f943c782ef0eee4f542a5874e8a8325ac97a83e50f1e0bbc1c3834f31de04941ea85a102de592cbce85bf2ffe066c2a1854123da16440db86a1093e0144a2e939d006563be3ef83e507aa633c40492f505de1e3c1c3834d04060d3c09287b90dea16840b7964b2f3a16fcbe397ff033614dc3af85430a8206648f68591036e048c35086b3093e0144a2e807f053600cc96b81ef0c8a339c97887750eee2de2ad5c6d30dea56aac1ec6f30a0d483e3df85f70df6483aaf0c6ef3079557639884c90c8e5572a28c94b1292205c8e49450aa33056c0cd53d38de64f4a4d9c13f2bc1) (ReplayFast.packedGroup 6 0xf7436092a70a1e148c2cf86570e12511c49b52a78e02032436085af2522643c21e9929254e4edca75864b2ab224caa75cc8f0b66320a9dbd4b9276d4e963e2952b0a820c941328757274a03ecb8f815b28d25e7c9dbcbad0b662eaa9d2c7c5064a54ac3ac93a530be54c428785232a162ffa9d2c2652f0e2fe42d98bf68f8b640c3e2454184ca1e042a08c5b0b6e32222a0c781064a0994a9587590a82617ca988c030a1e148c1f0950b19591f1613287c50b6a16dc63f47c598a21d4e2d98c4e84cb0c949d2952b04ca1bb4360824684cb0c9413287890ea6255c8e483e30fcd1d4e9d293412a55099619293a52a561b0413286e5048d09969d2952b26820c9413287890f061dc43ac895d12ae24348e487e7257e0f743a9859732161f145d1972b18a91f16368848f0192147cc4996688ea754ac19293a527a2255c8e492bf11f6257448682650eb21d543a993b7325a49fc12f815b0f8a642ca758c50b2172eccb978ca2a76f4edc5c758ff8cbe08a4b8d5089a0f21784844585d8ee21d64c2c53a5864a1e243c093a50fce4afc1f083e3194e300cc858bb6a74b0994c2e83252a561e044b8881b274a191c3258ca70dde5f5c16594b9176e61a61f1838708094e964b5890d12da248419287890f021dc4b6a87ab176e0dec192952b0f021d643a893a4b0bb0c94a9587830f021dc43ac875131fe32b4c4d951f12da0dec1c38921176e4e961fa992b06e12ea65fa80fb17514e3e07d8bd2a58b23ec9c74265a58a4e941328781301a2eda962c325274a09943c487810ee21d645db8c0307c21f9c4b5890d07ea4b14b958ca6a74b1d5cb2593a4a76f0c943c487710eb20fd4962972b17f94e96132952b0eb24e94c349923173a61749db5923b01a4e92c34d3a504ca60345d653a5aa560c949e886c10ee22fe49d28bdea7a31e24c9153a58f12166494293d126d30f845fb4265864a1e243ef952b0ee20cf407d93a50d82640c1328bdf17f25ca42cc93d084cb640c19293a52a561b043c4877107c60e1c9e887e72e06165c4b5816d07924da448691ff03361a8c354826530d25b5405b97850c8e14cc39853a5864a03ec3c4952b0f021dc43ac875118060f8c1c394052e0625ac4b48cad25ea243493696d526da191c653931d04060d343a6985f01f6300c61d8c95091616140ad83c9274964b63ac985eb0ff03ec5d55707ae0e4de2c34c3250f1254acc348c371922495493993b70fce315c0ad83dd2e7561a63c08caca6234c4428c52c5a57e4b144b541758b4205d4c349368a58b243448f83252a561d643a8987f258a4db2c91d34112ae4724c91592b84060864c3f8ca6ab6756cc105592387c21f9ac8cc3e31245644e1f09214864b54acc8c92450649511e40b9340864b0c946009447301a2ed2a23d44732460f8c491957d8b66321aa23d903064a5e1c60a4325aafa644c65999192a560f849a08957239247d490a85af064948563f487e70d22511a192d9192a561b043b896f5176a6464a9583e12e3e1b043b8927b32560fd46498ca50aea48541929152b2576464a95934112ae472447d83e12e3e056c64989472f3e3162c94c6b309f60b22c92c2cb0589644ec8c952b0eae648c1f0971f2682056c4ab91c9324a644ac93c3f52eae3292c92c5af0b764a6c9448c64b24755f4659437986f2157aabed57d0ea2647ac90c59918714d36296934cb23f20142e292a0b23b19ec39a53a982de4ea2a0ec0f102725072c87c5c30a09611e2da9288aafb643c65586e52afa611c600991d2e3a1e44c858ca4b23b54ac3c08cb10d821dc49c35847b21e54ac3c08cb10d821dc4c2396f51769611eabe990f2a561e0465886c10ee249ecb978ca4aafb643c65586e5308e324c5348a6d0f0232c41ee957d07c23002abed52b0d821dc4abe97330b5e55c265dc5b71975646e1f0971eb2331e0465858478f0232c4c87984707ba0f84a0a8c00b08f643c65586e5308e30e42cc848b26f2321ac23c771321e646465586e532365cccc23591ba8b62c0ac8cc7812a56643cc8c83e1196231642da9289248b49149a05919b21e1e043b88cb11956316460086e724e630e4c06816d176a5c74b9383e3308e2c0ac8bc6e50fd16456324858ab22716842c7590fb20a32cab97c78307ea5cbc90a59058ea26442c2ec15b24fd616e3ca985caa571e0c64e8783321e616c65083f72a5518b64ae890d12be24843c587710eb21d4431692c50f55616ec828783321e0fd4c8a8afd30b61aec3638c9b307630cac2dd9050f06644c5fd83e10f12643c3b8875930b65982c8ad9050f06644c5fd83e10f12643c3b887590d924e54c2dd27b12ba616c64c5913b21e1e0cc82875932160efc64c83c70dd22bf4364824730be32342d98c80b21f1e0c5d787830ea2643c65099118dfe0fec2e287feb21f03ecbc38bfa8a5f1b7c297590d87de4f62c85c3e9077e0c9490a57a9aa62177c8f052158eb21d44bd4452f8a5e4852317c04f009a18bac84d335107d641e3689292aad71e2c35d864d2ad5243e35d97db121e1f32c82c7830f02327ab64c6ed0b6a1f8a2bfc5b32d9215fac7bc48d31ed640e3ab964aaa3f1e24a8f989ab2031c0c40455e7ac4a579ac7fccad1962195c64f552b8ea21714a9558fd88ea1152976c6d325d963ee29684caad4f1204b5358f987221ddc3d558f78dda))))) (q (q (q (ReplayFast.packedGroup 6 0x7229f3c0872fa94f6625684dd2dc14f0e2009156a7730d1c10453a980ae53b2974c6dd0fb94b26101988aa5430f84b7447eb8f261faa921c599253948fe24691eb247e139a8f4d27924c624fa8f0c89530954756176877b259146e6323858a94df1cfc3e345a38f2e168a2cac7bf301e165210bc2172d8d25beb74895ba3ba59da481c5ed2e9d02c605884d0875f14e43dc9797075e5f0a40ec5ed0d82240c9a0474b903a0eda34cc69931ad1d263a4873b0e861d2c4ad49658bee17d433d49058d8e1664bde489d8ef25bd2409c24d07c21e964b287a50e7e51aa3d2d2510e7225923c1c3e52aed1e0635d87c68e7b1b0c3bc85990f991c3e40c896f120a4b2cc8947098c8a18fc20c96ee860708fc0fd42638606098c1e24705a39223ec29c85b314de228a32fc26d1a05168e37592428b031f449dc870a8abb14e42d9879323a91506246858089b7025401944b38e9a1d1439e84a587c2108ea3698bf2d9e1f1a208c0f90086010419b43ad81f201cc021804100e25d02192c805254108ce375823285e301349754265900a4c7a0e4d75d0ffd03e63a8991101f1071e3a6858481f309940e38c3d2a561e0465a80f903920f4c9a0895f262e60b4b8d41c984ca2c1c1788265038e30f4a958781196a03e41928771039232bc20883ad180a4d044af9317110e000c5dc84230b522272211c26518ba1e0465a8771064a03e420881c7187a129464b85a308451296a9582650f0232d49a0895712ba243436083252f8632a4c2e844d8f1a322a211c265038e30f43ab91e8875b1dc4192826501f21e041d68cb48823093460283ad87920efc5dc96d526e24e520e4c2650f0232d41928771075a093460283c9282a0f740e443ad8ee21e04a95826501f20b4417881c7187a32d4360934112be4c5c44389150c0a5d14385870f083e028c373850f099a123c62e42f184ca071c61e86d1195e0b441328781196a071c61e86d1195e54ac1788c052682257c48a824d0d8203e43b8870f0a1e16a4bdb42f18d4664320e4c3bf17720e1c94341c7838e252c40b81c8838f0c9407c877104ca322c0e3952b2daa07245dc895f262e2484c7281db2e460c9407c87710f1a1eac1bd826514fa29e43ac875130ba0fd4654837306e2162c0998131041e317424b92fb2f7507261328781196a473c19241c784ca1e0465a8caf2a561b0407c82f10b2e4e7c4af88d9122a071c289870f01ae51320e3d52b064a09943c08cb5195e0bc42cb939f12be4c5c4ae890d01f21dc43608915038e322c3c687ab31fe0eb43488605084663940ed88d914f629dc184881f10e21044387944d0596028c1368b07125e0a640e483fd078e4b246024411aa5609943c08cb50d8203e43b88325195e0bc42cb939f12be4c5c302842314f625744868915068231740e386e31952322c3c687ab31fe29dc1d6881510f21e0c382880924d62ee410591bf2972086422696bb2175071e132952b064a1e0465a86c1122a03e43b893170c0a108cc7287b314f629dc2f683090e161c2406f8227094a24940e38871103e322c1d6c78d0aca1ea21a0c6e70a810bc61328781196a0c94657952b0d820bc462e86e70a8224dc40b91ce85e309943c08cb5064a32bc07c952b0f061dc43ab91e1192e16649cf895d121a20248dc926b0cea5cbc5dc426b88ee114a134c6d327cd071e1138269038e079a0bac4c90326133207cc3252a56195c1328caf04ca1dc4a9583252dda05d49d493d92ab203e4c7a8c8a81f354ac13593a90ee20c9413296ed02ea4f64aac84210b324e7c4b1881b12ae23ec4ae890d11d2257c46c8a7b14ee122c3a886ef0c8e18f421e85710d821ecc32f86570eb2322c3c694352786160c07c815b05e212cc93f8c0502be0eb41a087a725d10bc60ba93a90ee254ac19282652dda4f64aac848b0b324e7c4ab88fb0ae2191c64594350b061ecc3c693c301f209ac2108a7b14ee0224a5c8bb905de0bc4b5c434184ca0c943c68a7b14ee1dc43ac87510aba1eb40928341027a0dec5dc812706e621341f5880d05e63012135c1752dda4ea43b8952b064a09949ec95590b324e7c323895d121a09aca5c93d5177109aea9596ed02ea4ea43b8832504ca4f64aac830914f629dc3a886ef0c8e18f421e85710cbe195c32e87a504d650d4645426b8d8216649cf895f11b2122c25a94ad01b24c5c304895711f61ecc2f684110afa160c9e1808901f20724409880f10ee23840f3851909b609acbc153d98c9632a20bad52b064a192c1328ca90c8e09941928757192e05d4b8f53a984ca4ea464b97a10da254ac192864b0c8e09943c1875119521bbc98e863d2b3214b439893d932163174247942aa7b3165c26486b329720aa45dc93d900063012c85d52b04ca5bb49cf895711f6624e8f58c8ab0271acc26457a1aa560c9432b8265195d5c7e602800329722ee29d4c75727515bb613287811969598e0a896b0aab3099461e94eb87f61714a6c47e18f121f829c7d38f17f9511e3258932a76f48ec94853a587c249ea953c3e1270d1f86b76955e8f8b1b943c4895f12ba255c48a890d23921c2c3d583fd2b4118b637098128b3f0f8cb3145418cae5e82132c541064a09943ef952b0f061dc43ac87570f8a4e941ee87e107c2167cc2f91e12a625ca42cb85232e5e4e7c5ff8bfd0cae18b22cfc3e30fc2) (ReplayFast.packedGroup 6 0x64a44e5951a87871dac35683c31c2264a420893bc8c0364cc3008d7507163844c9485f5034606b46c797971b4e34d404782a9019e376c05d883910e65edc5bd8b8b167e2e0c3bc8dc5267e5092bdbc76b0bea17ec3aa841106660cd4a1197b68c0364cc1c58e1102f21ab43b585f50d3a17dc2fd8755068e376c10d92010472486c1998dc51c8a2b3c5bd8b8b167e180499f593387160df4708592980a60154c9459319ade36043148d78ab87570c6cf592f82d6497ac96c37d325707946e059299aea0d1c6ed59238ef263d2c87c5f50bf2518421c590db21a36ba1c5c38b02f25354ae35439a87211bc2368e74a87350e4741590d9b3e18a46dc58ff894610e2c72c1ab059162fe234846f1cb55eee6e4964d1bbd50a62fb85fb2b0d0e2ec07838a96234ef493f438b962250a4747880707155d7660295bf97722e160018cb2871717ec2fa838b047a07ecb0494292b7e2024747438baeba1a743aa838b10122e12baecb85101205e41eb83a0ac5f09042a24ceb9d1e398c3018dd299d34af46dc4b85a85217d47478e631ba6180c6748cea963b33ac58e8b84aa371ab43b597baa6df17d42fb848126dd50a62fb8179048a17d4a14867a92234fc448896e88c1f11ac28d41798c1e05e4b17980f02f258243078e712a361c9c5838dd12eba17d465081e516c55d761eb8e44aa37603ca8d56cf8906524aa8dc5f50d3a05e4b0485f7311232846598ca9160e2d8c3c5951aac5f201cae9c6a50d3a1cbc3998e6b171309145c454938486259294ac5f50bee62fc58a47d78d3a1d543eb81930fa939c62fa85fb2eb92dc668a84ad1cb1197e14581870cbd2d1e6888e2b095638ca0bcc17916230dec2fa85f7196a32846548cb326824dc49b64af19a0636841368d9c934726944d193bc82f736246c584031b0505e6ae98e712f2e58bcc07860f0ed61d54578833702f600fc0c9818702f256dc588929517162b3c5b880b50b322d1a94ad80f1ce2574cbcb876b0eaa183cb178af1066e05ec0c38b11007e17ec2fc9295285a02bc0998032a52b17d42fb8b1516362c8c5908e098f16524a588c2670cbf502c1ed417b9ce21dac3aa860f301e58bcae98af1066e5e5c356869d053a0f6c0bd98e50cbe36841ff83eb2d9d05ee4d1817a95e35e5c35586ad0d3a01040c8818d02f256dc14e8e0916462c442cc929515e13826adb8e6b0d561a74c72865f1c12342439284cf1bfa12b461e465f8806197c6ce542d8ed21ab43b5869d0bf617e414e818d015e061ca1655d3b01e183cae998feb2171c9c71055d38c1e0b74738962f0ed61d54c8583db08220cdc0c1811f031a574ac85d62f281629e49de58ff9c8a1c9c72458e59bda37041368d0cb1af08a41168dbe9ce3603c7388b832b9256e2738c60f0bea17ec7389797301e17d42fd978307a60c0cadc52e78bea17ec021823b25ce07eac6ad3bd078962fe590864b1635622e2fa8ca0b0bb11e4ae3582d8eba1dac3b185f70eaa11cc9af580f8bea32842fb97f39952192c6595331a6624d02bead3cb07b55eee9de83c2a8e71d743b58373055251caae9d7bb26b54af6ae98d9c9ce308ec16e81fa89ff13fc916491399e2079459140b18d561a7405841798bf617e40bc460f8bea32846598caf257a2024b048e710c1e0dec2fb86b90eea244c65486e30f165522be1c5f50bee19d4be18cae8c1f17d42fb86750c1d382e6e98e0b04da348abdecdd31c420c2c6b355bd8bea17dc03d80790cf109ae2fb85f904d54af6c218e718bee56f2489c2d1160d183e6578e710c1e5ef42d5869d195e183c73897bd0eaa1f742fa85f707ae244a0bcc179257956e6adc8db8af8717dc74795bdab7a33a62fa85f719d15ef62fa85f710123a3c6e997bd1cc6180c674cce919dd5ef6ae3847900f6020473e82e72f431c1c705572f991631742d88c969ce35824404860f170239c4b1780fd008238847358e491b760a2c1ff8e55035a068c9ad4e718eba1ab43b5869d06e651cc154829b031a0a725c0c76b0eaa0cdc2fa85f71d1e374c7108d6706162e02307c33d0eba1dac3b185f50bee17ec3aa972f03fa0cec0ff80812c124d7c4048e8f1c4237a47388b81072218a4307572f8bea17ecb9797a1047607ecb0488091c915eee3ae876b055e0aac1b857b781fa4d6abd0d72f2f2f58cc6d3572f995e17d42fb972f2f060f4c7478e0b05a25fcabc1c5f50bf60a14baec23b03f521ae29c886aac5736e4b158da0ae9f0d9c1624b1d83ca2c72ba0c39119555cbe1eb8808ae3f373c3018e5cadeb1aac2fa869d0bf211e4b76c4cf087158c60829630ad9f384c6fa84031b512e26240896497032e245bd864b17014b8e23f92e2a8af515c4ae56bb8d7649c2b5cc6c92cc1244e5b18ca9160e32bc4898ca0ace71a6cb39401588fa0052b45d4170f994e8629c93a0ad031b1c3b9864d2ac24a72ab5cf4109be46828d3c7732ad53d1e8d891a709b23d1a959c6f300ae014424792b2a3af1e2c8eb55598dda6352a95c6f70f3a5eb2a76c06900da15ba275c6f30d4213ac39654ad88ea11fc28147c58d761dcc3e29660a8d7010cb45531388ea5a04ac94a39947628e401944c7898e4c4c2d79298a6270fbc26340bda62602f2263c5a1098e308cc55944d97e216dc60544c787f6131aa15c5a12f8d131e2d78bff039305fc26387610eda)) (q (ReplayFast.packedGroup 6 0x50b41cc8df7044236b40a08e59266220ec4118839111e099c27e8e2b1a2a1aac34e8175030e51746c8963d1a6d309e25680ac89fb17d42fd826704da51946e443999b5a0e6469b84fd1a2a021c91b826b1bbe50b4026883b1ce600e40a08c271b92087c38e44fd873234dc1358ddf285a013441d80390bea17eca118dc9043e38ac0c38d91011e36b40a084fc92271aac34e828b03261324a2e439984d6377ca168913107636b40a08dc9043e0abc7268399067a0d2c6bb9259829e5db2489c051048248dc73985f50bf6010cad881fb28460c241338d152942582c09c8d912c6235da135c83b1cb209ac06f80d31bee0aac69b483b88b64d9a135c26b28520d746bb81390cf20cf401c92a910a2587a135c5f50bf6244c428883b24b237dc1558d372d6602fc68a84d509b2508c72b8dc904d608ac73052598bea089c6e4925906754a5619e961ea46f213491b8913922650a291bc0391bbe013494a8d77027248dc9de881f284250b6a8d8e58a8434a546bb80f12842213423f8473285a396aa8dc0dd1b59508694a8d77109a03c43ae876b0ec617dc3aa94211cb64d7ca16d6591cad508694a8d77109a20b472a85d51cbd4ef62fb85f908b64d9c5c48e6108c6115472b53678bea17dc9de5295a6ce4a546fb53c1819a5aca9b3d3671c9a1a9435682cb035a0b0a9ded6752c094d9e1ee86a50d5a4a5416053318bea17dc38187070cea398294ac14f2eda4a546ef52eb81ba070294ac33d10f648dc10281c51b9256c492cc3211c5548de11082251bee48dc7304e558bee17e42a885591cb663f472b491386ba0cf4b0f8d7691f30134112881e8cf301340258ddf06ba35da050c0a1028e36b2050ce55014219e4111804d0bea17ec1cc8e712846099c68a8037103e20547398879040a00340534399809a3724b0381c526cd028633c83990082088c02686ab0d5a17d42fd8347068635dc726805301fa497c0d681a3014236b469b8d912846051c47c963d2c0e4f0233cc6791cc523e6067961c87330dec44f83991ab6372418581c5028657e4111804d1caa0e1c7318679102a0194975887911f2099c10389131cc218a472b942108ea15b472d46798bea17dc22d92590cf2398292cc45b08c6508472b489f8ed61d54bc1833517050e666ad81432bf2088c101804d1b920714185820510f621e4438889f2f760e6472a9237102a1974730411381e2044a91bc5f50bee586c7314e559caa37dc6d683ff019e58747264e5581b636b233cc2430e4e19e2613ce7104ce029a5c0c0870bee17e4b36969f1cb2135426f82c71cad2c6e0778d9101e603dc6ad8d7700822c5e029935a962b088c1a38204917322e493c46018d4a1ab4ba786009553033c06d8d2e934758e470843c38dca1ba458b43bd8c961924655438b9ae203f46a9417987862c541de817907160f7c59f837d13462c6c6f684011b450ef61e183dd0d5a1dac91b4179877a0f0c1ee81790d4a1ab42fb8aa924020b0473882dd10125f0a58dc5f518420ef461387790d8217dc5fe82cb05ba308c32486e30e1649643c04aa987161dac3aa833708220f0c1ee81790d4a1ab458d805525ca2aa41624b1b87161dac3aa833708220f0c1ee86a50d5a0b240288aa9823e272e062925e93472ba42fa8c21071617ec0ff992b167d0ef6b048b1b077a0f5c58d838b0ed6268c4e58b11167d268e2fd96090bea07fc58d8b810d5a1dac1e183dd078a2c541c58aa9325a268a554c5f515522c425c0cb15071617d4610992d15d10ef658a83c307ba0e2c356876b0bea17ec1de8c2115d22e040ff992d167d2e0635286ad0ed61d54c0083331ce20b0258ece1d0686379a58dc3c307be2c560bc8bb8955735542018d52878705e41e18bb892271c9c9de43c387862c5458e8b1b12265f0c16e978307161dac3aa83db066e060c0c6811f082217d472a8aab2c4d2c764898b1b07865e0c1c58b1d170201045884b1d9636524c03a8b1092272c6c1e182cb162a2c749988405116a205c404838b2f0637042fa872705ba387494a83c916c6477c489533187862c741be942ca5cb17dc2fd823504352c46588805525c94c9eae18da2a5cb1a9435683ef25ca2c4258ecb1b05962c542fa932716c632d458e8ca0a64f2c5440483c316365e0c1c5876b0eaa0cdc2088b150bea1c9c16e8aab023e060c0c6935b301e4c9a555caab157a28444d28779267d2c761be933096370e2c0bc86a50ed21ab43b585fb0bf24be458d89cb301e2c74a8d82c3034e03140d68033021e047c5b1551b82f20e2c30095b8a85b0f245b14b118ed62c424e5c41113952c6e58d8309071605e4ba9980f1c392c6e0bc8647163a0fbc58d533b808217ec2fc809b01fe00ca58ec6a50d5a0b043008e5296370c2458a83c307b60df435686a525f20e2c0bc869d1c263874ae48601053a0b0c01f81ad28592c561e183d707164ceca8d95bd162a201c7354b15ac1217d458a85f716360e2c2fd81ff1b822c7432486751c3956f6b0485f5162a17dc58d838b0bf607fc6e095bd163a19249de8e1cab7b0e2cc85960907164a5470e551b8bea58241c585fb03fe2d8cc96988aa77b56f4baa533b82f25d4a300c5f70bf608e410d43c38716384471283c30eaa58241c581790ed65d4c1998e712f2d0f0e1c58e11325218041e1933b2a350f0e1c583c31c22) (q (ReplayFast.packedGroup 6 0x353a5b9cb7316fe06bc2f14b7f80a20284022869d1636125492f80ef0ed61d542fd85f52b8e0204355939703f60cdcb7a883b28721da4087818726722dfc2b68e831aca21ccb294b7f898a1a9434e8731055e268a5b9c0a1098a1aac2fa869d0bf210e4267818d134606cc2f148739d0658dc736456d8bee2dcc5bf83bd0cae2df227fc0f71365131626280a10bea17e469496cd30ba36e472b8d9d045600ec02880450bee17ec6d8846d0ada5b746d984ff1b4258ac72c80df1b2221ccb488d6b01fa497c0498af11b3e08dcb0a4d9f9b3e509418492309b23037c47085f50bf263fc28d44ff8ada5b746d98db11b72014402285f50bee17ec2fc82ab1b3e364406c8d032bf6024c01980fd1ad636a46d194730f4e0d1c5e885e309fe64326d4c56d00a217e46d88d9101b2340cb6e85f52bf60aac07187d70d5a1dac2fb8241244611c4c8685e30b8a06cc0bc8da9078a396e1f08bfc9b23395c6ce82ab1b3e15b4b6e8db30fae36e46d8846d045600ec02880450bf617e46c88d03012600cc07780fd1ad604fc72d4d919b3e01346c18db91b6211b46ce822b007617d42fc80891b22207c73993d708713646b6e8db3029604fc6d18d6b24620c8c6d3456d9b7236c42368d4d0ada340c06c8d911cbe050c0a28da3316a36ca72fce571b3a0aac6cf804d1b7208ac01d80450bea17e440f8e731cbe360cc7f96aa9cbf0aac6cf80510bf617e404d9631006635ac0778e5baa3a0d2c1578da89b2336c42b68d0301b235346dc846d1cae3674115803b00a2011435286ad0d3a58ac3988af1053a26546c896311ad604e42fa85f931fe47026c8c9951a0635346c1960b105e3644411456d9a9a15b46c8c1451cb515b602885f90bf60114049803301de35346d88db91cae36742fa856d01be36841558d9f038a397472f8117107e21e4a7c8d909cbf0c24c0a95ac9cbb1da43b58b71021d15b62fc85f5087236e472b8d9d045600ec6d8846d1cba4aa447a882311c2128cb6e846d0bea17dc6d9851b2c4a15b272ec5f5009e364272dd6dd1b6539666d18db90f4e396272bcdb91cae368c118985d1b6211b42fa85fb0bf25b746d9814b0f4e3964a118e711a06099c21c959901b2128c6d7804f23813966352869d2c561cc46554e579b7261746d885f50bf617e411e95b12bee07ec18483211a9a5b746d981451caa57ec01c826708da1ab434e8d03053e0364a5088f90556367a72ac6ab272e2c6a715c2452445372619695c896ff17dc5bf8b729ab71a942fa869d0bee19d4a498732898b02846ad84c49b5b39ec26c8e6c9b270f940bc4d5b8bee13549168daf09b2356a262c0a10bea13146c8d5991b5d35fe0b4992e9aef20c405344c5814213146ad434f82720d3a41ec87f1079216e2ba855910b534de2fa85f71a6d356ec2e8db09a6f1ca48f94b1786ba50a2262c0a1162e36d406985f50bf210e425184c528ee340a5c0ce7f0aa635f258bc45f01422c5c5c04d15808a17d42fd85f900da020423e847b006607ec6cc8d9301de36140a2822b10492e066c18b7101a6340c04384ad2fbe02a25b8c1871b4d2c6e2fa85f908712c5e2fa85f931fe117c069851511ba20d4a6b49df8d821de493d49cb9d1e5e8473e483b8bea5662419c34713bd197e6bf865f0a9a15446bc465f9cce15646bd44db80a6041426d40a1814238ac6c84167a8fa029a050cdc90cbe397468a80a102b62c6c69b808f02ce397c2ba8b812aea058a0b3cd15014234dc0b3865f1cba1754af98e5916e2395c33cc4d92dc102860b380a11cbe175c73140a18cf23964a8d88331aee395402880a11ab64cec6c896a91b5920ce33c8e5900a202846ad81670cbe397402080fd035e497c72f8085012634545b880d9015220cc472967d2be6395a33cc1670bc2398a0b3c0a11ab620ec7158dad0142356c0208d1501aa059c6bb80fd162e02846ad8dad1a2a03540b38d7701fa010402889ca82cf38ac6c881671b5a396c33c96a89c5702846ad81831c55059e72d8dad0292197c72e80a11ab6396406e92371b221f5c0c08d371a2a2dc40b3811aa46f36b472c80dd0cbe178c72d81490bee17e40e0885f106a170c22c8e5729ae34dc0d78d770aa65aa233cc5530cf1480e06a96a89cc301ac03689649c9b01449e44e1597fa30342218bf29bef03f492f4ddf8e4a19d26e4c0a11ab620ee0c68e2a8faf014499d4679b05a395a32fc0a11ab6064471544db8bf617e401f84da8733033cb1e41758112035c05340a19b5a05d470a83ff080639346fb82a90142377a135c841021905d6731826b1bee36b406d8141073205d42fb92030bc2398411798bf069e20946bb840101de053c09a835b1c9913f614e83da84d709ac27e8d15030e38aa27ec175246e39cc33c865f1a6e021c27e80a68cbf197c1359237108236b40a0811701e206846bb465f8cbe19e606a8dac8cbf0c2491b8e730cbe029c00592b5246e210409b81148cbf05d427ec2670cbd09ae6d68d9104d634540ba92371ce6583413384fd1bee197e12080eb05ce1cac731426b9b2203cc1cc8175246e21046d68141022e0c24ad88dc9277a09ac113822b1bee4dbc7304399809a19e4a148dde84d705d46c880f3246e21046d68141022e0c24715826b1bee246c39583a10fae197a135c0391b5a050406d871c82eb00e41358ddf009a) (ReplayFast.packedGroup 6 0xd1c5e6432588fe142c05080cf003660b469c840f0716214c6a185fb0bea508c6958603007e017c065875d0bee014c0a892e1010634c411a8d2d0c5231bc02e88c92f62128c29a85d5064a23546a081790b6e112202ec1c500be017443f887711860824b2683810ccd142e01f801b0bf60e2c2fa9423019e34acc1688d100a6135469c80a110a6350c301805f01961dac3aa8521119e34b411a8b17010634c40a6850b1a49233e050840f0c06233c27b48d189aa033c69c80a10716214c6a186030bea17dc69388d100da11fc69e8553198218a469682a91afe06d2468c0cf1a4e0284207838b10a6350c301805f11a234f42a98445119f233c45f842891a3033c69380a10c060e2c02e80cb0bea17dc2ca8d2d09ee18a446a8a9d10fe4b84a3f8d308b2b015497292e128e5131602d805f098910ae27982c68037006c028803f012605a492f401b80a200fc049925f07160aac42985fb0bea508c02c875d0ed617dc00d80c9055e24ec55482c70b2a06bc21597c11b7a372c6e381790c52396a2cac0ef01421aac3b4876b0bee35a40878d6d1ade35e4c98818f038a103ca7c8bfd0b26234443d42c78bee17e4163442b81422aa4301809301920e2c01f82ab0eba1da43b585f50bee1d545b981af0b2a5f04c1681790856358c6a88b1d1ab910ae3ae97c102f21dac3aa87690b2a028430182ab0bea17dc2158e411bb638bc58ecc5f0c52334a215c0a10c06014401f809324be03bc02d805f01960a2c05b84a3299e10ac0504aa98716024c157801b00a200fc92f80ef0556214c2fd85f52846016c02e8d811bce37447298b731aca3a3c3958aa9022e20fc422887910ea0ddca128b1d04ce58ba554c5fb0bea508cae0891b1c892346050803d0bea17dc0e28603101a057c6694853890234da262c4c50251006e1c5809300a200fc92f87690ed6049408782af10a603bc1c582ab00a2016c0658127305a006c1a583471c9e384cb2c824102a64b8c728401b81de37746f083452cb2375c6f182410035214e1c582af031a014415585fb0bea508c02e885310fe23446ed85fb0bea508c01f805d01960d2c1a38dc71c260714120936f02a6081c0418e5308e618a472748d190fe376c1bb8dc48203040409344c590a22344222438b81b62aa4262838b024a014401f809324be1da43b58d531bea069c087818d1be1354eb1a8d71031a354a6b8c1250ed21dac08898448717014401f809324be1d743b4876b0eaa0e2c6b884db035e36242ca8e05013220fc42b8d9f1c0615d40b28133035a2eb41ef8df49b3f064cb1a81ad1be9362e2fa85f71bbd361606a8099281e5aaa6a7c0f32c89352e22f92a883c3118c95440a181425b740f0460d8c1a207a69dca4f162e573221cc0f3104907860f080a10bea17e42d484389a5f00341024b87848a4aba5c0c2310456385cafb8dcc96ff17d42fb86570c9a2a725b9c0531bed078605085f50bf25b340f04b1b843e37520f0c0a130ba0782262c0db01aa3422238c149027635ea0f0c4c5014250e46d48d8b03c236445b98b7f1a7a34ac6cf8149007608ac03288e51a7636a472a85f50bf2571c03d84710872128c28d85150e060b9c58d4b7f898a028402285f50d3a17ec2fc8b7f0292585c09d8d7b01fa014c019849508712dfe5b984c5014236a46c581e11b2250e40228d4b16fe4c9411580551afe36125bfc0a11b52362c5bf80490e3a13125bfc03b16fe353c0c08d8496e713140f08d910142350c74181490382217c41a95c7017e11c46d64b1b8e0e34bc26c8dfa94a70b241ae81b4949f013c0268de090772e0473441e18bc60784319c5c502f107860f086330bee3292319c5e30b5e07842fa92bf12d2205c3199341193918ce2f185af0c66028495f896d14a64c5c6d480512b8e01fc52781e1008a362c35587690ed61a742fd85f90eaa20ec58d84cf092a00cc5b9811f0672061c0d7810e96e72c7cb7f984f170d2c6e58d80a094a73954050483b814236a4ae3807f149e17d467641e18c66028441d85eb2b8e01fc6d48d8b0d5617d42fc8439272e178c2d781e0949f643c1d441e18bf202842fa8439098a1a9434e85f70eaa293c52d8a5715fe32640f0962519461cc4a9c8805194e0abc1d48179282a4f445fe41e1a8723a0c73d8dd102920374a7a81e11045293e2fc80a10bea10e41bd9439098a17dc5b98a53149e2bf472b8c9b2c4a3a0c73d814901ba53d447988230ace4c9458b88729caf395c2fa87552a72201464f81790dd2091a72bc5f50eaa1afc3648c9b2a72327a5b9c775271a1b1436086b9160a201c5804633814236a46c58b730c6536a604095c69b171aac2fa85fb0bf207ec9cb84388c6713146c88d8b287202843198d431a6234ac118803b0e3a367e027883b1a7118ce26286331b17052468ac1471c3118ce31984c51b2250e405086ab0bea1a742fc8d4b1a2a0604b764d4f807600dc6824d4b9b3a131268ac0491b32362c6c2823100761c72319c4c51b2250e405086ab0bea1a742fd8b1b2c2e133c9cb84952b8e01b404081fb0c6601246ce8d9f1a9e34546a54d4f96fe1a740508b1b092a011492f80ef0d56133c2628d91030e353cac68d589b3f4ce40c395d49b3b5f4cb1e46338ed61d5419b8d431a7a34c469286331a55364606e962c9a9f207c99289a3055258ca5bfc0390076)))) (q (q (ReplayFast.packedGroup 6 0xf0401f8a690ee61e24038806f00e601d49ca895d12ae24348e48035003a626c95f80430c8e233c3d5404380860114a5c8aad15361b3430d4035878200fc53480410ee64e544b1881b12ba243497a86c90f1200d40ce83cf070e0f8cb6a93d530d249ec203846f029208bc167866506a624240258064879f010c02289e313d21b3430d94df0c8e292c3d5419d80e601c41d383c1007e29a40208773272a255c8e482670f861f7c03787030dca0b44b98880905ce597c86e89d1075a292a020ca69007e0f040218045130e4cac53087c50c8e195cbec8a50807f00fc5388999007e29c402083cf130d01065388aa9007e010449d897e80830f0407d8cff14a100fe53883c10fa62954534803f19f61f4c52a8a6900e601c401f83090752079402180410722425a020c3d113f500fe01f8a2328c2271201fc411123626b401f92b9135500fe1e0878900e201bc020803f00e601d407d83e1134e00743f3896923b624c40ad85ad033910463ba83c10f1201c4037807300ea344c4d683cb13e603ec1f089d5003a0bd43f3841112d60dec48687ab26da287a689cd1328c20f444d54d13878203ec67fccff13b129565548a50943f191ca5c8a1e8fa729c452a8aa9078201c401f8043008a01ccb8e8a6914a227643ba80fb13f60eb44da83a507020f8cb818a612656261c0f28eaf2136425c85084af0fa6427252aca5514d1244e3ba83c10f12244a67fc77507821e24039807100de01d400e88cf07c21f9c4b5890d12271eac9b68647122529565548a51078224ecc188a55130e27ec4da8cfb87c257624ccc93b13310dce1b982a906e9334e245859926f13306025930c875b0bdc1d649c983ca272261fc5ed25e52dc635d87ca94f31b1c83f4a598956046a48dc91b2e1d292e1c38391134d291680d907b0c06418a1e0c3c114f111560a38f7887830f0422a815b252e29a44fd85c52f1e27641778803100a29c4530877307be4fb2515c0c92c26556a22ad29707821152489d4b914b111561fd89fb08aa5f744ec48cf86f60e444da82f50821115653480710082010c039833d0f1e0e1c17783df074e42647ba8fff08aa29c4c4a877330ee051499f889b129652641a68847043e636222aca6900e601d44008aa914c2294433f8657225d0f0653c83f12e6e2764534816d04be0f041e2875905d20bdc4da8777070e010c02291d307a2261c538939512ba2254486830f2daa0794323861d14a10f3e1e7891282fb121cc5e4167810e03340b396b2803b16bcbc788cf010629e451588cf0106007452585b31489007606483f5003a16bca98817d08aa52e410c8b712ab528ae61f88cf010628ac2db8a44987f233c04185af2f1e29e25e6d3710f61221644293f096e30afc12a872905cd2c761f0927895531dfcb734a5587ae246a456c8ad2dd124ee1ec8912923703e417a98669227095436e960e91a3015402886b30d4e0b22467c05100a616bc1fa81bc90bb03e495793b305ce1b3433898788b2b03942ca47d784da55420bbc177060a49fa2cac47309e614d2285d50709ef520413b442b89e64e021c5c0d302050dfe1bf918d09b2461a1bfc4df09ba461200dc017003635aa02dc4ef058d006e00d801700b606346d3405b80360e2c02d801b002e028420f87690ed617d42fd810f00b234a406980d11b62368423f942310a633a4065801b007e165400b8d4d0bea295408e92e1264d016e1bf801700b636cc6a68d2901e2034c08a8db1107e60b442596591b5d0e2e00b8b7086ff006c00b8e5d00b300fc2fd85f91c99006e00d80d7019a005c050841f0d561a742fb805906fe60b42ed85d51ad634a46d08daf1b6a36dc42982ab0ab212bcc8684d1187d016600d801700b20e2c6d98d6b01ae033400b805b00be02846948da11b5e214c155840f0aa66434ace84488717006c1bfc0d9002e36c202cc01b01b2005cc168db08037340c00bc05f01420354067838b0036580467d885305563484683842b1a2e103c314801719fe016468080f706fe1124a6e95d086ff10ac68b85590aa6347c2ea8d1a80b302842158d17081e1f5c0d48cfd1a3e15641bf882c802f035400d838b2c02214c69080cf19f60aac683842b1a2e18a402c80512c62005a02cc0a10bea17dc0218a9b0c06341200bc01700822dcc00d80d5019e031467d401781aa006c680838b019e33ec1558d072c02214c690842b1a2e18a402880a10eba1a94356876b0bea17dc0ca97831a0a180c00b8a9b055e497c68983c517fa06bc09987ff1b262f3200bc01b01aa0e2c0678cfb0556341c68281c5014258044298d2119fa03cc2158d170c52103c02c805f007a021400b881111ae21740d784f70892058c2d88d1e8037037400d838b0142364420f89131c650c962a88128803717ec1c585f52846033c05088530036350c6958603305a34e428583251a7a234402a92e505520cf448d8b171a62233c3d38c730886330a48dcd3d1a72028469394e51a4a56a40da48d1819e006c192982d1a7202841c588531a8617ec2fa94231a56180c6968629119e09042fd85f528461a94356876b0eaa3514395891b2c5e50dcb0482c907ee2022467cd3d1a8617d42fb8d310f4e3392192c0cf003660b469c80a10716214c6a185fb0bea508c6958603007e032c2fb847f064a349c2ca8d2d0c522a7497094731a62) (q (ReplayFast.packedGroup 6 0x1296176877b09494cfe48698f8a67703e49d85331aa661c1c83041d783ae086a995c69d0fa94c9e17682ef16652eee3ca87910f262eea986c0e301054c2e24786f90a0d4c26029805506dd4bee02a82390105149629c8af88a43149429080828a1b1a8434d805100ae143280acffb20261c1c80a52f38192567a442cb63160e221460252e383420652970c6a30d365d42968c203069b1e541a64307805e00c41834b3f96760bac5c944bd97320bac59f42f781f20bdc1e584bca59b1decc2d52a58f1263e2935c2ed07610a8e15187828a931e3448f890d27d218ac2a487a891971dd4465890d0c0e1eac0ed837b06650e061c0878f0f59129e372824d05a20f84b2f91c128e224d4253526987c61e541778cff28da255c3e5506b9d5a41ac255907ca4cf0fd435984970426556a931c66b0c2d113e10c844ea3bb0f8492891dd2819497ea2a8c9ca47f0c840fc5237848208f414c46f18d9e1bc4400872ca46700dc06b92a8a45b1af448a84a7124948a62d293ac9147122c37288a32e0e25b2909c68f0d166242908c0f702c5482617a833282030884a6988390176002c0068100864b03dc19251f389ba02fa8f1c0cd2fa64f028e9c0c9036d113e37c96c7089e03241fa82c904c2097417f803302665efa8e2c23b0665470e3a683b2a383093437282d130de5d128c6d7e1106d462624592430b3255ba8c3c121066d096e04b80b6842308443379854818f096c057816b018d43ce02697c906ed3b3e31a920099971edc6654ec3806e00f47688ec30f4e3b3a84ec48b26f1229e36388a68a3f16a428f508da16242ac314908ca1371ba44515099806e00ec168826e9db703a429a4e9f9d3e3b6c2a98ed4a12f11e429a507f8a6617aa4aac3e124a225a48ed88170f921cfc4aa4d7f8d8235fc9cf50638dea1cb2830c58b24c64972475c6e9088616dc475505db1c259a281ed2292ec1229e01b803d0916166425a4275849a0bb401b803b00724a841f088a9114e221c44a8275062a1ce4a364d7fa61600ec01e87790c11007600e8d7e96e700745b94fff803a4b8a7ccc01d2c612c4600e8b109ef300749d44f31803a4712297c01d0a5d3cbe00e92d09e5b00749e942ff803a0bfa774c01d2f893abe00e97169cc700748f14e5f803a4a9272ec01d2e15396e00e957e85f7007417d4e59803a5c6272bc01d25f5395600e96d89ca70074a444e51803a5602727c01d2b49393600e92e08c6300743184587803a161a719c01d24d1385e00e94189c2700749a74e05803a4d726fdc01d26b537de00e91c2892f007424b4df5803a499a6f0c01d24bd1a1600e86849bbf00749084ddd803a484a6eac01d241100ce00e8032810700740414dd19d9209b485344a1813e12826e5c9451a5a25226e3c01d08fe4b320fac0810982599c0fa843a90d71bac4354aad809e2ab2055c227015536b606a96e49b5316c491f481d8f662072178c03b05e10d0635c83408aff1e4c2bf4d9f8f1e638a6cec77b2ab90e2e024838a913b1b0444e4d1b8ef64cba384c6a70e11243e3b9890e89a71dd468d43f38272134a1bbc21f06ed07261f981c89b2703e4c144d9181f24ed26bcc0f9274d35c607c952e866703e4199433981f20ce219ac0f906691e1607c87849adb03e4a534d5d81f24dca6a9c7773055352e36898de9a871b349ee47478eee1d1a48cc7751231350606a968492cf03e44b34d3d8d9a5b2a69bc777305d06fe0b781be9a631afcaa24d2d8eee54ea695c77326c934a63bb93ee9a4f41748794d1f8f125c0268dc7892e05344e3ba926a99ff0f8cb924cfb8826523a66dc8052ffd0dfebe9966c800f12acb1f882f0152001c007837e987f105cb6646118c2218dc9af461181f21842556c0dd1a9524462558910955341541ff91269537205c8ed82ed29761a241d844a58f261292538c01d0d5a6352534c3d10ad5298634d86a10a0d295602b805100a63ba426c8f9894a303c409c94fa94974934ad381f894471b54a5a4a1f8292051c3d6451f8a3e1b4424784c9083e0284949450b838a142a19bc0f9066d27ee07c923093e719bc91949e9803a5a9a0f4c5592d5102ae13680ab001a07a2306c0370c19278e0678d4e93b3033c6ce49d5844e0dda4e8c40f08ba10a24e2c03701b220824dac1c52c9a192c10449ad88ca00f406e8147103d26ae2079692934f0554b61499980f601e433e4987a9d25324265829d0c26593a4bfc7890f22336a49dc7731925246e3b9877b16bd244606a96aa912f1194236918889131b9c48a88db0a221222442cca105da22141d58ca103ca191c44b889123ea5ba4b9494b92fe5225eaa18cb2910b1df41268885112e0ff44884913922641841fe90489227100cc0f48cf827e04a23e9c8ab259620644b185830d0e1f2a208d03f1df6136481e43cf803a014c98443c181a6136405f43adab264c4c279810509de06ea1bfc03d095611949bb43538ef662ca1a7c5390b050b3e486877707225eba0cec77d27bd01d61bf8f2f1e62135c79640738f121eb2038c2eb187d01be1f182d123965cc2022d1cb0fd1010e372870a80831b94932403f80960d3a01ac6e524ca495cb98401d878200fc53487730082007401a89d901f627ec1d689b523be07941c082eb2a4100d600e8a69006a257448688cf122500d601f80410d925984534401d8082) (ReplayFast.packedGroup 6 0x1f7c3f998270c7213ec3fa47f3abce1fcc48584fb08ad20ae7a587f3221a07044318fd110451fce7a58f5d148a2d9486b90688c37175cbe044158f7a186c23d8433082a1bfc9c6407780f601dc2b7427f900617842ee906d0fe609fc241912c8fe71e1436c94e9099610c430a856f053a05547ba427f900641b43c286d90bba175c3ab858f01f2178413387bd032e055491881230ade562422d847b2bda186c13f82851d2a44bc3f986b526a614144158eb70382218c75382b91d5342cc7d288229d4f00f401b8ea690573a549128b6502123aa44158f8f0e0e408c254804b298a3a8a897c5d721ed44b6c69856ea1b3120c33e907980fa15ba836d06d0bba175c3f883d3032e48c40dc506d8bba1ef4836507782ae5d7cb4d506d87a640f40cb4f5982a24f72768d0d91a4e10048964ecd9d9a3b44847822b21b52d96a3f9076948b29148368f5920f23e6c2ac8b64a10f090c8d45083abe64d7283dc36704353b5e06a8ed69d571a849df4109a10e3aac83d9083021241ca894c69b31053d368dd93dc9887195c3268c429e973d347a54f0388ea115a149c27f0525242e7f6907b21063c0c4859086a1ef536437f978f314d2e9e1be8ba6a1af12a4839965d1fd918e63de9779304e529c31c47b18dbe133a3d7c7af0e721ec2566c24d2be12076126881c957f0b445668387157d42f67d8911b069642f2844c6a12d69419e7d59058a0cb11a423191849f573eac88e501d8282051c7bb4feba0b2435c201840122513dd60cb828b03313d667f58f589ecf3dd47b3501b8d765584a5e4feba07e0c2c80d4439828210e27cfcb8304760a149c1876e82133e7c25681089d3700e401e80371d353fa6b6294a9299d3eee0b6816907b607bc0194e99a03a3a5674a8e9899cb339444b919f08ba463a7d5c3ff22993d4e09d81471f753d2e9868f4b027a3d4a7cbd0f70802100c89741098ab2042275bceb729e93b3676894d29d6f04ec0a38fab0e0e3eea753cecd1d6d20ae7f48ea720ce3e5c41590649d5342247f590771d5220ac7cd4e9581b63a5274cce9501be035c7544ce9807200ec01b8e9895e333a45788afc912f117c44b4ce58cb219843278ce4a9f71a8cc0954f58276051c7da54df821e378221fc0dd009604ec081843e9f1f3e3c3838f9ea8ff40c43839082a4331fbcc88403f807e3d72829c70720a6408a01fd219244a51fc01f54bb81ba0704431886510462ab444b4fa580963e92886c0db01ba4432a1ec0db28793d767ae8f58a7a750b4a1e501da7a640729f6c0dd019e3c7a7bac40308023dd27a6c1411e994f4e9e9906d1f363d649f6907aa7a71c1c9e9542d81be50b2768c22f044e08b4a5d909e9d9b3b443838ecca9a752ec8494fd1809e012c7e853d3a7a6117c83954cf8bf61dbaa5dc21d2b3642ca849c2290462424a7aecf510e0e3d72a3fc50f27a61c1ca3f5023a0461c1c82354a7883211420b9c173006500fe90c803f1f353e96027804d1f49528643881ea9ecb015411a80829ec33d947be822b1ec13d9611482311ec952662a8934ea9271ac4164548f8d46097412a93cea91300e4b014455a6ca115280ecf51203a40d4112947e9e8303747a0530d8286050409c8f90a35301449864f6b86960472780c77927753ae675c91b308c6468275cc46d08be46a274ace9501aa037475c4e959d4603648164e939d2a3c0406c80d31d253c0675480cd1e013a5606a80dd019e3a527b3cf6b1ecd435e86b83ff21e11fbe40487f10fde06e2a3fd02d206a3e3c236803ea1ef436c1ff90f69ed70ffc7b554778276478a7a6c14702763d32a39c3fb0379510e02880e101053d060678f40a87b510ca1e8f169d3b17140db8e9d037551b611d8241066d4f8e23c93e2a8cb437481b83ff21f1515678d90371ee6278c7fd53e381d24f8aa24d3410ef25122a1ccaef0a222bd2a1bc6fb2f5941f689f840320f950b60688f00a85319f4a958082a84b1304b37542181ee578a7edc1d724020ce274ec7bd2a121fc4a814c279d3a309c7ed4f8b9f165a547eb5419829e5adaa07c6570c922c62013c027016d4fc60a793e8a7df03c4095522b828248ac08c53ed88c600fa9f4c3cf073604d29f1c01923f54f7e2fd869d0ed64f3c19b41e1809e07829eec10502694f5e42089ac905703dc41553d39eba00fc7cf48c78da25e02004c141013210e44228009118e109285fc4a92cb9133634e86ab099942e607c831f0edd0a1e1439784a16742e4859822f044242fa859d0b92166089486d50b9844608c411690b8a7930d6cc544329810e0ca29ded4b3016d46b6a6189d0a32f08c4bfd4edd8bde19346e54ed9a37e5bc49c080312e712f363b98391179a5982769ced9232e3b742548ed2a32f12ac25691969db3464476c84af23594ed67a384dd09ae3cf27c4cee709b23e22003c465000d37466e890eea763090c6ea53a9870e01ba537c24d0d9229bc1d853a781f217dc3d0952ca73f09549c6c5f50db21ad29bbc24d0f49207624686e710394dce07c986ca6df1bec9f14fff80a23ffa140c45f2d1d074614081d103f14d9e1188039028652fa9b2c1450292052c7a9535d8d561a94283535b807257fa96fc14925bd074e30981d3187e1dba394c0e500a2055c4f442ad81d61ca4240853484f3073c156805508fa184c91082791bea59e29a7c0f12ba1))) (q (ReplayFast.packedGroup 6 0xdfa65eccbd269d3aa64668448867748841e9833a9d4f08ac11890b30676423a094c85f10c2212c739948d02513a7607b95d0883b1074265400781b2001a1bfc0dd06fd33560a08cd48a5f0f4c297486b8f6e21aa63dc5a118f52f0e1658bc288ab050422a4e9b8d82512225ed32709793a6606991f2864b052419244a78d7a129a4d5c45d1355397e2e097729cbb04e49f74e55845a424a702c0db2859372e10f968299d308f491f4a718ed629c2673c0511f3107262e581c88b031dfc2c04ce5807260424dac3f51cbd261e11289b48db31b644c3460d81aa183242ec24310b9335e3bd968a99ab03549f34cc38dc65a0265dc7bf1dd131ee3df8e5c98eb1acc72a4c65909620b2624c3d928b9310e3aa932a984f4bec16042c38d361a8c1614c17a1f23ebc1a290dc9227244ca3245098d561a94284445388ea114a608cfcf1fbe18a47d34bcd811e484220ed37508f61074c124ae98f0e1e243c5878d270a332256dcae900062b6a5e1c6a70d664be23f8cc430fe12dde63d8b770b6a16cc6324b77997631aa522ca4516ee317c60880fb17852dde63a8cd696cb494c92b8042948b31cc66185b119a9242e06e80db1fe9241e7a880f31fc5225e16d82d9010520aea87870c8feb1ae435f8afc8fe706349aa47f196ee311a3d8c47f0f611fbe9da956b1e8d1fb6a078afc807f00fc94b47b181ca14d22cdc59b219d0a0626b82808daf1aec3a087808943217c25083da8c7311fc265431f863e08fca54461b9c9e0ce230ac0cf01aa3a5a2cdc3471fa513ee87c8faf21763dac7b944bb9ff6276478d44a187564cd220ec4cb0db64dd42678491086d10563aa876b0ed238121fec199032e02d41ed431d8d366282159d43d27a5009eb7c96d1004e048a149c13b0e39040e06e81030952241c2cd427fa556058a0f7cf5f08063dfa0ebd08b206d074618e9382807f0fec0e8803f2b463d642e6988483a3178401f80c90b9a5e540db409f8db6133a01fc09f0bae00fc0c081ee807f175c04f81d101fe075c04f815503a203fc09187030bae01dc0c1830729da020c23d8483007e0b9c37f91bb20ee51cc0d387ff2a46523c87b41d1807e027c2eb88030bba4a0c0cd83db023e07440ebd78f3181074638187ef2f81027e01f80770e060c1c17394ed100617842ee85d703a20544041937d08f609fc0d681a12506027cbc7945d033241dca7d86ff07b6075c160427f860e53b403b81d102a2020c23d84830bc217742eb803f013e09fc9ee8f4d012a4b0cbb7427f82a2200c2ee928303760664a1983db01f24f7c74e409f83a205442ee85d7013e065a0e8c03f00ee1c0c18382e729da200c2f085dd0bae1ef414982b30dfe069c00e816d23765f04a6c90770ea21d8486c8f0304fe02540c381d084ff3a540cf83db0612075c8598e9924563d9a0e8c33503a2579c13f41d18dae1864be781d109750ace2eb94728527200c3819218820304f40804095812a02da0ebd20103ae0cda146d50327ee04d2145c69d0d561322084c3fd204900fe08480b5007d09ee3b5876929bd086e1ff9120807f00fc08481810bae07be10d81b92f1e042e07e98c0807f1c0c13d821b1006042c62485d70e061784084803f0ac25364af381ef04fe5af4bc78331251a16f460b828b051a339c5b08bb71912514c6e5428d979a2cacc4a8b36851730045af96f7176909fe8338f9720a640d2085c10b04371fc4c88410b8bae042437f810a83df175c10d410b8f7a1ffc3a89595304a1054a3d4109807e1bfc2f085dd0bae042c0aa95890ade120c23d937d03de03fc7a68123278e579c084821b1ea60fec1338fab2c7603740e088611ce6588c05684ad2329086ebc7907683df17740cd410b807e17740cf4101868e040201fc03f0eba186a01fc21b0306061ca76821b0bae17842ee8703007e1b7c3d8978b099611ec08581ef21b21e74a6c82a90e1107be2eb85dd0bc2086ca76803f099611ec08582850f62124421b990529ed042e26587b1092210dc36f94e90f7a0a7430a81ef1bea042c3f890f6807f1c0c01f827ba9d6436201fc5d704360c1c1e99239007e0a14bc78f59051a1ef413d86ff0d6a1054bec8f4b0bae17842ee8267322251cc064879d05563c0caf38fa519ca042413f80dd1dad09fe674871d03823d844308e732d2a309c7eb403f8436175c01f8151013f1bfc7a6403f8436027c13f87bd0dfe0a4c14585e11d2a17842eb86ff237641dc01f9473034e3e5a04fc21b07a6178474a827f1d36027c84441fda976419438e409f8d4e0c1ca7685d70bc246ec7ac907729d63d2c401816f0d4e46ec01f81c110c605a420e86b30d421ef4900809f0f0a3fa40fe87f1006206f425082b319ca3aa204fc6a7237648040e08863013e200c7dd84191d52225c8328f8a882b11ecbb44307810241e2145d3290db253acaf3427f8bae11ecc12939b08665da49e3978f079a0c1c12a86d90f7a0a749c686150fda1dba10dc7030436175cbcc90d8843709fc05a827f052e0a0c148828b1006175c2f085dd0f7a0f4c0c68415304a1e1430d87ed0fe21e743cf86b52bce41dc766821b00fe05447cb84fa84373d8c2b795890102116c31c8135005a086c3f9910d0fea1c740a08f668feb013c02690cc8fe73d745b29059208e41a47f69073028642fa31ccf63105513ee2eb85e10bba) (q (ReplayFast.packedGroup 6 0x58a29f3d40307b54f4e1488302a78708fc1994da3829605246d14dedb1ae37b26b5cdb3027e35aa6b7c04d009635ba9c9c227044236f282ec70120b9382e2379690964333ac7058afc95b72b6c5905041aa8241025eccbd907be30929b2c0f90ec20bd4a825217a42e300a8c9c6cd2e7145ae22f844727261462820c73529c61cca7cec45d08ce399a7c8cf911f6e3e748204145828a05247a850bd844a078285bc229046242c21a2c345217a3efc1a390c28adb610cbde856c9d5b18547538eac911b21f44464fa389be50fa1a2d0bd068a0d0c7d1429785060a5c35a4ec381a61374a1f454f8a9e45ac5af4ba796de2d4c2da975296a72d4c7c78ba694cf3b0c5334f5b809a42da28ac51508d6464a22ac45526ca3d6a7c8c1491f213d6e8208143028e3d6a8c9c46508da464a97bc3e30f2a4bdcaaa53bf87ea06e27c1cf831eaa05148264f83829205047c14fe19d4a3f8481253b5847e07e2917c46b245d45ae1c38b2a9f8b45ac2a98fc496a73e3c5a9454f86fa0e445da45478a8e153a90ec17f24394ca63c4839105da0f84aa694c0a61301ac03483a926110de63b6853708861e5c474891f06f13fc612687b92a950e063bb83809fdb1dccab44fc38a9a15647e14cb98efa0e4481a4c698a723fb2631cc690b6a16cc6314c6998d216dc65c48fd8a7223f2750cea11fe212ac7fa4b6fa6522cb41c38b6e99eb1e5c3c68cf4a6fb0fbc9be539f8f3601c2964c44311b6248427392c90b454e6e1f18baca44b110c4af922512b94ca61c89328a7070b7437a8350a6fb16fc94c40b98b621edc37580b8a6bb5ae457551f18b0a47c49445353828e5d9a99ac6e523b94cae64980fb17594ca65b7837d178d2f76246848b17b94aae36788070fa948462da92aa83e31a9c35983f503e25d6c1fa9723242142068409748a64f54dc38680a3090e5e9a0f8c3f503e24842961c807195d4aae24681c6a4df0bd419b515d87be457292bc7730f5148860a79504a4330f8c5c952018ee63002227c7a1089d479e3c5862b8dc61934bed862b040610f4515444fa86e113a8aec77322b936a68df9219280102e622185ef0a72479c6d49221120202e4124892124020b220e3c70f038e427a3e9c4b307c21f4c4a992351e5d485e65880fb176d02361bd808c95b32c7c07d8ad897532ea463c51f781f62e8a8b0d21708ad457617791f731293f068b0915d0aa23f020f8c1f12e454906c3f8c869e8f1bec7a3523f8ef22fea8fbd1f730ee152c44d8d9ea1e70b443a048938c9a1e2c2f787b90eee0e4417698f923865d1c4a5853d0a7e476c44983b7061e094c12890f2a44b24844748378a3871ddca9f4f2fa3865eca19fd749067e15221bcc3790b452c4658883ef320e23447975221891a49048f54a798ef629e290ecb1102ee0fbc949826324214866092941ea423127c24e88d10065436e8b68fc70aa245d27a6c3e321b5122635e8488984f0fd416e8f4d184d480610185a2a3e74d043e386c915f923f624688fca36b1dccab49410a3470ffc8424ed19da21cca8cac6f505ba5cb286dc77b2dad427e1f095bb0fd1258640c896116e13956965896316e10406554915681a3034408046a18d421a9c39644eb89d660f22c9ce550b26427c11390da9d4f18540668f048b2708bc75344cd8142107c26645878b0e164a8c7c4132cdd463611e81f8a30b1dac7388338a25f48dc14c912d864e0ea2886d39f04aa56d2339c6730ce2020a87bc4792ed1436635086a70e61435e9c0921d2c8d433636787da9b031b446c050bf85ea0cd238ad6f30e29424e894964ea11f1a8c35487308213412c0849038a1174f0c8774bcd979a55d4a1f4d0d81ba036c884460f91a6183a4d9c0f113652cfe6868b3ea0ef195c6ae4f91827e052c7c84fb7828e04ec7db5073a36a3f742a991a2a0df03dcb2c50218a721234ab9436fa04241ba03dc07b2a19023610c836e811702340458924a0db03e4a96506981d202527cec13d1f39419e3bc877b16b5341e3648d06a0cb1b245755059816603b2829c7752069411e3bb90358f1254443d550238eea1eaa7f6c6e5313216127f0c26d202d204e35d86e510253f7e3748a6f8d92204a38fd1db102e29ba38ac7150e3d3f5e07b918c8e3f1c7c074825a9fa3033cbe9943e9f9f0f843a74f99b0ea612442f4c2381f632ba60cc0a1083e374c6f497bd19d659325e5cbcb000630625eaccab1846000c5ea4ed18dde3e62561c30b04da2b0a693cd271da2410a7cccf993239346605084af095234627ddc6a50d3a356c3964fab87ea0dba7d4c78907c20bb4c7691cc9f4f055c95a4fa59fa63f843148fa8984f0954ad586f5184d1d2e364824d0e953e66241847f0e6918e623d86389f2f0284234845d1cd936162558d849f1f0e1c1c88b289f17083c1b74f6b8eee2d8233cc4ab0cf13d9e37492a685774b2c15d4f6180a2015c2824f5f860a0eec7964f5d85be0b8404142e385c60b940414f53a49631427a6c6f51e8f030c9f24d81a9921cc23e4d26f0f92255c47d91c9128d343617782ed1659341e3608afc9a0b028420f96051b7239ec69094791b0134066868d0119fa34142858d0683a308ec0e844cf8d725522158c2b1099d3ba608d947d27813b5e7ba979a9d9b1d6407c97d485631244bd542a5854a0ac435a47418d761d045b84eb7811e) (ReplayFast.packedGroup 6 0x3654a008439044e373a08fc0071cfe02842338d7d107626ca058c2a1305a016c15085d909fa18cc00380a1083e1aac2fa869d0bf219a429480b1030206346f0811f1c8119a62fb85f50cea57a428445158142107cb028007051617dc6dc8e7b1cda005c254840f186a30bc2128443117e237c28a46338bee17d433a805b01424fbc27e95e91d060a842ec8e8d305a39b4284840f0a9a128ca4b45099d1a1aac3b480070b1a3a0c736854d185e31fc2cc8c88854317dc2fa8675000e13f4af480a1083e0a2c2f18e7b095230ec61c8c370f8a18ca02dc669000e17ac13b853120fe1c0c2f2805b1bda1a942fa869d0bf60074284819b0ec61cbc52798af28460a823b1c85317124d52284c0070bd61c0c2f2805b1bda1a9434e85090e5e293c6e297830541142600385090bd519a600385eb04ee14b4352869d003a14243978ed71b7635146b389e31b35142642995d289fb17dc2fa8675000e57a47444007800e015c02984fd29da344227ec0071cc2015c029806d0bea174c2e785d11f7613f4523887316fe2dd455144fd9cc2015c02985f50bee2a1454f8ab1077a21ca266c0a1007a36ec7478de91832005c672846910e223e220ad78f07410bc62fa85fb27a50a867428d15014200f420f8dbb1c423a3c6758017216e19a20ffc0eb08fe393200dc2452881001e00d80070bbe392200dc191000e177c72482a12f06001c2ef88530d4a07fc0c985db0ba21a7499082c70a6203ac3ae87f70b42062c00d8e8516ee358a00dca4f1bda4fbc1208415079e006c6aa42a1800e177cae981ff8bbe09da003c1ff099a1a9400385dd014217d434e85f705425b3c3968e8f1cfa348c5ba84ab1b450a860ff86a5000e177434e94e11c9239ac2fb85f5134507fe00385dd03263922003c00703220bc40c285fb0bf2376c08f8033018a37ea004d393163636fa003c5a905e2001c0bd80a1083e1dac0048335113e4ce45a38b40801316ac1788007032a05ec00484fd0ba607fc13480a10eba1dac3b185f70eaa461473898152bda0e846e9935f067a38dc6ac8e2f29ca35d20ffd3ef0eba1a942fb85f910121ffc0d182af0036142422c95eb296207fc8c292b683ff099c150830903fd13f6352869d06071cb413bd5e9308500262fa85f70cea09a400441ffabfa07fc67e80871a4907fe73995fd014e33f20bdc6ad0d3a0a7c3b585f50bf605ec19a81ff158505ee356869d053e1a9400487311f3a37c2004c76b0bea17ec18183392bb9001e004978303164fbc17885ab01421dac2fa85f702f6174cb0d8277066e13f416e83db14e20aa46c189cb136e001a4e5c0a10bea01346f38dd71b7a2a846f149b7802e4fbca0f44fdaf061dac19b85f70bea586c3ae86a510121ffc15484fd04ce49f41ed44fd9b064fbc0508d011a423fa213bc5f70bea00242d582f1031605ecb0d85d32f064fbc9fb80a1082a4c9413b84fd061226dc003cdb1000e340a4dbc0170ada01346a8958f1b0d15b600b940e89fb4f9c1d04277af06105499293ef014200f420f875d0ed61d8c2fb875507a66054af6801b1ade34149af81fd2bd505eebc186a50ed61a740bd833704ee1cb42b64277af06356c23b827682f75e0c9f78dc08013062c17885ab0d4a1a744e585d309fa2c846d093f7280235ac004876b066e56b44db400982f636849fb80a1155638946fe8d090956002227ec4fd0142107c35285f50d3a17ec6748c4d0e622bc4690c0a12bd239ec6b28d211b0a3662626c5f50bee59d423b94d5189a2c5c1ac81b8989b34ec05095eb1b424fbc9fb803d0382362438e44fd8d4a1ab43b5869d26d60f4c14e95c909fa2c8639885f50bee3134adc49cb8d4a17d434e85f70e66272c4d1c67506422c82178c5a927ee064c0c781891b1e34d43b585f50bf6508c19c8267015e09ecc0a933913460aa41784d8f8b52064c0c781891b1e34d6a2e8d349b1f1ab434e80af053609ecb0c97970d4a1ab411e9433058134d66d38d591b1e278c69a4dc1882a37026f8c4cd0142107c2fa85f7168e374c7228da38fe23112178cda31b4e005c1784dc1814239f46918dc1000d3556050803d1aaa36ea6e2c2412881272e35285f50d3a17dc399867513963a146554d118cbe291a561c76b066a0a8426680a1083e37c46ac8dc51a222d1c5618e109ba702846e286031c89360e6c18231044a375a6c1ce1d0446379a4d1c9a31b4d35566e0871c9a9b16dc2d98a3299cb05040a38d5484ef293c0508dbb1cfa374c6b38d9b1c4208a49eb827696431ab434e829d0142107c2fa8b20949f34e41558a4e936f36cc6a68d83136e33927f4c0071b6138966d093f70142107c0bd84031aaa575c00443218142107c3ae87690ec617d43aa823d06423fa26cbd6351c49358e6b18d969f3b028420f869d0bf608f49e74da1802e36c406f8da089fb1ab434e95b109f9390605092311c6e363c6ba8e4108ce5082740c3233161358e0508e81260a358a6f6cf9d0141376e91884710142107c6d38b471a2204bc6c74dc19ba6087c6f44d8990c24e4c7398d091bfa24446c44da39b4e052471b42f19b8a0bc46ed4d6b9bda635c1138dc088e311c46b54d159b4634546d9541fa7ee503e050803d0e3934e602780491a7150062fa85fb2b920f4c18153f7814211942338e74882b1d743b1805505562c5c20a53efac2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec5f2448599ba2f1407d8c1288e34e3c67b44258ee662cc4ae890d12be245435d91a7121e330cbbd9749009a0884289842488a742041b941cb8ee662cc4ae890d12be245435d87b30dc619348d3890f19865decba485490aca088c0e5433f8ee662cc4ae890d0f661b8c326833f121d0dce3c58372884b052c91743bd9766308c5ff43738dc6627a1acd4b917f90ca65f9851117cd0c0e3c487aa85e31e24a2b401988ca0062163c5b318d10b062758504854346f48b0428baf12435a13dc58712b109de40192c283fb0b6c7a341d181463a9a0bdc0cd2eed05e60a48fb6823f1dcc7b54103896e43da058c28503a102862cc925525461ce4245874524c215f2013c5ab004d016e349868d2425016623b8610803b1b249bb401989560364b568e910a35005e3018a9c80133aa440a4007800e53b4730805700a6291cb108872800f001c2fa85f70eaa002462192ab0cea00642ec85e12bd236e4c1680a11d06119c00b8e8d1cda153496f40198012001c6218755255600642eb801d2bd217dc2fa86750142107cb02800705161a943558db91cf6005c02c95f30a0501662fb85f908a6028425485f70bea19d402c401d800e310c2eb80a1083e0a2c2fb85f50eaa4aac33a869d0fba39dc7438e8900b612ac68e8c491a7e420c26e8b750bea17dc6378c730c9a31c200cc0070142107c14580091886200c0bc85f70bea1d5495586750f86178c2d784fd2bd236e47418e7b029212a461c8a17020630dc6198775072e547a004c009003217846dd801d003200240588523058e3e5c2f0869d0d4a1cbc52781ff023e395c10e8e21028e15b208fc75d0ed605540a8889f06e64b9426640b18bc209da00cc0090bee17e4c7e801880b717dc2fa87f1188a0ef46254059814217d42fb80590fe239b4746840f2cfa600c21240198d561a9402d85030ed2001c2c685e7003a006405085f50d3a17ec05895e9100a1cc40bc811f1a3212a4a118e791b9a180c62f8c8c823f0074003805b0032028420f828b03fa02c635586a50a06001c050841f051639ec7368e8d0952135c614405b803a1a9434e80090bae0c0a02cc0a10bea17dc254801b188a312c47083bd118a536c736401d8012120c83c89648033001c00485f70bf236d400b8019003a63f40038e870d563a240508e7708ca1a9434e8e690a06103c26b80590e061cc428c916b11ba18a441a8de5055602fc69f4059800e39dc26b8e890bea17dcaf380a1081e17d4655916b0c9631c200ec0070bae3a2a00cc0070bea17dcb6784831c0659d42018e1a8013016c058811f001217646c585330a5a148c298872b058e00646d98daf1b7236dc2a695ca8033007400b8ded014200f428495cb03fa197c2578b73029a03f4918801927d2087468a97970e3a06340278d16803b37b49f785092b96197c00e8017000e1a94356819702f606b402c82c101de2c5cb228aaa82f7005c050803d0bee17ec69c871d0376087483d95f48013002400385e30bee17e40bd41fd8bea17dcaf24009800e178c050841f0516047c02d80b1100a1c0c35285f50d3a09ec0048731090a0a840fe8db91b624af42548c3285432e0c09092e683fb028420f805b01621c0c402811f000e178c13d8009090a1a74352873103fa05347ae41fd949e4fdc2388515002e028401e841f038207f44328b8111a6006e254851a80134fdc05085f50bee586c6d082f11b42191c9fb801b02920a840d88d97035e3724004401b9c02100c71b801b1c310a8623893f702f20a8400380a1083e0a2c2fa85f71cea3804254840106510a860bc97332b9a36842d780a1007a070438e886110c622fcb4488f326020e5c15096350802063468442a181420a843f389d112d62434811427b800e028420f828b023e17d42fb827b06b236e46d884a92bc90d66050841f04f6121434e86a501621cc408f93ef000e178c9fb8359003a005c52780070142107c01e8199032e3dd407381b10e3a29c410e83db079e4f7a1acc0a10a2a572c1ac8e751abe399c6bd84a914a10d666a4801d002e5914b4a80f31ad109ee9fb811f01621c0c02d80a10bea17dcb0d8da104f60bc66d78db1135612a445f88df0a3509ee2fb85f500b6586c9f780070bc64fdc178827a865330ec190cc3313be30d2178c01d1b42001c0cc819705e206bc004c0a1007a34e430080090e3909ee9f793f7003a09ea150c0070142107c14585f71cca50bc2548c3484f757346d08007014200f42fa85f70332065c13d82f101261c740da821d1ad6002433d835929a9047e02d80b1100a05e43818007014200f420f86ab0ed236d473f801708ce052408f85d91b16148c395858d1d0e3a241638e0316ee31b473495b7080208bca08804f1c7620844ab832111864724b8f92790cc9047e00385f70bf2178c08f817b8b86116208fc0071b6a028402d80b1083e1a9434e811f02f605341508731090a3d72150c0070bea17dcb0d8e030806386c00d8e3a82f7001c00b8d7d10765aa400e8d94823f02840038e69081e39dc20f828b1cfe119c02d80b10e061a9434e8d6102f61cc408f82a119ce136c69f83291a390a860038d611b6a365476b89e31a7d05ee0038e7f01423584734804f1cee36d40a48467007a17d42fb961b1c06047c1508ce709b605ec69f860128024e4c8e342a1800e35846da80170332) (ReplayFast.packedGroup 6 0x2bb6253860c872b037c1ca922e958747d48e485b532252afe35f82d111c7221c48a88e2955719ac98e95852605138e06780dd09c52a86401929694e30b445754a5187222afa524c5ab14d105f695d817c8a7705f461b85ab07a2201c866417d97be05f429d8a4381f216ac9558c3682fb2f7c29d8a43185e1e4c372925312da25a44b88887122a476c40d8a49142e1834575850130e2165c61898f702f9292661787931486494c4b6891517be14ec0208a4915d5183637286bf049a470416889311a6210143868409045211b40a3860c8a772d04521853b185d05f6614817d26f114ee3c982ed2a9a22ccc25890d112a285c61c8fa90eee0e44c7c93292a8615942b1874f080a0c4406d822b0a762092527c6470c9a0d62521c3e125762f7a501c7730f126142500c37d0ef652dc20286812aae22d24e5c16f28552596326901a85f30be44b249b78ef6505c8ef49b3840a26ae41e93c093471b9c494495996161e4c29c874e92772d0c2538b7a91c734c40ed85808f5704fca4546198aa6154489b44fd89061a84a56405b8172016c0e5c805252d016e2d581cb196a072c2d5805b2f0e485a02dc1cb0b562edc2d08c950172165c5b082eb06fa485c65883a102da047c30c85d30bbe016c2da890f18b5016e1f18795192a4f14a02900500b644f44b5945308d613f230cc7ff2012450c62d86ed0b6a63dc81a92f708de13fa0e5c0b903961eac471975d02da4f6cbae816d0ba632cc2b68bb90b5230f436385970f9a257448696d50c8e0e1c2d085ab268a2d8c1d08619079a448c7078ffd0af634a230cc5a9187a1b1c2cb87cd12ba2254175830f03b616ac5838d9d19421b3430c83ef1d9a4ae2471c1cb196615b45dc85a9187a1b1c2cb87cd12ba24344af87ab27aa255c47d80b911b222dc5dc8cb3070e5d742b687ff02da256462e85e931ea143c48288e320924f6c1d048e381aa4b7a3d5c1cb0b42325a0e5c1cb11c6165c3d5890f0f920f8c5d147ab91c605b40e585a90b2e24ec3c493a10ee651441f792b930c6243c9ed81930742153c3e48ec1225640ec3d58af31852029423792de927730e4939890f18b1072e2cb85a90b42238c49d89a32736618c3c481cb0f9a255c8e492510dda243c62849a398822f1c94e879507c6255c8e492510dda31ac487c16d2fe1238e2cb85a1121e238c9d0842491c72ed49348c00884b49045fb433f87c2486216cd87b0371072e36486c715d902e60e585c52f1e16842d580b9192a02e42d083fb32222eb43b093cb18fe2fe48ae8c92817316a42e285ab0b2e1edc19f86ff252e0fecc8885df187632b465894d90ec21af49e58c890a722edc6018ca72f2202e476e8b0518b62d8412a83d301925cecc4782c9030a0b647ed433f8b5217142cb83fb322253643b093cb067e32ac1a9cbb317fe4574642433f867e30bc61c8bdf173a14e4695433f8d76122c21287cb12ae23ec8f5834f318a0cfa0e5c5a10b56072c64a81cb0b5632b40e585a90b56165c47186e506a525960f6833291c7072c429c5ab19691e0e90b8cb486a730ec84e8c88839716844718c9111c616842d4859706a61e0c64b86e510a662cc4ab91c912be245435d81cb07ea25941f092790f4a61f465b49658dca1e4c4aa41cb8dca214cc59895723920cf45f08a031402301c92e8bed089e2ff40e58c148f07500c1a9c8e30b42165c1a985090dca214cc598957239224b41f087832b422f1a496d7311725243e5d6926917f10d4e2d0859702da325c5d6973112d2205c1a9892d23fe2bea471c5a90b2e238c4878965195e30dc3638bff0fa649c40ad979f18ad259648788e30b52165c4b289ab2d762f7c61483f5134526ae4b28597121e238c3728cd32d760fd45fb8c4f134763143e949658b5230f447185a10b2e0fd45b8895711f6322c2459205069e6314b9749598b5e4814645490fa806238e2d588090b2e238c4878bd5176649a45ff490f91c6165c1d5816d195e32ac95c93db2fe206440c983a10f9211547c7890e91c716a42cb89592eba1b94471971d12a925662cb83ab02da4ae49ed97f10322064c1d08455121e5d4cb5d8b52921f3dfc8048ec5255a4122471cc0517be1b946698bf6913f24f42e9978e90e70f246c844259486321c2128c8282e70e0c112834c82e305c40b948538e7225545fc483ba6562fe23ffc52326291fde2278ed88edf480c75e476b97be30e40018b9c8ed3472cad047639f823f0c7e2475d99de1d566108003179d1cbe3bc8c9c8e33033c23092de800f001c9b24297800e0a5a38ac00724411ad600387148d5b001c85c46ab800e41b2352c0071ebd0a9600382a48d3b001ca82428d800e0a32349c00727791a36003937284f3001c13c41d3800e074a12dc00704b519d6003903c8cd3001ca4f465f800e3cb2319c007252518b600394c68c23001cb894601800e5bca04bc007012d13b600384ec854f001c15345fb800e1c622fcc0071ae117de00394b28beb001c35a458d800e1dba19fcba318ae313c62c833f18a9161e06e97668adb1dcc659435386a62d622a4c6a30d521cb2294d46d2e7d145667984431999144e1f1862d2aa914265e58ce086271bd4189410791c6041a281c8d30a3113f697a890d09b513aea0893ff18710e5e3c583970caa1eaa26dcd9f09fe4f52266c00716da35e45fe44b7973e)) (q (ReplayFast.packedGroup 6 0x3bcc5ba82b703c2060c14b8ee6830707e40c141d191de04b20c1ce97006e0adc02b8f3d004a07440c1846308ba3d24799949d2d9a3c242fe82b483070adc02a80531e223bcc09e828901ee3bdc0c18f2883f3063479441e1804601ac18482bd1e1207e40f082911e510786035830900460af478481f9056e01540298b751e22088c779813d00ae3cf46a38e97006e0c8c7738e5d10a23ca4142807901ae48cc0f0845d1e9259947994323861262c215ec2b700a63bcc1858ee71e5206340c18f050c2a5aa477b42b780a63bcc02b8f3d0aa653b47a142b580aa3c440e280531de62dd415a8ee731620c24b26886f10f22c5215ac30b052f507472e428984460d1c66041e9a9ba3a720bdc0f12dc5058e1a3813b288904a6027803d08ba1c72081c14908de1c7205fc57502c5026e14c91291d564432040c33f0a1101e60409037028e437403c8faf02823dcc07e93c924620c8c8454081810201e47d78e0d0136444c0a8903702063fec0d291170bce068478d80cf30ea217c41a81a327ba02fc26a84df220e3c0cb4b87a108361aac1d68912820701e47d780810136444c08185d502a20a22081c081206e01e47d7910f0bce0374975885f106a06bcb1e8f1a813740dc04080791f5e15842f281a5035e12ea040d0370b5601e47d7808103423fec04d8f73028203cc08181931d7a035404495df2b1e070413383090941040e03c8faf010206b4845409b80f23ebc04081ad0322422a040c0791f5e3c6c0408ffb01360644081910f0ba2176c0dd805b06b64d52081c18f1d7a01e47d792310322023c08185cf222e0dfc26e814702f62f3c86e41038a1e3af488980b90292602439a812f0876374204dd455010301e47d7818b010102160a08eb680f301e4042910f0bb6444c2e891170aa240dc04d8f73269e09ac426409b830a063c3b78ffa810b021403c818f1d7a021481b80dd027601e40e0885f10c2212c73981032d5a02a487f84a32d5e441c094911703d2026a094c079030a173c7fd906f2225040e03c8089013706147fd4085a06e3dcc07880dd2c8901e681b807901361754042911321fe13bc5e591071ee6154c3d5409b857a17aa042c03d00f240dc09d804b222a17548898467010a3c6c067969503824b7c38e8f7310c2218c2a9821d17aa23cc8838ebd2602015c23980e90302488c7fd90dd07125952042c0790baa444c81b81251c1a06a40728ffb17c213fc75e85530126441c0d996a308e61bec27c8085033213ec14b82b50d2502160c6908a80f340dc09d804b222a445c2f285e7010a11fc78d80e500f243fc01e809b1ee605540c081831ffe3af410e80d51b5a12bc38e886108d211747399119220e4f84a358dd0813703c4b2280d51d7a061c0d3908a80f311fc78d810300f2026c65e8f728207156421591068137040c04d813b1c1a07046d68ebd030e13048fd908b304a0adc217938c80f311fc78d813b222a05540c08fff1d7a087401b80d51b5a219421591070ab207840948079223111fe09d9115019e61d442f8861106a39cc23f8ebd010e046cb50967b0946137c87f96af220d11fe06781810c310af681b813b222a443c2f392eb10c239cc15e8ffb03523c6c1b48672857b40dc88780dd2caa4bbc78d833d0bce04940d990f9182e0d2c0ab90bb046e0e9a042cffb01ee40dc88a85d5222e15d40428ebd1b5a022413f40858baa04947068085037206dc15b82bd0bed021681b8ffb222a175488b80e908fe04ec262852309ea02dc01580852d2e216c88344f5a22a40dc7fd847f0baa445c26285230aea04ec09289f309ea07040f4965510be441c42b8457170205949cc972f01f62dda27ac2671ff640dc06784f51e3605540ab8f73033243740dc82b9052242ec285909493e717547fd9037024a27cc0dc44c58aea3b6c26a84c503d22f3488384f31e35131607b813b019e3c6c2ca91070ab2216c00784c493e7175488b85230da627cc781910703d21564067842f185e3c6c03c98ba97972f2c75e81811ff613bc88384610aa613fa5e5c14917c23fec0d48bca97c344540a480d5038221845ea90ff10be212c0448be11f5e03dcb2c910709df13bc9c04be18292070442f8835035e02ec78d4bd588ce5a225e7c3271ba12f2e8f18f1a8fe705a4c0d819e875b0eb406a86739d7a061c87743ad88fe19cc7d781a3034a068488b8f1b0fe6217c41a94f1217602ec04380bf1d7a137c0749107079e0eb410e833d16fd1fce0e081412116060c7b9467382ae05a40918619ad2a3dca27ac0dd019e443c7ff8f1a8877128c255945f21fd10be06782bd1e35090e6468599193d02060d1908a80f3128c121824521ba08fc84a8239217601e487f84af1d7a020443a88450fe6487c7b94081a8ba099c0e280812a0e3dca03cc4a300f102060c690ee80f301f403c806b0102165c21d8673085e01f4b61442f80f213d218ec619226905c60b883cd02da53f20b8c0b5079a0964a3383cd18ea491c05a85a9063a066c21781708e671bd472b8f5d0e652e4e3638b89a0ce1f325c1cbbb270d2e0696b858e96ff20d443c8d2f01752dee07b834b024d2dd678883471de52dce02d85e496db19343248c1c968f1104329942e96431e2495093ab31f12c6e02d85e289eb17ac2f2848109ea14d258bc4dd19a909c636493952dd609c2578cfed2d71) (q (ReplayFast.packedGroup 6 0xe5c1c898f90c5647342088653027e1c742df84e3091a2a5a320c621004601ac40389c307224db43208a9e858716ec03a82bf0a0e16bc95f896b121a25b448a89210f22174c33986ef0c9a0b0c3b7906131f226c23b7d8f913710b0e2e98a750e06019c02a805100d61404a5a82e705851bbe51e8ab90dde1404511899d2aa62a8a377c7030c42008c03586ef1546190636a86408ddf645454446738b8601d2320c77f0ce516ee28387c30fbe64042dd80750b83170c51745bb857e01d42d78507257e25a4936896d11b61ba42dd9273091a291c83084432a6655e4273846d01a6146c46e88352c7916ee2df8a4c8a0f01d42e28a7c857f01d415f8507100a29f440385af00ae01542dd85f73196191c2e18a3d147e275c3b99919284e5b522ddca3715662ad42dd92b30ee62a4454198f31441141e15f80750ba616bc02b805500a201ac03685c12a56141c5208abb0b764c2c37c8a99151a28a4b6386410cfe4a144f88abd14d2000c508450780ea174c02b80550ede141c51e8ab919561be437286ef0c81141e010801f0046009428385c31471141e3c485af00ae0154028989b12d62434283930b147e1b6ca3089b131f2191c32b97b50c8628d44eb87512ec5141e2d7989b12da24542e9802300d6141c51f8a130d7a1eac3238657146a288c52547ab80aa014402180410596482c4c145078b5e626c4b6891500ae015402886f90c82141c32387ab02fa289a3d5c6bd1786010a3b7d52b251d17062e985af00ae014451b8ab1156617045308ab70f12626c4b5890d0ede4a3c55a476f8ede52d4c7c89c0857f0afc52e476f804601ac4038ab10cae2a7436a877f144619cead3974c857f01d42d7952b0ce61dbc32382bf100e17dc33587ab14fa1dcc3769559206a25a41c38817268227923d5cabd13de2a9c376838720a50afe03a85d30b5e19cc3b786472a56019c02b805500a201ac03688090cfe288cad38a6905ce1becb6386450f0e0afc97c83dd04921eac4e789a90c2a1bb41c380448f5763e44a5894923b64724935955914211dbe02b80552d7d19cea9585d300ae015455d86ed0ce62ae44038cab0dde5ed4321864113da1d4434d93ad296a267437ed6fb16bd1bbe655806b00da191c33f95a714d226745068693acbe24d40204673aa562aec2d7805700aa1f0c40485f7319627b43359919248a2a8a315c06900ae0144029806b06120e441d48fb51f661364775461980ae01440298fd51de213647e640758d2654ac03a8a5c85270c747dc407580a2015c2828693145e01a4033806b100a01b4a1486ef0c3218ac149805500ae19cc865822500ae4674012805100da178c83885a9087e10cc03a429380a2015c2828693145e01a4033806b100a01b4a1486190c5619cc8ce846d1e72034c02a90cb044a1bbc023803f20e225dc149461980d2019c0358693100a01b4a14805100ae141451786ef0dfa137c26e86190f561dba327c6530c9e32aa3d5c0570b6215443fe919a8dfb01a4033806b0d262014036942900a2015c2828a2f0dde1bf426b87ab0b62154479b87fd807e1ab454947ab80a2015c2828693145e01a4033806b100a01b4a1486fd09ae3cec3b7ca850c9a2a2237ec05700aa014430c8f0d0c523cd2377c05700aa01440298c110dde137c26b8eee8ddf015c02880531f9613747764693948e1bbc3498a7d0b621234028805324ba25a4936957b036d1bbe52686ad80a2014c9ce469380a2015c342c505145d19ce02a80510c523c3c26c90d08c57015c02891a51e8a13648d7461980ae01448cf84df1e7d18564bd82d1138517de02b80550dde5b1a285c6ed14dd14260cd98cd033d13fe78c84d9221513ee1c3837d16bd13e61eb8b5e89eb03a405b44d1a8c22cda262c18709a112ee381835395420b16162890f2b4632ac1a98cac88ff32148ae8bb2858b173423f84bb058a1ff41fd983509ea1d7c1ef84db2f5232746438f0119250b1626282cb0b9a1bf41fd983501924bccc1082c50ea2397c667961289b70bbc35d877322ba61dc9bf889b12965b5433084da898b11fc26283dd07be13d62e698330f0e12ec35d847f0f72568c37e8bb5074613e2262c47f097613144b1881b080a255c8fa895f122a1aec27a977b070e13e6ad19823176113d635d95a309ea1c2c3238bb50a9e4cb49e38b0289eb568c34886e32582608c5e844c58d76598426286e330463292262c6bb0f8e1cfc39d9661297a2d7c37e85cd0f7a1314124824d16064e349e393b3091e11f4bb444c58f720ec44548915124a1c34243850f252112eead18cb1289e11fc3dc85cd0dfa0fecbba98211876329c35e83a28943093472a83b0802b191c91d801488ff243c23f86bb0f66173437e982317fa0fecc1a87870746300223fc90f18050e8e315891f127203241d1977b049264921d1c5ef0dc61934315891d123e0e8c49c8487276d10ee2ee805a885f12640b785c90d0910ae454896d24290eb648d87c686ff1b9435f82d1049a597c8e08935264d0cfe05c85e2864708b4118870a857b1b941f08aed24c90ade24582c6856b518c44a8916852f184c61f86ac851303f409a41839e52060c79282891d023b9a144c0531de6060c792806900d60a2419e860b06120ea2144c1831e4a01a403583a6850b46b408a41f988be1c720f0c3f3290224ba0c1c05500a6) (ReplayFast.packedGroup 6 0x11ea7685ea804701d4160401780ea015c028812b002e008c023810d263e1e7c0fd88d1307a28c451e89d722ba27da086c05700a205e452088d125c218cc1f089f6808f005c095870300ea015c012805100da060c8bf917d08be04347c381190946011c2199178821b0434184812b00ea45fc02b917d08be01440c180d300a63f2400b870307e6140c422410d825601d48bf801731623e1c02b917d08be01440c180d30e0604344708518821b014c7e4884302190466069851711ba237c41a8e73287e046c80781811d95011e25484ab2306063c7654023802e04ac03a806900ae0154023802100a2014c0c181190d9e622401181232686052c7e4917f219245f47c390a901a6117c07881390279052e08c814b0d9e015c02888d10c6660f44fb83e114810466028805702f228fa00bc12b25c22344319807500a2060c02b83490232135400b8a0f057e0f841614119825601d402b80510fde1714028818300ae0d243f785af0b7e62b40ad816d232a0464124836f140a2844a769273269a27d21b7c7b307c22a3454c89a507be1234abc86c913e22404ae285f7156d0d268bf84d922f90b06034806d0b8a15bc2f4414b8d9e008c035806d2a5619ec378412b80ea04ac02b80510b5e1fbc342412b80ea01ac036812b02960b04161952b069228fc36786f1004619ea1a4c12b02960b041618075002e0afe55c983f057e27ba161cabd002e2902160c05700ea0144095814b07f629043f781ab00a201d4520805726f63d0455d87730f6601540298a8d0f1a0b0454c92850a7228a49a68561058639bc7e990cf2022156cb2a834911cd0b0e02880750306014c26c8fd925de404a160c05700a229042df87ee857f01440c1806900ae01ac19e83a7070e0b0a0a5c12b00ea015c0288f61307a12640a585cd25662aec5148a99250a2a320a5c05100ae0b047b08a6100d601b40a5802314fa54ac33d414b8b9a2af2095c07502560f74959805100ae60f424c814b14da501453a8a1924aa29320a5c05100ae0b043798a6100aa01ac03680230cf619143a885ab0fa904ae0958a2f002f01d4367988900464d0c0368025086e0084034812300a2060c02b8055008e014c00b80d309b23e247e990cf231642ac09c80f108ca04f610f8824802f04f400b4023b112008c01291fd26ea1dfc1ec85ad2ed5005e012806d086e4d0c8c88017215904f6028818300d2015c035806d0bee0e942b782c309ca46aa00bc057234201440c1805500d601b433d91b30822005a095c07500a2060c1ee805500a601ac03682bf251225b44b5896912422434095814b14da04f4553836f09b23f64869834713de17dc33d840b15690dbe02b805500a6166ca2389ef0bee2ad209ec789102e01d4028818307ba015c02a805300d601b41b784410c8e19ec92b85f709ca136423590cf0b36088c4b9813c89cb015c02a805323423f6486985531065110640b805700aa632c9a08a9c827b01440c1805700aa011c02980d309b23f4c867859b027a56ca1b7c773124201d4028818300ae0154023805300d601b43108b47264619ec7d2813d081625d41b784112342034c8cb8821107221dc8f9807500a2060c02b8055219e1cd401182671b964234a1193c11da9104626c862921a50dbe1b7942e8817192ca23836f89b246ca0a5c3dd251225ac48686ed00a2060c034805700d60b0c0a58ab906de2acc2fb83a686df2a8c3bc86c100d201ac03686210f2219ec39a976d254e0fac506414b87ba1e240a58773206a191c39a82cb0089052e02b8055154e408c9b6864731962ad2095c3dd251225b4490812b00ea550455a86cd06de46e4545412b80ea55041ee928912d2205c0958ab30ee6052c1bd83872d720e444f3899126c227020a5c6cd0dda40d43239062825729b436683dd251225ac486896d124201d43b9812b0dda40d4323836e825701d499183dd0f221b34aa085fd00a2060c029836f0c8e4184a17925723d213640a58fd931f20d1c1bb90ad0656464409588c113a104ae425887929a204aa1bbd64d29060dda1b7c05700aa1cd46f586a105490b0e89f84d922710afe1ee8a3d147e50144b488172d7246544c141fb84be04620bcc8d13079046602a80510dea0b2203ac5bb058601d46558807157101d603a85c30b760b0c0bc862b00ea174c011806b02320dec1c38a75100e0f5c2808a2313d607ec9044179947e201c51d4119857e01d42d78507257e25ac486936d061225b4490862100a201ac0368179126624fc2c587af08820dbc0a4856711ee23c443b88412c9a046496f82b327da033c20587270cf9102e77283271e0d0dbe034805700a201ac2088673074e04fc19e81d082f30afc03a85af0a0e4afc18485bb058619044b689210bae01a402b8055008e014403586470caa194c0bc83a7067a102c272836f0ce604fc305882125523b8443f887710a20c9c09684430b46261c80c44e5808e1c7409d81490c31102e15f80750b5e141c95f8971103625b446d86e900aa014420580dd019e13943148f0c881701447028e93067a0c2402b840b07ba19cc3058ee1030262b2339c05314aa3e6a0bcc057008e0144029841102f24fb438e464192f2201c4bb462b858616ec03a82bf0a0e16bc95f896b121a25b446d86e90f22174c0348057008e0144035864112f228fc4e387770752)))) (q (q (ReplayFast.packedGroup 6 0x14bc4b48817282216ac64a452f8b5a20ec3c4852f24a116b695c83d10a6b3254216cc9318fe168c64b8535085a4ae441d442d992e10b41df8bf8885b1f0c21645358b46325c3e185ad0a6a2fe4216c4a5085a2d6229ac5ad0b46325c1f583c916b214d49698afa8b5b168c64b878d0ee62eb441d83e32e2a61a4165986315f6167c7a945a38f8631fc2e281cb19220b14628859b191e1bdc3ce94d923764a041ee8bad09b62fe22cdc7732666247440b87808aff0bb41f091e1265d0f2e1e592268ab71cfc39c953485ff0bfc0b845418ef61b1c9c34535a3be255c8fa92a12e6e2fe2216cc950a5e10b45378afa885b5c245fc83e1085a3234360934113be22744af8957191e2eb448a91c90f42086422783f50a5e09543f4952731b6318a216c3d3278e4ecc036978d0c8e10b461886c71282629464882cb08822d946c98795175914be37486ed191e113c628412d82764c1c096452182a20e9228bc5d30bbe177419f442f8aee470a00bc017085d05c600b81708a1b005c3994507802e499a0ffc01703fd09ee00b827a89cb005cc574499802e1a9224bc0171eb90b8e00b82e28883005c44b4435802e5d0a219c0170c35104600b85208817005c5c343a5802e371a1bac01713d10dbe00b8e2a8693005c42e4301802e3cc217fc0170a5d0bee00b865e858f005c17f42c3802e32ea160c0171a850afe00b8eae8527005c73141fb802e26d20c1c01718f505e600b8e5a8297005c17d4119802e3962041c0171cad01d600b8e5280db005c728406b802e393a034c0171c99019e00b863080af005c7194055802e4aba029c0171c2d014600b8df6808f005c24b4033802e37d2012c0172445008e00b80328043005c041401f8dca20aa00bca47002e00842ea85d90ba2008c2df801f004a29d403a8a4c804b005c2968a6500420464033925d12da245400b85d900a2060c2ea86ed0a1e015c029924f02ce3a7c05a898a803f005c0298051004a06d41ee85d10bb20464034805500d65be4b68801f25fa61041d4852d0ea21d64023935900da052a033c5c1004300940288053036d007e012801700d2008400f96f92da2048c27a8196808f019c03582e700f2009403483a90c2a011c27d8391141a502c4f6404780a2060c0299009008e3ef2036c06d135225f4c4389ec829727ac503806d875603ec65586fd00d904f636d837e82570bb408dc789084501b64c080fb1339011e0478fd70601009608c80250f121e4c5444025827a052c0958597057e201c01280470235009600b806700da518401294b48237056c08c816f02da2a4c4dd93351409011e0a5812b0b2e04f415f8807002e53b40ad811900d201ac023851d0a1a05f4a5a848b0752046c2d98a46823704640bc82c702365d044e1417980ae014454489b90722450482291370e323c8a023c571029604ac2cb813d057e201c00b815b0232019c036853528c2011c1e883d92b060f740fd8179148d07ee2d985b51461011e035806900da005c033853528c20ea436d805700aa008402987dd0ad6048c3a887590ee219fcbbf83750c86011a0a5ca4702da04f435681190f26056c00b958307ba052c28e8a4d0b6614e43f3896924da16142458a27114a27d20a5cd4d03f504f60ad81190b5e170c0b7816d029604f40fdc29307c2229454b81fb147d0a4e502902113ed052e0b681ab02de170c00b85d90b5e04ac2cb815b02325be4b689375029605e41f183e12612274a0bcc179146628144dd896f131d05e63f5817913ee07ee47e967682f35034498897a829729fc4ff8a3113722634540848d0dda0bb42f686c5159904f64ff88a5151504ae09585bf0256005c2e8815b023204f42e1816d1466281453f83e112b60a4a09ec017025617442ec85c3035605b408c813d02320f848c1413d93ee63dc4ff412b82b6046400b958302de05b41ee812b140a27fc3c985390afe613437289f70a46281a095d58302de056c0a585ab07ba04640bc813d025505e654b926907ea27820a5d58307ba052c16092cb12c622ac40c8119002e015c02881fb266e14b40bc8a9727fe286a0bcc54102f107ee16092cb12c604643ef82c3101207ea161ca9716e22a4a160d2cb12e2046415f8807058204f454295a115110b0654a95a115250afea7685e48297560c1ee814b0527046402a940d126226ec4c7850107a62a5cc8d9269218a2a3c1bb81f7214907ee08c805100a6060c84291b71fba033c2da813b1f3105e63e98a3e8297046409e812b281a24c44dc8501131904f63c993a282571f4c545411b80ae014c149411994fa046400b805100a61764a394119a52e29f2086c60107b501d62cc8a18808f29744c58a6d14ca551c4ee40258a1a14d2011c05700a641ca00bc075002e008c532806700ae0154028806b021a009402382e7023201e41688a7120ba260c939812b131d011e03a80170046043453280250236011a095c5bf0d59046e53e85a100ae0154095811b2d7e191c3e28a6c82571b942d085970f2225540959863140904ae2cb86bb24e204ac0508a188257015c02885af0a0a27dc1f795828237015c0288a211522028493985af0a0a28da012c0250b5629d2012c0252da229d2012ca6500ce007c012806b00da0b9c05b807905a229c44d085ab26ea10d4769411980ce01ac17389a505a201e2086c5a900ea) (q (ReplayFast.packedGroup 6 0x200cb6840438086300402180fb085a55f41f08b5f07b216ac974877105da09dc37286dd322e427c215896b12d225c40ad8915112a476c40d926b04921a240e381110331071e1888315071a0e3c0ed803b05360b2c385870d081211b406e8a6b0e39010e02180fbb20648a2021c2770dca0f6436e842d01f617b435c86570eea071c45183e912da4c5c48a8ccb0c0e5f9402143e9a6d2568207dc27707d22fec5ad80fb07c21ddc1c88baf1a3e191ca5c95e687d316acad3427787d232ac2d585012b4e5b4413b856907ef297c5318b5d193604ac5ff43e987b225320f9c39b03e648221e5c5a531550ed612a82dd07ea032496c42fda45216940b785cb0eae163a0e3c0b30b4e0bf40e383b507d20f2c2808b3707c2095436d96d307b2250a1f4c5a70db60dfc26843cba8c22b1a1dac6db16be3004280837f1605071e05985a70dca1b6c1da8c0106fe2c0c0e38ca50f2247740ad85a7016a0f640cd41c78f7618b462c85a726de483c243842d0b6a071c05a83d92a310ed605983b50b4e56844b8881b12d2476c4b68915110e0e443bb8d1f0c9a191c26980b3079652e41f48b8f17f65becb698ae087d31b6c1bf80fb07725b4c5d743cb8166296c5fe8c990c1a5b4c57f43b58dca1f7c1f0972918020e443bb977517d25e7421685b5149e40d217eca4905fa0ed42d386db26760f2c5ad83d12d4a544c3ac936287971ddc1c887890dca52dc17f87f52a92195cc188bae876b169c36d933b16be05c458196fb30622ed217eca4905a20bf417f8b0285fb0b442d386db26760bfc57e8ac70eea195cc1883911a3e0f8c56940b3864230ec0e582fd187a02cc5ce83b530c62bacb7d83cb16810ed617e876b016702ccb9b8bde81670bf40598c3c8643072c17e8c3d0dca02cc5ef8321168252f44ab91c92aaa5cdc5ce432185fa0c8461e42fda52e200c61d8c39185e072c38185c5058a30a42cd8c350f3a1bdca6c928123760f745ef84db17390996a0d85ea8397099461d81cb0a7509961da8b41185e108c61a877b04ca2e7417e83e915d61b241fb8c3d0dd20f8c5c143f78b4607245ef43e9986e30bc1328b9d05fa168c5ef86d324390bf61da8b4104ca2e74175877b0f6630bc2118c35085a14e43cc895d23be2bacc318bdf094a072c61e4265876a2d043bd8423186a30bc3cb8265187a1ba40598bdf05fa0fa4c29842d0b6655c49fd906484cb30dc3cf83f704c90ed62118c35185e1e5c61b83b50f7e144c5ef8a43187602cc61e85c105ea1e7c2fc978f07ee171c29b85890b5e30a43008c39244a4d722e0c51317be290c61d8c2f173a168e8ae8c388a7705f461e4513b0320ed6bc38bdf039630f41da817d1875072e0e58c36884730dc29d8423187230bc3c68b410eee05f461d85a315d65ae44ae895712c624348e4881b31f249743238c292972032429185c3173a59cc28945a3968205f461d8c2f094a618c5ef453b986e0c84211cc3d0f3a647a190c0b32f0e2f7a0fbc6e50d2502ce1d587df0ed60c840fb8647016652e461a40b3864207dc61c864b0c9a30cc0598c3683ef30e43c483e1121a63e45a081f7084512ce1eb88ca884730e43c48c3724a61f144b68c3b122a010457585010a2e4faa190cc390f121f7c1d5876b07c225ac93c9251186a1bb42278c2883ef1f7c1d5876b142e285438180b3186630e40958b4105ea1dd43c483e1121a07dc61d9859064107de381853a82571dd43c483e105da0e449948fa92bb255342bf8149116625240f1840531f2036c32e888e81670f84059877101f21dfc5a08c3b025630e2059c3ab0fbe02cc61a84231a7902ce1f083ab0fbe1e44374927912d2476c40b817d18762a6c537895512a62d04575859702b60f4c9e381f703360664338876b01660dbc90444238f421daa1dec24d04e10ee656980fb16050ed61dc83bd01f61dcc21685a3076a2b4c2858ba32eea17021dac77307c21e2421182e901f612cc1fa85cd0ba2188493d86e924f21a2435b86870d921b1c4aa896b12d22bac579859711d2476c2da83b515f20a84a99844320ae5e942af45d187ea1e242fb85d10fcd17de3b9896b12d2243440b972b2d722bfa2e8c5b50ea517361fa85230b865cec94881690a0d168e216983b12820f842d185c1973a63cc92045a385ba09541fa975725b60c8406492730d8e49ec62a43bd87c2280c3ef87c3077a20241fa85a322ae16ee1e98b008b470f8450187730d92142c93d853598ae113c65143b9885a14d41f087df0f8620242978cab16061b941e9915707ea5c745da895505460ee4c904535885a14bc581825505ba14d44a08c9c8a6b0f8444e89df324e2ed2297ca6f0a161ba462c8ca52eea113cc909269176910b629a8c931542325c21683d716b216b45fc83e10a5e2bec3c483912bb21ddc590857f0d063232297c3d9085b16b45fc852f085a32542b58c8d0b462bec97485010dba1dc45ac8c93072216ec64b83e10f12134c2bf8c9103b60b74a4a45bb885a325429785a315f61b7440187da8b4710b464a852f0b46325c64985bb1922200486645bb885a32542d18c970a5e15ac6468d3716b2200c9fa45a3885a325429785ad17f20f842d18c91094e04f461845a38a5e10b464a856b191a16b45fc86cf19261f74aec80f916b114be649852f192e2a842d18c948a5f165c2d68bf907c2) (ReplayFast.packedGroup 6 0x17b407e92312dbe0c246e1821f290d083602c8e3508ce10846ec833d0be617bc21a88c910fe083223bc4211bb2016471a833d0be617bc7078223041221ec45f84b108ee38a2258ce0f08423764111833d0be617bc104887b10e212c46ab84b51b8642fc02c8e35110224242208e4308fa184cb328031086d12d62f985ed061607aa258c0591c6a383c19e85f30bde10846ec82230412220448484411c8633e42588e2924620cbe23e9209052e08fc309832e89630cf42f985ef08423764104887b117e016471a84778be217b4225c467085111062f785ed0f4e08c42378666886b17c42f6842885b703746d2405982a2016421a84411bb20d7470790bf046208a41168e431b8637bc24192fb05b65612220c4350446089421cce0f2d82390a21acda5067a17cc2f784211bb2082443c885f02a2018497596b11c61108eb618e28884336941b38e2306ba0ffc707436581ba036c7188def046a0e9202cc0590846369202cc4211c1e054467c821d045a088c11882291bde37647218dc3074a0d941b69231052e120c7188e29004246a40738d3300b2343c33c8e2c884748c42108e0f067a17cc2f7842310f208246ec8367085f0ffc711442388424824707815100c2217c2018def04760e949758e3088430544030835d246237644d3839b064e013403b8e291ef2370cb6096b1007a087c71894bb1b4901862f985ef00c236940a081470276355c7078d7308460cf41ae92311bb2521421044239b4a04ec6b981411aae04dc14444218be617b4184832703d6370a1ecc83d01750ede2f985ef040d0d0e0a18ca082ff1e243bb839105da4ca48ee84390621015e0bf805686771c042fa4315a74e52e48df844f08365bba15ac6e32a910a7606e97fc83a311ac2a881d084b321140068d7684a71ddc1f083911a3d09461f0824d0d95082ec7c9371239d078e16e8255310107363db848d134505761d58ada828717f41c7815d180a17f44428143039a02d412a82dd2516620419d929f03bb0fd4adf41cd828617f40ae8885016a32bc6028b630d821b7c3be94bd12be25744b19317112a206c12a81cd1772077430386470c9252e465441dd96c61b7c05a8caf297a257444a8963103609540e68bb912ae47d417681db2e46249c14e82cb03c607741c88cb283bb0c4408881dc83c7056c0b4818b076e10d4348850f0dad07762d48f74839b0f7c1be980482bb2d8c3be92bb196a057458381e52e6e0ad45dc415f82da2c420aec1710287108c0a18c052fee02cc0a18c0508460f645b18bb905d64aec65a85990d86122c53d877d06fa335c39e895f12ba255c4b188d9112a23ec40d830f2b5e0d0c0ed81e3096a12c423680d902ba32bc38398ef0819057605182590da64c620a1cc3d0286255c2fe844082870f640a1860316c607742ff803b0846099c2fe88fb187a122c53d81cd071e16642178a7923f2257c0ae815f0a7a09420e6ca7b16c60f642118143187a47d430181dd0bfe00ec17682670efa17f42f687b704160734436853d0a7e15ec2b9838f09160bb421783b712be094c128c8d9101e12c425a882f01b2029a0e6ca7b091623ec3a2838f0b3210bc2c1895f02ba057c46c84b1096a11b406c81cd2c15082e53d8b6307b2108c0a18c3d091623ec30181dd0bfe00ec17682670efa17f42f687b70a720e3c4368599085e155c2c1895f105205740af88d9101e12c425a882f01b2582a0e6c82f1176203c41484d70c4e112a0a1cc3d08ee23ec0e6825104a61a5c3448b6305da1df42fe8a7b14ee0e3c2cc842f12be257498b88950c120c5418784210286082c1a1c0f501e6160a105c8112c2107362fe80b3039a255c22041cd839a02cc361848b14ee29ec29f853d16c60bb41ec877d0bfa17b43db91f512520e3c2cc91d50f9a0edc4ae815f112a346c18a82310286045441f88791016209c3128343041507365b182ed0efa17b43db8477039a21b223bc5fd12ae30f4220c38f085f16645c941cd987a1e1c1ec85fd0bda1edc24586c31252188c0e6838f871e32d20e6c6c30f6e17b424589290dc22d8c47d82ed07b2191c3be85fd0b322e4c2c18d7f12be25740ae815f262e22543048315061e29ec65484210286045431f883f0406073440544238bfa221461e8b630efa2c1c95d8cb503ca16649e6895d112a518cb9b8bb887b30f6461e43e9840a21fc4e243d987b22d8c2fe838f07d232a465a8e0919650fa62fe838f196a1edc645853907d23174a5e895d273e113c5dc43e9b24632d21eccb630efa17f405986c307b232d42cc89c90f9a257c98b971b0c0a076c0ee81e3084202cc2cc87cd12ae47d447d895d112a257c46c8caf160e1b4c53b8a7b05ba0fa460282550dea620414d80a303262414287964f08460f74b9497572bb6349a211c2ed24d63cbc129815d10222034422888b084640c406f82d688475b8c4d6831087d30f34b8243d98bfa0e3e95d838d8086221217ec7770eea2d6a13bc5cf00b5071e325864d183503ee37595c504924b2203dc7732ac64e52021c6dd008616aca5a4043b0c6010c03d82fd0859010e03d804307b216ac9749903192d01ee02182770e060f6436e80fb0b565b44ad3880316c65d746508cb314ee0cf42f6865707220954b7e81c7195252e48df807b2f4651ac23b84410535071e3db88930f1610ba07dcc050b56))) (q (ReplayFast.packedGroup 6 0x35cc6c68e3101ba015471480610d161a540b180891a1e049c420885901324bacb2a885f117a041c7169643270238fc26a85750b7248f40b241079c62369403080dd00aa38a40328e3508f600046b9804b03f2087408394431bde055c15782ab068902666d28e39031e02646ab4163800235cc07b804b0be617c4406812790c23694718806125d5039e02a842280cb01946d240df81a6015471480011ae6012c05e84d509b24e0471640bd8be617c405e406580ca38c2068c33d0259019606e846b00aa38a40008d7300c2070442f88cd00ba38b4b5784a3261e13549c0405d8be217bc2a9844880ab017471a85ed0be20154225405d80ba369202fce0f096a370a02ec0011ae601746ab80f100aa17c42f6964500be10a202ec0550be217b402e8e4308d2109c06f80d080bb05540328e3100ce37bc02e8e0f08063692072c1851b1901760328e310be217b402a805d084e05541ba85db01d238e42578d0e81bf178472340658bda17c402a805d00ca109a068ce3100cb12ac2548d0f031e38e202ec06308ca11747188e2d1b4a05540338def00ba34cc394820880bb05540338def090600046b9805d06de4bec70780d11bb101762f985ef01d2343c02e8dd91356081a02ec63700ba149c4cc405d8c6e3c0a02ac8c9118222c443f88351092015422d806308ce11942348e351c62390c02e8d5700ca03940748d332782343a02ec84b00b901960008d730be617bc0aa836f25f6383c9dc8dd880bb00046b9961f07e60cf4184837d1eae383a02acda51182212c0008d7300ba38d40e98d5702aa015406d80dd06ca037c6f78e311bb236340ff81631c1d01560e98d57007a22c402e8e35000235cc025806100ca087402a8def045a089c7078dc3064e48e202ac0011ae6012c03088b1007a019410e805d1c6a074c6ab8155117e0e9471880551a6646a42418e4311f2049a02ac05d1c6a074c6ab8155118a20bc46088cd007a0834716805501ce2964687420d8be217bc26c844683a722c442480011ae60184a55412785563762083c22d045e10e202ecda5116221240008d7300ba05ec6ab40df81aa0604687405d807a23044588da500ba36346d288bf10c200046b981811b5a343a02ec84b000235cc02580610be617c474e80f7064a154c093880b1c7e38b419e808f1a6606cc7118b7b1bb20aac9068def1c86036c117806480ab22c446480011ae6012c03085ef0bda11d47bc821d00ca034c06f8d331bde421c7b280690476390c6ec8e0f00ba370a000c0551b1a068469980011c52041c71a84671b4a018421a88bf10c261d202ac0011c52041c71a84671b4a01546ab84352986026202ac0550215041e0a8805527ba36346d2810b1aae04d407780011c5201840838e2d262613547e880c91a65041e03085ed050901660678fa2800301646f7800103460d5a000c0591bde000471f81b106ad00066c680011c62016402a8da5020e06b4699808503a5041e0838dee8003369402a800103a7042c6ab400199f638b402780591bde036c0008e3502a201540308039026a4f74169802f1b1a52440448d0e800311e410681d3000100262f885ef08c200220e9c039006e355c687814d01d20082000c0011c8611bc02c8def045e369406d82db1c5a104c030949b1a66012438e40019b4a01646f7805519f2087c0008dd903aa38b412282db045a089c7078dc3039e35b476781d2848b33e42f780390076295c1228d571b8618d401882972cc90b6e02780db00c217c42f78815119a11242a68e3f0362041a122c03b006e370ca128d0e83ab104c27884bf03a900061108000843f01646f78da501b601540308cf900c61184716841309e212fc0ea8dd9076e21e4be841d59e5618dc0ea934b0be9083602c8def1b4a083472182450411083610e846f0002376411b82098806383a000c0db00c2000469981ad020f10047114001809a17cc2f7820710f221f440a8839000202ea02ccda500b2041c70780550216355c1068e350a423d6410e823b1b1a08246e1420d80b2041c70780550216355c1068dc31c8e1cac10f88c308825294721421f80aa042c6ab806110ce211cc3a965b1a6606846c6420d845212d4a40921e820f090425841058f4e11bc083844080b3369471880dd00aa01842f985f10216355c01c82db1a66012402c80ef020a3634047821e80b30b6c699804900aa042c6ab80391b4a38c41068e3508d6037402c8e0f00c253cc0308cf92ca2208c72182290446370c13c8dd885b7369402c8e0f055e10ba169c5f30be204d4077821f90165f42106c1512d85082627b84b480b3496402ac0610842376423b814f041a38a402c821d044a08847218def00aa038c0738da51a66478c6874059843e355c01c820d1c5211dc2108dd9009a016471a833d00c217cc2f7820910fe0b4c11e840b1bde12c4718846b05b62082258c47901d60f3a205c47706b60d5e71184011b490b4e19e85f30bde10846ec820910f621c41068e2908ee053c02c8e350bda370c6e5826705a611ac2378e311c86019c1228def27c609b468740ab90e239cc2f695cf2d5e343c25180aa85a70cf42f985ef08423764104887b10e217b46e18dcb08ee0d5c10f83391102242443f8d5700720834714814f009a018441080cb0816390c33282d3302a37ba10fc4770842376419e85f30bde) (q (ReplayFast.packedGroup 6 0x45cc2f584ef08e6456c23393011a8259041c48ec9043a449c074802480bb4154005802f1f8e06a4794818128ee3b2200dc065001617548b385cf22e612a4232905500c605540178fc7027601740e0930f087e2184432821d117e234c049801b22c6103c26c84271e52196c05d405d801617548b385cf22e641540318ec9033600bc7e3813b03822184739836903523ca2005c05d001645d40178fc70ab2458c049c1552b11002e0178fc720aa04ec03181c110c239cc42f884b00ba5aa4ae8900d001606140c091731d9259ec032c9a722b501760178fc720aa436c5b9806301a100be055916d2b16415403180ab22da0544032809322c6013c05e91670bce117c02e810b1eb204d404c8f85201a00bc0e0930f00723f4442f886509461c7479488cd11a65c3410e851922b6103c25584471d92194405dd443090645da02ed16308be013c82a806302a201942b796c30906456c8bb803d081e02ec38e81470282449c7c2835d01fa27ec863805d0b52063cb6f86291d9218748b584ab0fe102ee1188225017502f6055966322d902ee893835d218d018e06e806322cd02ae0329055012645d42b081490bd22dcc2f280b900c614cc2988523015604c40e08457004221948b1821d08c21534b24409982a241540a082891f09019682a80991f0a050403281a11e52033cc3a885f106a591400580ba81572dcc2f280b9026208440414065a0aa02647c2900d01e60194049917522ce17a426b958b22c50196b2280639c96036c06a80cf21de3b24794806300c902660a680fd09aa024c918809916e6024c8ba83f90bd2633c2f280b916ee14cc298808327e2482411f9872813348c40a6809322ea562c8b184d709be459c79481ad1ffe04041cd82888127024c8b1958b0131024e05e91270132069480680ab1f0a41540a081510126563c0e0933d10be218c41a93670baa45dc8b38483047e535c01084031e52038c87740bd8132069480680ab1f0a41540a080390126070442f8865106a1754b60916722ee535c55690bd045e3ca486382ab21dd02ae07e81b10216455c19e8aa9283248c44d390c706120c9c8ad96c1214e45dc301837681334154049916d0292069480681c110be20d40d783991e51024e06781af1e51019e07b804b01ba53fa032c06701925174369859522c6019403c8093052a429c11380e1212e1ec4055915a80cf517412a806500f20384725829b09da019c8ad809922ee56ac11785950f62458c055d16d20aa036c0a481288133019403c8481047e510c82a813701b6100c0e0912710c2054c0a788411f0a05ec7e3406788f2425cad586010c2659e2032d45d04ce024c0708e4b050e09f414790a709da0ab416e82ab22ee425c2ca90c722b6458c0e2968d290653e2031c4b909860a9a030c35f1d9d017e2168599194d0176bda810a80ab08fc309959729390026354828304b500060008d730012355c07880551c6a0194467884d000235cc004826b1aad01560048d5700be369402e8d0f01aa015471680011ae601842ea81c11c7e217c2ac8c6480ab017468780551c52104cb4b80011ae600246ab80f100c6017c02584d509e634cc0668087017901760048d57000235cc02e88d710aa20b402f80551c52573c716800100ce35ca02ec0551c52017cae78e2d292200ac02e8e4308c600046b985f10bde1124033c5590baa38fa02ec05f00aa38a48fd826701d200246ab80011ae659c46e1805d10ea21141f9830b1c1e055c1ba405d8012355c2f985ed1b96541c6ec8ddd1c1d0026004815501cd002602f80551c5200046b98e3500ca019c68780091c7253bc716846100ba235c6d288551d3a0392033c06500be015471480011ae6573c0c08e2d1b4a363423081e900b900262cb80a30012370c0338597014600246e1809900aa38a40008d7319f217cc2f78e0f01560304721949d0c2600c420b8413063e62e46b68e2d0b1a0cbc230805d1d9e23546ec887f277103060328061020902ae03180551c5200046b9804b0be617c401780ef01fe52746c68e4301122734220409980aa38a467c80671c1e08c411682231c8637bc6ec949d005e09e2033d6df01fe066a004c0551c52017c23c8009044e08a46f78e0f01d61392004c06500c20024721846f020a383c03388f50acd019e03180551c52017c23c80011ae6012c03092a92466032c2728dee8013019c7078da500ca018c02f80551c5200046b9804b00c233e406a8009025a38b419e834703aa3762033c06500c60154714805f08f200046b9804b00c2054c1b780671b4a032c6f78009038238b4055886080cb017c02a8e29000235cc2a885531c7e13bc716406380aa38a402f80391aae00ec6e180371a1e018c71a80e9098211e40008d732b9e07d4a2f8e2d004a390c2a98e0f0f4e2a1a031c0e908f205540fa802080bf015471480651c6a11ec02f80390132355a02fce311b4a03740328e3500aa38a40008d7300c217c40318e3f0182355c0e0885f10c22194466887111a60a0402f40c180aa38a403289a71c6902660aa856e80c703040d4809880bf38b420993812d5e1354251930f2ff2018c721949d2d82017a060cda51a6638c402a8e2900ca38d423d806125d6217c46680df1c5a4e0406085d71c8d037e22f820c813338c40008d731b1a03dc04c8d33011e037a04ccda50002) (ReplayFast.packedGroup 6 0x56845b2896d12d225c4443891523b6206c927850f043e4704126986b057a028c243809f143904ce1f0946117c50436253810d07ba0c5410f8bfd008224e449a891f23920dccbed989b087a080c2d78a2b17de4974604410d894e1afc1688789043e2d9207bd86501db60c435f82d10dca1e244038517007e03dc07683910eee55243b483e1043d03de69b865703ee2cda076cb3d027a24ea070c6bf11c501661f584e8807b134ca89950b0fc20e4c1ca4019900e145c534401380862bf2007d1cb0fcd001e00385d300f1001e00385df00f1001e13e8281000e06140c581890342439481290eb1e263acc58b8f68800f0a0402d82790b5616a43818019001e5abc0098149000e3fd448592eb08d6219402c88d31d42146a003c5a10502016c099800f280e006409880071bfe00f435581231ede05146a7403d86d60d847f540078b420a0402d8133001e501c00c82790e0616a4b578013029204c409485ab01ba11ac0e0886110ca39cc469851909aa016401e81ad01c203b4003836d0f42532c847929e800f135409994070d560b6407b96ef2996106431b81f906e20eec00340f78266501c35582d9211e4364b9e810c81db0d741b086ab2bda5a1c98e845681c337e44888d0a800f04c41b8800705b20f6c13395df1d6a0ffc758403d81ba1c0c0e0886511a6146426a813101da06ec1ad8367007a532c1088dd4807b037453390b30e3a00f47ad405981ba1c0c0e0886511a6146426a96af0262064c02c81bb06b60dac1b1836701c242cc01e8f1509ba43f201ec0dd0382219401e871d0716013478540e1adde532c20d95e10f0a37cc2c64059835a517407086d331b61bd410487308027442468690fb1fee50ec009851b09563aec0c990e68027237c4728e7310d224440e08ebb0282063c7b8400f803209e43818283001e4444884910309ae117c28c88e510d207040a08f710322439a007c28100320a0c13c85a10e0609dc0a481c110be219442b88d3001e442c7fc910508d6146428d84ff035a43d4009816507c2325a009c5ab002632d465992851915004e26a927301ed003e00c82830292070443288d304f21c0c0078ff51fe611ac26b8518801f05240e0886511a6217c13c8703001e11ac28c84d721c606446a78f6c801f20d414082772202118402c854d1e2e322c0d690f107c2215c46681650b6a1114007801302c10a0e06e81459d2a064c8724019850216842d482790e0609dc819902f205a3f8c235801920525abc81584d70a9a322c0a282830a310516b57902b205a40cc47088dd117620d442b969d1d86003c0098ef902c206b41f0902680333f8c8168283028a063c00c8ea2828b11ac7a88907028a10b408a9653108a16c428142839d2a064c812428184fa016c19e93bf0316062474a90eb204a439c7d6855102590066044801884fb177403c42798a2e01e213bc03f00f109ae01f88088483093424687b52dd261ac96589690d3108b61168c58847f1bb49084239807e32ba0bcc6e7249d00febee8239100a200c2e282c529d605e46558bb51802316465283df07f6321c01f84430b7a2c6c21685b12aca45ea0bcd4eb100a200c162823902f2300c5ff8be917fa166c5fb41798dfe53ac4028803058a5f743de823f04822edc62d8ca719120e1cbc88443160a114c12a8775023e05e464f424184822e8c5d8859b175509061ef84da847f11fc656423987da08e4be6854e84730fc42e282392f9a201412f86ff24920b249468235079a09dc2a2833e847309040d0880507e209aca6c823f2f9a200c13b833f0a1e08e406f8c83190a32246438b570dc6259206fc0df226a3ee42a68fb284ef5e3c1f894d9100a00fc655856110062ecc6518b5d190a32b42f787b31aa614e40e4842c84d706a412042458212446c20090d484831714941423f8b8a5f3420a423988e6528a118c64729722c4a116d1f717d1088e37d8488843f191c5b68358824f09243dd821f15de049c57a421f84921eec1268be717e6049e36d8126841b428485787a72161082611c8dd4840f623493741ffa72e02d484441f98e221c6c2fa413980420dbc9e141138272044a0fac241238907a619a8339047a5a6a0eac39b073a00820e9c657099d069628392908227012c01c811282f7191c37685b52069026e12a829f0d3e026a0b9c5990165058e2cc842c829b0cc419c82f52d3504de36898e6817302e42f541298bd603fc2f44127891e0cea083c7930a724b144ab87cb0d021a1c9bc4105a0b63e542a9905681ff09dc44f80f181fe03c442940ff81e2174c13b893d0ada03fc2d485af0166040693b8c8a81ff168421640f18b4210b407885d30b9e1ffc05c40f181e216ac07bcc890b2e63dc62d40f18b52165c1909273189e4e8462c40ef87b6002a075c6452dde18fa074c3b915c1039ea9e98370e690396074837481c71e542cf40df824a0c72068c3e302e5033e11089b2819b0f9415140cb8ece1262060c68d1f3d00263518008817b1dd48eb40bb87c62802003c767000d02ae17e925e81331d7c1bc409382a644ba032c7c10519018e36884c880bb11c4679402f972e32d2012c13b00cd006e241806880174154031802f1f8e002cb4a8f848017002c0178fc720aa04ec025801b22da017480680632d5259540e08553067a2184431886522c609dc73988bf11e6))))) (q (q (q (ReplayFast.packedGroup 6 0x129c9c5837f28ea00dc4418a25188e102420293470cb2196c0a380d51141007e070801f0086201c0098cab0fea0f8402c87d10dca145c58780f715ae1e5491e8cff019a2d94124893502b61fb4308870d0df650e424982c281ef010c00980e1100e32ac3fa83e101ee2d9432394b90fd9038600f83e100b21f440218807002632ac28b82d115fa2c3c07080f724a625b40c182d11616248457a85b7322a2c6437d91bf04321e84b90848927021c242628a7081ef1e4c58540e18086004c00f880719560b4458780590fa21b943dd8ad72e6248f4585896d04921a5c3088af50b6e4cc458c86fb0bea124c57782230ebe592a00fc043100e004c655801f05a22bf4403801319560b44009805907c2010c1eb8b5f0efa0bb44ac401f8026201c655805900861fd43e8851701c2011425180f715ae04340ad801e821b0adc585401f87ea5cec5858af52872007a07bc6e5296e13e2022cafd1336265c3fa83e107561b9407b8249024e16d4215804507ae245427d870b15ae602c3f640f787c21b94a3a87e52a6e10242028935091a0c8c0a3870b0e1a19642c340e187c21b9412691c103ee597c253837f28ea54dc01b8935144a311c2048405091a493c32c865b01aa4d4a02cc043100e004c65586e50a2e15ac3fa801905a2016407083e1049a03ae0fb965f094e51d4a9b89350812101424697cb249d038600992b9180101c65ca84a71741016600c8013100e32ac28b805906020efc0b68bc705ee1bf202cc807002632ac00c82d10086145c2b587f500b23054bce83cb06522fcc606801f8f2616dc00f4059894e04f40be403180862c0a00cc0431606004e0218031100e145c009801900b22b942b58afd077e2b540708acb00e225acc8c84c7161a16cc584407185d60f8c3ba87890f6a4bd448680711b3e4f542a58b0881c3489c5724059900e006401889951326145c009856b15fa1e2401f87bb00060f840958ad515960bd407c87dd0d6e08c418a8d5d07864942018c8070a2e004c2b580190062010c1f095a112da4c5c57e86570eea1fd430381db09a60dec1298ac724120ee2018c043100e145c009856b00321e243da87bb15fa1fd432b803101f25a943ee869b01c20bd402c907711962b74c4d8939062a0fd42d7834117fa0e8c56f40e181c2489c56840e1870e0f8c2694031900e145c009856b00322bf4070803107c64ae408640e180260efc07b401387ae010c00c8807002600fc0018b01158e0f84ad0896b121a0e443bb825301d65d2432394b915fd004e00c880700260f44070401380260f4402180f780321e2456083910eee293cc7c8d1f2a3e25444a483dd0b5e24848e4813317fa113c07b4133a3ce03de56f925d15c5004e1e887d10f9e006408680f72e6225ac1f1839109a65d8c009410d80862b4207bc043158103ae1f095a112d62254372839104a61da4331866113b60b540bf40e180862b92018d51314a2134a00cc01907a24ae400cc0eb100e2ffc9d480f707ba628c0b086e501d600c4403851700322c9469b8baf0daa15ac55f896d021900660b086bf05a21b940758031100e145c07c80190d461f74086896d122a03843858657175d006607b803101d60f7416886e504ce1e243da8807003204cc4a8896d175e626c08685ed0eea195c0e9955f0d361f44020837b17225d6c19981451271058607b83dd0d7e03ac01887890f6a092434a801912a225b4c4d8133175e34dc3ba86572abe010449c974b021a2c943e888cb172205161748546826700644b680eb00621b54524810d97224974c4b8b8d030624b200cc0f707ba1afc16886e501d600c413388070a2e2454385977b0c8e195c5d786d5249a00645fe810d296a5612086c6fb2eb2540207bc2d101d600c440385172b42544c4b88baf10361b542028391149252d459240eb8062201c28b803f00060f8412680eb0dca0b44ad0951312da2ebc070856a81d70f84a37824d007e000c1d580310f12201c28b80eb24a225b44b491db25422cbca5a94610d6e12dc1288ccb174a0f2c5e240eb900e00fc001803107560f8428b868f0dda2e945de85c3079612142d9870f280a55e44b4815b23b6474c950810b165e0f5c0cc409f83d609ba018c03105ea60c404f8267100e145c1fa80eb01ee170c06494b507ae4bccb3981f50a8903de3dd831517fa2fc4a2692bf12da2484605858b1446071a075c0310f760c5404f880701d603dc63b825128c2312a07bc3e1198e5e7c0ad816f12621fac66c40eb80620f8493c809f0f120bd407586c50c960f5c6ae40eb900e145c5118c9a8063027c4038b5d006260c404f80eb07c222b2075c80717fd00c6c18809f100e099c07b8b7d0f421bec8df82192972113c075938100624ed430f83f681ef0e443bb80f717fa52e4227864717e25134376903481ef1ddc1c8878907c24ca47d48b2104ea15fc98d80db029211bc32381df0e3a52e455740ed8722411a04fc8070a2e027c2b583d1100e145c04f856b0d7e0b44372878901da56845b2896d0c8e1934070824d06b103b604f877f0daa1afc168826707ba0f8407680f70fee2ff207bc7890c9a5dec49c8935123e24348e498f9313616bc8f38b3520c22ce2076c8070a2e288c04fc6bf0f1203b417a809f0cae01042598938813f03dc07686bf05a21b943c487b5100e145c3dd810d0266) (ReplayFast.packedGroup 6 0x33420c1c01318f905fe0098b2282fb004c4cf41658026338a0b0c01307b505160098b30827b004c5c5413780262d9a095c01315ed049e0098ae6822b004c658410f80262eda086c013193d04260098cac81df004c65340e580262d82070c013160903660098c5a80a3035c97f402380a2098c13d83c5093a127c182802281834f6479340a384d256ac0729194813f037c617407180262d845af8b2b166e45745ab406b8dda150202ec03f252d00be009802e8067004c077401b8da214b4264801b0066057c94b84252eb900ce66d8013118e1b4429684c900361bd41a882df319216bc24886af129e191cc7d80a329f612549c1815f0252158409b969b0a1a05540a8803300e206641fe806b2e52004cbae971d066e03e4165809f24c61e8c060853701b22ea4475805c81b308b4b3b88eb12d62ff4486850b24ae2c6204fc09f0152341c91f89672ae21bb45f740a98026300a04fc013066e076c04f8ba92cee25b4443826f15b1027e19b81db0856259c443826f15f901c60d498e4806701c40c3800a80371bd41a882df05c2253c29686d1025204dc00d850d02623eac109807102d200ca04bc0131911022e85190df04da3b1a022c5ed008901be0799909022901163cd804480b3439c200904c808b1df439b4043821209141ff840321bd007e3dc86e7049a007a020c1510d3900f602b985e806b1afc168879507c62d94372973112da2454927846d12e2206c4b592f5110e5becb6b8035213201bc204873f049e092c1c2838301ba0d5440f8e7310e202a404f4031802600c4381826b001500c63728031007a01045d796fb27162de41e88b3c8083004c133803d2e6e0f6a01ec3d7008200c401e95a119d9010601883e10792307a01ec971103625a48ed896d122a221c01883d707922a9415e8c1e806b0b4435f86e50f6a00d403797310f2a0f8c1c2896d12d64e1c443891525ea1cec39f90992e8a493c1aa80d9245a022c8cb94cc80631f0c133803107b605b401e940b175d00f6b7d973107c626f44df80f680630f244098bfa804f55343a7889111660c4420280f501b6591200cc78b0081004e5508019129a004c92d85ab008600c402c85eb0bce14242e180771c26049c01340198b56010c070803100b2006400985eb0bce00f4c1285c300ee0c1c0be820124723b4c0c6945d008a02dc7b193f32fd600ac6a38593056601e4489969720fa07bc0d88eb9261a205438e88351e0a0f0483a40458f761b3c09e97850dea025a01ec013006216ac2f5803d083a061c0c6801325fa1d643ab87510db600c42d585e70bd6010c02c80190f76170c1838201247204347a58045027a244c9f98cab0366075c80a89d92b210116183807705ce63a4c6e867b00e2085438482a500890436183807703620544489856f31d20b9a038c2a9055606d201ec01325fa1d643ab86db006216ac2f580430032016405580e10f7601dc1838201247200f448982e71a9663a4c6e850d031a19ec0a88215030e011608781b500660a9a01ec5eb0bce0c1c03b85af0ac24f143c483dd280a25ac48691cd0f5a1ea432398dd05ce01e4201920707ea2cba018d2bb0086016400c87c3071e006401e8bfb00e2143c0b280310a5a148c01e8c0117ba01643a88be90b6a1bb4aac8b3715c225b41c88cb911b6545c32384e117fa10f49c2403d8062148c296805900e200641f0803d16be01140868aef18561b143768240821b2c0c1288c58808b311c57e825118e500f601885230a5a1c0c00c803d15fa02cc1288c52807b01641f080b3007a57641288b48807b26244c2812b158d00c62d5805900e200640a286db068604340b083e106fe00c44c48afd130a2b1c5818539007900c600c87f50026496c28e86db094601c402c81650ee216ac28783e106fe2bf4a858b5f15ea0bb424680450e9e54dc16582490061059600985ab0fb20f4400c807100b216ac95580130faa1b7497e81458a1e02cc1a1810d028a058659b8c0117f634dc570414587c2129c57e950b160504f63678ed082673b148a284af2265049e0aa8264821b0fdc65540e1a576006400996f9071901c600992dd0859016600996f880335e4c009c807002608e495d80190026201c28b803f008601641bd83912eba2c1c5b182d107ae288c9048ca103b6246202cc05900321dd400988070a2e00fc038943080b3010c95d8019002600fc3dd975d160e1afc1688059008232a418a88850daa1dfc3fb40719446328202cc03f0899010632682b4803f0f54c3589368033004c01f8cb28027038403884d5100e004c65580190d7e0b4400f80590dca0f5c5af96fb172a04344b6888711b62454927804107aa0ca4323821f2f3a52e455f8581182a1a5c0ed85b504de3ba470a84e6821b497460640f785a21b944b68971122a206c92797ef008103861e8805880e301641e88013003e2fcc009801f1416282400c880719565dd41e58be7182a01c45fe80e107c62e54bcf815b056e3032070c7910d7e0b44372927911722d944b689710c9e194448a881b249e5fb42024071aeea006402c8807002632ac22780712df613e2018c7950f222b5cc0b8b18803f004c40385171956016400f803107c21f44372824d2cbe129c1bf8abf28ea220c49a8a2511520af200fc3e100b21f44403801319561b9428b80e1003e09348e081f72cbe)) (q (ReplayFast.packedGroup 6 0x44002800d1d4a3e4c7aa860b07420c241f9883f106a0d2c96793c1203e3bf411b969b00b215440d49050806f010c01b8153067a00440028f93023a3d5201bc3bf067a004400280431d4a40947c9804904da405c11e8037075101260029025001609143818ea501ae010c02495ed2bde0ea46ef821d047a407c80b89d5111a0b5a024c00d000a002c12280111f26010c184860b1eaa024c02e8b0700ce0f84093403786120c9c3058f54802300dc0ca80051d4a012400280371eaa010c812800b1d4a035c0a7826d059a405c11e83a9074e0c2419e835d203e068477e8b7f019e20fc008819f022e17747c14037800a409400582450e06010c752814f006e01241369017009708f4896404982ce068477e403781fa3a947f3808901ae00dc80b82270fad00de0ca814f29cd001602480430742010c025800d080201240a7968721da53c485a8225009a3acc06a8037000a0184bb0810300b1018600684011d660124021804b29e2053cb4390ed216a089419e83a9047a4d240e292e3080242d406a8f13010e0f64102404b809200342008eb301aa010c7d6813b0382217c4258061009643b2030d68702a60e8494a8f68809704ec00684011d66035402481c110ca218c01b800b0086012c02c8e0b2826089484890b501365612028c7a10c79012e09d81c110c6012c91c824507420874108871d297e11a487191e521c10126006800b048a010c02e8401000e43a43818eb301aa012487284ad009e072c87396c11b01013e0a481c10c1e2192024d2270a6214cc0ea9728801b412c86f800b1d8e0034021805d0092013c21d85df0a2e1774078833d229a453c8a9846b02920144033808b059a56148c690c3038601341f44051abde57b48a69237079e04fc7df4049a096437c006804300a2012476380370016177c2ee914d229e11ac0a480db01c208c4bf1405180160a6402785a90bbe145c849945f23de02ca027c043001a01263f9819a801b437c184904b0086036c763800b00923efc006804f0116428c028831b1f02078412c83f280a30ce4028817d229a11942359149134e453a028c33902a6116c07c813922aa091423184692606452cacc9148809f116c11e804f04ce01440be81d5048a5a6c3928112809f0c241938f8107e62114418883f10960c6476380db015a029c0ba84a3010e402c793804f229a47bc236845f22aa463c8a5404f9f02116c0be81a903aa07a48a99499229d003609d804b00163b1c71380db01f20c240068327063203047c0822f059a08841f99155218621140308831048a16340568725094647bc20b966e801b3b1c04590a3044e0032024c00b0086079c02782990116073c02480670489073e0a781cf05ea0c6ca92819522aa05ac23184690866452c2099148839f116c19c81cf229a05f40ea810a839f11ac22f914f2b16452a027c0432096002c0f380f9047a0c9c02780c108b6073c1e7817d25c641620f3c14f045e08848aa90c306ba54920e7c23d08b60f3c028817d8a660912089d15508de453a028d14d08da11948aa80552291013e713804f009a452c861835d039e561c31d87148093412c06d83090086014404583271f02044c7df80c100924b8c79340c181b60c241938f8102825222028c00b1d8e036c0be800d027605247df914f0bba17842eb819b22a245348a981a10181003601b830900a220849ad800d10ee3e040f38327214508d62d0979d2f35084e2da9558841b5ae403340f587c2293c3e240b9995e15b43c0895d112a2ee405c8b6303a21ecc1228e1f196625744868957000630141c096d51a5a11bc07a965326fa50d205cc24500160f4c2b680b9048a002c147928707922f6205cc3090f022574486824500165d24b6a93d51a26191c2b08213051e0b4403c80b90a8a08ec11a820d295e4302109c3c7278e1d720bdc7e924aa0c82033c05d160e2c0c0bd806712ae4724109842d0f125b242e68af280cf084c216817b239e0c84a0885972cc21a1c340877323e61e2429682950ac2178c2d785c304ee1f8c579852515f223a4486896924da161403383e102be2b82033c7890fc625c440d8985067a019cb9a8afe80cf15942b18789088654cc83083970abe019c3d38406852b1dcc8f985cd15e65cd42da827711d21e245798aff0b6a1494c0e8af882f72b4c1f1971530d20b2c02e8003070e084c21687730dea0a540af97752fae05ec56f4295852a1dcc14b91cf01650a5614a8af2842706fc9be80e8837f05bc2d085bf0b221a9c359964b0a8604642ce81bf04265c8c1fa929f05925b7c76b42978b86148c2e6895d121a2b4c9ea856116350a569398320851f0174583428d92c625c48ec428985ca4bb2142cc15184a16d45f9428382c602ca015c02b26a10a062d98106817b4d049b880bc84fb477c5af427b8ec205b4a044279891616644b0834e84ef1e244ae896b272259820e8c2eb2fcd04fe09f81d084eb0f4cc5b83388027004c3c1405f8026017a121c013048509ae0098514823f004c08f426980260ff2132c0132dfd094e0099452849f004c9a2424b802631b2122c01304d509060098cf08463004c539422d80262f4a111c0131791087e0098bbe8413004c5fa42018026319a0fcc013163d07d60098c7883d7004c66f41df802632d20ebc01317b5074e0098cf2838f004c5eb41898026) (q (ReplayFast.packedGroup 6 0x7438f88b5126e101420481cd00f2002c0bc859701d6007c21641798942460c17480ff0316064414a81ba81d70b4453b8a7b0d7605e42cc80eb18b9073615282d10e3e22d42048405126e093453b8a7b0d76007c21681dd0e921f2c4ab91f5039a24c4c62808a83bb0b4435d829c81d75dd4059401d81d600741fd83dd07de0fd4602920114065b5c5ca415d8dca27f414687e91112426407b40eb803a0fbc054401d82ba0b4400e83fb03be057400e83dd03ba088c372824d0d7e03aa111c6e5049a48f41fa822283bb1b9412686bf0b7e16840b78591090e51c20aec2a9003a0fec00181f881a305bc2df979d036e51742d0819a803b0fec1ee80d102ba1b9400e83f5077105761fa82d102b903461fd80d103b90a762cc80b302f25dd40454179828e1b9c0bc88ed06460a7200fc16f2f3a16fc4e5859101663174243801e81a31b941ee801d05521b9400e86bb0f2a55dc1778b6512da25ac4b8891525ea206c3868355130a03442048405070a0a72154c3f515a5046e1f08a0281830bb43bd83e1023501661e9805880a70304029404b8e06012a02cc70300b1019e033805281731c0c05c41bf837e014a043c08700a50036381800c841b083402940118022014a024c04900a5018e031805285130a24029401b8036014a153c31300a5028e0518052854b1c0c28b40e781ce014a151c54900a50a7e1da80528537173402941e383c6014a14cc7032835027604e8052852f1ffc02942958e0614a2145d19500a509f6820805283e31c0c0f8427bb0ae014a136cc2700a5098e145805284bf1ad40294259a1b2014a123d2d900a5091624b805284830b8c029423d8e065cfa11dd26300a508e636c8052846f4c0c02942318c2e014a113d5ab00a50896beb805284434d34029421fb1d6014a10ed5e100a50846c6e8052840b63c40294203b1b6014a0f4d8e900a5079ec64805283cb0b0402941e1b076014a0eac94f00a5020e0418052839f59fc02941cb8bf6014a0e4d31d00a5071696d8052838719ac029419d8e0609120bfc66f00a505f6336805282f70b8402941758e4e014a0b3c72500a50596390805282bf1c5c029414f8e26014a09fc71100a504f637a805282731bcc02941378da6014a093c6d100a504763668052822f1c0c33b411385ba014a084c72b00a5041e296805281fb148c02940f18a66014a071c52b00a5036e298805281ab1cc402940cf8e5a014a065c73500a5030628f9839006502eeb5c827c815b03dcabb40a7807e328204ec6f309f9026e01f8c8a812700fc5dc4091807e2d8a045c03f18b9022601f81de810f5cdc00840098d620022034c79319e90166122800a80a701a402c8c57195e3214bba810900a616cc0838599039501a602c835318ad01863d991df2ace255a02cc06100b22c0400583d3079a2d745ff8c8502121dec02984a5277632bc49e8bb280c3018401f851700b232bc08480530b6a49cc084816d16025fdc17f92d3079a5c245cf83dd03322d1414681110ef622640e8406180b22ffc11c805300c20f84c23406180a6042437685b512d22c041f088a51536056c0bd972716b9016602c823900b24a5c65740598dda014c2da81090d92091c6554053821232ac0298c8500b245745ff4059a6fa10b2029c42d1766014cbee8cae80a73214122800b30a604245ff84a507c22d7402989690e3e16ea029d25d24f214d2026c15b2e4d012e13d82450ff1012629685a90bd663a40344047891612346164045a30245f201bc1610335008ec6381968023008c1f7805d049e004495c98632f0e057c0b6927f04c6012c01b8049048205fc0eb813d02ca14e40224011921e011c02680232572618cbc3815f02da49fc1f7826300960ba412f805300221de402c8b4d165a038c56440598ef201849a08ad312ba079444a8b6f061d00465d7801116d5014e0298baf00b20046c8c837d002101665a19273169d014e02992453231014e5698053165249cc5934053a682257444a819d07222d4c9398ba0808f01343ef80232572618cbc3815f02da49fc1f7826300960ba412f85af00a6011c02c85b518be01845698b9b0b322e9c6ce406187c60df405d93410596257494f92f525a1016601185ac808f097c0bb87c1008e0bea029c5af009a618c95c978702be05b493f83ef04c6012c68380230eda1d8412f81770f820eac02c8b2d15922dac1f1877924f6038c2668b4d00a6011e92580470e464a4202cc5af009a5e1c0b683ef0b6a16cc0dd80c91695013601192b930c65e1c0af816d24fe0fbc131804b0099015e044809104e501362d6805d0685008e95c98632f0e057c0b6927f07de098c025876d05d2072494c802328d248742d785970d6e01345c4895d12ae015c645906715f2313c0718baa80af472402b925d32322e8a02bc89517722c1c5b18ca106fa0672026c1c903be0126024810e80971d843ac83ef0dea097c8c98aab0d9a49d490e863301960274164404987c605b493f82e92f0e0fbc12f84fb0022248c2d78057121e092a01bc189043e05b412f927f27b60fbc174813706fa087c1f18011124655542d786ed03760324100401187c625ac4b892f510360d34202820305964a7a006c24500f100160088005001a010c01b94d52efa01240a980930096377c7c98fe1203e0d2c5694049832a010c01b83a10612) (ReplayFast.packedGroup 6 0x77c1f08015126a47240264015a8b602cc24585c30976077c08b80a90f7200d400a896d009b625c04b40358976045c12480eb0025005605986bd0dca24ac48180ef021a1be49d98015278d007e00681170152007406c84bb03be0f8437280e105a21afc126965f094e07dca3a8935080a1024be5870c803b003402c80e10232045c054824d0d7e1234a9b801980ba077a006c6bb005a017400e86e7003e1e044af8957122a472400c8117009a5cc421696c9158600343c88b8f006a2ff2026c02d00ba10b400c8117003e1e044ab895f122a257400e86bb001a5d7408b8c05091a23ec37384d5006a322c03683af1951006600c805d005a10b45b1804d003a123400f878112ae23ec4ae889509aa1aecc4985970b3202cc036815b19165cdc1fa8c0504d20bb41d78111246232a4046831080db322cb979578809b006402e9753074202e200cc02d003a007c026878112ae4724b98806d003224b408d8bc68033007400f878112ae4724b98802d009a618c95c8ad3033a0062036d1c92e3a5b22026c78112ae4724b9b804d1586084c600404dae6e1e044ab91c924ba301c3c0895f122a1b9c35d83e1254e1e94124980b12fd00d612a980a803f01743bd801f006a003459b8b6310262b1a01ac01f003a04643bc86e700ba246c1e9800b006a02cc0b9851124e61d0465082cb314900d63bc972700da056c053823f247d007ec318117003a04643bd877900ba007c5b18ac7006a5cdc595401f8dce14442cc927321e62b3a00ec119003e007402640a1916e4b7a00ec05d01421aecbba80b30b321f2c4ab91f512ba4bd42e1890f018609e40ad973b23a60f74092810b01ea007406880cd0e86601c9fe8b98803b0f4c00e40f580160a940cc40d180ba2d8a066c5390d7616643e5895d0f660c243bd84bd25e21e3465940c3921e2f045c28c0e81431aecbba80b30b321f2c4ab848b0f6603acbcf844f0492056c7f782791991013602e8c5d003f048c0688255019a0fd4075801f0b5e028405980f501ee013406140f58dca1aec09a40c3902e52f45a4401f81a2095406680eb07ea048c0a281b90262007c07a8969102e2dc42cc80b32e4e48c4061414581a2095406680eb07ea048c37286bb02b603dc09ac93712d24b1c07a40f7a3b6205c3c0873f17d20f841d940f5b12e2fac58e8c6081d70fd42e180f52f3d033606881230dca1aec06697750166166466987cb12ae4724b988baa819b03340ad8be9174649a4966859901665c9c5a440cd97d203345d140d1824603dc0ad816901a203ac0a280cd17d103ae35d9775016616643e587d312ae4724b988b8e81a31b941fa815d0b8662140d280eb01a204d207bc12301ee5e7c0aecbe910262bca07bc12300ba0034091803302c20a940cc80f70b8648c48e940f78dca1aec0a297310f2a0f8c4b5938725ea1cfc3bd8355158a26bc07b414595a6204c5c6412382da618cbc3940b2fe24ae40ce801902462b1208bd709022d04d6287851d02e61d02091cf4d15a50466016842c822f0074a0a40f5b10a556c0b481a501d7083c098841081a30b2cc3040abae66627204fc5d7005101066028ff1195100f63c6925726e25982016c5bf00530afc12e802d0b425c4401489cb0f7e1674bf4816f2c9600f42c881b9036e1d5c3b6875f07ba0fd415c870903b2116402096df0156048c33a809e8157095c19680d0813f04842a780712eba027c06f8bbb189e01ac04b404182de16840cb8199052208d2014c7bf007a16742d0964b0eae1d7c07a80290bc6045c0204029ac961d7c3b68757023200b4014816f0b4201744e587bf022e04d40858715053203ac0b38215066e08dcbae80ab002602cc36387c72e5249ec4ab8bfd19fe2ec208bc19d037d03d62f396630bc903ae0cb8199052213d2061c5a9016a065a058c74d167e462405940ad8166058c08a402182fe05f40104037a8ba00da037c11331a101960b08e1280af065c7ba978480631dcc3974025a07e4074c3a401f84aa46fca5c863703fa4ec4a80401984ce00ccb9b801f04ce0b4403c8117073e00cc02583ab0a9e05b4804801907c632cc0ef878f0a9e0b4435f80bb1236257c4ae8963110e2254486881b081a287c02b806f03a22d8a00cc26705a201e408b839f0a9e00cc00f816d24fe02c485082e902ee012c1d5801907ce2ccc0eb88af136e04d4427961f1f7900662a78025038e05143a3801900610096372803b04ce00cc0b6927f0eda1d843ac854f05a201e408b839f201202ec48d956d26ae258c236822b1036103401280651f79007e13382d100f2045c1cf803307de153c898401984ce002cb7d82d100f200cc35f86e502da49fc3ac87610162153c0e387770f12552400c8647045a5d949c2400d815a003400f8ae0815b02b40068c0501ea3002056c0eb085a00346028ae117ee16cc0ae401f93fa30144fc9729015a2e3a006c00d1026046c581400d803a2c1c168801f2e522c1c35d8c8b01d610b4006815b02d205ac13c80b32eea3174b9786e7103a1234650957905265454480400d81d610b46458b07049a1aecb9d8c5d2e5e207465080c3032205e40064191836a04944358ca9062a1bec10c949282f306bc11e839b1f15030e0dd81b901860494098886b19520c54a5c83491c0d03ae2df85a12c9605bc2c8854303e1007e58382d10d76)))) (q (q (ReplayFast.packedGroup 6 0xe4401340178042006406681eb2afa003400c82ed07c2005c215813d05360fd40fa984712d2476cb7483b1190e07e4124868901f6044cbab81d28043012c009401d801a0374027400f885a00ac0258013009601d40158019001e036411f80a8801f00ac03a80d9001a01242ba802b0032024cb9987e712d2476c03a896b11d225b446d8887019a02840258099027a15e42bb833d020e049c251802106121bb407080ef07ea138cb2a80a9049a156ca94986b05e61b1406b800f059603543239035190e007406440ef801a15d408381270b2e0fd482f8dab0bae4e9c1508eff035e041404b40d78806051c09781c104de218411494a0819309ac2af4099809200ac010809300ea012c29b80c901b20064c23896b0aea1d941fa8315012e026407740c980320324104812b12621fac10040c98b6a12348f840a1801a008400c80b301b203841288087015101d60158074812700ac1ee8019282a0f8405440498056012403ac00d010e0a6c0094049809200ae216800d005601d4010828f0126021c0864093821e4e544ae890d12ae60340a1809a80eb00ac08780a3019250444ae890d00ea1584049800d0536175c2ee80eb22dd024e05193d5012501d60158075014650444ab88fb011647ac04d4075801a03f42e1829b163500ae00680c900ea019c00680210f92078405984eb12be236406b8281005617742e98b1b001a0a7c627402b801a02cc8b2904f01ba02848b481030a32239443481c1028e00ac890410388ca117c8ac96af22bd035e00688a70a1e03f40b381090bbe1784482917121d2413c8b480d7045e28b40814075801a021c0a58c01029648049ca8957028a056cb9991c92d9201d45f4414b87c2142c38f8969026a313c00683e10e3e25a41338135190e08344ab91f51262056c03ad79f00e90516006973323921c14b648c8717d60a6c03a40c98192026c06480a307a60a3c1e4842d0ee64e544ae890d12ae050e00680a30f1a1b243b9810d05ea0a6cc2c808b091a0102064c00d085a0f241e98067019214bc60041358b664a6a064c00d07a6019c21683c92d72255c8e491f5042604d403a875300af6464c89805680eb00343c496b912ba24343b980fd0b862c6c2b087a90f5a4f54323837b04f6032494880b30a0a073c03a98f308ea0b2c5c88245077a076c8c34135801a10b41e983c90536003417a878900ce5ae44ab91c9042625744868773026a61645f5909b17f904d6006878900ce5ae44ab91c9042647d44ae890d0ee63f7cc8985b305ea61646304125801a019a026c5390b660132091c77305e2473a044c00d0421017e2b88253012d014609b825524360142010c02d30c60f4c09280ad1b2600b4006812530c602b417a808900be0f4c0f98083054e09541448020815b058c0094089824600b4c31800d024a058c04484a307a6079412186c30f2202b4054864b07c2357493c4125801a07840594123805a047c0598163001a618c1e980131b2607cc041828a823f00340f04077801a0a9a02ec05d00ed005602e801480830174020410180ba0402023c05d008d046e02e8284805f0174017408180ba0202009c05d0025046602e8142822f01743aa410f80ba15b2086c05d2eb903de02e8b7681eb017452240eb80ba5cba001c05d0005038e02e9728819b017412740c780ba303a061c05d199102f602e8b68817301745e040af80ba32fa055c05d16a9029e02e8cc481470174659409580ba3012037c3a100dd023602e8c8a80e73f749678f8c80df153c8a340698612018e043803280af2e34aac8b9480a304f4037404d8b324ffc91a91f8807f05848914031801a0a6a015c05702ae00ac2b7847b001a5b04183923901f208c4b4d85d700521774ac485e1007e0dec2b0842d00620a6c0318163016618e4bb880b500a2341c02680690f8e25744ab890d23921eb465996c918b1018e01f8089002a045406c8073284e02aa02bc00d060e5a6c14d8157005615bc23d800d2d820c1c91c80f90462175c01485dd0bc2015c12c8063016600fc2168031009201dc2ae9273189d01de216972f0201015e0ab802b0ade11ec00696c1060e48e407c82312d36175c0149589007e15840af8051085a00c4024804d0aba14e4659808b014e5cbc1198ca8809b320464380bd1905012604480d931ee025a018c26500620432015c00d02ae5b04046830700ee5ac42b782a3019611ec7d38049074e03e4059802d009a3b4c015813d01460fd4a2e8a528057032c0c68ed700ae04f401580cf0d3e0fd433481b4809b055c2b7847b001a5b04b5880cb1f4e03e41188077009200b4059805d2b120c1c1bd85610b2e173c04e8095009a2ddc00a9411006225744868ae90f5902560c781932d320532046c00d02ae5b0418380772d6215bc065847b1f4e0124059806d1da602540578287030e06040a6406d8316002a02cd38104c6038c265404da3323b7c25591b0809700340434035861a1cfc18b401f87a6364a00ec2f51b51005e347869705da0f8415d83b0802b092c0c181890b6210b2006c00d002a039404b802d04a6045408f878d002e0bb402e8fcf03bd005e054804b03be618cb9b80e12df6043a00ac00d003a036400f80c707a60054216816f0b925f1c3fd80170296150c0f6825705f209d41559419036d005600f800d022e02a400e80d90976) (q (ReplayFast.packedGroup 6 0x1b1c3e689572392021c00094b9053600b4012925d094a2fb2012cc07274a32da011c77b31e5004600682248013012c0b040038612012c0194001801a021c00680110002002400183090a9e0e8400a813d054e058488d9121223a00bc016903901021664059801d223e0752008c0010366003418483a10a9e00040d58011010e0092008cffd1e3a06c401a90388003004401181a7001a002400183090a9e0e8400a80372462012c01282a70052179c00b877b1ffa40e47d891230002447406e96a92caa15540308124806f0044004819907de00960068003002a0c2415381608047002400183090a9e0e8400a803b036e48c401190051e4641144f18f7a804700340128ef520023f947a7900701a613740a0846d00450096006803f004a3ddc7be80d309ba00dc7614025811e03cc021913b004a15d413f404381e6023c7618085106e410c42c80be807f3c7c77d8ee32cd6353a01dc00d00060c242a783a1002a05b41538161007e3c74892911d09ba034c74c803788da4742008c00d0022021c006800306120e8400a82a702c2010a008c00d0052002400183090a9e0e8400a8011006e06840b685e7054e0aac0b0803f002e448488d9039224a44741a28fb101020374236812d02761664bfa4037801a0c240018009002200540dc82a7010e00dc0858268802306ec00881bc80474c4497540119eb2178a004c00d00220c2421d8003002a01dc01940038006176c02d4003801a000c083801506120e840049069026e06040c3803b034e0684113820304aa178490d80228077003418483a1000600540048187020e41a40c0803b0346071201dc00d044e01442f0802382b2020a004c0030612153c1d080090bb217540d490491d8a450c792814923c5002600680290006041c05983090a9e0e84004914502da02b2004c00d0052005c3bd800302b60c24083816d016202cc36380f10a9e1f1c4ae889506220c3c08881db03c60192001c3090006002401d85d9004500ee0068009032e000c08380b30612153c1d0810b036e17547568133201241247de91432d5213bc9c440098012000c184854f0742002c0c68f25201241244f18f7e806b276409d8fb080130034001802d020e02cc184854f0742005c2ec85e1036e042c22a81632086400c4ec8f2080070034016800907ba041c00a81b3035a00d41f7945d044e0ae400685e1002e036c07e81070612153c1d080150006037c22b8451039210643ad825e8007003408380b301fa321c001878900d6313a01ac03b032e00240d98035134e2dca01ac00d032e0444016810701660c242a78034807700340cb8111005a041c05983090a9e0e840998035802e012c3bd86c70f8e00dc4ae81e3112a4fe2004c00d020e02cc0048029006a0c240258109074202b46934035801a06ec08380150612089c01d4009801a041c078830907421764022810b0332065c004805300ca595c3e0803480a70c241d08f751225011600685d9002a089c0068309036a041c01dd45d0336021c0b040358396244a018c5390af9005601680450062191c01a8019002a080437680ed190d00d60228c87006a16bc022803b001a0e443238309254a048c060894b0166205c2d4810703ce08349a0817502e202d411c8c08807716bc0228309015e00ec00686470386030c3c5820b0166026c0f34035808a191c6438391006a0232022c00d00a601141458074808b01140188063055a00b405980530c8e01b448981ab00b2126a036c00d00a6018c03a8031055a0114036814f0612553c2f281a903564f92022c0450062018c1568053061201e41d0854f00de244c82490090baa06cc0d895911f22276203cc03100c600b4059864700b3005402c80f6808b014c018806300ea0034156807901b609b412a83f500fa04c4bab81fb299617547d08401008901d6006805300d1018e0068053061201d40314093801a088203ac00d020e0a2c029c0750b52014a03ac647016600b400b877b00ea1e4cc79804b013101d601680170166191c05180598f1a082a029c00d010e00b400b80310c8e0c2402980a30f1a016403a828e80b30034051817502ce04fc32381ff016a132c02c8239083e59941958e9b042e045a029c00d005a005c0ba8167027e00c4323830900a607fc05a84cb00b208e420f966506563a6c10b854f175e03d401a92cd1839014e00b800d0062191c252806723be25744ab890d23924a9492e8bf2809f00340294031801a00c405985a90612013a03ad1df267e2572018c0310c8e024c3bd80750b32490c2ae895d059e028a04cc4a504163052049c031003201d42d985390f26191c00689cb002e087c2cb91f911fe4cfc08a4075939610b2018c031012d014e2d4821e80630c24018800d016616a4027c05302ea00342d48127256211f407e81390b864b548f28413043a10da018c0310c8e321c184854f0d8e0eb4091895d121a251405c4049801a098406282468077046405340398c163f72001c0c7000602e201ac773060640d44a586812aad00ae0068017001e02ec4ab91c9010e00ac1098035166a0f8409a8b4a806b003400b800f0f1203f42e180310a9e2c6c2b0807a805700340438017001e02ec4ab91f516765b6c2858b2d05362d3200bc00d010e005a013c039007600d200bc0a9001e039400c83e105da005c3c487772652) (ReplayFast.packedGroup 5 0x2407e816701220056000800d0f1200ac0339863297200540099558802b000459a8f6716a1004e00085b50dda4a9c59d4009801a00040028b5f000e00440168003001203fc048802b00ce0034059807d00fe0a9c323812306f607ec0c297b880130004006800516be001c00880b3239e255c8fa91c9005a000c2f185af001200acaac991300ce012c14f8b3480230004006800516be001c48d85a9020e178c2d7802d024e125400180090f1209dc015890d00ce516424882c730b20812004c001000a0242003c00101ca00160018121073a5ee2001c021001a000c0028007005a003c1108282800f00140018007005a003a003c00d000e5e1c5b98129044216bc07e84eb12ae47248fa8056800f5e1c08640058002012c0384003801a0004001808700e1000e001809f001d000e006800102aa055c0a8807d00fe002c00185a901fe062c0c985db016604f48f6827d1d2a001c07381ef245641aa001c00b07a605540ab887302a2000c2f385af00260434074973301c61f9c4b488170e3e48049ca4003801a041c2ea8029000202cc0568013085a04340268072800300340008003002a041c1534003801200a400280170005001600280b3001200a40b14009801a000400a80030bb20a9a001c00d000200541134001800600b400083090011000600083bf001a005c2168067002e007400680050b3202cc00a813d044a0b2c8ef895f110e00142cb86c90ef6004404a401d801a477c4ab91c9000a16640598001002a04f411282cb003a0d643c8909b2d920a6c5f5401da3be257c44386c90ef600142cb801185da1d2c126815b289609ca002c00d0612021c002811302c200041fa80230212004425185a922a2413c8b2821b003a3e9c8b44011801a001401181650612021c089816102f600041fa813d002202dc12d98c301fe38f2011c00d000a044c0344011801a02cc0028113010e000400a94b9053600b400b93ff0d8e019c4ab8011085a011c020808a8023003401680170d8e0c24043800502264ffc4ab88fb239247d4008895d121a22544af892100ce1dec0b080010536005495083590c5e1e4495f811b0722048c03d83971d7e40e4013846f0292029438e4011801a0014089802d002e019c3bd808706120584000801529720a6cc0a8fa7256a57b40a9819f032a03fc0ad93af08ae1d8c063802f128e301a002c00d00020a6c09e802d002a00440598005002e1dec011805c800b003400a813d002200041fa8049010e0c2411380cb02c213d40024023801a005409e80110166000404394b905361dec363802500461f24017cbeb274a3182012c00d0ef6005409e80110166))) (q (ReplayFast.packedGroup 4 0x140aa815702a21584001833d00120bd46c99187001e0f4c0ed806700165ccc0088773041a2bc44ab8647239208440598163000e032c1658271027a1a440679251023a0f741034011801a002c00480031b260f4c033800f000a05540ab8873190e10b414099211802013c2858c58801700240018d93000a0bd419e842d014600341e980670d92055c8c380f902aa1584106895d121a002c323805512ce495c01e80a70f1608ec061400b801a043c007815502a2084405981630202001c2d780cb0bce062c8f64009800203440068001000a2d7c2b08789001202cc005806700562bc432380888017003400480b3020e16a4093807f016a0ac4089823880130034000800516be1e2448d856100061b1c8e7816312ae46d48e4864700120a6c00a4009800200142b08b5f0f12246c8e7895d121a1eb44ab91c902c600242d780ff23465012004c003067a00140a8815502c6001c005807d00fe179c0c581fa800f00042f085db00723e32002c00d000200145af800712360024094822101fa02cc01686c7239e255c8e480110f1200745a695590096004a00ec001239e255c8e48213009a2d2a008c001001a00140038009044202cc016812901fa246c21680ab31ea02f2004c00d00020014003891b16be000c00880b3005a1b1c8e789572392) (q (ReplayFast.packedGroup 3 0x17c00c80e5012e045402585b301520f84a02896924da47e42cb821f0141000e000800d0006001c05985a9020e00140078b5f01a22d5c01585b300ce618c05a8b3709964f445ad8431048208e2003c001001a000c0b18009050249cc5ab8c4f001e03f42e1800680130004006816327fe255c47d848b01a2023400780310b5e03ac07e8007852e02742b74005801a000c2d4809303d215ba001c00d00060024002815502ae21cc008800b0166001c00c80a901c2094414d80d8802300040038003003e0392005c009023e0034002815700060554004926f0b52001c01680170112015400d400980020394003c02d001a) (ReplayFast.packedGroup 0 0xb42168001001a000c00b80050166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37490 : (runProg 6 (evenMask 217) (s37490,get4 s37490 0) p37490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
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
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h64 h78 h79 h87 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37490 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3292,Z7347,(R u1 Z4 1)⟩,⟨Z916,Z4389,Z916,Z916⟩,⟨(R u32 Z1614 32),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2575,Z6474,Z2575,Z2575⟩⟩,⟨⟨(R u68 Z173 68),Z3506,(R (R Z7482 u64 64) u80 80),(R u68 Z173 68)⟩,⟨Z1108,(R Z4600 u107 107),Z1108,Z1108⟩,⟨(R u68 Z1863 68),(R (R (R Z5755 u42 42) u106 106) u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),Z6678,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3738,Z7667,(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R (R Z5153 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2022,Z5966,Z2022,Z2022⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6940 u80 80),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4136,(R Z7790 u64 64),(R u78 Z683 78)⟩,⟨Z1398,Z5411,Z1398,Z1398⟩,⟨Z2319,Z6226,Z2319,Z2319⟩,⟨(R u121 Z2979 121),(R Z7128 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3352,(R Z7418 u80 80),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4496,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1718,Z5576,Z1718,Z1718⟩,⟨Z2613,(R Z6530 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z225,Z3585,(R Z7521 u64 64),Z225⟩,⟨Z1127,(R Z4683 u124 124),Z1127,Z1127⟩,⟨Z1919,(R (R Z5778 u42 42) u106 106),Z1919,Z1919⟩,⟨(R u117 Z2740 117),Z6767,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3789,(R Z7693 u30 30),(R u78 Z478 78)⟩,⟨Z1325,(R Z5191 u124 124),Z1325,Z1325⟩,⟨(R u112 Z2061 112),Z6022,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2900,Z6988,Z2900,Z2900⟩⟩,⟨⟨(R u79 Z742 79),Z4184,(R Z7822 u64 64),(R u79 Z742 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5451 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6302 u80 80),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u121 Z3040 121),(R (R Z7201 u64 64) u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3413,(R Z7439 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z4552,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1771,(R Z5684 u124 124),Z1771,Z1771⟩,⟨Z2662,(R Z6558 u30 30),Z2662,Z2662⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3632,(R Z7587 u64 64),(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1177 87),Z5074,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1963,(R Z5802 u107 107),Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z6830,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3835,Z7724,(R u4 Z557 4)⟩,⟨Z1344,(R (R Z5353 u42 42) u106 106),Z1344,Z1344⟩,⟨(R u121 Z2126 121),Z6090,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2919 57),(R Z7026 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4296,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1497,(R Z5480 u107 107),Z1497,Z1497⟩,⟨(R u112 Z2435 112),Z6358,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7250 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3470,(R (R Z7460 u64 64) u80 80),(R u4 Z155 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4574 u42 42) u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u4 Z1827 4),(R Z5720 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2683,Z6622,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z361 68),Z3691,(R Z7644 u30 30),(R u68 Z361 68)⟩,⟨(R u87 Z1218 87),(R (R Z5105 u42 42) u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1998,(R Z5836 u124 124),Z1998,Z1998⟩,⟨Z2806,(R Z6886 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3878,(R Z7751 u30 30),(R (R Z620 u14 14) u15 15)⟩,⟨Z1377,(R (R Z5380 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2242,Z6154,Z2242,Z2242⟩,⟨(R u121 Z2938 121),Z7084,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z877,Z4340,Z877,Z877⟩,⟨(R u32 Z1557 32),Z5524,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2497 112),Z6422,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3231,(R Z7292 u64 64),Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3312 u96 96) u124 124),(R Z7352 u64 64),(R u1 Z11 1)⟩,⟨Z941,(R Z4409 u124 124),Z941,Z941⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5553 u107 107),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2585,Z6486,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z180 1),Z3534,(R (R Z7487 u64 64) u80 80),(R u1 Z180 1)⟩,⟨Z1115,(R (R Z4612 u107 107) u124 124),Z1115,Z1115⟩,⟨(R u53 Z1874 53),(R (R (R Z5759 u42 42) u106 106) u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z6694,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3750,Z7673,(R u65 Z428 65)⟩,⟨Z1288,(R Z5161 u107 107),Z1288,Z1288⟩,⟨Z2027,Z5982,Z2027,Z2027⟩,⟨(R Z2880 u64 64),(R Z6958 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4151 u42 42) u106 106),Z7801,(R u78 Z687 78)⟩,⟨Z1403,(R Z5416 u124 124),Z1403,Z1403⟩,⟨Z2332,Z6246,Z2332,Z2332⟩,⟨(R u57 Z3000 57),(R Z7157 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R Z7426 u80 80),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4512,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1736 u42 42),(R (R Z5653 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,(R Z6537 u30 30),Z2623,Z2623⟩⟩,⟨⟨(R Z250 u14 14),Z3594,(R Z7538 u64 64),(R Z250 u14 14)⟩,⟨(R u87 Z1160 87),Z4690,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1935,(R (R Z5782 u42 42) u106 106),Z1935,Z1935⟩,⟨(R u117 Z2745 117),(R Z6787 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3801,Z7699,(R Z515 u15 15)⟩,⟨Z1329,Z5316,Z1329,Z1329⟩,⟨(R u112 Z2067 112),(R Z6042 u80 80),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2904,(R (R Z7000 u30 30) u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z746 79),Z4256,(R Z7832 u64 64),(R u79 Z746 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5462,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z6314 u80 80),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨(R Z3073 u64 64),(R Z7226 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3420,(R (R Z7443 u64 64) u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R (R Z4557 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1789,Z5696,Z1789,Z1789⟩,⟨Z2667,(R (R Z6566 u30 30) u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3639,(R Z7604 u64 64),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u87 Z1181 87),Z5080,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1971,(R Z5810 u107 107),Z1971,Z1971⟩,⟨(R u53 Z2762 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3858,(R Z7733 u30 30),(R u4 Z564 4)⟩,⟨Z1355,(R (R Z5363 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2191,Z6102,Z2191,Z2191⟩,⟨(R u57 Z2926 57),(R Z7036 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4309,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u78 Z1532 78),Z5486,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u79 Z2442 79),Z6370,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7264 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3475,(R Z7466 u80 80),(R u68 Z161 68)⟩,⟨Z1077,(R (R (R Z4578 u42 42) u106 106) u124 124),Z1077,Z1077⟩,⟨(R u4 Z1834 4),Z5728,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2692,Z6638,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z373 68),Z3719,(R Z7648 u30 30),(R u68 Z373 68)⟩,⟨Z1235,Z5114,Z1235,Z1235⟩,⟨Z2004,Z5856,Z2004,Z2004⟩,⟨(R u53 Z2817 53),(R Z6902 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3882,(R Z7759 u30 30),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1385,(R Z5389 u107 107),Z1385,Z1385⟩,⟨(R Z2266 u42 42),Z6170,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2942 121),(R Z7108 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z887,Z4354,Z887,Z887⟩,⟨(R u87 Z1590 87),(R (R Z5532 u42 42) u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u112 (R Z2505 u80 80) 112),(R Z6446 u64 64),(R u112 (R Z2505 u80 80) 112),(R u112 (R Z2505 u80 80) 112)⟩,⟨(R Z3235 u64 64),(R Z7299 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R Z7382 u64 64),(R u1 Z15 1)⟩,⟨Z952,Z4420,Z952,Z952⟩,⟨Z1680,Z5560,Z1680,Z1680⟩,⟨Z2601,(R Z6494 u30 30),Z2601,Z2601⟩⟩,⟨⟨(R u1 Z192 1),Z3563,(R Z7502 u30 30),(R u1 Z192 1)⟩,⟨Z1119,Z4632,Z1119,Z1119⟩,⟨(R u117 Z1903 117),(R (R Z5764 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),(R Z6712 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z440,Z3775,Z7679,Z440⟩,⟨(R Z1311 u30 30),Z5171,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2033,(R Z5990 u30 30),Z2033,Z2033⟩,⟨Z2890,(R Z6970 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z697 78),Z4172,(R Z7807 u64 64),(R u78 Z697 78)⟩,⟨(R u32 Z1407 32),(R Z5422 u107 107),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2345,Z6262,Z2345,Z2345⟩,⟨(R u57 Z3010 57),(R Z7191 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,(R Z7430 u80 80),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z4520 u107 107),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1750,(R (R Z5664 u42 42) u106 106),Z1750,Z1750⟩,⟨Z2645,(R Z6545 u30 30),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z263 78),Z3613,(R Z7566 u64 64),(R u78 Z263 78)⟩,⟨(R u87 Z1164 87),Z4696,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1945,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1945,Z1945⟩,⟨(R u117 Z2750 117),Z6818,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z525 79),Z3809,(R Z7704 u64 64),(R u79 Z525 79)⟩,⟨Z1335,Z5325,Z1335,Z1335⟩,⟨(R u112 Z2073 112),Z6058,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2908,Z7013,Z2908,Z2908⟩⟩,⟨⟨(R u79 Z750 79),Z4272,(R Z7841 u64 64),(R u79 Z750 79)⟩,⟨(R Z1469 u30 30),(R (R Z5468 u42 42) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2412,(R Z6326 u80 80),Z2412,Z2412⟩,⟨(R Z3078 u64 64),(R Z7238 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3427,(R (R Z7450 u30 30) u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4566 u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1813 u107 107),(R (R Z5709 u42 42) u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2673,Z6582,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z340 4),Z3645,Z7620,(R u4 Z340 4)⟩,⟨(R u32 Z1197 32),Z5088,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1975,(R Z5816 u107 107),Z1975,Z1975⟩,⟨(R u117 Z2782 117),Z6861,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3862,(R Z7737 u30 30),(R u68 Z581 68)⟩,⟨Z1365,Z5368,Z1365,Z1365⟩,⟨Z2196,Z6118,Z2196,Z2196⟩,⟨(R u121 Z2930 121),(R Z7070 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4314,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1536 78),(R Z5500 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2482 112),Z6394,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3199,Z7276,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3489,(R Z7471 u80 80),(R u68 Z165 68)⟩,⟨(R Z1098 u30 30),(R (R Z4582 u42 42) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u68 Z1848 68),Z5739,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,(R Z6650 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z389 1),Z3726,Z7654,(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),Z5137,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2009,Z5862,Z2009,Z2009⟩,⟨(R u117 Z2834 117),Z6912,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3886,(R Z7764 u30 30),(R u78 Z631 78)⟩,⟨Z1389,Z5396,Z1389,Z1389⟩,⟨Z2295,Z6186,Z2295,Z2295⟩,⟨Z2946,Z7113,Z2946,Z2946⟩⟩,⟨⟨Z899,Z4368,Z899,Z899⟩,⟨(R u87 Z1594 87),Z5538,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6454 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3244,Z7335,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R Z7404 u80 80),(R u65 Z20 65)⟩,⟨(R u87 Z961 87),(R (R Z4476 u42 42) u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u65 Z1698 65),Z5565,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z6514,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z208 65),Z3570,Z7513,(R u65 Z208 65)⟩,⟨Z1123,Z4648,Z1123,Z1123⟩,⟨(R u117 Z1911 117),(R (R Z5774 u42 42) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2736 53),Z6734,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3783,(R Z7687 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨Z1316,(R Z5184 u124 124),Z1316,Z1316⟩,⟨(R Z2055 u48 48),Z6006,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2895,Z6979,Z2895,Z2895⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4178 u124 124),(R Z7816 u64 64),(R (R u78 Z701 78) u80 80)⟩,⟨Z1418,Z5430,Z1418,Z1418⟩,⟨Z2356,Z6286,Z2356,Z2356⟩,⟨(R u57 Z3014 57),(R Z7195 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3385,(R (R Z7434 u30 30) u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z4538,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1763 u106 106),(R (R (R Z5669 u42 42) u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2658,(R Z6553 u30 30),Z2658,Z2658⟩⟩,⟨⟨Z281,Z3619,Z7576,Z281⟩,⟨(R u87 Z1172 87),(R Z4724 u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1954,(R Z5792 u107 107),Z1954,Z1954⟩,⟨(R u53 Z2754 53),Z6823,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3828,(R Z7717 u64 64),(R u4 Z548 4)⟩,⟨Z1339,(R Z5331 u107 107),Z1339,Z1339⟩,⟨(R u57 Z2095 57),Z6074,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),Z7019,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z4280 u107 107),(R Z7851 u64 64),(R (R u79 Z754 79) u80 80)⟩,⟨Z1473,(R (R Z5472 u42 42) u106 106),Z1473,Z1473⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6342 u80 80),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7245,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3443,(R Z7455 u80 80),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R (R Z4570 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1817 u107 107),(R (R (R Z5714 u42 42) u106 106) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2678,Z6606,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z347 4),Z3675,Z7639,(R u4 Z347 4)⟩,⟨(R u87 Z1209 87),Z5100,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1984,Z5828,Z1984,Z1984⟩,⟨(R u117 Z2786 117),(R Z6873 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z595 u80 80),Z3874,(R Z7744 u30 30),(R Z595 u80 80)⟩,⟨Z1372,(R (R Z5374 u42 42) u106 106),Z1372,Z1372⟩,⟨Z2207,(R Z6130 u30 30),Z2207,Z2207⟩,⟨(R u121 Z2934 121),(R Z7076 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z859,(R (R Z4330 u42 42) u106 106),Z859,Z859⟩,⟨(R u78 Z1546 78),(R Z5507 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 Z2488 112),(R Z6409 u30 30),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3207,(R Z7282 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3498,(R Z7476 u80 80),(R u68 Z169 68)⟩,⟨Z1103,(R (R Z4586 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u68 Z1857 68),(R Z5750 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,Z6662,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z404 1),Z3732,(R Z7659 u64 64),(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z5148 u42 42) u106 106) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2014,(R Z5914 u30 30),Z2014,Z2014⟩,⟨(R u117 Z2844 117),(R Z6934 u80 80),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z638 79),Z3966,(R Z7775 u64 64),(R u79 Z638 79)⟩,⟨Z1393,Z5406,Z1393,Z1393⟩,⟨Z2304,Z6206,Z2304,Z2304⟩,⟨(R u57 Z2951 57),Z7123,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z911,(R (R Z4381 u42 42) u106 106),Z911,Z911⟩,⟨(R u79 Z1598 79),(R (R Z5543 u42 42) u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6464,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3259,Z7340,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u112 Z3293 112),Z7349,(R u1 Z5 1)⟩,⟨Z917,Z4391,Z917,Z917⟩,⟨(R u32 Z1623 32),(R (R Z5549 u42 42) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2576,Z6478,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z174 68),Z3527,(R Z7484 u80 80),(R u68 Z174 68)⟩,⟨Z1110,(R Z4604 u107 107),Z1110,Z1110⟩,⟨(R u68 Z1864 68),(R (R (R Z5756 u42 42) u106 106) u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z6682,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3739,Z7668,(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2024,(R Z5970 u80 80),Z2024,Z2024⟩,⟨Z2859,(R Z6944 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z684 78),Z4148,(R Z7793 u64 64),(R u78 Z684 78)⟩,⟨(R u32 Z1399 32),(R Z5412 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2320,(R Z6234 u80 80),Z2320,Z2320⟩,⟨(R u121 Z2981 121),(R Z7132 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3353,(R Z7423 u80 80),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z4502 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1724,Z5583,Z1724,Z1724⟩,⟨Z2618,(R Z6533 u30 30),Z2618,Z2618⟩⟩,⟨⟨Z228,Z3589,(R Z7522 u30 30),Z228⟩,⟨Z1128,(R Z4684 u124 124),Z1128,Z1128⟩,⟨Z1924,(R (R Z5779 u42 42) u106 106),Z1924,Z1924⟩,⟨(R u117 Z2741 117),(R Z6781 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3797,(R Z7694 u30 30),(R Z490 u106 106)⟩,⟨Z1326,Z5192,Z1326,Z1326⟩,⟨(R u112 Z2064 112),(R Z6026 u64 64),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2901,Z6989,Z2901,Z2901⟩⟩,⟨⟨(R u79 Z743 79),Z4186,(R Z7829 u64 64),(R u79 Z743 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5454 u42 42) u106 106),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u78 Z2383 78),(R Z6306 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3050 u107 107) u124 124),(R Z7217 u30 30),(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3415,(R Z7440 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4553 u42 42) u106 106) u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,Z5693,Z1782,Z1782⟩,⟨Z2663,(R Z6561 u30 30),Z2663,Z2663⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3633,(R Z7588 u30 30),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 Z1178 87),Z5076,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1966,(R (R Z5804 u107 107) u124 124),Z1966,Z1966⟩,⟨(R u53 Z2759 53),Z6831,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3837,(R Z7726 u64 64),(R u4 Z560 4)⟩,⟨Z1346,Z5357,Z1346,Z1346⟩,⟨(R u121 Z2128 121),Z6094,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),(R Z7030 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z811,Z4300,Z811,Z811⟩,⟨Z1498,Z5482,Z1498,Z1498⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z6361 u30 30),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,⟨Z3158,(R Z7252 u30 30),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3471,(R Z7462 u80 80),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R (R Z4575 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),(R Z5721 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2684,(R Z6626 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z366 68),Z3692,(R Z7645 u30 30),(R u68 Z366 68)⟩,⟨Z1221,(R Z5106 u107 107),Z1221,Z1221⟩,⟨Z2001,Z5837,Z2001,Z2001⟩,⟨(R u53 Z2807 53),Z6890,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3879,(R (R Z7753 u30 30) u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨Z1379,(R (R Z5381 u42 42) u106 106),Z1379,Z1379⟩,⟨Z2250,Z6158,Z2250,Z2250⟩,⟨(R u121 Z2939 121),Z7087,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z879,Z4346,Z879,Z879⟩,⟨(R u32 Z1560 32),Z5526,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R Z2502 u80 80) 112),Z6430,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,⟨(R Z3232 u64 64),(R Z7295 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R Z7353 u30 30),(R u1 Z12 1)⟩,⟨(R Z942 u23 23),(R Z4411 u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5555 u107 107),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2598,(R Z6490 u64 64),Z2598,Z2598⟩⟩,⟨⟨(R u1 Z181 1),Z3546,(R (R Z7488 u64 64) u80 80),(R u1 Z181 1)⟩,⟨Z1116,(R Z4616 u107 107),Z1116,Z1116⟩,⟨(R u53 Z1879 53),(R (R (R Z5760 u42 42) u106 106) u107 107),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),(R Z6698 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3754,Z7675,(R u65 Z430 65)⟩,⟨Z1302,(R (R Z5162 u107 107) u124 124),Z1302,Z1302⟩,⟨Z2028,Z5984,Z2028,Z2028⟩,⟨(R Z2881 u64 64),Z6959,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4152 u42 42) u106 106),(R Z7802 u64 64),(R u78 Z688 78)⟩,⟨Z1404,Z5417,Z1404,Z1404⟩,⟨Z2334,Z6250,Z2334,Z2334⟩,⟨(R u57 Z3001 57),Z7161,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R Z7427 u80 80),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z4514 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1738 u42 42),(R Z5660 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2634,(R Z6538 u30 30),Z2634,Z2634⟩⟩,⟨⟨Z251,Z3595,(R Z7551 u64 64),Z251⟩,⟨(R u87 Z1161 87),Z4692,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1937,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2747 117),(R Z6791 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z517,Z3803,Z7700,Z517⟩,⟨Z1330,(R (R Z5317 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2068,Z6046,Z2068,Z2068⟩,⟨Z2905,(R Z7008 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u79 Z747 79),Z4258,(R Z7836 u64 64),(R u79 Z747 79)⟩,⟨Z1447,(R (R (R Z5464 u42 42) u106 106) u107 107),Z1447,Z1447⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z6316 u80 80),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨(R Z3074 u64 64),Z7227,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3422,(R (R Z7444 u30 30) u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z4558 u42 42) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1790,Z5698,Z1790,Z1790⟩,⟨Z2668,(R (R Z6568 u30 30) u64 64),Z2668,Z2668⟩⟩,⟨⟨Z334,Z3641,Z7615,Z334⟩,⟨Z1182,Z5084,Z1182,Z1182⟩,⟨Z1972,(R Z5813 u107 107),Z1972,Z1972⟩,⟨(R u53 Z2763 53),(R Z6855 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3859,(R Z7734 u30 30),(R u4 Z566 4)⟩,⟨Z1358,(R Z5364 u107 107),Z1358,Z1358⟩,⟨Z2193,Z6106,Z2193,Z2193⟩,⟨(R u57 Z2927 57),(R Z7038 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4310,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1533,Z5487,Z1533,Z1533⟩,⟨(R u79 Z2443 79),Z6374,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7272,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3477,(R (R Z7467 u64 64) u80 80),(R u68 Z162 68)⟩,⟨Z1082,(R (R (R Z4579 u42 42) u106 106) u124 124),Z1082,Z1082⟩,⟨(R u4 Z1836 4),(R Z5729 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2693,Z6642,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z379 68),Z3721,(R Z7649 u30 30),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),(R (R Z5128 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2005,Z5859,Z2005,Z2005⟩,⟨(R u53 Z2818 53),Z6906,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3883,(R Z7760 u30 30),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1386,Z5391,Z1386,Z1386⟩,⟨(R Z2267 u48 48),(R Z6174 u80 80),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2943 121),Z7109,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z888,Z4356,Z888,Z888⟩,⟨(R u79 Z1591 79),(R Z5533 u107 107),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u112 (R Z2506 u80 80) 112),(R Z6448 u64 64),(R u112 (R Z2506 u80 80) 112),(R u112 (R Z2506 u80 80) 112)⟩,⟨Z3237,(R Z7301 u80 80),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3325,(R Z7387 u64 64),(R u1 Z16 1)⟩,⟨(R u87 Z954 87),Z4472,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u65 Z1689 65),Z5562,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6498,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z202 65),Z3564,Z7510,(R u65 Z202 65)⟩,⟨Z1120,Z4636,Z1120,Z1120⟩,⟨(R u117 Z1905 117),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),(R Z6716 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3776,(R Z7681 u64 64),(R Z461 u14 14)⟩,⟨Z1312,Z5179,Z1312,Z1312⟩,⟨Z2046,Z5994,Z2046,Z2046⟩,⟨Z2891,(R Z6972 u30 30),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z698 78),Z4173,Z7810,(R u78 Z698 78)⟩,⟨Z1409,Z5423,Z1409,Z1409⟩,⟨Z2346,Z6274,Z2346,Z2346⟩,⟨(R u57 Z3011 57),(R (R Z7192 u30 30) u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R Z7431 u80 80),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4524,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1760 u106 106),(R (R Z5666 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2647,(R Z6546 u30 30),Z2647,Z2647⟩⟩,⟨⟨(R u78 Z268 78),Z3614,Z7567,(R u78 Z268 78)⟩,⟨(R u87 Z1165 87),(R Z4700 u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1948,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1948,Z1948⟩,⟨(R u117 Z2751 117),(R Z6819 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3823,(R Z7711 u64 64),(R u79 Z531 79)⟩,⟨Z1336,Z5326,Z1336,Z1336⟩,⟨(R u112 Z2076 112),(R Z6061 u30 30),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2909,(R Z7015 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4273 u42 42) u106 106),(R Z7842 u64 64),(R u79 Z751 79)⟩,⟨(R Z1470 u30 30),(R (R Z5469 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2413,(R Z6330 u80 80),Z2413,Z2413⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7241,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3428,(R (R Z7451 u30 30) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4567 u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1814,(R (R Z5711 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2674,Z6594,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z341 4),Z3647,(R Z7622 u64 64),(R u4 Z341 4)⟩,⟨Z1198,(R (R Z5092 u42 42) u106 106),Z1198,Z1198⟩,⟨Z1976,Z5823,Z1976,Z1976⟩,⟨(R u117 Z2783 117),(R Z6862 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3866,(R Z7738 u30 30),(R u68 Z586 68)⟩,⟨Z1366,(R Z5370 u124 124),Z1366,Z1366⟩,⟨Z2198,Z6122,Z2198,Z2198⟩,⟨(R u121 Z2931 121),(R Z7071 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4316,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1543 78),Z5501,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2483 112),(R Z6398 u64 64),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3200,(R Z7277 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3491,(R Z7472 u80 80),(R u68 Z166 68)⟩,⟨(R Z1100 u30 30),(R (R Z4583 u42 42) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u68 Z1851 68),(R Z5740 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,(R Z6652 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z392 1),Z3727,Z7656,(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),(R (R Z5138 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2010,(R Z5866 u124 124),Z2010,Z2010⟩,⟨(R u117 Z2835 117),(R Z6916 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3914,(R (R Z7765 u30 30) u64 64),(R u78 Z633 78)⟩,⟨Z1390,Z5403,Z1390,Z1390⟩,⟨Z2296,(R Z6193 u30 30),Z2296,Z2296⟩,⟨(R u57 Z2947 57),(R Z7117 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z901,Z4374,Z901,Z901⟩,⟨(R u79 Z1595 79),(R Z5539 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6456 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3246,Z7336,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R Z7405 u80 80),(R u65 Z21 65)⟩,⟨Z967,Z4484,Z967,Z967⟩,⟨(R u65 Z1700 65),Z5573,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z6518,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z212 65),Z3574,Z7514,(R u65 Z212 65)⟩,⟨Z1124,Z4674,Z1124,Z1124⟩,⟨(R u117 Z1913 117),(R (R Z5775 u42 42) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),Z6740,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3784,(R Z7688 u30 30),(R u78 Z467 78)⟩,⟨Z1317,Z5186,Z1317,Z1317⟩,⟨(R Z2056 u48 48),Z6010,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2896,(R Z6981 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4179 u124 124),Z7818,(R (R u78 Z702 78) u80 80)⟩,⟨Z1422,Z5443,Z1422,Z1422⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6290 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R u57 Z3015 57),(R Z7196 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3386,(R Z7435 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z4540,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1764 u106 106),(R (R Z5670 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2659,(R Z6554 u30 30),Z2659,Z2659⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3620,(R Z7577 u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1174 87),(R Z4728 u124 124),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1957,(R (R Z5793 u107 107) u124 124),Z1957,Z1957⟩,⟨(R u53 Z2755 53),Z6824,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3829,Z7719,(R u4 Z551 4)⟩,⟨Z1340,Z5332,Z1340,Z1340⟩,⟨(R u57 Z2099 57),Z6078,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2916 57),Z7020,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4284,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1478,(R Z5476 u107 107),Z1478,Z1478⟩,⟨(R u112 Z2429 112),(R (R Z6346 u64 64) u80 80),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7246,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3445,(R Z7456 u80 80),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R (R Z4571 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,(R (R Z5715 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2679,Z6610,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z351 4),Z3684,Z7641,(R u4 Z351 4)⟩,⟨(R u87 Z1211 87),Z5101,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1985,(R Z5829 u124 124),Z1985,Z1985⟩,⟨(R u117 Z2787 117),(R Z6877 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z599,Z3875,(R (R Z7747 u30 30) u64 64),Z599⟩,⟨Z1373,(R (R Z5376 u42 42) u106 106),Z1373,Z1373⟩,⟨Z2210,Z6138,Z2210,Z2210⟩,⟨(R u121 Z2935 121),(R Z7077 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z864,(R (R Z4331 u42 42) u106 106),Z864,Z864⟩,⟨(R Z1548 u96 96),Z5508,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2491 112),(R Z6410 u30 30),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3208,Z7288,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3500,(R Z7477 u80 80),(R u68 Z170 68)⟩,⟨Z1104,(R (R Z4587 u42 42) u106 106),Z1104,Z1104⟩,⟨(R u68 Z1859 68),(R Z5751 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2716 u124 124),Z6666,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z405 1),Z3733,Z7662,(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),(R (R Z5149 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2016,Z5954,Z2016,Z2016⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6935 u80 80),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u79 Z639 79),Z4128,Z7779,(R u79 Z639 79)⟩,⟨Z1394,Z5407,Z1394,Z1394⟩,⟨Z2308,Z6214,Z2308,Z2308⟩,⟨(R u57 Z2953 57),Z7125,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z913,(R (R Z4382 u42 42) u106 106),Z913,Z913⟩,⟨(R u87 (R u79 Z1599 79) 87),(R (R Z5545 u42 42) u106 106),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6466,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3260,(R Z7342 u64 64),Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u112 Z3298 112),Z7350,(R u1 Z7 1)⟩,⟨(R Z938 u23 23),Z4392,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5550 u42 42) u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2581,Z6482,Z2581,Z2581⟩⟩,⟨⟨Z175,Z3530,(R (R Z7485 u64 64) u80 80),Z175⟩,⟨Z1113,(R Z4608 u107 107),Z1113,Z1113⟩,⟨Z1865,(R (R (R Z5757 u42 42) u106 106) u107 107),Z1865,Z1865⟩,⟨(R u53 Z2723 53),(R Z6686 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3741,Z7670,(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R Z5155 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2025,Z5974,Z2025,Z2025⟩,⟨Z2869,(R (R Z6945 u64 64) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4149 u42 42) u106 106),Z7797,(R u78 Z685 78)⟩,⟨(R u32 Z1400 32),Z5414,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2321,Z6238,Z2321,Z2321⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7136 u30 30) u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,(R (R Z7424 u30 30) u80 80),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z4503 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1734 u42 42),(R Z5585 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2620,(R Z6534 u30 30),Z2620,Z2620⟩⟩,⟨⟨Z244,Z3591,(R Z7527 u30 30),Z244⟩,⟨(R u87 Z1157 87),Z4687,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1925,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1925,Z1925⟩,⟨(R u117 Z2742 117),(R (R Z6783 u30 30) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z493,Z3799,(R Z7695 u30 30),Z493⟩,⟨Z1327,Z5313,Z1327,Z1327⟩,⟨(R u112 Z2065 112),Z6030,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2902,(R Z6991 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z744 79),Z4188,Z7830,(R u79 Z744 79)⟩,⟨(R Z1444 u124 124),Z5460,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u78 Z2384 78),(R (R Z6309 u30 30) u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3060,Z7220,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3417,(R Z7441 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4554 u42 42) u106 106) u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,Z5694,Z1787,Z1787⟩,⟨Z2665,(R Z6562 u30 30),Z2665,Z2665⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3635,(R Z7593 u30 30),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1179 87),Z5077,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1968,(R Z5806 u107 107),Z1968,Z1968⟩,⟨(R u53 Z2760 53),(R Z6838 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3841,(R Z7729 u64 64),(R u4 Z561 4)⟩,⟨Z1347,Z5359,Z1347,Z1347⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6098 u64 64),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z2921 57),Z7034,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4302 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1499,Z5484,Z1499,Z1499⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z6362 u30 30),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨(R Z3179 u64 64),(R Z7254 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3472,(R Z7464 u80 80),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R Z4576 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),(R (R Z5722 u107 107) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2689,Z6630,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z367 68),Z3696,(R Z7646 u30 30),(R u68 Z367 68)⟩,⟨Z1224,Z5111,Z1224,Z1224⟩,⟨Z2002,(R Z5854 u124 124),Z2002,Z2002⟩,⟨(R u53 Z2808 53),Z6899,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3880,(R Z7755 u30 30),(R (R Z622 u14 14) u15 15)⟩,⟨Z1381,(R Z5384 u107 107),Z1381,Z1381⟩,⟨Z2252,Z6162,Z2252,Z2252⟩,⟨(R u121 Z2940 121),Z7093,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z882,Z4348,Z882,Z882⟩,⟨Z1566,Z5528,Z1566,Z1566⟩,⟨(R u112 (R Z2503 u80 80) 112),Z6434,(R u112 (R Z2503 u80 80) 112),(R u112 (R Z2503 u80 80) 112)⟩,⟨(R Z3233 u64 64),(R Z7296 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3319,(R (R Z7361 u30 30) u64 64),(R u1 Z13 1)⟩,⟨(R Z943 u23 23),(R Z4412 u124 124),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5556 u107 107) u124 124),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2599,(R Z6492 u64 64),Z2599,Z2599⟩⟩,⟨⟨(R u1 Z182 1),Z3547,(R Z7500 u64 64),(R u1 Z182 1)⟩,⟨Z1117,(R Z4620 u107 107),Z1117,Z1117⟩,⟨(R u53 Z1885 53),(R (R Z5762 u42 42) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2727 53),Z6702,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3756,Z7676,(R u65 Z431 65)⟩,⟨(R Z1309 u30 30),Z5168,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2029,Z5986,Z2029,Z2029⟩,⟨(R Z2883 u64 64),Z6965,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4156 u107 107),Z7805,(R u78 Z695 78)⟩,⟨(R u32 Z1405 32),Z5420,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2342,(R Z6253 u30 30),Z2342,Z2342⟩,⟨(R u57 Z3002 57),(R Z7169 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R Z7428 u80 80),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z4515 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1741,Z5662,Z1741,Z1741⟩,⟨Z2635,(R Z6541 u30 30),Z2635,Z2635⟩⟩,⟨⟨(R Z254 u14 14),Z3596,(R Z7556 u64 64),(R Z254 u14 14)⟩,⟨(R u87 Z1162 87),Z4694,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1939,(R (R Z5784 u42 42) u106 106),Z1939,Z1939⟩,⟨(R u117 Z2748 117),(R (R Z6792 u64 64) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3806,Z7701,(R Z518 u15 15)⟩,⟨Z1331,Z5319,Z1331,Z1331⟩,⟨(R u112 Z2070 112),Z6050,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2906,Z7009,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z748 79),Z4266,(R Z7839 u64 64),(R u79 Z748 79)⟩,⟨Z1459,(R (R Z5465 u42 42) u106 106),Z1459,Z1459⟩,⟨(R u78 Z2394 78),(R Z6318 u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3075 u64 64),(R Z7228 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3424,(R (R Z7448 u30 30) u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4560 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1797,(R Z5699 u124 124),Z1797,Z1797⟩,⟨Z2671,Z6570,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z335 4),Z3642,Z7616,(R u4 Z335 4)⟩,⟨(R u32 Z1193 32),(R Z5085 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1973,(R (R Z5814 u107 107) u124 124),Z1973,Z1973⟩,⟨(R u117 Z2780 117),Z6857,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3860,(R Z7735 u30 30),(R u68 Z574 68)⟩,⟨Z1363,Z5365,Z1363,Z1363⟩,⟨Z2194,(R Z6110 u80 80),Z2194,Z2194⟩,⟨(R u57 Z2928 57),Z7042,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z833,Z4311,Z833,Z833⟩,⟨(R u78 Z1534 78),Z5494,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u79 Z2447 79),Z6378,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3183 u30 30),Z7273,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3483,(R Z7468 u80 80),(R u68 Z163 68)⟩,⟨Z1088,(R (R (R Z4580 u42 42) u106 106) u124 124),Z1088,Z1088⟩,⟨(R u4 Z1837 4),Z5730,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,Z6646,Z2698,Z2698⟩⟩,⟨⟨(R Z384 u80 80),Z3722,(R Z7650 u30 30),(R Z384 u80 80)⟩,⟨(R u57 Z1242 57),Z5130,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2007,(R Z5860 u124 124),Z2007,Z2007⟩,⟨(R u53 Z2820 53),Z6910,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3884,(R (R Z7762 u30 30) u64 64),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1387,Z5392,Z1387,Z1387⟩,⟨(R (R Z2268 u42 42) u48 48),Z6178,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z2944 121),Z7111,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z895,(R Z4360 u124 124),Z895,Z895⟩,⟨Z1592,Z5534,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6450,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3242,(R Z7305 u80 80),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3327,(R Z7397 u64 64),(R u1 Z17 1)⟩,⟨(R u87 Z956 87),(R (R Z4473 u42 42) u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u65 Z1692 65),(R Z5563 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2606,Z6502,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z206 65),Z3566,(R Z7511 u64 64),(R u65 Z206 65)⟩,⟨Z1121,(R Z4640 u124 124),Z1121,Z1121⟩,⟨(R u117 Z1907 117),(R (R Z5766 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6725,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3778,(R Z7684 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1313 u30 30),Z5182,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2052 u48 48),Z5998,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2893,Z6974,Z2893,Z2893⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4175,Z7813,(R (R u78 Z699 78) u80 80)⟩,⟨Z1410,(R Z5428 u124 124),Z1410,Z1410⟩,⟨Z2347,Z6278,Z2347,Z2347⟩,⟨(R u57 Z3012 57),(R Z7193 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨Z35,Z3382,(R Z7432 u80 80),Z35⟩,⟨(R u68 Z1002 68),Z4532,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1761,(R (R Z5667 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2648,(R Z6549 u30 30),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z274 78),Z3615,(R Z7568 u30 30),(R u78 Z274 78)⟩,⟨(R u87 Z1167 87),Z4704,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1949,(R (R Z5788 u42 42) u106 106),Z1949,Z1949⟩,⟨(R u117 Z2752 117),Z6820,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z543 u107 107),Z3826,Z7713,(R Z543 u107 107)⟩,⟨Z1337,Z5329,Z1337,Z1337⟩,⟨Z2079,(R Z6062 u30 30),Z2079,Z2079⟩,⟨Z2910,Z7016,Z2910,Z2910⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R Z4274 u42 42) u106 106),(R Z7845 u64 64),(R (R u79 Z752 79) u80 80)⟩,⟨(R Z1471 u30 30),(R (R (R Z5470 u42 42) u106 106) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2415,(R Z6334 u80 80),Z2415,Z2415⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7242,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3430,(R (R (R Z7452 u30 30) u64 64) u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4568 u42 42) u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z1815 u107 107),(R (R Z5712 u42 42) u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2675,(R Z6598 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z345 4),Z3649,(R Z7633 u30 30),(R u4 Z345 4)⟩,⟨(R u32 Z1202 32),Z5098,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1977,(R Z5825 u124 124),Z1977,Z1977⟩,⟨(R u117 Z2784 117),(R Z6868 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3868,(R Z7739 u30 30),(R u68 Z587 68)⟩,⟨Z1367,Z5372,Z1367,Z1367⟩,⟨Z2202,Z6126,Z2202,Z2202⟩,⟨(R u121 Z2932 121),(R (R Z7072 u30 30) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4322,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1544,Z5505,Z1544,Z1544⟩,⟨(R u112 Z2485 112),Z6402,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3205,Z7278,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3493,(R (R Z7473 u64 64) u80 80),(R u68 Z167 68)⟩,⟨(R Z1101 u30 30),(R (R Z4584 u42 42) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u68 Z1853 68),Z5742,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2713 u124 124),Z6654,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u1 Z396 1),Z3729,Z7657,(R u1 Z396 1)⟩,⟨(R u121 Z1265 121),(R Z5145 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2012,(R Z5867 u124 124),Z2012,Z2012⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6921,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3950,(R (R Z7767 u30 30) u64 64),(R u78 Z635 78)⟩,⟨Z1391,Z5404,Z1391,Z1391⟩,⟨Z2299,(R Z6194 u30 30),Z2299,Z2299⟩,⟨(R u57 Z2948 57),Z7119,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z903,Z4376,Z903,Z903⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5540,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6458,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3247,Z7337,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R Z7411 u80 80),(R u65 Z23 65)⟩,⟨Z970,Z4491,Z970,Z970⟩,⟨(R u65 Z1703 65),(R Z5574 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,Z6526,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z214 65),Z3575,Z7518,(R u65 Z214 65)⟩,⟨Z1125,Z4676,Z1125,Z1125⟩,⟨(R u117 Z1914 117),(R (R (R Z5776 u42 42) u106 106) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),Z6762,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z469,Z3786,(R Z7691 u30 30),Z469⟩,⟨Z1319,Z5189,Z1319,Z1319⟩,⟨(R u112 Z2058 112),Z6014,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2897,(R Z6982 u30 30),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z703 78),(R Z4180 u124 124),Z7820,(R u78 Z703 78)⟩,⟨Z1423,(R (R Z5444 u42 42) u106 106),Z1423,Z1423⟩,⟨(R u112 Z2376 112),(R Z6294 u80 80),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u121 Z3036 121),(R Z7197 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3388,(R Z7437 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4544 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,(R (R Z5671 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2660,(R Z6556 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R Z303 u15 15),Z3621,(R Z7578 u30 30),(R Z303 u15 15)⟩,⟨(R u87 Z1175 87),Z4732,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1961,(R Z5794 u107 107),Z1961,Z1961⟩,⟨(R u53 Z2756 53),(R Z6828 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3830,Z7720,(R u4 Z554 4)⟩,⟨Z1341,Z5334,Z1341,Z1341⟩,⟨(R u57 Z2100 57),Z6082,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2917 57),(R Z7021 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4289,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1495,(R Z5477 u107 107),Z1495,Z1495⟩,⟨(R u112 Z2430 112),Z6350,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7247 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3446,(R Z7457 u80 80),(R u4 Z153 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4572 u42 42) u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u4 Z1822 4),(R (R Z5716 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2680,Z6614,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z352 4),Z3689,(R Z7642 u64 64),(R u4 Z352 4)⟩,⟨(R u87 Z1212 87),Z5103,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1986,Z5834,Z1986,Z1986⟩,⟨(R u117 Z2788 117),(R Z6880 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z618,Z3876,(R Z7749 u30 30),Z618⟩,⟨Z1375,(R (R Z5378 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2213,Z6142,Z2213,Z2213⟩,⟨(R u121 Z2936 121),(R Z7080 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z873,(R (R Z4332 u42 42) u106 106),Z873,Z873⟩,⟨Z1553,Z5521,Z1553,Z1553⟩,⟨(R u112 Z2492 112),Z6414,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3209,(R Z7289 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3501,(R (R Z7478 u64 64) u80 80),(R u68 Z171 68)⟩,⟨Z1105,(R (R Z4588 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u68 Z1860 68),Z5752,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2717 u124 124),(R Z6670 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3735,Z7664,(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R (R Z5151 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2020,Z5958,Z2020,Z2020⟩,⟨(R u117 Z2846 117),(R (R Z6936 u30 30) u80 80),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z640 79),Z4132,(R Z7781 u64 64),(R u79 Z640 79)⟩,⟨(R u32 Z1395 32),Z5408,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2316,Z6218,Z2316,Z2316⟩,⟨(R u57 Z2955 57),Z7126,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z914,(R (R Z4383 u42 42) u106 106),Z914,Z914⟩,⟨(R u32 Z1611 32),(R (R Z5546 u42 42) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2560,Z6470,Z2560,Z2560⟩,⟨Z3261,(R Z7343 u30 30),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u112 Z3304 112),Z7351,(R u1 Z8 1)⟩,⟨(R Z940 u23 23),Z4408,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5551 u107 107),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2582,Z6484,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z176 1),Z3531,(R Z7486 u80 80),(R u1 Z176 1)⟩,⟨Z1114,(R (R Z4609 u107 107) u124 124),Z1114,Z1114⟩,⟨Z1871,(R (R (R (R Z5758 u42 42) u106 106) u107 107) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z6690,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3746,(R Z7672 u64 64),(R u65 Z427 65)⟩,⟨Z1282,(R (R Z5156 u42 42) u106 106),Z1282,Z1282⟩,⟨Z2026,Z5978,Z2026,Z2026⟩,⟨Z2878,Z6957,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4150 u42 42) u106 106),Z7800,(R u78 Z686 78)⟩,⟨(R u32 Z1401 32),(R Z5415 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2322,Z6242,Z2322,Z2322⟩,⟨Z2999,(R Z7144 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R Z7425 u80 80),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4508,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨Z2621,(R Z6536 u30 30),Z2621,Z2621⟩⟩,⟨⟨(R Z249 u14 14),Z3593,(R (R Z7530 u30 30) u64 64),(R Z249 u14 14)⟩,⟨(R u87 Z1158 87),Z4688,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1928,(R (R Z5781 u42 42) u106 106),Z1928,Z1928⟩,⟨(R u117 Z2744 117),(R Z6785 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3800,(R (R Z7696 u30 30) u64 64),(R Z514 u15 15)⟩,⟨Z1328,Z5315,Z1328,Z1328⟩,⟨Z2066,Z6034,Z2066,Z2066⟩,⟨Z2903,(R Z6992 u30 30),Z2903,Z2903⟩⟩,⟨⟨(R u79 Z745 79),Z4254,(R Z7831 u64 64),(R u79 Z745 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5461 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 Z2388 112),(R (R Z6310 u30 30) u80 80),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3072,Z7224,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z88,Z3418,(R Z7442 u80 80),Z88⟩,⟨Z1018,(R (R (R Z4556 u42 42) u106 106) u107 107),Z1018,Z1018⟩,⟨Z1788,(R Z5695 u124 124),Z1788,Z1788⟩,⟨Z2666,(R (R Z6565 u30 30) u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u79 Z322 79),Z3637,(R (R Z7596 u30 30) u64 64),(R u79 Z322 79)⟩,⟨(R u87 Z1180 87),(R (R Z5078 u42 42) u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1969,(R Z5807 u107 107),Z1969,Z1969⟩,⟨(R u53 Z2761 53),(R Z6839 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3854,(R Z7731 u64 64),(R u4 Z563 4)⟩,⟨Z1349,Z5362,Z1349,Z1349⟩,⟨Z2190,(R Z6100 u64 64),Z2190,Z2190⟩,⟨(R u57 Z2922 57),(R Z7035 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4308,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1531,(R Z5485 u124 124),Z1531,Z1531⟩,⟨Z2441,Z6366,Z2441,Z2441⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7256 u30 30) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3473,(R Z7465 u80 80),(R u68 Z160 68)⟩,⟨Z1076,(R (R (R Z4577 u42 42) u106 106) u124 124),Z1076,Z1076⟩,⟨(R u4 Z1833 4),(R Z5723 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2690,Z6634,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z372 68),Z3718,(R Z7647 u30 30),(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),Z5113,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2003,Z5855,Z2003,Z2003⟩,⟨(R u53 Z2809 53),(R Z6900 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3881,(R (R Z7758 u30 30) u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨Z1384,(R Z5388 u107 107),Z1384,Z1384⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6166 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z2941 121),Z7107,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z885,Z4352,Z885,Z885⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5529 u124 124),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u112 (R Z2504 u80 80) 112),Z6442,(R u112 (R Z2504 u80 80) 112),(R u112 (R Z2504 u80 80) 112)⟩,⟨(R Z3234 u64 64),(R (R Z7297 u30 30) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3321,(R Z7369 u64 64),(R u1 Z14 1)⟩,⟨(R u87 Z948 87),Z4416,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u1 Z1663 1),(R Z5558 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2600,(R Z6493 u30 30),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z186 1),Z3550,Z7501,(R u1 Z186 1)⟩,⟨Z1118,Z4628,Z1118,Z1118⟩,⟨(R u117 Z1900 117),(R (R Z5763 u42 42) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2728 53),(R Z6710 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z436,Z3763,(R Z7677 u64 64),Z436⟩,⟨(R Z1310 u30 30),(R Z5169 u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2030,(R Z5989 u30 30),Z2030,Z2030⟩,⟨(R Z2885 u64 64),Z6968,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4160,Z7806,(R u78 Z696 78)⟩,⟨(R u32 Z1406 32),(R (R Z5421 u42 42) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2344,(R Z6254 u30 30),Z2344,Z2344⟩,⟨(R u57 Z3003 57),(R Z7190 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R Z7429 u80 80),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z4516 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1744,(R (R (R Z5663 u42 42) u106 106) u107 107),Z1744,Z1744⟩,⟨Z2639,(R Z6542 u30 30),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z262 78),Z3609,(R Z7560 u64 64),(R u78 Z262 78)⟩,⟨(R u87 Z1163 87),Z4695,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1942,(R (R Z5785 u42 42) u106 106),Z1942,Z1942⟩,⟨(R u117 Z2749 117),Z6795,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z520 79),Z3808,Z7703,(R u79 Z520 79)⟩,⟨Z1334,Z5323,Z1334,Z1334⟩,⟨(R u112 Z2071 112),Z6054,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2907,Z7010,Z2907,Z2907⟩⟩,⟨⟨(R u79 Z749 79),Z4269,Z7840,(R u79 Z749 79)⟩,⟨Z1464,(R (R Z5467 u42 42) u106 106),Z1464,Z1464⟩,⟨Z2401,(R Z6322 u80 80),Z2401,Z2401⟩,⟨(R Z3077 u64 64),(R Z7237 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3425,(R (R Z7449 u30 30) u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z4565 u42 42) u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1803,(R (R (R Z5708 u42 42) u106 106) u107 107),Z1803,Z1803⟩,⟨Z2672,Z6574,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z339 4),Z3644,(R Z7617 u64 64),(R u4 Z339 4)⟩,⟨(R u32 Z1196 32),Z5087,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1974,(R (R Z5815 u107 107) u124 124),Z1974,Z1974⟩,⟨(R u117 Z2781 117),Z6858,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3861,(R Z7736 u30 30),(R u68 Z580 68)⟩,⟨Z1364,Z5367,Z1364,Z1364⟩,⟨Z2195,Z6114,Z2195,Z2195⟩,⟨(R u57 Z2929 57),Z7057,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4312,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1535,Z5498,Z1535,Z1535⟩,⟨(R u112 Z2481 112),Z6386,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3197,Z7275,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3488,(R Z7469 u80 80),(R u68 Z164 68)⟩,⟨(R Z1097 u30 30),(R (R Z4581 u42 42) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u4 Z1838 4),Z5738,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,(R Z6649 u64 64),Z2699,Z2699⟩⟩,⟨⟨Z387,Z3725,(R (R Z7651 u30 30) u64 64),Z387⟩,⟨(R u57 Z1248 57),(R Z5135 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2008,(R Z5861 u124 124),Z2008,Z2008⟩,⟨(R u117 Z2833 117),Z6911,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3885,(R Z7763 u30 30),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1388,(R Z5394 u124 124),Z1388,Z1388⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z6182,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2945 121),Z7112,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z897,Z4364,Z897,Z897⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5536,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6453 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3243,(R Z7333 u30 30),Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3331,(R (R Z7401 u30 30) u80 80),(R u1 Z18 1)⟩,⟨Z958,(R (R Z4475 u42 42) u106 106),Z958,Z958⟩,⟨(R u65 Z1694 65),Z5564,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z6510,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z207 65),Z3568,(R Z7512 u30 30),(R u65 Z207 65)⟩,⟨Z1122,Z4644,Z1122,Z1122⟩,⟨(R u117 Z1909 117),(R (R Z5767 u42 42) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),(R Z6730 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3780,(R Z7686 u64 64),(R Z464 u42 42)⟩,⟨(R Z1314 u30 30),Z5183,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2053,Z6002,Z2053,Z2053⟩,⟨Z2894,Z6976,Z2894,Z2894⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4177 u124 124),(R Z7814 u64 64),(R (R u78 Z700 78) u80 80)⟩,⟨(R u32 Z1412 32),Z5429,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2348,Z6282,Z2348,Z2348⟩,⟨(R u57 Z3013 57),(R Z7194 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3384,(R (R Z7433 u64 64) u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z4536,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1762 u106 106),(R (R Z5668 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,(R Z6550 u30 30),Z2649,Z2649⟩⟩,⟨⟨Z277,Z3617,Z7570,Z277⟩,⟨(R u87 Z1169 87),Z4708,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1951,(R Z5791 u107 107),Z1951,Z1951⟩,⟨Z2753,Z6821,Z2753,Z2753⟩⟩,⟨⟨Z546,Z3827,Z7715,Z546⟩,⟨Z1338,(R (R Z5330 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨Z2911,Z7017,Z2911,Z2911⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z4275 u42 42) u106 106),(R Z7850 u64 64),(R (R u79 Z753 79) u80 80)⟩,⟨(R Z1472 u30 30),(R (R Z5471 u42 42) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2418,(R Z6338 u80 80),Z2418,Z2418⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7243,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3441,(R Z7454 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4569 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1816 u107 107),(R (R Z5713 u42 42) u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2677,Z6602,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z346 4),Z3651,Z7637,(R u4 Z346 4)⟩,⟨(R Z1205 u23 23),(R Z5099 u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1982,Z5827,Z1982,Z1982⟩,⟨(R u117 Z2785 117),Z6872,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3873,(R (R Z7740 u30 30) u64 64),(R u68 Z592 68)⟩,⟨Z1370,(R (R (R Z5373 u42 42) u106 106) u107 107),Z1370,Z1370⟩,⟨Z2206,(R Z6129 u30 30),Z2206,Z2206⟩,⟨(R u121 Z2933 121),(R Z7075 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4328,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1545 78),(R Z5506 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2486 112),Z6406,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3206,Z7281,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3495,(R Z7475 u80 80),(R u68 Z168 68)⟩,⟨(R Z1102 u30 30),(R (R Z4585 u42 42) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u68 Z1854 68),Z5743,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2714 u124 124),Z6658,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3730,Z7658,(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5146,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2013,Z5868,Z2013,Z2013⟩,⟨(R u117 Z2843 117),(R Z6931 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z637 79),Z3958,(R (R Z7768 u30 30) u64 64),(R u79 Z637 79)⟩,⟨Z1392,(R Z5405 u124 124),Z1392,Z1392⟩,⟨Z2302,Z6202,Z2302,Z2302⟩,⟨(R u57 Z2950 57),Z7122,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z908,Z4380,Z908,Z908⟩,⟨(R u87 Z1597 87),(R (R (R Z5542 u42 42) u106 106) u107 107),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6462,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3258,Z7338,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R (R Z7413 u30 30) u80 80),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4494,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,Z5575,Z1712,Z1712⟩,⟨Z2611,(R Z6529 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z219 65),Z3581,Z7520,(R u65 Z219 65)⟩,⟨Z1126,Z4680,Z1126,Z1126⟩,⟨(R u117 Z1917 117),(R (R Z5777 u42 42) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),(R Z6763 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3787,(R Z7692 u30 30),(R u78 Z472 78)⟩,⟨Z1322,(R Z5190 u124 124),Z1322,Z1322⟩,⟨Z2059,Z6018,Z2059,Z2059⟩,⟨Z2899,Z6986,Z2899,Z2899⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4183,Z7821,(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1441 u96 96),Z5450,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2377 112),(R Z6298 u80 80),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u121 Z3038 121),(R Z7200 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3412,(R Z7438 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z4548,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1770,(R Z5675 u107 107),Z1770,Z1770⟩,⟨Z2661,(R Z6557 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3627,Z7586,(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1176 87),Z5073,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1962,(R Z5795 u107 107),Z1962,Z1962⟩,⟨(R u53 Z2757 53),(R Z6829 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3833,(R Z7722 u64 64),(R u4 Z555 4)⟩,⟨Z1343,Z5339,Z1343,Z1343⟩,⟨(R u57 Z2102 57),Z6086,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2918 57),Z7025,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z757 79),Z4291,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1496,(R Z5479 u107 107),Z1496,Z1496⟩,⟨(R u112 (R u79 Z2431 79) 112),Z6354,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7248 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3469,(R Z7458 u80 80),(R u4 Z154 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4573 u42 42) u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u4 Z1825 4),(R Z5719 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2681,Z6618,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z353 4),Z3690,(R Z7643 u30 30),(R u4 Z353 4)⟩,⟨(R u87 Z1215 87),Z5104,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1995,(R Z5835 u124 124),Z1995,Z1995⟩,⟨(R u117 Z2789 117),(R Z6882 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z619,Z3877,(R Z7750 u30 30),Z619⟩,⟨Z1376,(R (R (R Z5379 u42 42) u106 106) u124 124),Z1376,Z1376⟩,⟨Z2215,Z6150,Z2215,Z2215⟩,⟨(R u121 Z2937 121),(R (R Z7081 u64 64) u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z875,(R Z4336 u107 107),Z875,Z875⟩,⟨(R u32 Z1554 32),(R (R Z5522 u42 42) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2494 112),Z6418,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3211,Z7290,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3505,(R Z7481 u80 80),(R u68 Z172 68)⟩,⟨Z1107,(R Z4592 u107 107),Z1107,Z1107⟩,⟨(R u68 Z1862 68),(R (R (R Z5753 u42 42) u106 106) u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2718 u124 124),Z6674,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z418 65),Z3737,(R Z7666 u64 64),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R Z5152 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2021,Z5962,Z2021,Z2021⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6937 u80 80),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u79 Z641 79),Z4134,(R Z7786 u64 64),(R u79 Z641 79)⟩,⟨Z1396,(R Z5409 u124 124),Z1396,Z1396⟩,⟨Z2318,Z6222,Z2318,Z2318⟩,⟨(R u121 Z2977 121),(R Z7127 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z915,(R Z4388 u107 107),Z915,Z915⟩,⟨(R u32 Z1612 32),(R (R Z5547 u42 42) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2573,Z6472,Z2573,Z2573⟩,⟨Z3263,Z7344,Z3263,Z3263⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37490 ok37490)
