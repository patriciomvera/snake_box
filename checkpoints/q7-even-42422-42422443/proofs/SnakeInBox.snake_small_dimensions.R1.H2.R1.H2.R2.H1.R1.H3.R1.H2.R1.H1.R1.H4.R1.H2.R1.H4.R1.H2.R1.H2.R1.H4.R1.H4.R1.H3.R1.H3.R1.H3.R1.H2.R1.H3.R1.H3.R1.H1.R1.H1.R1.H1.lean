import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s41967 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178789) (lf 720657313635139596) (lf 155653)) (node (lf 56628003282983) (lf 1026922978548154426) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228341815) (lf 963882476215304222) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 9372062984415078187066) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1646761) (lf 3244369) (lf 846764700808478740) (lf 1646761)) (node (lf 103915460059301) (lf 1035953267681312868) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217821732469624815622) (lf 7896125292435443646508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 1144034160576036954) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940557) (lf 8925724700) (lf 936838893184614436) (lf 14026940557)) (node (lf 12550840499) (lf 1080959575597105180) (lf 12550840499) (lf 12550840499)) (node (lf 100344827939109294114897932) (lf 1026916379263762478) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175136976) (lf 936826794463068174) (lf 16175136976) (lf 16175136976))) (node (node (lf 50029859676187) (lf 837764097751072812) (lf 8117396151526836600880) (lf 50029859676187)) (node (lf 101717107974313) (lf 1080983764853276700) (lf 101717107974313) (lf 101717107974313)) (node (lf 14698602707) (lf 963870382258569270) (lf 14698602707) (lf 14698602707)) (node (lf 8523849849) (lf 1022431475628900388) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1204363) (lf 3408175) (lf 972865489838211084) (lf 1204363)) (node (lf 1384489) (lf 112159246516300) (lf 1384489) (lf 1384489)) (node (lf 34638307647519) (lf 1135026961187029022) (lf 34638307647519) (lf 34638307647519)) (node (lf 139103053766861) (lf 981896875395989580) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 747685509140365334) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1135043454465704056) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973286983) (lf 9371927868729675431980) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803273) (lf 1135033558256894048) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013756563) (lf 117656804573212) (lf 990888685782925360) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 1144013269854748700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1695823) (lf 9371765743541136310324) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1022421579084578838) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569883) (lf 963865986695086126) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550600218) (lf 1144040757645852700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120960776290452) (lf 9150611981338590085174) (lf 120960776290452) (lf 120960776290452)) (node (lf 8121098337) (lf 1044959919260631078) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1105927) (lf 3391803) (lf 720658413281001486) (lf 1105927)) (node (lf 12416524453) (lf 117656670437462) (lf 12416524453) (lf 12416524453)) (node (lf 516157) (lf 1135043453861691422) (lf 516157) (lf 516157)) (node (lf 6510288977) (lf 9372062994310682837068) (lf 6510288977) (lf 6510288977))) (node (node (lf 918828891447050372) (lf 3391851) (lf 7305757412386998288406) (lf 918828891447050372)) (node (lf 855780697969082534) (lf 119852807471132) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 15638077641) (lf 9372062976718496792620) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 9298240003512342544486) (lf 1859787) (lf 1859787))) (node (node (lf 47832447049751) (lf 138547391594524) (lf 1044938478381236284) (lf 47832447049751)) (node (lf 1499191) (lf 1080966172666970140) (lf 1499191) (lf 1499191)) (node (lf 936862535504150670) (lf 981883681256456244) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7986667575) (lf 1130524463084568602) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805772432) (lf 927840488210939956) (lf 10805772432) (lf 10805772432)) (node (lf 9224218816401005428890) (lf 819750793317302302) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14430134471) (lf 8855355991966666555450) (lf 14430134471) (lf 14430134471)) (node (lf 3293449) (lf 1022424879901212728) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598057) (lf 3342661) (lf 972865489972428814) (lf 598057)) (node (lf 12550758563) (lf 1144034161046044762) (lf 12550758563) (lf 12550758563)) (node (lf 8338874188302428700867) (lf 9371756731943835041836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127558718603428) (lf 9372081009808703979598) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 6789194537325686030362) (lf 7600842263877932630150)) (node (lf 132503030833321) (lf 1026915279751708700) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698504387) (lf 8043618181331607306286) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 1022418279878557708) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893717) (lf 8926265374) (lf 990910676015480920) (lf 5972893717)) (node (lf 101717107859607) (lf 1026933971449659420) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178595473) (lf 9372080995515052818484) (lf 132505178595473) (lf 132505178595473)) (node (lf 1007675) (lf 124807858618438) (lf 1007675) (lf 1007675))) (node (node (lf 55528357437477) (lf 100064618610742) (lf 55528357437477) (lf 55528357437477)) (node (lf 8389107757) (lf 1026920777309929502) (lf 8389107757) (lf 8389107757)) (node (lf 136903762043033) (lf 1026922976333529146) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293461) (lf 1044959920871243838) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 720660612170072076) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1080966174076698682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 1117004865827602462) (lf 4228309039) (lf 4228309039)) (node (lf 68725987057755) (lf 8412643151291691417676) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1812045835) (lf 3473751) (lf 936836693356052500) (lf 1812045835)) (node (lf 97318390243469) (lf 1080990363332509798) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211393151171) (lf 8412643133699505373228) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751488355205487591464) (lf 9371981937213971415130) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7674638256168252850316) (lf 95666437472284) (lf 846768000148668454) (lf 7674638256168252850316)) (node (lf 12282388643) (lf 819754091852234780) (lf 12282388643) (lf 12282388643)) (node (lf 121509793849541) (lf 1144009971320225838) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506722107568) (lf 124805308383252) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 120409073868939) (lf 1080958477629521964) (lf 8117504237917893689392) (lf 120409073868939)) (node (lf 136901614280873) (lf 125351037239324) (lf 136901614280873) (lf 136901614280873)) (node (lf 14698569875) (lf 981884780768084022) (lf 14698569875) (lf 14698569875)) (node (lf 8523817073) (lf 1022418281623388198) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1597587) (lf 3522863) (lf 7010510422517748121612) (lf 1597587)) (node (lf 7046766631) (lf 1144026464464650316) (lf 7046766631) (lf 7046766631)) (node (lf 105015911309487) (lf 131948912312350) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114554583) (lf 1026932871938179148) (lf 17114554583) (lf 17114554583))) (node (node (lf 42334217805837) (lf 3473761) (lf 855771900197453846) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 1144052852273938437) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7047028805) (lf 1135001672419639340) (lf 7047028805) (lf 7047028805)) (node (lf 8855486620552901755048) (lf 1144046255204073568) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 29139004497941) (lf 9060483100) (lf 882806692772347960) (lf 29139004497941)) (node (lf 103915996995749) (lf 100062001020956) (lf 103915996995749) (lf 103915996995749)) (node (lf 12322920481182758551566) (lf 9371783757939645825076) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 137454121795762) (lf 1022431474689376278) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 51131384569869) (lf 1026916381478387758) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559979) (lf 1135043453861691420) (lf 105016045559979) (lf 105016045559979)) (node (lf 1761367) (lf 9150620988537844842550) (lf 1761367) (lf 1761367)) (node (lf 14167666970339759226976) (lf 1022421580829409328) (lf 14167666970339759226976) (lf 14167666970339759226976)))) (node (node (node (lf 581639) (lf 3522875) (lf 6493947546356924235790) (lf 581639)) (node (lf 15637881001) (lf 1135024762768031830) (lf 15637881001) (lf 15637881001)) (node (lf 4094107697) (lf 7527055302971760164908) (lf 4094107697) (lf 4094107697)) (node (lf 1876195) (lf 9150548944137946316878) (lf 1876195) (lf 1876195))) (node (node (lf 43432789811215) (lf 3285391) (lf 747685509408800794) (lf 43432789811215)) (node (lf 855780147877691534) (lf 131948911771676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6107537483) (lf 8855247898978539700270) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 9298276037806919712880) (lf 1663147) (lf 1663147))) (node (node (lf 118207768879251) (lf 94566925828126) (lf 972881983854805054) (lf 118207768879251)) (node (lf 34638441930775) (lf 927853678659469340) (lf 34638441930775) (lf 34638441930775)) (node (lf 53331750412361) (lf 1035926877187604532) (lf 53331750412361) (lf 53331750412361)) (node (lf 8120901689) (lf 124805711134758) (lf 8120901689) (lf 8120901689))) (node (node (lf 10805772432) (lf 1035926879268028468) (lf 10805772432) (lf 10805772432)) (node (lf 4094124077) (lf 1116988373152940062) (lf 4094124077) (lf 4094124077)) (node (lf 972895731106496662) (lf 9298086856935755857978) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244301) (lf 1022435875017654328) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253511) (lf 3260743) (lf 7674638246268285353998) (lf 1253511)) (node (lf 24741897609229) (lf 126452763508832) (lf 24741897609229) (lf 24741897609229)) (node (lf 55530505183301) (lf 8412535047308448284716) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 1135024762163822678) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140973581) (lf 3441021) (lf 7010591495007622332442) (lf 1140973581)) (node (lf 8855234388183685070992) (lf 1135001672419213340) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 44535388921925) (lf 8855274920576303972398) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927759) (lf 1044959917515800588) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393367) (lf 131950321729566) (lf 6789194542823244169252) (lf 12416393367)) (node (lf 855785096552530086) (lf 1135020364117164060) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 941365585509941392) (lf 8412553067204515938358) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056379) (lf 124809066578008) (lf 2056379) (lf 2056379))) (node (node (lf 88255274378863047984037892) (lf 1135007170716205110) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810909) (lf 1144014369366392862) (lf 68723570810909) (lf 68723570810909)) (node (lf 1794139) (lf 1135009369001033786) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 1022431477910601798) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 747685508469276684) (lf 1138821)) (node (lf 127005338427555) (lf 1135009369605242938) (lf 127005338427555) (lf 127005338427555)) (node (lf 8523341871) (lf 1080977167783411742) (lf 8523341871) (lf 8523341871)) (node (lf 68725718605853) (lf 8043744298613848326220) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 10403029131) (lf 3227993) (lf 7231862348601457147924) (lf 10403029131)) (node (lf 792728653582860428) (lf 1144040758115811430) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7896134315035445444742) (lf 8043744281021662281772) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 9372081016405773746266) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812127763) (lf 100064484048924) (lf 1044926383753330726) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 963869282075574300) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724033677) (lf 9372026949020989390894) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 1022420479438716948) (lf 974931) (lf 974931))) (node (node (lf 119859250946186) (lf 1144008871808172037) (lf 7969930296323065118788) (lf 119859250946186)) (node (lf 1116994424628740248) (lf 138546787385372) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14832787653) (lf 9298140897932261146678) (lf 14832787653) (lf 14832787653)) (node (lf 1040497) (lf 1022421580158320678) (lf 1040497) (lf 1040497)))) (node (node (node (lf 106501) (lf 3473717) (lf 7674638245168773726220) (lf 106501)) (node (lf 3825606697) (lf 1080977169192976462) (lf 3825606697) (lf 3825606697)) (node (lf 105015844192430) (lf 1080989262411497502) (lf 105015844192430) (lf 105015844192430)) (node (lf 14631485646) (lf 1135019264605683788) (lf 14631485646) (lf 14631485646))) (node (node (lf 81000834017453136196747268) (lf 3457381) (lf 972865490509299734) (lf 81000834017453136196747268)) (node (lf 97318524510351) (lf 94560953024540) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490512069) (lf 9150611975841031946284) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 8855473108646722584676) (lf 893003) (lf 893003))) (node (node (lf 10182836931263069331460) (lf 126452763508764) (lf 990893083829436472) (lf 10182836931263069331460)) (node (lf 103916265447573) (lf 1135007169977434140) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027448523) (lf 8855355988668131672116) (lf 14027448523) (lf 14027448523)) (node (lf 8389566517) (lf 124805308432410) (lf 8389566517) (lf 8389566517))) (node (node (lf 17044242358287) (lf 1116988374025961518) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399583387) (lf 837764092583575582) (lf 103916399583387) (lf 103916399583387)) (node (lf 12618104419557713690646) (lf 9372026953419035902006) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3416479) (lf 1022431476434206768) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3440961) (lf 747685508603494414) (lf 1630343)) (node (lf 3959808043) (lf 119855693693018) (lf 3959808043) (lf 3959808043)) (node (lf 1441185969646010416) (lf 8855220876281263800364) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1876069) (lf 1080977167783559246) (lf 1876069) (lf 1876069))) (node (node (lf 81605370651179753903570950) (lf 3482023) (lf 855771900465889306) (lf 81605370651179753903570950)) (node (lf 7583703087) (lf 783720896249823260) (lf 7583703087) (lf 7583703087)) (node (lf 99739700883462732043010058) (lf 819750796135940142) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 1022398488668962828) (lf 7584194637) (lf 7584194637))) (node (node (lf 7896026202252887867526) (lf 102263507337246) (lf 936856485370658884) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 1026932871938015260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192781) (lf 1144013269855109172) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712007864) (lf 124806919094328) (lf 16712007864) (lf 16712007864))) (node (node (lf 11476967587) (lf 1135006071204577332) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860085) (lf 837768490630152222) (lf 68723570860085) (lf 68723570860085)) (node (lf 12691792317210438467608) (lf 9298122885732774887482) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162383) (lf 1022424880169648188) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253509) (lf 3457357) (lf 7010438369321756573716) (lf 1253509)) (node (lf 33538124849165) (lf 131950455947360) (lf 33538124849165) (lf 33538124849165)) (node (lf 15369543875) (lf 7896044227642150830124) (lf 15369543875) (lf 15369543875)) (node (lf 127558852821190) (lf 9150621006130030886998) (lf 127558852821190) (lf 127558852821190))) (node (node (lf 5435957261) (lf 3359103) (lf 8117540254620284813338) (lf 5435957261)) (node (lf 1466419) (lf 837765192095219740) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 7600977388355065577518) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 137999447867406) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563877013) (lf 138547525812254) (lf 8560118002699601379364) (lf 14563877013)) (node (lf 855784546461073558) (lf 1035945568885194780) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1080978823225868432) (lf 7896125297933001785398) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389369917) (lf 127558583844968) (lf 8389369917) (lf 8389369917))) (node (node (lf 99517413531813) (lf 918836587625283642) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905971885) (lf 102261024309278) (lf 139100905971885) (lf 139100905971885)) (node (lf 104576584816600607743361050) (lf 8855473085556978401338) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3473693) (lf 1044959922079203408) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 855771899526365196) (lf 1138823)) (node (lf 8486285992611741450374) (lf 963882479369502796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216705591) (lf 119853210615838) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725718491165) (lf 8855401037858544992332) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 11476787339) (lf 3391835) (lf 7674728321559367811092) (lf 11476787339)) (node (lf 1433647) (lf 1135039056419192944) (lf 1433647) (lf 1433647)) (node (lf 8486466157489704943750) (lf 9298122878036193493036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 1135032458745249888) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 112159112134684) (lf 882802294725836848) (lf 14161191059)) (node (lf 33538930286613) (lf 1035926877187244060) (lf 33538930286613) (lf 33538930286613)) (node (lf 936861435992506508) (lf 8043600170231632674868) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 1022408384944848918) (lf 679987) (lf 679987))) (node (node (lf 33537051025429) (lf 810743599364210734) (lf 33537051025429) (lf 33537051025429)) (node (lf 1531963) (lf 1117018059967332380) (lf 1531963) (lf 1531963)) (node (lf 14832836757) (lf 1116992771199860790) (lf 14832836757) (lf 14832836757)) (node (lf 1024121) (lf 1130512369261789222) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1155205) (lf 3473719) (lf 720657313769357326) (lf 1155205)) (node (lf 11879653543) (lf 1135020364855738446) (lf 11879653543) (lf 11879653543)) (node (lf 139650796011694) (lf 1117019159478976542) (lf 139650796011694) (lf 139650796011694)) (node (lf 139652608213198) (lf 9371981929517390020684) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 112711552868493) (lf 3457383) (lf 7305658333195195957270) (lf 112711552868493)) (node (lf 105015105904807) (lf 102258473943068) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027399365) (lf 9371981911925203976236) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 9372026978707803340900) (lf 811083) (lf 811083))) (node (node (lf 810731505810817156) (lf 136347495137285) (lf 891816091050360892) (lf 810731505810817156)) (node (lf 846777897163571348) (lf 981886979388424220) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14027448463) (lf 9371873829932193398836) (lf 14027448463) (lf 14027448463)) (node (lf 8523800679) (lf 1130506870898262042) (lf 8523800679) (lf 8523800679))) (node (node (lf 1288063580369010710) (lf 1144009971924451374) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 102816351084699) (lf 1080958476085461022) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441748119) (lf 7896125300132025040954) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 1044959919931719728) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3178821) (lf 855771899660582926) (lf 204817)) (node (lf 11611234443) (lf 1080983766396960858) (lf 11611234443) (lf 11611234443)) (node (lf 13624713411) (lf 810742497369554988) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 9371972923417646891086) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 113811198713999) (lf 3539315) (lf 972865490777735194) (lf 113811198713999)) (node (lf 97318524526737) (lf 918828887084204060) (lf 97318524526737) (lf 97318524526737)) (node (lf 13758980235) (lf 9371765740242601426990) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 137999447851020) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 117656670355486) (lf 990900780410830918) (lf 1677910037)) (node (lf 105015777091763) (lf 1135019264605519900) (lf 105015777091763) (lf 105015777091763)) (node (lf 101553901350691461164236816) (lf 9371981916323250487348) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056315) (lf 124807321747518) (lf 2056315) (lf 2056315))) (node (node (lf 12013887651) (lf 918834388602028086) (lf 12013887651) (lf 12013887651)) (node (lf 4094074925) (lf 1135006070465789982) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 8855419042361449857082) (lf 14564384969) (lf 14564384969)) (node (lf 3178773) (lf 1130517868296405052) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384593) (lf 3490127) (lf 738678309751390228) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 138547525812320) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1630279) (lf 8486340038001930223660) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 1026940568519573594) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456911) (lf 3473791) (lf 846766900637040676) (lf 11879456911)) (node (lf 3959873587) (lf 981880382318559260) (lf 3959873587) (lf 3959873587)) (node (lf 59928551661581) (lf 9371864819434403758126) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161841) (lf 1022420479036063758) (lf 7584161841) (lf 7584161841))) (node (node (lf 7969822190145161576596) (lf 783720902222528556) (lf 7010591501604692099110) (lf 7969822190145161576596)) (node (lf 8120639543) (lf 1144031961552699420) (lf 8120639543) (lf 8120639543)) (node (lf 1761491) (lf 8855355989767643299894) (lf 1761491) (lf 1761491)) (node (lf 139104999932092) (lf 1022420480512458788) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 8412526037914533249156) (lf 981886982274367546) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 138551150198956) (lf 1116994970222805022) (lf 138551150198956) (lf 138551150198956)) (node (lf 14832853147) (lf 9150666026733141884986) (lf 14832853147) (lf 14832853147)) (node (lf 3440927) (lf 6124958620587021942796) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 7231790286609372577804) (lf 548869)) (node (lf 56628003266595) (lf 1026922978682372154) (lf 56628003266595) (lf 56628003266595)) (node (lf 4228341807) (lf 981896874993221662) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 9372080998813587701818) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 7379454317793767374980) (lf 3260753) (lf 855771900063236116) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 1135032459349426276) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821735768226848774) (lf 8412634126500250615852) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500754985) (lf 8855464095949909688410) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879587985) (lf 9059942428) (lf 1044925284241702948) (lf 11879587985)) (node (lf 12148170915) (lf 1116988373152940060) (lf 12148170915) (lf 12148170915)) (node (lf 114912724082885) (lf 1080959575597514798) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175136944) (lf 1022431474152505358) (lf 16175136944) (lf 16175136944))) (node (node (lf 50031738724379) (lf 94566926254124) (lf 8560118009296671146032) (lf 50031738724379)) (node (lf 136901614297269) (lf 1117012562409111580) (lf 136901614297269) (lf 136901614297269)) (node (lf 14430134467) (lf 8855401025763917086774) (lf 14430134467) (lf 14430134467)) (node (lf 8523849841) (lf 1044959919126413348) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1335435) (lf 3440943) (lf 990879888347725836) (lf 1335435)) (node (lf 2751782949) (lf 1026932874287022156) (lf 2751782949) (lf 2751782949)) (node (lf 69823216672815) (lf 1144034160575987742) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980353229) (lf 8855419052257054507084) (lf 16980353229) (lf 16980353229))) (node (node (lf 1155085) (lf 3342685) (lf 792721505414152214) (lf 1155085)) (node (lf 34637770711055) (lf 1135043454599921784) (lf 34637770711055) (lf 34637770711055)) (node (lf 7047028807) (lf 1026915279752134700) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803241) (lf 1144040757645852768) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161240211) (lf 119855693643804) (lf 1044931881311469616) (lf 14161240211)) (node (lf 103916265447603) (lf 837769590141796380) (lf 103916265447603) (lf 103916265447603)) (node (lf 44535523106831) (lf 837768493180338228) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859795) (lf 1022424877619511318) (lf 1859795) (lf 1859795))) (node (node (lf 33537050976269) (lf 981880385204600878) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178115550791936065562) (lf 1117024657037197340) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 118761350267028) (lf 9298185933928534933558) (lf 118761350267028) (lf 118761350267028)) (node (lf 991345) (lf 1022418282294476848) (lf 991345) (lf 991345)))) (node (node (node (lf 122887) (lf 3440955) (lf 7305586271203111387150) (lf 122887)) (node (lf 15637749925) (lf 117656804655190) (lf 15637749925) (lf 15637749925)) (node (lf 4228325425) (lf 1144050653250650142) (lf 4228325425) (lf 4228325425)) (node (lf 1585320401323098192) (lf 9372081008709192351820) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 918828891648401540) (lf 3457387) (lf 7674737329858134196246) (lf 918828891648401540)) (node (lf 792729753094504590) (lf 6442696732) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15638143177) (lf 9372080991117006307372) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 9372026979807314968678) (lf 1859755) (lf 1859755))) (node (node (lf 84022336846697872777953286) (lf 138547525812252) (lf 882809991307231294) (lf 84022336846697872777953286)) (node (lf 31339772796967) (lf 1116994970222805020) (lf 31339772796967) (lf 31339772796967)) (node (lf 1712209) (lf 8855419039062914973748) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 1044959918455324698) (lf 2039929) (lf 2039929))) (node (node (lf 1319064) (lf 981883683739484212) (lf 1319064) (lf 1319064)) (node (lf 9224227823600260169882) (lf 837765192095219742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14430134423) (lf 9298077849736501100602) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 1130512370469748792) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 990879888481943566) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1144034161180262490) (lf 12550758539) (lf 12550758539)) (node (lf 1613893) (lf 6863008545114027376684) (lf 1613893) (lf 1613893)) (node (lf 125909249589412) (lf 981902372954128470) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 927837190414786694) (lf 3375485) (lf 6936768489915630878746) (lf 927837190414786694)) (node (lf 132503030833297) (lf 1035922479140667420) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698504331) (lf 837765194645454894) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 1022420478901846028) (lf 7584211023) (lf 7584211023))) (node (node (lf 5973155865) (lf 9060483102) (lf 1044956070567280732) (lf 5973155865)) (node (lf 105015642841255) (lf 1035941170838618140) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178579145) (lf 7896044233139708969014) (lf 132505178579145) (lf 132505178579145)) (node (lf 2072827) (lf 138001998151750) (lf 2072827) (lf 2072827))) (node (node (lf 55528894308389) (lf 1080963975053443126) (lf 55528894308389) (lf 55528894308389)) (node (lf 8389107741) (lf 1080963973643681822) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 1035930175722487866) (lf 16711885001) (lf 16711885001)) (node (lf 3326229) (lf 1022425980218163268) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 6789095450437302304780) (lf 286739)) (node (lf 88859811120682653817520134) (lf 1080966174210916410) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309023) (lf 1135019264605519902) (lf 4228309023) (lf 4228309023)) (node (lf 53332555816989) (lf 8855365009061525962828) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 1812062219) (lf 3539287) (lf 972865490375082004) (lf 1812062219)) (node (lf 103915728511117) (lf 1080990363466727526) (lf 103915728511117) (lf 103915728511117)) (node (lf 127007486173379) (lf 8855364991469339918380) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404901) (lf 9150666044325327929434) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1204243) (lf 95666571690012) (lf 855775199403425830) (lf 1204243)) (node (lf 12282388627) (lf 837768490630152220) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 9371972905825460846638) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 1022407285298987028) (lf 974965) (lf 974965))) (node (node (lf 102264984453258) (lf 1116987274514333740) (lf 8117504242315940200504) (lf 102264984453258)) (node (lf 136901614280857) (lf 126450683084828) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832836819) (lf 8412697182392592056374) (lf 14832836819) (lf 14832836819)) (node (lf 8523817057) (lf 1130504672680280102) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1597603) (lf 3309873) (lf 6789194529629104635916) (lf 1597603)) (node (lf 3288670245) (lf 963883579015348302) (lf 3288670245) (lf 3288670245)) (node (lf 140200551866551) (lf 136347495694366) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114554575) (lf 1035940071327137868) (lf 17114554575) (lf 17114554575))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 882793497961725974) (lf 80999653353768227677749252)) (node (lf 91277957943849737030778894) (lf 1144052852743716988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5973352521) (lf 1144008871808598060) (lf 5973352521) (lf 5973352521)) (node (lf 9150634525732254580904) (lf 1135043453861691488) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83417800140907063963435012) (lf 125353251864604) (lf 891813892027105336) (lf 83417800140907063963435012)) (node (lf 103915996995733) (lf 1026920777309929500) (lf 103915996995733) (lf 103915996995733)) (node (lf 12322920481182758518798) (lf 7600977391653600460852) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8121131109) (lf 1130517865746268182) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478164998020038606868) (lf 1035923580733145134) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105016045559963) (lf 1144050653250650140) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106488855) (lf 9298194941127789690934) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 1022424879364341808) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3350935) (lf 6789095451536813932558) (lf 1171591)) (node (lf 1400875) (lf 1135024762902249558) (lf 1400875) (lf 1400875)) (node (lf 499769) (lf 8043564137036567134252) (lf 499769) (lf 499769)) (node (lf 1892579) (lf 981897974907617358) (lf 1892579) (lf 1892579))) (node (node (lf 43433863553039) (lf 3375473) (lf 792721505682587674) (lf 43433863553039)) (node (lf 1450033) (lf 136347495153692) (lf 1450033) (lf 1450033)) (node (lf 5302214723) (lf 9371756733043346669614) (lf 5302214723) (lf 5302214723)) (node (lf 137454121730218) (lf 9372063014101892137072) (lf 137454121730218) (lf 137454121730218))) (node (node (lf 118209782161559) (lf 95666437472286) (lf 990896382364319806) (lf 118209782161559)) (node (lf 31339772698647) (lf 963882476215304220) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192783) (lf 1080962874132398132) (lf 62128917192783) (lf 62128917192783)) (node (lf 66527500640313) (lf 137999850668070) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1335331) (lf 1080962875541815348) (lf 1335331) (lf 1335331)) (node (lf 4094124061) (lf 1135002771930857502) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 8043744288718243676218) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 1044959920468590648) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384583) (lf 3293511) (lf 7010609502809062080526) (lf 1384583)) (node (lf 33538393350181) (lf 126452897726560) (lf 33538393350181) (lf 33538393350181)) (node (lf 11953832472922519257092) (lf 8855256905078282829868) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 8486529212276024311894) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473615) (lf 3473789) (lf 7231952423892539605018) (lf 3288473615)) (node (lf 1080961229026328720) (lf 1144008871808172060) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51132458688581) (lf 9150422825756193669166) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927727) (lf 1130485979371716622) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 131950455947294) (lf 6936768495413189017636) (lf 14563877015)) (node (lf 855785096552530070) (lf 1144027563506122780) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8855378520966094717072) (lf 8855274924974350483510) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2072701) (lf 138003206111320) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 1144014369836744758) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103916399665325) (lf 918836583665713182) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765696388745191374922) (lf 1144016568389992506) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293463) (lf 1044959921408114758) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 792721504743063564) (lf 1204357)) (node (lf 127005875298467) (lf 1135009369739460666) (lf 127005875298467) (lf 127005875298467)) (node (lf 8523341855) (lf 1135020364117164062) (lf 8523341855) (lf 8523341855)) (node (lf 68725987057741) (lf 963882476886474828) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 11476770955) (lf 3277145) (lf 7010510426915794632724) (lf 11476770955)) (node (lf 846773498580123788) (lf 1144040758250029158) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8486430125394151096454) (lf 963864884700430380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 1035953265466703968) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 100064618266652) (lf 828759099197292592) (lf 10134659219)) (node (lf 1482805) (lf 981883680853491740) (lf 1482805) (lf 1482805)) (node (lf 121510062301325) (lf 9372062977818008420398) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 1044959918052671508) (lf 974899) (lf 974899))) (node (node (lf 981886983751221386) (lf 1144008872278605868) (lf 8560226106682844512324) (lf 981886983751221386)) (node (lf 9150418326558640242840) (lf 139646433230876) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832787605) (lf 9371927874227233570870) (lf 14832787605) (lf 14832787605)) (node (lf 1040481) (lf 1130507971215212582) (lf 1040481) (lf 1040481)))) (node (node (node (lf 172037) (lf 3359031) (lf 8117360102938608271372) (lf 172037)) (node (lf 7046832169) (lf 1080977169327194190) (lf 7046832169) (lf 7046832169)) (node (lf 1144019321196298414) (lf 1117018059967332382) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17047437526) (lf 1144026463994642508) (lf 17047437526) (lf 17047437526))) (node (node (lf 81000834017453136398098436) (lf 3359079) (lf 990879889018814486) (lf 81000834017453136398098436)) (node (lf 105015240155303) (lf 95660598870044) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027399367) (lf 9298185928430976794668) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 9298194966416557129828) (lf 892971) (lf 892971))) (node (node (lf 99516071190675) (lf 126452897726492) (lf 1044936279357980728) (lf 99516071190675)) (node (lf 101716973625493) (lf 1144014369366392860) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858300559) (lf 9371864822732938641460) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564533) (lf 137999447965722) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870935) (lf 1135002772535476270) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911276715) (lf 981879282806915102) (lf 105015911276715) (lf 105015911276715)) (node (lf 12618104419007622332438) (lf 9372062982216054931510) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 936845487771353136) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 3473729) (lf 792721504877281294) (lf 139271)) (node (lf 11745468587) (lf 119855827910746) (lf 11745468587) (lf 11745468587)) (node (lf 1597507) (lf 9297942734051098345516) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1117005965339394126) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370723237347941498886) (lf 3391859) (lf 882793498230161434) (lf 81605370723237347941498886)) (node (lf 7583703085) (lf 810742494416699420) (lf 7583703085) (lf 7583703085)) (node (lf 13893214411) (lf 8855256906177794457646) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 1022399588180606988) (lf 7584194605) (lf 7584194605))) (node (node (lf 963870386017198214) (lf 102263641554974) (lf 990899680899203140) (lf 963870386017198214)) (node (lf 93696104730989123407855638) (lf 1035940071326973980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 101553310987325458780586000) (lf 9371972909123995729972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16711876792) (lf 138001058627640) (lf 16711876792) (lf 16711876792))) (node (node (lf 12013838499) (lf 1144013270325116980) (lf 12013838499) (lf 12013838499)) (node (lf 33539064438813) (lf 98962489376798) (lf 33539064438813) (lf 33539064438813)) (node (lf 12691900403601495359512) (lf 981886979791339578) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211535) (lf 1022425979681292348) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384581) (lf 3408207) (lf 720660612706942996) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 136348368306272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758963909) (lf 8043618180232095678508) (lf 13758963909) (lf 13758963909)) (node (lf 127558852821158) (lf 9150666042126304673878) (lf 127558852821158) (lf 127558852821158))) (node (node (lf 5436219409) (lf 3383707) (lf 747687708834709540) (lf 5436219409)) (node (lf 3691421747) (lf 918829986595848220) (lf 3691421747) (lf 3691421747)) (node (lf 51132727140365) (lf 7896125293534955274286) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974385) (lf 1130494775464869902) (lf 1974385) (lf 1974385))) (node (node (lf 12416458905) (lf 139646903238686) (lf 6789194543922755797030) (lf 12416458905)) (node (lf 1515577) (lf 1080981565829988380) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 8043699250522946633782) (lf 1728595) (lf 1728595)) (node (lf 114852565098911132447113276) (lf 1022408385884373028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229502117) (lf 927843786880041018) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916332548268) (lf 1026922976333217822) (lf 103916332548268) (lf 103916332548268)) (node (lf 12765696388194831515674) (lf 9150620990736868098106) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490077) (lf 1044959922616074328) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 882793497290637324) (lf 1204359)) (node (lf 8486322021408760414342) (lf 963882479503720524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576082975) (lf 1026940568519524382) (lf 34638576082975) (lf 34638576082975)) (node (lf 12839492374438441746460) (lf 9150548943038434689100) (lf 12839492374438441746460) (lf 12839492374438441746460))) (node (node (lf 13624270987) (lf 3440987) (lf 720660612841160726) (lf 13624270987)) (node (lf 34637904994343) (lf 1135039056553410672) (lf 34637904994343) (lf 34637904994343)) (node (lf 1646665) (lf 9371909854331165917228) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 1144039658134208608) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403111059) (lf 112159246352412) (lf 891809493980594224) (lf 10403111059)) (node (lf 31339638464533) (lf 1080962874132037660) (lf 31339638464533) (lf 31339638464533)) (node (lf 990906280989769868) (lf 819754094670823476) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 111830139851395718072385586) (lf 1130494776001740822) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237069845) (lf 819750798618968110) (lf 51129237069845) (lf 51129237069845)) (node (lf 34638710399003) (lf 1135032458745249820) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564237461) (lf 1135007169977778230) (lf 14564237461) (lf 14564237461)) (node (lf 8389533793) (lf 1022431475763118118) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1220741) (lf 3506487) (lf 6124985643284297842702) (lf 1220741)) (node (lf 12416524455) (lf 1144027564110495822) (lf 12416524455) (lf 12416524455)) (node (lf 1144019321196298414) (lf 1135033558256893982) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332555800657) (lf 9150666036628746534988) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 774698310208405636) (lf 3539303) (lf 8117315072439892623382) (lf 774698310208405636)) (node (lf 96218744414351) (lf 112155286552604) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564270277) (lf 9150666019036560490540) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 9372063007504822370404) (lf 811051) (lf 811051))) (node (node (lf 1237015) (lf 136348368306204) (lf 936852087324147772) (lf 1237015)) (node (lf 828761849185206420) (lf 102261024309276) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 13893198023) (lf 963869282746941492) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 1130507970409906202) (lf 8523800663) (lf 8523800663))) (node (node (lf 1288063580369010702) (lf 819754097153851444) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 9224227824150620029098) (lf 1116987273641295902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384967) (lf 8043699252721969889338) (lf 14564384967) (lf 14564384967)) (node (lf 3211529) (lf 1022420481854636088) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3195205) (lf 882793497424855054) (lf 335889)) (node (lf 11745452195) (lf 1117012563281772634) (lf 11745452195) (lf 11745452195)) (node (lf 13624729795) (lf 8412526040109193527340) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 9150666037728258162766) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 113811198697611) (lf 3252619) (lf 990879889287249946) (lf 113811198697611)) (node (lf 132503030849709) (lf 963864884028997660) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893198019) (lf 7527109347266800336942) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 1022407284762116108) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410071) (lf 117656804573214) (lf 972891879459455056) (lf 3825410071)) (node (lf 101717107957911) (lf 963883575726948380) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595533) (lf 9298239976024551850036) (lf 132505178595533) (lf 132505178595533)) (node (lf 1024123) (lf 138001461280830) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 927841587856785462) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094074909) (lf 1144013269854748702) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 9150566947541339553850) (lf 16711885015) (lf 16711885015)) (node (lf 3195157) (lf 1130522266342981692) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646737) (lf 3539279) (lf 747685509006147604) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 139646903238752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 56630687948871) (lf 8855274919476792344620) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 1080983764853325914) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940559) (lf 3506559) (lf 855774099891798052) (lf 14026940559)) (node (lf 3691405347) (lf 95663954444316) (lf 3691405347) (lf 3691405347)) (node (lf 100344827939109294114947140) (lf 927837187193028654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7583965233) (lf 1130506870092955662) (lf 7583965233) (lf 7583965233))) (node (node (lf 1269787) (lf 810742499852582956) (lf 7231952430489609371686) (lf 1269787)) (node (lf 3825639449) (lf 119853210615836) (lf 3825639449) (lf 3825639449)) (node (lf 1794259) (lf 9298077847537477845046) (lf 1794259) (lf 1794259)) (node (lf 2089087) (lf 1130506871569350692) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113556504708) (lf 981886982408585274) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1135011022429913260) (lf 1135009369000722462) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14698569931) (lf 9298239979323086733370) (lf 14698569931) (lf 14698569931)) (node (lf 3473695) (lf 6493893502061884063756) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155659) (lf 3227941) (lf 720658413146783756) (lf 155659)) (node (lf 56628540203047) (lf 1035930177802911802) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228341791) (lf 112156629106718) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 7896134317226884448332) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3408215) (lf 882793497827508244) (lf 1138699)) (node (lf 103915460059277) (lf 1144039658604183652) (lf 103915460059277) (lf 103915460059277)) (node (lf 118211393167559) (lf 8855355984270085161004) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 9298185953719744233562) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 94566925828124) (lf 792724804620124198) (lf 14027071633)) (node (lf 12148170899) (lf 1135002771930857500) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301387) (lf 1116988373153349678) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506722107568) (lf 1022435872199081998) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 50031738740763) (lf 1026915281966759980) (lf 7674728336952530599984) (lf 50031738740763)) (node (lf 136901614297257) (lf 1135026961187029020) (lf 136901614297257) (lf 136901614297257)) (node (lf 14430134419) (lf 9150548930943806783542) (lf 14430134419) (lf 14430134419)) (node (lf 8523849825) (lf 1022413883576811558) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1597579) (lf 3457327) (lf 1044923083876270092) (lf 1597579)) (node (lf 3288670247) (lf 1117004866700378188) (lf 3288670247) (lf 3288670247)) (node (lf 69823216672799) (lf 125351037239326) (lf 69823216672799) (lf 69823216672799)) (node (lf 138553297944780) (lf 9298140910026889052236) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 42333143932939) (lf 3318163) (lf 828750302433181718) (lf 42333143932939)) (node (lf 91277957943850287122169894) (lf 1144050653720461432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436416069) (lf 1080958476085887020) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063176) (lf 1117024657037197408) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 119855827861532) (lf 846777895753318456) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 963870381587218460) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028331806735) (lf 8486340042399976734772) (lf 61028331806735) (lf 61028331806735)) (node (lf 1859763) (lf 1022425977131155478) (lf 1859763) (lf 1859763))) (node (node (lf 51129237020685) (lf 95666437881902) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124557991190806554) (lf 1135039055815114780) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 120960373522580) (lf 9371972910223507357750) (lf 120960373522580) (lf 120960373522580)) (node (lf 991329) (lf 1022420481317765168) (lf 991329) (lf 991329)))) (node (node (node (lf 188423) (lf 3473723) (lf 720660612304289806) (lf 188423)) (node (lf 12416589993) (lf 1080981567373705302) (lf 12416589993) (lf 12416589993)) (node (lf 516153) (lf 1144052852273938462) (lf 516153) (lf 516153)) (node (lf 827491) (lf 8412679181188222074958) (lf 827491) (lf 827491))) (node (node (lf 1171471) (lf 3506539) (lf 8117504223624242528278) (lf 1171471)) (node (lf 855780697969082510) (lf 125351036698652) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1663051) (lf 6862999539014284247086) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 9372063008604333998182) (lf 2056395) (lf 2056395))) (node (node (lf 84023517438318590189256710) (lf 139646903238684) (lf 891817190561988670) (lf 84023517438318590189256710)) (node (lf 31339772796951) (lf 1135009369000722460) (lf 31339772796951) (lf 31339772796951)) (node (lf 53331750412365) (lf 9150566944242804670516) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121032793) (lf 124805576917028) (lf 8121032793) (lf 8121032793))) (node (node (lf 1319056) (lf 98964972765236) (lf 1319056) (lf 1319056)) (node (lf 1548349) (lf 95663954444318) (lf 1548349) (lf 1548349)) (node (lf 118211661586583) (lf 927843784262795322) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 1022431476971077688) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1106053) (lf 3211591) (lf 6936723447322287325198) (lf 1106053)) (node (lf 6862972516324592599178) (lf 125353251864672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 55530236715075) (lf 8043600165833586163756) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892455) (lf 1080981565830070358) (lf 1892455) (lf 1892455))) (node (node (lf 927837190347636870) (lf 3391869) (lf 8117360110635189665818) (lf 927837190347636870)) (node (lf 797232803100295312) (lf 1080958476085461020) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8043708269824413548682) (lf 8412553062806469427246) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 1022425976460066828) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268893333) (lf 125353251864606) (lf 6789149506826970382372) (lf 10268893333)) (node (lf 105015642841239) (lf 1080977167783411740) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178579089) (lf 8043618185729653817398) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089211) (lf 124808529707088) (lf 2089211) (lf 2089211))) (node (node (lf 55528894341157) (lf 1116992772072472630) (lf 55528894341157) (lf 55528894341157)) (node (lf 33538661785629) (lf 1116992771199516702) (lf 33538661785629) (lf 33538661785629)) (node (lf 16711884953) (lf 1080966172667281466) (lf 16711884953) (lf 16711884953)) (node (lf 3162391) (lf 1022431477776384068) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 7010456379322219577356) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1116994971095728186) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8523341879) (lf 1144026463994478622) (lf 8523341879) (lf 8523341879)) (node (lf 68725718605901) (lf 9150512914241415659596) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 5033287691) (lf 3178841) (lf 990879888884596756) (lf 5033287691)) (node (lf 103915460010125) (lf 1135033558861054054) (lf 103915460010125) (lf 103915460010125)) (node (lf 127008023044291) (lf 9298086849239174463532) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 9298239996915272777818) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1543675923) (lf 98964972404764) (lf 882796797167697958) (lf 1543675923)) (node (lf 12550824099) (lf 918833285130780700) (lf 12550824099) (lf 12550824099)) (node (lf 121509793849485) (lf 9150666020136072118318) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 1022413882368851988) (lf 958547) (lf 958547))) (node (node (lf 119857170497674) (lf 1135001673023848492) (lf 7231979464182001549372) (lf 119857170497674)) (node (lf 833265998702641304) (lf 131948912312348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564352197) (lf 8855419040162426601526) (lf 14564352197) (lf 14564352197)) (node (lf 1040505) (lf 1022420480646676518) (lf 1040505) (lf 1040505)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 7010555458514021908492) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 113258623926350) (lf 3825541157) (lf 3825541157)) (node (lf 140200551866543) (lf 138546787385374) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114521807) (lf 1080976068271931468) (lf 17114521807) (lf 17114521807))) (node (node (lf 81000833945388945089052676) (lf 3375461) (lf 891800697216483350) (lf 81000833945388945089052676)) (node (lf 97318524510375) (lf 1144052852273938439) (lf 97318524510375) (lf 97318524510375)) (node (lf 7047094345) (lf 8486529189186280128556) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579047833768) (lf 1144050653250650208) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10182728842672787832836) (lf 125351036682247) (lf 936849888300892216) (lf 10182728842672787832836)) (node (lf 99517816152213) (lf 1080963973643681820) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920480632667160590) (lf 7896125296833490157620) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8121131061) (lf 1044959918186889238) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478164998020038606860) (lf 1080959577006932014) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 103916399648939) (lf 1144052852273938460) (lf 103916399648939) (lf 103916399648939)) (node (lf 12618104419557713788998) (lf 9150666024534118629430) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3195139) (lf 1022425978875985968) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3375425) (lf 7010456380421731205134) (lf 1237127)) (node (lf 3154485291) (lf 1144031962022789206) (lf 3154485291) (lf 3154485291)) (node (lf 499761) (lf 783720899605282860) (lf 499761) (lf 499761)) (node (lf 1859779) (lf 9298140911126400680014) (lf 1859779) (lf 1859779))) (node (node (lf 25840603750411) (lf 3408241) (lf 828750302701617178) (lf 25840603750411)) (node (lf 3288719405) (lf 138546786844700) (lf 3288719405) (lf 3288719405)) (node (lf 6107553867) (lf 6863008546213539004462) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 9372081028500401651824) (lf 7584194661) (lf 7584194661))) (node (node (lf 819738705199775878) (lf 98964972404766) (lf 1044939577892864062) (lf 819738705199775878)) (node (lf 30239992635415) (lf 981896874993221660) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750412305) (lf 1116991671688233012) (lf 53331750412305) (lf 53331750412305)) (node (lf 136904835801273) (lf 124806382223408) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2617548835) (lf 1116991672560844852) (lf 2617548835) (lf 2617548835)) (node (lf 8389107771) (lf 1144009971319816222) (lf 8389107771) (lf 8389107771)) (node (lf 66526963769431) (lf 963872581281824826) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 1022421581634715708) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646727) (lf 3342663) (lf 7674728318260832927758) (lf 1646727)) (node (lf 26941055082509) (lf 131948912312325) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953940561512800755716) (lf 9297978762848117375020) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563297027211302) (lf 9150611998930776129622) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3506557) (lf 7010609509406131847194) (lf 5435957263)) (node (lf 1080961229026295952) (lf 810743593928343580) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 42336231399437) (lf 9297996778346138517550) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 124805308334094) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805780629) (lf 136348368306206) (lf 8117360116132747804708) (lf 10805780629)) (node (lf 828762948696850582) (lf 981902372551442460) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1080978823360118928) (lf 9297996782744185028662) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8389566557) (lf 124809335013468) (lf 8389566557) (lf 8389566557))) (node (node (lf 99517413499043) (lf 1144014369970962486) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021045) (lf 963872580610506782) (lf 139100906021045) (lf 139100906021045)) (node (lf 12765696388745191374874) (lf 8486529196882861523002) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326231) (lf 1022435876628267088) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 828750301762093068) (lf 1335429)) (node (lf 127005875364007) (lf 1144016568860000314) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576148527) (lf 117654187327518) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555702301) (lf 8412679180088710447180) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 13624254603) (lf 3342681) (lf 6789194534027151147028) (lf 13624254603)) (node (lf 846771849111306380) (lf 1117024657037197317) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8486466154191170060422) (lf 8412679162496524402732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 1080989262411497568) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403094675) (lf 102263507337244) (lf 846773497706807344) (lf 10403094675)) (node (lf 29140480991253) (lf 98962489376796) (lf 29140480991253) (lf 29140480991253)) (node (lf 121509793800333) (lf 9372080992216517935150) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 124805308399638) (lf 811091) (lf 811091))) (node (node (lf 981886983751221386) (lf 1144008871808172039) (lf 8560262135479863541828) (lf 981886983751221386)) (node (lf 1116994424628641944) (lf 1035953265466703900) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14161584277) (lf 1026920777310273590) (lf 14161584277) (lf 14161584277)) (node (lf 8389599345) (lf 1022424878693253158) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 303109) (lf 3408183) (lf 7674692288364302270476) (lf 303109)) (node (lf 7046897705) (lf 1117005966212005966) (lf 7046897705) (lf 7046897705)) (node (lf 139650796044470) (lf 1135032458745249822) (lf 139650796044470) (lf 139650796044470)) (node (lf 17047437518) (lf 9298185946023162839116) (lf 17047437518) (lf 17047437518))) (node (node (lf 95117487743115) (lf 3408231) (lf 1044923084547358742) (lf 95117487743115)) (node (lf 97318524477583) (lf 98959536406556) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564270279) (lf 9371972904725949218860) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 9371981942711529554020) (lf 909387) (lf 909387))) (node (node (lf 12147925139) (lf 131950321729564) (lf 855787294031331388) (lf 12147925139)) (node (lf 103915996881045) (lf 918836583665713180) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027448519) (lf 927840485727911988) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 1022418280818081818) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636696870927) (lf 1135002772669693998) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911276699) (lf 94564442800158) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384979) (lf 9372080996614564446262) (lf 14564384979) (lf 14564384979)) (node (lf 3547567) (lf 1022435874480783408) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598023) (lf 3522881) (lf 828750301896310798) (lf 598023)) (node (lf 11611234467) (lf 1035947770123173978) (lf 11611234467) (lf 11611234467)) (node (lf 4765294659) (lf 9371729710346070769708) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 1135020364117311566) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 81605370723245044590043142) (lf 3424627) (lf 891800697484918810) (lf 81605370723245044590043142)) (node (lf 91882494582086001678942224) (lf 819749693805658140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13758980291) (lf 9150404811357684154414) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 1022401787203895308) (lf 8389501029) (lf 8389501029))) (node (node (lf 963870385950048390) (lf 112159112134686) (lf 936857584882286662) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 1080976068271767580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 101553901283135817486237712) (lf 8855473082258443518004) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136904768684216) (lf 124807187529788) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 11476983971) (lf 1144013270459334708) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860077) (lf 1080962874132037662) (lf 68723570860077) (lf 68723570860077)) (node (lf 103972048137830297584074776) (lf 8412697184591615311930) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244303) (lf 1130512370738184252) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646725) (lf 3440975) (lf 6936669407425293664276) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 136348502524000) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15369609413) (lf 837764095133827116) (lf 15369609413) (lf 15369609413)) (node (lf 127008761233574) (lf 9298239994716249522262) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 9731956877) (lf 3408255) (lf 792723705108496420) (lf 9731956877)) (node (lf 3959857203) (lf 927837185984806940) (lf 3959857203) (lf 3959857203)) (node (lf 59928820162573) (lf 918829987938271278) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211025) (lf 1022418280012775438) (lf 7584211025) (lf 7584211025))) (node (node (lf 14563942553) (lf 139647037456414) (lf 8117360117232259432486) (lf 14563942553)) (node (lf 3825655861) (lf 1117010363385823260) (lf 3825655861) (lf 3825655861)) (node (lf 6107619411) (lf 918834385984782390) (lf 6107619411) (lf 6107619411)) (node (lf 16980590812) (lf 1022413883442593828) (lf 16980590812) (lf 16980590812))) (node (node (lf 6641602578041397330052) (lf 963872583764852794) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1135011022429913260) (lf 1035930175722176542) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832853203) (lf 9298194943326812946490) (lf 14832853203) (lf 14832853203)) (node (lf 3522845) (lf 1044959922884509788) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 891800696545394700) (lf 1335431)) (node (lf 8486322024707362447494) (lf 981896878013235276) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823216705583) (lf 1080983764853276702) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853197) (lf 9298122895628379537484) (lf 14832853197) (lf 14832853197))) (node (node (lf 11476885643) (lf 3473755) (lf 6493947550754970746902) (lf 11476885643)) (node (lf 26941189316623) (lf 1144046255673950320) (lf 26941189316623) (lf 26941189316623)) (node (lf 4899528773) (lf 8412697176895033917484) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 1080990361923141728) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 113258757996572) (lf 936845490254381104) (lf 12013723795)) (node (lf 33538661720085) (lf 1116991671687872540) (lf 33538661720085) (lf 33538661720085)) (node (lf 990904631520952460) (lf 8412535051706494795828) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056419) (lf 1022418280549646358) (lf 2056419) (lf 2056419))) (node (node (lf 33537051025421) (lf 837765197128482862) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 1080990361923141660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832672917) (lf 1144014369366736950) (lf 14832672917) (lf 14832672917)) (node (lf 1024113) (lf 1130517866820010022) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1351813) (lf 3522871) (lf 6493920524759159963662) (lf 1351813)) (node (lf 15637749927) (lf 981902375437156438) (lf 15637749927) (lf 15637749927)) (node (lf 4228358201) (lf 1117024657037197342) (lf 4228358201) (lf 4228358201)) (node (lf 6510321753) (lf 9298239989218691383372) (lf 6510321753) (lf 6510321753))) (node (node (lf 918813498284261508) (lf 3309929) (lf 6936768487716607623190) (lf 918813498284261508)) (node (lf 105015105904783) (lf 113254932398108) (lf 105015105904783) (lf 105015105904783)) (node (lf 15638012101) (lf 9298239971626505338924) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 9372081021903331885156) (lf 614443) (lf 614443))) (node (node (lf 47830836387863) (lf 136347495137287) (lf 972880884343177276) (lf 47830836387863)) (node (lf 846776247694688404) (lf 1026922976333217820) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 13893197967) (lf 9298122882434240004148) (lf 13893197967) (lf 13893197967)) (node (lf 7986798679) (lf 1022431474957811738) (lf 7986798679) (lf 7986798679))) (node (node (lf 1288063580368977934) (lf 837768495663366196) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 9224227824150620029082) (lf 1135001672419213342) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384919) (lf 918836585008037946) (lf 14564384919) (lf 14564384919)) (node (lf 3227913) (lf 1130506872911527992) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3227973) (lf 891800696679612430) (lf 598033)) (node (lf 12550791339) (lf 1135026961791287386) (lf 12550791339) (lf 12550791339)) (node (lf 14161600707) (lf 8855247897879028072492) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 9298239990318203011150) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 783705509597364358) (lf 3449251) (lf 1044923084815794202) (lf 783705509597364358)) (node (lf 132503030849705) (lf 981879282806915100) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698537163) (lf 7600896323561772761134) (lf 14698537163) (lf 14698537163)) (node (lf 8389500973) (lf 1022408384273760268) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893719) (lf 119855693643806) (lf 990906277968969808) (lf 5972893719)) (node (lf 105015777091751) (lf 981897974504865820) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858316945) (lf 9372026952319524274228) (lf 114912858316945) (lf 114912858316945)) (node (lf 1040507) (lf 124807724400708) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 981884783251111990) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 837769590141796382) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 9298140900131284402234) (lf 14564384921) (lf 14564384921)) (node (lf 3227925) (lf 1044959920737026108) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384601) (lf 3178833) (lf 792721505279934484) (lf 1384601)) (node (lf 103915728511147) (lf 139647037456480) (lf 103915728511147) (lf 103915728511147)) (node (lf 98530627489893313900199942) (lf 9297996777246626889772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 1117012562409160794) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715085) (lf 3539327) (lf 882795697656070180) (lf 10805715085)) (node (lf 3691405331) (lf 1026916379263352860) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939109294114947084) (lf 981880382721572910) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225344864161882050265136) (lf 1022421578547707918) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 17044376608787) (lf 819749699107340332) (lf 8560118003799113007142) (lf 17044376608787)) (node (lf 8120639541) (lf 1026940568519524380) (lf 8120639541) (lf 8120639541)) (node (lf 1728707) (lf 8855364996966898057270) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529086) (lf 1022424878559035428) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113757855876) (lf 102263507648570) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 138551150149804) (lf 1144016568389681182) (lf 138551150149804) (lf 138551150149804)) (node (lf 14698569883) (lf 9372026955618059157562) (lf 14698569883) (lf 14698569883)) (node (lf 3490079) (lf 7010402336126691033100) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286731) (lf 3260709) (lf 7010438364923710062604) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1035930177937129530) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523341883) (lf 1080976068271767582) (lf 8523341883) (lf 8523341883)) (node (lf 53332555817037) (lf 8043708269816829296716) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 1006739467) (lf 3424599) (lf 891800697082265620) (lf 1006739467)) (node (lf 103915728511141) (lf 1144039658738401380) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023060679) (lf 9371864818334892130348) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 9371972930014716657754) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14027202705) (lf 94567060045852) (lf 828753601639153702) (lf 14027202705)) (node (lf 12550856883) (lf 1144009971319816220) (lf 12550856883) (lf 12550856883)) (node (lf 114912724082829) (lf 1135002771931267118) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174940336) (lf 1044959917650018318) (lf 16174940336) (lf 16174940336))) (node (node (lf 120409073868947) (lf 1035922481221517356) (lf 8117450194722365145136) (lf 120409073868947)) (node (lf 136901614297241) (lf 1144034160575987740) (lf 136901614297241) (lf 136901614297241)) (node (lf 14698569923) (lf 9298122883533751631926) (lf 14698569923) (lf 14698569923)) (node (lf 1040509) (lf 1130500274633703462) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1335443) (lf 3506479) (lf 6789140486433576091660) (lf 1335443)) (node (lf 3825541159) (lf 1135019265209892940) (lf 3825541159) (lf 3825541159)) (node (lf 69823216607263) (lf 126450683084830) (lf 69823216607263) (lf 69823216607263)) (node (lf 14698602703) (lf 9371927886321861476428) (lf 14698602703) (lf 14698602703))) (node (node (lf 42333143965709) (lf 3375457) (lf 846764700942696470) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 1144050653854679160) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973286981) (lf 1116987273641721900) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579048063144) (lf 1135039055815114848) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1220629) (lf 8926265372) (lf 855785095008075832) (lf 1220629)) (node (lf 101716973740181) (lf 981884780365135900) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920481182758551622) (lf 9297996781644673400884) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1728691) (lf 1130512368188047382) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569877) (lf 95666572099630) (lf 51131384569877) (lf 51131384569877)) (node (lf 105016045559987) (lf 1144046255204073500) (lf 105016045559987) (lf 105016045559987)) (node (lf 120960776175764) (lf 8855473083357955145782) (lf 120960776175764) (lf 120960776175764)) (node (lf 925793) (lf 1130506872374657072) (lf 925793) (lf 925793)))) (node (node (node (lf 319495) (lf 3506491) (lf 6125012664882062114830) (lf 319495)) (node (lf 15637815465) (lf 1117010364258517078) (lf 15637815465) (lf 15637815465)) (node (lf 516145) (lf 6862972516317008347180) (lf 516145) (lf 516145)) (node (lf 843875) (lf 8486466157483194499150) (lf 843875) (lf 843875))) (node (node (lf 25840603766799) (lf 3539307) (lf 738678310154043418) (lf 25840603766799)) (node (lf 855780697969049742) (lf 126450682544156) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302231115) (lf 810743596881182766) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 9372081023002843512934) (lf 2056363) (lf 2056363))) (node (node (lf 84023517546404981246148614) (lf 139647037456412) (lf 936853186835775550) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 1144016568389681180) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843434573) (lf 1026919677798645812) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121032761) (lf 137999716450340) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805772432) (lf 1026919680013271092) (lf 10805772432) (lf 10805772432)) (node (lf 4094124085) (lf 1080959575597105182) (lf 4094124085) (lf 4094124085)) (node (lf 14430036119) (lf 8855364999165921312826) (lf 14430036119) (lf 14430036119)) (node (lf 3195149) (lf 1130517868027969592) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187975) (lf 3227975) (lf 6936768483318561112078) (lf 1187975)) (node (lf 1417261) (lf 125353386082400) (lf 1417261) (lf 1417261)) (node (lf 55530505150531) (lf 819749696624312364) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 1117010363385905238) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3416479) (lf 6936804518712649908250) (lf 1187857)) (node (lf 1080961229026328744) (lf 1116987273641295900) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1679437) (lf 8486340039101441851438) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 1022431474018287628) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780631) (lf 126452763508766) (lf 7010510435711887654948) (lf 10805780631)) (node (lf 105015642742935) (lf 1117005965339246620) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080978823360118984) (lf 837769592691966006) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056411) (lf 138002669240400) (lf 2056411) (lf 2056411))) (node (node (lf 88253503491431971867082756) (lf 1135007170581987382) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810925) (lf 1135007169977434142) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117012018962432152) (lf 1116994970223116346) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227927) (lf 1044959921273897028) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 738678309214519308) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 1116994971229945914) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228243487) (lf 113256140750878) (lf 4228243487) (lf 4228243487)) (node (lf 51133398229021) (lf 9298086866831360507980) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 9597722763) (lf 3211609) (lf 1044923084413141012) (lf 9597722763)) (node (lf 846773498580123812) (lf 1135033558995271782) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 127008023109831) (lf 9371873825534146887724) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608659657) (lf 9372026973210245202010) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812111379) (lf 98965106622492) (lf 936839992696242214) (lf 1812111379)) (node (lf 12550824083) (lf 927840484519739420) (lf 12550824083) (lf 12550824083)) (node (lf 121510062301381) (lf 9298239972726016966702) (lf 121510062301381) (lf 121510062301381)) (node (lf 958515) (lf 1022418280415428628) (lf 958515) (lf 958515))) (node (node (lf 119859250946194) (lf 1135001673158066220) (lf 8117423179721670639676) (lf 119859250946194)) (node (lf 1116994424628740264) (lf 136347495694364) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 14564352149) (lf 9150566945342316298294) (lf 14564352149) (lf 14564352149)) (node (lf 8523751521) (lf 1130506871703568422) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1089541) (lf 3424565) (lf 7231916387398939181068) (lf 1089541)) (node (lf 7046766629) (lf 113258758144078) (lf 7046766629) (lf 7046766629)) (node (lf 140200551833775) (lf 139646433230878) (lf 140200551833775) (lf 140200551833775)) (node (lf 139652608213198) (lf 1117004865827766348) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 936836693490270230) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 1144052852877934716) (lf 105015240155307) (lf 105015240155307)) (node (lf 7047159881) (lf 8855464070661142249516) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052578913616040) (lf 1144052852273938528) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10182836929063844724740) (lf 125353386082332) (lf 972878685319921720) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 1116992771199516700) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912858300615) (lf 918833286473154612) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566565) (lf 87971265798170) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478164998020038557708) (lf 1080959577141149742) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 103916399648923) (lf 783720896249823262) (lf 103916399648923) (lf 103916399648923)) (node (lf 12618104419557713788950) (lf 9298239977124063477814) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326211) (lf 936845486160740400) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1368199) (lf 3408193) (lf 738678309348737038) (lf 1368199)) (node (lf 3959791659) (lf 1144031962157006934) (lf 3959791659) (lf 3959791659)) (node (lf 466993) (lf 8412499018511429255212) (lf 466993) (lf 466993)) (node (lf 1859747) (lf 1026933971449806926) (lf 1859747) (lf 1859747))) (node (node (lf 43433863667727) (lf 3457393) (lf 846764701211131930) (lf 43433863667727)) (node (lf 62125695688749) (lf 139646432690204) (lf 62125695688749) (lf 62125695688749)) (node (lf 5302214667) (lf 7896026214343152943150) (lf 5302214667) (lf 5302214667)) (node (lf 8389533805) (lf 9372081032898448162936) (lf 8389533805) (lf 8389533805))) (node (node (lf 963853893275631750) (lf 100064484048926) (lf 891820489096872004) (lf 963853893275631750)) (node (lf 34638307581975) (lf 112156629106716) (lf 34638307581975) (lf 34638307581975)) (node (lf 62127843418185) (lf 1135006070466150452) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712007896) (lf 138000521756720) (lf 16712007896) (lf 16712007896))) (node (node (lf 11208532131) (lf 1135006071070359604) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504349) (lf 819754091852234782) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332287348761) (lf 8855401027962940342330) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326221) (lf 1130507972691607612) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187973) (lf 3244363) (lf 720658413683654676) (lf 1187973)) (node (lf 33538393350157) (lf 131950321729632) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758931139) (lf 9371765739143089799212) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 9371972927815693402198) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473613) (lf 3539325) (lf 8117423161029972967450) (lf 3288473613)) (node (lf 1080961228892078224) (lf 819750793317302300) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 51132727140421) (lf 9371783754641110941742) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 87970460688398) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393365) (lf 138547391594526) (lf 8560081973902582349860) (lf 12416393365)) (node (lf 855785096552431766) (lf 117654187327516) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1080978823360086160) (lf 9371783759039157452854) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8389566525) (lf 138003474546780) (lf 8389566525) (lf 8389566525))) (node (node (lf 125905692565667) (lf 918836587491065914) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021037) (lf 981886979388424222) (lf 139100906021037) (lf 139100906021037)) (node (lf 12765696388745191309338) (lf 9298185936127558189114) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3375389) (lf 1022438075651555408) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 846764700271607820) (lf 1597573)) (node (lf 6715398561535624495238) (lf 1144016568994218042) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638576148511) (lf 1135024762163740702) (lf 34638576148511) (lf 34638576148511)) (node (lf 68725987057693) (lf 8486466156383682871372) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 10403045515) (lf 3359067) (lf 8117360107336654782484) (lf 10403045515)) (node (lf 846773498580074636) (lf 1117024657037197319) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8486466157489772093574) (lf 8855401020266358947884) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835915977) (lf 1117018059967332448) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013707411) (lf 102263641554972) (lf 855780696961564720) (lf 12013707411)) (node (lf 33538930286629) (lf 1026919677798285340) (lf 33538930286629) (lf 33538930286629)) (node (lf 990906280989769924) (lf 6863008549512073887796) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 811059) (lf 137999447932950) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 1144008872412823596) (lf 8560262142076933308496) (lf 15944730714125)) (node (lf 1116994424494424216) (lf 1080989262411497500) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14832836805) (lf 1080963973644025910) (lf 14832836805) (lf 14832836805)) (node (lf 8389599329) (lf 1022425978204897318) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 565253) (lf 3424567) (lf 8560262104693537964044) (lf 565253)) (node (lf 11342766245) (lf 1135020364721520718) (lf 11342766245) (lf 11342766245)) (node (lf 139650796044462) (lf 1144039658134208542) (lf 139650796044462) (lf 139650796044462)) (node (lf 17047404750) (lf 9371972922318135263308) (lf 17047404750) (lf 17047404750))) (node (node (lf 112711552835723) (lf 3424615) (lf 6494001593950499291158) (lf 112711552835723)) (node (lf 105015240155279) (lf 100059182252060) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638012103) (lf 9298194935630231552044) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 9150666049822886068324) (lf 909355) (lf 909355))) (node (node (lf 12147957909) (lf 131950455947292) (lf 882808891795603516) (lf 12147957909)) (node (lf 846777897163571364) (lf 963872580610506780) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 114912858267791) (lf 8855364995867386429492) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147447) (lf 1022420479841370138) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636696838159) (lf 1144009971790233646) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911211163) (lf 1026915279751708702) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748167) (lf 7600977394952135344186) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 1022438073504071728) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598021) (lf 3547567) (lf 846764700405825550) (lf 598021)) (node (lf 12550774955) (lf 1080983766262743130) (lf 12550774955) (lf 12550774955)) (node (lf 13356277955) (lf 6862999537914772619308) (lf 13356277955) (lf 13356277955)) (node (lf 64328208785445) (lf 8855464089352839921742) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 96216999387275) (lf 3506547) (lf 936836693758705690) (lf 96216999387275)) (node (lf 97318524526761) (lf 837764092583575580) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698520779) (lf 9297978763947629002798) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 124805308317708) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253401) (lf 112159246352414) (lf 972886381901316166) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 1117004865827602460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 101553901350691461298454544) (lf 9298194940028278063156) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136904768684216) (lf 138001327063100) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 12013854883) (lf 837769595174993974) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860061) (lf 1116991671687872542) (lf 68723570860061) (lf 68723570860061)) (node (lf 12691900407449987383320) (lf 8486484160886587736122) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260687) (lf 1022431477239513148) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253521) (lf 3457359) (lf 7010456383720266088468) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 138547391594592) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 8412553061706957799468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 9372081014206750490710) (lf 1908841) (lf 1908841))) (node (node (lf 10805715087) (lf 3441023) (lf 828752502127525924) (lf 10805715087)) (node (lf 3557187603) (lf 963865983540641820) (lf 3557187603) (lf 3557187603)) (node (lf 51132458639373) (lf 8855355985369596788782) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584161873) (lf 1130504671069667342) (lf 7584161873) (lf 7584161873))) (node (node (lf 14564139161) (lf 783720902088310828) (lf 8560081975002093977638) (lf 14564139161)) (node (lf 66524279136309) (lf 1135024762163740700) (lf 66524279136309) (lf 66524279136309)) (node (lf 5839151123) (lf 8412634131997808754742) (lf 5839151123) (lf 5839151123)) (node (lf 16980590780) (lf 1022418281489170468) (lf 16980590780) (lf 16980590780))) (node (node (lf 8412490009117514285188) (lf 963872583899070522) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 138551150198964) (lf 1080966172666970142) (lf 138551150198964) (lf 138551150198964)) (node (lf 14832853195) (lf 9371981919621785370682) (lf 14832853195) (lf 14832853195)) (node (lf 3408159) (lf 720654015100207116) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 936836692819181580) (lf 1597575)) (node (lf 8486322024707295297670) (lf 112159112298572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705567) (lf 1117012562409111582) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353243) (lf 9371909871923351961676) (lf 16980353243) (lf 16980353243))) (node (node (lf 13624369291) (lf 3490139) (lf 738678309885607958) (lf 13624369291)) (node (lf 34637904994319) (lf 1144046255808168048) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436416071) (lf 8855419034664868462636) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899561) (lf 1117019159478976608) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161207443) (lf 117656670355484) (lf 972874287273410608) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 1135006070465789980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990906280989720716) (lf 8855256909476329340980) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056403) (lf 1130506870629826582) (lf 2056403) (lf 2056403))) (node (node (lf 51129237069837) (lf 918829990421299246) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 1117019159478976540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120960776290500) (lf 8855464076158700388406) (lf 120960776290500) (lf 120960776290500)) (node (lf 1024097) (lf 1022435873809694758) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1613957) (lf 3359035) (lf 7010429358823966933006) (lf 1613957)) (node (lf 11879653541) (lf 981902375571374166) (lf 11879653541) (lf 11879653541)) (node (lf 4228358193) (lf 1135039055815114782) (lf 4228358193) (lf 4228358193)) (node (lf 6510321745) (lf 9372026965513663807564) (lf 6510321745) (lf 6510321745))) (node (node (lf 7527046280383705464964) (lf 3359083) (lf 7010609507207108591638) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 117653515780124) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564335817) (lf 9372026947921477763116) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 9150666050922397696102) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 47830836371475) (lf 136348502523932) (lf 990895282852692028) (lf 47830836371475)) (node (lf 846777897163456660) (lf 1035930175722176540) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 13893165199) (lf 9371909858729212428340) (lf 13893165199) (lf 13893165199)) (node (lf 7986798647) (lf 1022435873004388378) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805772432) (lf 837768495797583924) (lf 10805772432) (lf 10805772432)) (node (lf 9224227824150619963546) (lf 1144008871808172062) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441649815) (lf 8486421110491804434490) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 1022421581366280248) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598041) (lf 3293509) (lf 936836692953399310) (lf 598041)) (node (lf 11745452171) (lf 1135026961925505114) (lf 11745452171) (lf 11745452171)) (node (lf 14161633475) (lf 9297969755648862617644) (lf 14161633475) (lf 14161633475)) (node (lf 127558718603460) (lf 9372062995410194464846) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 927820697673220230) (lf 3187075) (lf 7010510430214329516058) (lf 927820697673220230)) (node (lf 132503030849681) (lf 94564442800156) (lf 132503030849681) (lf 132503030849681)) (node (lf 13893197963) (lf 7896044228741662457902) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 1022413881831981068) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410069) (lf 119855827861534) (lf 1044949473497514064) (lf 3825410069)) (node (lf 105015777091735) (lf 113256140750876) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595529) (lf 9372062981116543303732) (lf 132505178595529) (lf 132505178595529)) (node (lf 1007707) (lf 107762877947972) (lf 1007707) (lf 1007707))) (node (node (lf 55528894275619) (lf 100064484393014) (lf 55528894275619) (lf 55528894275619)) (node (lf 4094009373) (lf 100062001020958) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043081) (lf 9371927876426256826426) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277077) (lf 1130531062436134972) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646745) (lf 3211601) (lf 828750302298963988) (lf 1646745)) (node (lf 97318390292621) (lf 1035953267547095140) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217785703672605851654) (lf 9371783753541599313964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 1135026961187078234) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456909) (lf 3309953) (lf 891802896910827556) (lf 11879456909)) (node (lf 12282405043) (lf 1035923578652311580) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 8855419035764380090414) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789224625) (lf 1022425976594284558) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 32437673631771) (lf 837764097616855084) (lf 7231979452087373643814) (lf 32437673631771)) (node (lf 8120639513) (lf 1035947767908483100) (lf 8120639513) (lf 8120639513)) (node (lf 1728659) (lf 9298086854736732602422) (lf 1728659) (lf 1728659)) (node (lf 17114808510) (lf 1022425978070679588) (lf 17114808510) (lf 17114808510))) (node (node (lf 1368103) (lf 102263641866298) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 927853678659469342) (lf 1564735) (lf 1564735)) (node (lf 14698504347) (lf 9298276008120105762874) (lf 14698504347) (lf 14698504347)) (node (lf 3522847) (lf 7674485122781442850828) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p41967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c96d930101064c1655793038f2629e2980c76515564bfe3c98a76a5b71d9496d92fb8f0e4bd63cf8a7aa5b7041c3a8824525e6020c96bc7651fbf1e1c3cf8a7c9f2708147c9498fa5f21c7496b92f525b61a6c38187010cbe1d443308245020e00fc0419213131e1c7433980510eca1da497d8fdf25fb1e1c54952fb87c20f741e6898103e626fa4c7c71d0ce601443b48a8f14263f7c1e483c7131e07cc4e84fdf9fbe3e3c3338fd4a5f31a8438092f7897e1d3a7e7c4371f9d0f461e88b9aa5eb4bcc34d92daa5e71d3c0bb8750a5e329945338082a5df081497852d7a5ae4b6e96d876525dd4bc63b2876908664bc2401c8030f754bc610e8f92a5df1e1c3cf8e9aa5db46ac41a52eb809e477c10c8387002a484a3dfc0630f7e224a974c33107ed4b9697287bca5cf156444892e591b62202971c2e301054b8636392130106012c164480591b62012543ca85150e020a96bc71d0ed21a6c96b87030cc20a1c1fa52df91f24adc94e52dd82ee020a0c8c7670ed2063e0c78190a5b71d9475e87931d31063e010818ea5b30a2c1fc52d78e3a1a6c3a8832f0cc14b5616d82c4a5a70e8496385f2a5a30dc41b4811b02d2053a967c22b03cd4b3695086030d9616242c3825904aa00b2965c30f061a499293ac76524e94b263af82f9030a46cc2f692c79092215c45052c5a58a14ac32085b1037a221c46e87f8a58b21dc46887fb03794b0e3b2877ea53f1d0494f52458ece4912960c8dd110d21e64558878a57f05dc12292bd820e020a8e9c7610306183c8e952bb90ae212295cc839256f234445c52498d7e492442252478ec2106492352b5859a0a9a959c76105f2105c1ce52b18ada238a957c7610802491a8e8c761080a0614953839f0d7a4742956c761030a17ba955c1070ae24aa604082eea54f10148d252a5a4ba1b2a336c6470cd94a8e07c80dea5431b043918602a53f05041ab529d88f619a294dc6150dbe02a48e25299848a0e5a94bc8f310994a562ad8540a52712f4041526789ae15ec30e8602a3431da48cd83c123420c341879266a52315d42f5528f8f7e018a8cdc7690d920984131919aa51b23044738872a51715d42d747b78f6e204a944c8c30d7d4a1e26e86ca91cb050406781bc8f631ec4472528584ba1b2a3d9c7b3053a1ff40dd489791e6225a941c42b071d4a0603d807f038149fe24781c4a4fb046c0aa527b8afa15fc01642eb848e0b92173c2eb00f20b9a93cc4df09b600b293bc4d3242949d6216877ea4e710bc3bf5271847a08dc330526f8c96193c10c48bf8f6e22fc35f526d8d7e0a9446088e71041227e3d9889ea4d7239c44c526789c6499a934c09f030e499e270802ca4cb136426a802ca4c700a40c6445f813e117c091802ca4c30fbc147525fa4a623da92ec64d0c9e00b2438c8d110e1496e32486609053192490a47b58f6a20a291fc75d247d49662248350a4af19ac92ac82324a7237445b525184a20a921c8c3910d7d19b623d866ca49f22e44688888a49b03fc176523f849a1044166877d247e0a92925c6bf113a492646888c2a387470c3be524785f20e72922c61f0ee9490e0bb8396a483225c47988e2904b2344412523f904a234447c47bf91921efa91ec457092548ee01e8237039e07e291cc35f071948de08181c88233013c11c82b3042d02ee01c828b0175045e08c81170e5148d618083baa46700ec17f830b027148c62da8728a45f190437d8556a45b00ec0b78082a457192c3655229839e07da913c05108b6134c24852258a6215a2911c6490c9a11da910d1450946453290fd21f093e12748a8521fa2aa12948a7521d9ec2127c7b2521b8a76116c24842b985720edc90cc1d504c9485e25884b30a2d48563b482570d954446112822b21e5440e90a91110446440a90ac229045e43ca909c04f0476020a908c1150271483e0c5818d076e48362ff86caa41704540b78138a4131d9c8f480bd240f094c902c4d70d95480e2e08728a40312cc29a856ea3ff014425b8082a3fb1be437d915ea3f70a2c17751f98c9647de3b28728a3eb0a348f451f3867a0e328f8c32f071947be14791e8a3db0eac0c551eb81fa06fa8f4c0390175200e4708802a3c3013c8f051e5846e47928f3c173038d479602781cf0435478e07f81012239478610d80150105477e02782390439218e46f8862a3bb210447387f6a3b71d6c8ec85ef073e225c38787b711c61dca8ecc75b107e211c3db87b311c6227c2f685ef0e1a1ac43b951d78836475606781baa39f1d842648183239e1edc41f889723a70e8c8e8c7190be1473e3f781ac8eef1d8c3bb51cd8982020a8e5c8d511ba210a8e4c75d083e46e48e3d1ad0ef915b6479883e8acf159c03d856ca38b151426384fc84f31b7c13c51c3a35a0e828e0c301067946fe324865ea37b1f9c46d87d4a3771d9c26b86028ef31d8c3bc51b98eba107c0bf83d3049e0e828dbc7b510a946d625d874ea36706141d251b1828206e28d7c64908ea198a8d6c8f52357239c4204279815209e28d4c2f50739469e3e888df10f90e4647388c0871f0e4403e838ea34b1d7c0c283a091e3213447988f0a34702a480b51a18c061c9c1e0519f87be467605481aca337180c2c385890059071632582150ce9070e0e1807703894666263847b0a4d1a9e03b807d05dd1a9635280810d4d) (ReplayFast.packedGroup 6 0x1d4c459871f0b9205a404180f91a7a0c8497c92db0d461c1c4c788870eb222cc7b34eeb8d464c1c31c85e1010603e47b38d3d8a463bc24edc98f25b6221c19087590e0e1a8c97c89db260e3d8a515d2b71139276e190898f25b6221c3ac87070d464be43a988b31ec518e629087670eca18e2459c17325e51d6639786d50d2219dc32287650eb21c7c362804d009601442a089db078a28ac3a685c91de64bf43748d3d0e7a4a7445988f3115a238c32c877308c63b66302859e91a7239c469871a9a7b1e1c5274a2b8d8a012c0288541009e01343b2872106da34f45158f2b1dd63c9c2918ed894571b1402580510a8228ac779c7651db31e1c51d4a2b9456013c0258ed906963e742918ef29db33f1c2918ef6945701440278fc306963e624edc6c5009601442a0804f009a1c84515836d1db23f647de8efb1f1e3f5478f834b0a46276a76cc3cd0eca1da476c4a2b8eca1da43a68a2b079a3b663c38a1694571c7c02680510b921b1402585411fb23f6c77d8fd51e3e0d1629185ab14550c864c7888725b61a8c33b92f90dfe0d1419092d70ea61cbc36a86450eb21c7c041922d02e6168c2d084630c0a196445788dd11d21dcc2268f4e9aaf223c3edc8e10fb50c8697c898f25b6221c1a286ff0d4619dc08081050aca1d4c1b9872f0daa1944322871f0d8e1da46ab86050ee216842cf812708c611dc32c802b116223444188f6b1e9e3b647ab863d066207e47a3829104da316463a82f50641355e7b787670c49323625385d694c71f1c3dd43459f4e1d3437f86910d4619dc39786450eca1d6439086c70bb61794041804d0096013c53182c306da323469e92fd0dd61cfc102866b1de63e2c7c38f1b116a22dc14f834511ce237446988f70e3615d43be8a4e9a7b27843c289ec94c71d9c3b28a530f0a298a646c9b90f0a269a443d2db0d221a8c33b898f25f21d943ac87210d8e221c3838c8d0ea634f46ab923f0bca020a91fc7531f4f1d9c3b285610bb618ba7c9c16b0299355e322804d0096013c5578a8f05860db43738739136a27a4102923f0cd534f63b287210ed20ffc69e8f93010605ac1b58d569f270ffc3638fa6991b221c38392db0d464be43638c8d07fe34f47c9838701063e9e07d82c50eca1da47d38e03082233b27d3c407080634527c9c7650ed2355e6ab8e03080236d269ec3ff0eca1c843b4804d009e2abc5098371083227a241bc8dd106d323696d88870d221a8c4c792f9191a3e4c0b9838725bd317e1ed83df18bd323644387070ac203ec0828c8d25b61d3434886a30cee263c32886450ece1d943ac871f0d8e1da47ad930d25be0e0c1ae835f03fa0b0c69e862f1cee380c6b08d1519860f1c1668fa6a61b32347bdc76907f1323696d874d110e1c1c34886a3131e194497c86c7191a3e4c08082931ef60a427c9c74d0c8a1d9c3b287590e3e1b1c3b4808323fe484c026804b14be2abc5098a8f0b920b0c373873914963e4c2ba83830efa274447b82f526171ccc977c8dd25c3235438d4f7b8ece1d9438f832f03f200ac00e8083020a15847ad8493247217243174c8d8d8e1da4034838b02e60e1c6468f7b0436073c1fb828ea5bf1d943b484351eb5224646d8890a48f237c3e84f7b8eca1b1c3b48d7f886a0b02646c7650ed235fa443d2db0d221a8c33b898f25f21d943b486ff110e1d4c96f8f7b00ee0e2c0b98169070e355c64682db1aff10cc7ad4c8d8ed2355c32882e503fa323469e4d57880e10346b64c8d9eb60adc6464d3d8ed20fd465b8df51afe355a646c6450eb21c7c36287691cee477c6468d3c9cef1ce43738e770b9148fe92f877ca3bf1ce437385411cef11e43be925f0cd134f63b483f51ba234f464c8d7f878e39da646c7390dce1df447c88f511a2239c45c8841253a37246468d7f049e0f249234f7b8d461a443a992df0dfe19dc32287590e3e1b147bd82df25c2020c8ff83ff056e013454785c90a821b9c39c923f14953dee35186910ea64b7c3b48f7b0706477c7c9930b1bea33b46b6841125dd4c2e8ef8f930106040c3b287690866101c7ad4f938eca1da42198a8f136a27a42088f929ef71bfc33b86450eb21c7c36287691ef6020c8ff804d0096284c54789b513a217242a086e70e72104412883c705ea292c51c839d26134a747e7d2b710893dee328876905c60fd40fe8fcf18fa349c0f283d91ef53f3e3b483f50eb2101c7e78cb718a6317c373873904a20f1c8e3c2f5238e0e727e7c4070eca1da41e48fcea5bf19443b287691c062abc984930b01060b8c66183c9261a0e0c96f530d8eca1da47018d1508063b1c55792ef1b694c2e3b28d151d8e1da47018077070e4bac6da843308063e4a984c765155e1da4701865105be0b6c0418cc307160f2496fc3f503fa358473bc1e51ef5221e96d86ff0d221a8c33b898f0c8a4be43b387650d8a172c4438e91155e3b1c2ed85e51cee18bc041857501f20b7c2a08d1508f21bac927c73d0b5a493c334523f8efa4b7c51c487f90fe1f1e47087c6910f1d9c44387931cfd221e96d874d0d221a8c97c87650eb21c843b487931d4217946f48a79080e020c16f8d0705c632a439c86e70b9648fc3be81ff040a23dc6cd88dd06da0da4443813b26124a2c73453098bc2020c16f8436a60f05d4979c10301054b6e97c87650e061c043a892f3048a)) (q (ReplayFast.packedGroup 6 0xffc2068f16869b07944e786d90c8a0d348a391490c8229da1a6c2cb13ce01c40098065055e1b2c4b7814d098a0d34508824f07924acc428cd9308a10d3639f803b007200f41809275067a1ca455583c50ae61d74373845110a6214446888dd1172230c46a866b0d7e1c6c134834d20093d7e12783c9255d3bbe373877c910f00e401e885585b6094c14842a9855201cc032898f0d22005410c89b3151a00f442a89cf1f32279c10290f290ab0aa40398065131e1a4400a821913662a34038803d062621544f3838d040a0dd48b24855807e18e4541898f0cee26cc15488f1131a1ccc06a8f1f007a2154443844f21e923c639986450db20b3412683d90cb609d445788dd102d221e01c803d05220a5c7c58257078a20fc50888f305ea20b418f4855807e18e454189b3055201cc4c7806f00721bfc17288871dde23c436b8a2710aa1462777c03d007e43f2443c06f0022019401e80dd209d0aa64c78691151a26cc3758677007e18e4541864501aa3c7c15489e70e7e081433588b5116e22e447388dd11a2210441188390caa273c3e8c7d11f16263416688868fa326cc0378039007a01cc16582e5054a092c128829507d6284232ac2f306ea0d42154c2a9007e18e45418f5f0caa3e644e781e5131a1f4438388f18fa23e644e780d513663c7c4c78691151a1bac0398065002a086401f86391506191401c82cb11e23f1c178830714221d8412883c7073a211446888c30d7e131428c86cb144e09f427684e9206923c6546803b007e1d344788eef1de31c9c2d14eef80e6019400a821900e2004c39483710b86053a478c37313661bac01c803d1de22aac21b875d0e72095c14a83c508a223c43be47d19f32273c06a89b31e3e263c3488a8d0dd600fc31c8a830c8a00e401e86ff1f160a4414b88450496095c1e288d11422230c3b086bf0fa2095c4d9896f086e033c51b855b0c56289c2648a5c8fa31dfc55587390fa121562698fa6855303544d98f1f131e1a4454686eb0cee00fc31c8a830c8a21544f3873f040a0aa433582cb059a22d44c688e710823e2a42acf9d0e0e00fc31c8a831ebe3e644e7865701aa26cc78f898f0d222a34375807300ca005410c864500de00441658fd91f8e215406e905890ab26cc3758f99139e3f64394857300de00ec00880651de2037455590391dde1ce47a5831510aa1c6c42b88d89f8f3f1c3a94fd985e20c1c508876104a20f1c1ce82a71f7b20944224f9d807e18e45418f99139e07944c6898f007200f437f8291052e095c7cc83f69ebf03544d98f1f00e601944c78691002a0864546803f0c722a0c7ce8fbd0e0e26cc037807305960b947ec8f991ebe1ccc4e74fd9807e279c102910c9ebf19dc322803b007e3e644e78fd9210a3d7c8a18ef11e960c541ac8aab10a21ca439c88dd0ae64b827eccf990ea6273c3228039007a00fc7e382f1060e28443b08251078e0e7441f88f3115a196436b8a270a321b247eac3f705293f1e038801300ca1ca41b685b9029d3f0e8e5871a9f7b01cc032898f0d22005410c89b3151a00fc31c8a83221a08144f38f99139e1ccc01f89b30c722a0c0f2898d01aa3c7c4c78677007e18e45418645007200f437f8291052e092c12b83c514221d8417a839d107e23cc45686590dae289c2ad8fa7946e033c4b74f9d80ca00fc037801101ba416a7ccc03b007a3e1e17f8f8685531bac39f820524ae0aa27c7c8f3103d3e2e01d8039007a0a4414b824b04ae0f145088761255e0e744f382f105ea273c7c3c38306753dae0f28f789ecf088c7d04a6394c6018a7b1c2b1056e0f0a7a9c0711e9f01bc0df4f4b86360c742284f4784ba10a41644f2b80de01cc1724f1f87fe104478bc77f15553bce01e803f22ca45f4329917a931f00fc31c8a8300e201bc009806501aa4bfc555874f0ea21c0c3bf82cb12de071c77889e7029a263c0a085db14913bc61ff8373085610bc1c18a111366273c3b0825105ea0f1c228839d1b2715b4426498f807a00fc85a90ab0ca6427a443c24d054918e632486388fa31d741258257142210748e34759916e237443a46398d36197a06ac0d5260203543c3876525e9155e46888b08643010c46f87d101a1035631c92f925b61a8c1908707131e221c3ac88b30eca1c843b487870f3e03547ad8ef3086a10dc3a982df0566020c0b5836c81ab1a8c4598f670d221d9c3b287690de611142208f531eae1d347b584ab1b263bc4076855710fa237c3e880d517fa06d478f40d58086101420180d49b271d9c3b2876901f2020c0b4838b070e3c5c1fa82db25d603747a58097069e3ccc5f48d93030a35ba793c7650ed20adc21b4f1f831e3cca78dc04301a2109c06947bd91b61ef40314efb8aae4b94031480380c6200c0f34ef7915e23744744639a5f24b6c35183210e0e263c44387590c7222cc7b347e58566086231cd2f925b61a8c44383210e0e263c3ac86390a421a4424b8493004a00a43f24ef3886e10d416f89db870e020a446c787185d1f9629088b30ece1da43f2819525462232459d30711661d4a446cf331de2171c0d88f168fcb1f942dd87528fcb16a43b387690e861d344598f6b0c8212ac2e38f17008a05742ea888d11be1f940a2811103263cca31cc9db0c713bae4468d3d91be1f924edd2f925b61a8c1908707131e221c3ac89db1dd6) (q (ReplayFast.packedGroup 6 0xfc4f589b7150a2a442198a1508121914375873f040a45fc8b383cd04a2194c9578fcf0cd52306038806f038e230240fc03b007a27ac4db89d31522102418086eb040a0cf419d83c507d60dcc4c9824d059a0a942289297103d23060328073002a3bcc10b8a5d1fb61dfc7e3806500e6005410b8a5d007e18e4037803b007a40d44588301067a0fac1d482e50d961c0c2628677209e2304478504f8f3e29a2460c6d50c8a1d6c375873f040a19ac45a88e711821afc3cf824d130540d6037803b007200f403989bb06020cf41f583ab05ca25f448882cd201f432c83e819720253f6e0328073002a085c037803b007a27ac4db89d315220c04102833d07d60b944c982cd22093bce7cc88b18f3e2712275c2a90f0e01c403781c709d51f46038831300e60e340328015042e27ac4db8a851522102417983750c8a1bac39f82051de60d4433b883d0cd6215c45d44eb80ca01cc00a84eb042e29740388313071a03544588fd913d610cc4db8a9108121f427ecc4310efd3f1e3cf89a49f4f09449574f9d84a246a278bd0c92022065c83d48b180ca01cc00a84eb042e29740388313071a0aa401f863900de004c00880d5151a0b94458877f0e0619dc06e920f12ce266e4d4899b115e25da458c8b115092a360328073002a085c038806f0072004c008803d04ae0a54546877f0756053406e89671336252c541c3751e3d259e009807100ca053478b83751506259c78fd0a520aa06c48664f178f3e277a546c06500e6005410b89eb136e2a44541c375040a441a52ec6910ce528de13e86ca89d73d4c154803f0c7213ac4784a278f0e2a124c7c8c303fe0b2c15248f18f3e2992275c2a9062601bc03980d509d60b9446188f107ea1b54322803d131e0f9c508c1e521f1263e00a801104ca1d6c4bf8977130e0f3412882f508061bac365839d098a4922478c6550f0e22c2461c6910e0522c6037807305ca0c4c01e89b713260f7416681e507fa45aa32ac42b0efd13ae06a82a909d61954189803d07ba0fdc87c4877915a20b432d831f0cee0dcc3a84655807200f412b82950caa1e1c3bf89b7131e00f487d465588560eac3c3803b007200f4458894489d70aa406a865509d61dfc43b86910f0e2a4243bc7870efe23c2300c8d110ed13ae1ee877f0e6218043c389b7142a230c20187030cee13aa4d9c411080e2672461c3dd0daa19143ad803f136e285420188c309d609f4329918c8c031b543ad830704ae0f0c0bd8787128a1ca490a85730c02131453086110ee649042f848f1936e23c44c7c40f12e523c64788653229923c601f91428cab0aa4189878711e20fdc32a48e3802600442ff81948cab0f7401d9081002600440c583dd00721954276d017032e433a275c6d50c8a1cc43ad8039007e285427689b704a20bd41ce84c5107e23cc45688e30cb21dcc30284eb0a3a28a2478c42b25e9235601d8039007e421480d819721a5230e27684c50d9519563cf892689db28544db825105ea0e74375924885530aa43918725131e19dc01f8639150600ec01e84ed110e263432a89e7115e273c19d88b78e9a168a457c1e5115d19564c6803d1f32273c0f283d907fa3de2276c2a9131e1a445468677007e18e4541864500ca005403980d51366086478f8655139e13b445b898d1173079447848b793661bac36086c30cee191401c803d007e0a4414a86ff078a146451384e914223d4c45b8f5889db273c038807313ce0e3410283751f1113a636b87330c8a1d8412882f5073a20fc42288f311a222b446186590d7e13b42748ee6916f26cc360806f002201942158aab12de03743ae91df146e214e0678eec90830bd418f481786221ca23e8c20506ea45e232ac9b30dd63e644f3873f040a19ac45a88b711ce237442088230fa10d3695c865485533d4c06a834d102e279c154803d10a643ea154c03f0c722a0c4c786770552221c4c6834d102e279c45789cf00de01cc038869100ea478401d803d01aa22e43838a5d11aa0fe419f48d58e9a3c5a45cc03f0c722a0c4c786770552221c4c6834d102e279c45789cf0db21a44546864501aa22e401d8039007a0c0419e83ab128222c68079079032e431a457c6d90c8a1ccc1ec82f306ea196c18f88b111a220c240bc34d0552221c4c7803f0c722a0c037801100ca035440b82cb0e0e22bc12e84290d96235416248af931a00f450883c91f320fd487c4817931a1b6433b86451f32273c39983d90cb622bc46e881704ea092c1278a111f170c1c21483fd07750d361548887131a263c348803f0c722a0c038806f007600f4039807501aa07944e78f9913ce47841a687071f160cec39383010ea628447af883f11e6229c2e58543007600fc53b86430c0a16927c5c74d131a07944e78a5d1e2f00ec01e803f0b461c9c777c3f906792976037801100ca097416186cb11ab14cc06f434d931e1a44546803f0c722a0c1548887131a07944e78f9913ce1cfc36c8645007600f406a86ff069a0cec180885314221d847af884910ae23f445c877f1dde2aaa45cc887131a279c5088f5f1092215c450884511a2230c1278761055e1b2c21a84c50d7e1ba451b84d309ba18b453b8a2714ba29243039290869b01c40f289cf1f32279c54686770076004c032803f06e61d34429834d0cae168c2bc8a4902a225bc0a090aa90a7) (ReplayFast.packedGroup 6 0x20ce4798832900f232440347cb91921f2a3ebc8c90fad21a6464888290cf2324434485d91b62172407c8db101d1f9e46d87e68fbb236c3ee485791b6219a41ec8571079207642b881c8fff215c3ff47f590ae1fd23fec8ab0ff91fce45587f2917b234494448a391a2233a417c8dd105d212e42588a290c3212c430489590962252436c84b10d9229645288bc905722944154811914a2042404c8a5101121be45288fe8f5b23843d6485b91c2216a3d5c8df0f55202e46f880a8e37236438d47c391ae1c6a35fc8c70d7d1f0646286be89a321bc26840638f86018a3ddc7c100c51ee63dd80628f5f1ee4031400f8f5e003a3d6c7ad001d23d620e86ef0eba060c12891c29093212442b88fd0ef9226620f8185073e1c643ae83a10d7a1c4c35b877d11ea239c44c85f2873b1d841ce43a58ec20e921cfc761073d0e8e3b083a28ee71d6c3b9477d8eba1df22f7c75f0bdd17ce3af85f28bd71d7c2f545ed8ebe17b22f8c75f0be1196e322865aa2cb01448b2510d809644327c9c04d1f254a8e02592a281ab1d8c06a52d584a64b5205dc0ff017549c63249270a47b014491e526184ae498293ec04d24f948d63b49234a437014490d5229846e48a215cc09d0571482e01d920aa42300ec90851e381fa478a8fac09123e9085e02782168433013c10c421b809e086a10fc04f043d125602884948933014424c449380a2124a248c0510921125e0288496843b013c10e41f7807a07da1e1c7690785180e3b38602818300e406040bd807202f20edc64f03b511863268460827300ec09c40e180960382072c04b01c919d63258674829f01340a74151809a05420aac04d02a9054e026815281c7012c07140dd8096037206fc04b01bd02fe01c80be818700e4061414d809a0532339c64b0ce519c6325867083eb00f40fa41fd807a07f20fcc03d03f107ee01e81fa88ef00fc23b43bb8ed20eea1dec76907790efe3b483be87831da41e046638c92198a3bac7630ee914ce02585329d231d6c74852678ece499a546c03d15194a863b392a0a4df013c9375223807e488a946d28d0d7d4abe0c291d923494a5e6d792578f3e365a3d5c7ab001d48fe4408558a3c3037404c91df81361b2a8e5c5f9031d314e8e582d105a6314a8e5cd0f059a32f28e3c4950c9a117439451c1a00a41bc0cb909aa36b1ca4092917aa3531b0c13182610e5246362c18585005945fe89d8641227945ee36186c1014249728bcd125089e44528b5c02900421392299c0fb0a6644328b3c25301f6040416191e50521459622d8492a21b026c06f50fd84ba10a416250f38096013c1614a5d8c96085452e46618c9219843a882411f9d430634d874ea16b1b640f282749d231d7c3ae8e90a1571bac39c877ca13f193c36181f90521421626385450a5141ee2f28752a0eb0b8c43b4ef3870e3bca32fd1b50cbd416e2ed8752a09f15e42d1503582ea07227ecc5851fb13f6e0b581690ea53f662f085c89f9f1d3c3a8817707193e362c887289f1715ec394414b93920dc41b492d102963bce1c280829ddf1a8c1c28750951b01ac00e81f8944f406484181a522952726026804f06e125ee8228ff7032e40e24b3d05b215606c486948f1a1b642cc0d8906291c7006400d818c9183156c38348b18bc61d3a43bc5610e0d20fe350855f0e01207e829844f20a91f4632386eb0e7e081433547b78f6e20fa2dcc5b90ea51dfe322887689d7192c52e42a985521e1c154803f0c7201c4037807300ea230427582a9110e23c43e8879f0efd1f461f083cd12fd1dfe154864509d6221c47880d50fa222c47cc92f50efe277c4b088e30d860abc40f87030cee259c315862913fa260c5348a2d14823d7c39f86e92611259e038806f002600440ca897a91c70aa4275888711e203543e888b11f324bd43bf89df12c2004c0388065029a005c03a89670e4a1b2c40f88e30c5618a45348491145a290423d814107f24302471c96111c601c4037897b87f206fc528803b007227f4493818509da41d24b3c03b007a3bba478c4eb055249d497d47d185520c4c27588870fa20fd41ee879f110e00fc31c898311e2079453248f180e201bc01e81bf21f120c6418881991a220623e8c7d109d60aa401f863924ea289c27592750552221c3c38071062601cc1c689eb132622bc33b8750903f1a4433982b311851f46275825d0626221c06a8f8a89d70aa401f863901aa13ac3e8881f0c963bcc218877f0f0e23c2460c79f25e1207e27587d106260aa41ee83f70e461b0c037803b007200f401f8073052a3f3c17288b70e051f4627586c30c960aa401d803901aa1f444b38787103e1dfc7a988c112f626647e383ab1212266e7848ed7130f065c79848c1807200f41e283e11f8e23024bdc06500e649bc325806f206a25ec7a4820513920fac1728987059a3d324bdc64b1f1a3f1c10289c892cf3e6432a878713a5230614a897a8fa313ac15480d511821e1c038831300e60e343a886770c9600fc31c8f53151a266c038831300e60e3401f86390c961f443bf8f5307ba3f3c1d5806524de0044037806501ba01c41898073071a259a7e7c03b007a3c447bc831b1f75230615480d50caa4bea275c2a901aa13ac4604fc7807600f48e048c18f0e23040328073002a3bcc10b8a5d007e18e47ec88f180ca01cc00a8217007a)))) (q (q (ReplayFast.packedGroup 6 0x1e403e81c0a67f2e345d2879717454a960c48187076e4a9299ec07b038d4cee2bc85a0a67301dc2b8533782fe0e7a99ac30106714cce1d5818ea663059c0a6532f83e6198a968c3c92523093c1d0525784ae0eea8cec3010e51367e04c80e49b2f095c91a4d8d84c2360e131927a98d7024c8f44be383da0a3a243c7f303590a865f182a1090e365c63592d09af3192c247857920b6176c9894c6ba4ae36bc9678d790c5a18ac6c18d8d25be227445085570fea4aec94892c307fe4cbc6cf933105e247e43ba870f18d5347e3038181233931ae9678d790dae181c2c58b2d0e9e060433b919f0cb631ac3bb83c507e206ac18a8d1ea6634b3c6bc8b2d0c0e06048cf8c6b0eee0f141f7839f1ad54cbe346932d8eea1d3c2cb91bea65717d439453258d1a19c2938d271264a085a994c1d303e94c9e07d82c4a64b073c92d532388f219d2972c4570921121e97284868d2f1a5c3a784b5098619c2990c6750ce208f435753178af2167a06bc25f01ae0b12243c2a11b2e18c498b84870ce21a5c94853178c6a18c46cb931725214c7e11e8216a62f0a843b28d970c96176c3cf8daf0e9e1d4c3469317091a1704901931da59e11dc2d1816f2637045c1938138a62f0a842ed87530eca192c2bc93138e52172408e931287d30fa43b9531588d6218403151e1896a12dc3a7465f8d3a197a473c5df010201fc03d9314854347846cb82a125211f0e44f87c285434c5c6c18d970542020403f8be311ce18ac9618d8d07fe15d43cf8daf26324b3c6bc84c9071a4c6c93a8d6b030a1ddc1e283f12386093c635531ba61a10c26d3c09701b935f6261875291cf369c6c18d970542191c6be86310dd21e7c6d792f11af21514473887524a63d8c33b88b0a633178c3a953179b2e4a44150808100fe01ec4f185df262b1d3c8ff84bd0af2168c2e4811302994c4e0b4814ca5f3092435452f584921ab2975c24507194a26960889aa2af05bc09c4db184ba0eea669d2410bdd231620f884911310a861508be31b2e23148ab92910716347c3c9879f1b6236bc3158d8d25860ffc3bb83c50eea181496792891af2228459687f5257606048ce8c6b07de334c6b551578542231403b8d970ade35f40bb816f02d205cc6d392eb1b06125c23d915722a94bae2bc85a3247a1722669c2f5073d23166cb929125d6365c15092f50f3e36bc66992d11b06054c1508be30c5636343a782490d521ddc4628663071a13d41f68d6b031e070c0c2909b24c343542d590d899a7365c6c1879f1b5e054c96892cf1af2172c6cb8be30c56363496192df0c0e0ffc45088970fea1ffc8db88a70c86498466992751ad6061497c81baa4c30ffc3a68373053210c49868d1f1f9e0904122926118d60f64988c2cd08a14c361f68776a5d74c3497551578c82455a987c09701c94c366cb92911b2e0a843cf8daf0bb61d3c12486a90c921ddc98683c50ec635f45f184cd071a0fb419183f11ad61ca46358405030a093c2b991c2a61b363431492d0a613045c09c5241a4821dca150cd9705424a42980c7ad0fa50a8683d82a0a5fb34f43d752fb812e4a8a944d2890ee94b7e30384c911a10a866cb92d11b2e4b7c97a82a10c564a446c18d8d02a62f8c6cb92751ad64b0c0c283ff0f3e36bc3a985cb259e35e430384c911a2228444b87f50ffe229c0dd864325f303146c68d97259e35e43038be31ad606143ba8777165a070c0c78597078a06b42788966a5eb18b496852f388ea46fa978c6210ee94b7e6cb92df25d718c4972cd970f3e49146d752e18a8a239a96fc7a520b636b296dc0fb01c54b5e300889ca5a716ec2f352d18f2636c2967c6230ee94b362ba860d259313242f5529d847e07f294bc2470d510a866cb82a125231e946d642a1a0b60a82944c605248a188c5968d8d1af249ce0c0924f899217ba91cc6d50ee548be12883a4a413091c35651fb81f2038a27ac45709290a8694b91e1054236b43d28d9685431d4c3a886771b4e334c5f185cb1b061cf437586470eee1dd41e2860523f6466423d8d7d258618ac1ff8d971b1a188c3af8d79165a13240c085eb113a228444b92b70fea1ffc453866b035a06ec32184f5054222f28fdc5750c3e36328f0d1e11b6147c606292b4827f04f409f87ab0f5d47863c98d968eff1ccc3bf4e778eba39da8e7c60f239d474e3b392cc91cb102c47251c38ec24b4a8d9c04b23c1459e16c9166a13f192484f51998c8e493a855c4c923a53f6620b92c89f3b27249684f8b8072482232fc6490cbd3d8e39e929c91ff12ac91748f38ec246ca473c6e923312386282922491bf1d74855414982923f6246ec7671f1519563b2865491b71d9493948d98ed23d8a46bc7611f391f9602787e491a31d7c94848cf806a4b3a464c1692471231e25f9224918b09048f848ab812247b2441c0ff23f50e863b083a08cb3191432c412b806604aa334c6470cd107a601a81e883d700d40f541e7806a079a235c03708d502be01880ae816300c405840ab806202aa056c031015902ce01880b2828f01140a34145808a05120a1c045028504be019812e81a7010c06940d180860342104c0470411082e023820a840f011c1034131806604c2236c03708d90836023820c825b00cc096447f809211fa240c049090111f6024847c89070124241466b8c8e19aa40ac8e71029) (q (ReplayFast.packedGroup 6 0x11e43879399253d31469a586290c561e7c72e8e7518a21fec300861d24ea38f49ac8d0ea6d70c1c1b5534b86aa3a34988c79f1cf549ce3c987a51d953a3e73d87931d1d350e1e283ed07de350c64f837526211bb63768cc98e761df2628c6550542239493a8d0e91cf39444728d0290930c1c21583bc8e231f2c3ef46b585ea0f1c1cf435586aa4d2c302936b0c46314447393b924e617bc9ca87110e321ad4424937e98a30d549b5934b038617a40c78f310ec6181445087f50ffe4aec62886330c6a16a42bc8521272a4f0c6648435219e1ca41ac844b21994eb629d85c8a72b104c2028dfc99930f149b593c3037606e49ca8435086e06ac0d68341053204340ac80e9010e051c8de80d298a30d549d6934b06aa4dac2f4818f0386228495d8777078a225c45387ff0fea188c30281b9272a06b49e792d1254e0e7c9a8825105ea0a8446d8c5107e233229e7cde51b824f3c3168dcf27a2436432085ab21ae14d486a53d18c0a172c2cb864309e2434a9e7cde50ace371c86b53ad8816103c20282a111b633a29cac3c516824df41cf83f105ea2c6a9becb4125a22b929b1c07705d93bae2148e3f84ba0f0a27fc4c909fd34de9478d369af33bac2e9435583860d542f4863326961d8c3028d79060e1ddc1e283ed07de188c2bc87290c9e19240fd8f4526c61e4c71f927326f3225c3f753639a963a540f28ca49af30d549a587630c0a4d8c1e283ef0c4635e4939937903021e4c5c653798bde1e4c2648e2c9af322843fa82a1081617a431a86331c7e3aa46bc878d1d4938fe3c98ba71c7e347c65f53638eee4d2a9a4c78d0f263a92705c1410e824f2a1aac65506a934de44985d286ab4d2c1aa88e703022e340e182a108161d8c302862316aa4ee496f857316e618b45b285670a8a451c7b28729074e1dda473c6050c464d8a1aac8e703020a845c6889b258220dc44e92b7081634dc3168b730aea05043a085b30b5e11e42e585cd174649d43a9874f16020dcc33b83550fa207fc33a8b9c9a6f2e3444e860126962d9493a8b0126b2188c5aa48e791421ffc3fa82a108164d2c0dc814111ce18b45b986050c4638648cf8c9719170fbc3bb48e7a69617a431882a10c0a49d49ca88e70f4a4df2473c2a10c0a49d49ca81c308161d8c9a48a3116ca188c47385db0ace382c180919f1a6e322c1ed83ef22fd4d26150860524ea4e543b19349135a188c473856719ee151486b83b5228d4d860c093c0a69f06149a7487f90fe02ba9afc11b029d4d2e9af934b26bb4d84766534ba6be4d749bc86050bda4d2c9d6535fa6be4f363c39364a6bf4d74302879f171a06049af535da6c24d729e5c37505e60d4a9e3c40f049a4d6a9e1c5e903864dac0c790d0a707102c0c29382a77f0e0c9d753618f0e1e4c753535da7924d749df93c726c14e360a08352a6c3228495d8605271a0a8446d93c31bf6343c1289361254d4f0e45092bb27954e3695d87ff08164f0c17c9383074a39d435e814127194f0e20591b11b9d4efe45092bb0ffe18b49e393bf0542236c9e193cb8f3e379468183cd04a24a9a9a7c3cd080a4d3a6e3cdc70a8a37029dfc40b11424aec9df8dfb05f20e7c9b0c3cb17494d7644d92c1106e227495b93610caa0a849ae840b1d4e39d42ba81410e8216cc2d784790b96173476492751a1e1d4c3a783730cee0d543e881ff0cea3b029b0d36103022e9432a935ca6c349d4316865526c14f269b28ecca78f06149de8dfaa78b10c496153c39cba37ec8eb8d0ea783103c9a453bf881618149c193bd8f3e37929c1c3cd27054d8630282a126ba39749b08d0ea7770c1c39453b98bda17ac0c084c916a949ce71f9273174d4ede26186aea76b0794399865aa7671af41d253b187ae2e8a9d7c2ff06714eb630293630bde188c2668e5ca7570c2410c53a98836094447953a787061d4a9d2c2ff07060cda9d1c25305254e8612986caa73f06141d1539d83ca0c7a9cdc5930e514e369c685eea6bb4d749b2c79f1d5134c669885451a6d4d8e9b285ef0c5a4d8a9ccd2751a0607fc10286751d394e5e3cf8e64a72b39449b08d02a7270ebc394535d85421814205935d03024e463cf8b8ca6bb4d7c93a935ca6bf17b42f78575099a1e7c9af535d91421ffc3cf8d0326c206e4728814126b9239e2bc88e720b6176c39491f90e9e192497c538f89924ab29c6d34703714e2e93c86caa713033c26382ab270f1ed435f538587ae060c9a7538385f24d3a9c0d1a907814dc639886dd26e14dfe2f786bd09920e946e0537d9a1a396c5d1842103024d229bdc08f00590fa639883e8a6f306045d252418db649029bbc16502994dd618083c0a62707cc92d4d798bb61d3c33b8a6f11ce416c2bc8d791d3a4be43238e770c92171c98953738e7e08143e892b9a5720d429b8c3e70ee54dbe323873f25dd4db618083bca6d31e143cb8eca8f034da43cb87811d514dae0c2818116814da676587851d494d9e03a88e6a6cb17bc2f684c90aea38629b1c4cd0992382a9b0c42126914d7e728935d8c5a3992959c24f07aa4aca9adc0cf0de20a9a9acc0cf0de242129abd2c70bdd4d563648292a6a705043a0928a8a53133406786f10a514d4617c839ea69f47641cf534d82d6054a9a5c5750c5a39d29a4c4cd019e17bc0dd93478ffe22829a2c4d30c614d0e11d821ca683) (ReplayFast.packedGroup 6 0x1743e688050f92506c05547cd80f21f9c8a184a5228e03ec82c87cd001612748a2826d028a4524030849b03d2194423494250cca19bca10910aa84b01e435486ab0ac2176c24b47cd810e12748a2826d028a452402e80610936506c05587c90f9a1f14402882b248e50940f481cb039a442c33782190532502416a85210de6125c2ed86aca84b12748a2805d00ae0154030849b0ca211943d581cb039a442c33782190d520a6437982d4a83705148a4848b1eb23d6c2cc858f229606a40cf913521a24844a0cc32b0e511f9e13687e7000a021c82c80fb228e500605181452292017c02e859b0b2e420c513914b025a13cc3ef87cb01651f9e03c826d014605148a4848b00be01747ac8f5b0b3616342cb856b2106289c08680ab21521f243ee813106260c6c893874d07260d6e1ad87288b2b028c0a2914900ba01842cd85970ad6289c00580ab03d220243e6456b814605148a4805f00ba166c2cb9083144e140e05587110259051625584a1228e4514a0080fb20b2051429a856a828b12ac8a394010202406407d9059010e041c88b80790b2a42a42539143007e12848a2845700a212bc8a6805f00ba126c7ac8f5b09ce140c2ae8491092616a4332866f0d96442ca0c9421015e072c00581cd0f9243ec3f3865d03ee051412c81b10af200b4394812121a15066133826d21f619740e881f6a803165485484a7228612848a280510956451c257914d0916126c7ac8f5b252608f41218249048e442c87d9127222e07341a5940109ce1444281901904da506482c8537282b5054365541980ba018414e80872836081aa00c457283211da2b5c4af229a129c8a184a1228a115c24d84770cba43ec32884ab228e0184249856b0cca19bc08081072216406488b81cd053a5002a11c10f032e04b22cac49b0956451c2509145094e450c22b8594a80309b4104940103d1508602e8061053a021c104941b815e17163e3880c8b2b14d42e384908917126c2459149094e450c250914508ae12ac8a38077095e45342e294210a1e1654034807d0a6a15bc37f9403245a16822e2c48b2292129c8a184a1228a12ac8a3849b0a6a48f22cac48b2292129c8a184a1228a115c2559147095e453403b849b0b2a50842bc84f48b2b122c8a484a7228616542459149094e450c25591470a1e171485484a1228a12bc8a680770936420c086940d20b214dca0d45c58e4e122c8a484a7228612848a284af229a05a42e2811f09ea19bc1b48154a84315c43458476a83f289c288941d812202f2a0dc457092215e42d0850f0ad611daa0cc5350ad5505e04e818c8ad7124c345856aa82b026406f41eb80be01840f587e10261502e105940190162002245c48b0bba502c8a384a52286127c8a284f5095a4534337910b02d642a40b89083021a05dc893807d00be018424d85e50d5e194432e90fb0636073409781eb0fc320243f0448b82ee449c0b590a90bba502c8a384a52286127c8a284f5095a4534337910b06965004332849b091605c4841810d00d201c403e805f00c23d647ad868b08ee16342cb84d30e52452c28d86cb03b2024c0168121060a43440fc819b21f604b40e687d91016082aa09c34b039a082aa05d401281614d4910540f8d960a0c92d540da106017c02e84e70a2240645138087025a1c44056540b8bca50040bb807700fa126ca0585710d5e11d48a1849d0a6a4512a00c5dd02ee449c03b849b281e451ca009143095250348a6540189361774a07914728221774a07914709364b949108177224e01f423a85e528021abaa08c0770ad1503e24d849f094a45149729142a81b50042b7540ba24e500637f9400a813021c06954078bce1d342279126a80b12948a384a7229212748a285bb0a6a50142b3861d258618baa02c49d228a126c25291470a6a129c8a485bb280a01dc96185690c3a18baa02c49b0952129c24e914d229245142dd84970d22179aa01d1272803113c88b53ff8b7612429fec08f01ea037a9fdc72506d94fe6049810101794fde11f81f8a7eb18343088b4ea7e7040c8f353f18faa1f9c0a25293807e4a4a006d28f00c61fa44368147001a11f29f7cc7507c237a29f6c7350b9a16b29f5d27b0b453bde77b8658a7d303ac88e53e782de0cc41cb53e5811603429f1c0ed20a542460198037006a42429f0c16f06794f7e311851a9e4f03e415b8f2723654f761af8152a7b73ab433d8e9aa7b30d7c0b48394854f094415344f5896213d29ebc1cd03cd4f5614481f6a7a73c4c18e8f82a7a30f1c1ec83db15ad4f3e15b80f905c94f0e1f083cd07ba315a9ddc03f007214629dcc41b04a2475c8ee83a08ff31da418083c10d861ca21aac3550c3e1fe29ccc76927754e5612b83bea6ff033c7fb47f98ff24dfc3c3935c9dd70c1c775537f8ff24f229b7c0fd01854d2e0b38152a53f02440c64e8f812e06321aac3550ff23a3a427c6ef0ef91fe63fc861f109d350e0d89058909f0d543fc865503860a842058b810c46388c7058c8b193e1b7c0549275193e33fc17382cd049a445413b8d43102a213a705c3c50eed31462058e0a91cf0bcc9b747f983864d2c314862b0c0a1954150840b18a23a9c7288e650282187471686db098e1fe47ac90a902aa0c3c46e47f9971a0f8c728840b085a340c47380cf0de21fec3fc87f70c0220dc3d8852d0ee6))) (q (ReplayFast.packedGroup 6 0x506e35182a90105506608281c883cf0c6c0f3540f82a2503608f811d0e51501e04780f523d202f49fe80dd280b134c9d0540182ca05349198728a6c7043409752218cea1aa28a6c50d0d95451618682610781127e24e8455025a127c23548099012217a415c80b040e0a6406e47ed90da1fb216ac7bb10560b528a1c07d0bcd39c626084bf010201fc467c74f072921860838570900b01dc2f347e78a2615c23f1c1010add1f3607085708ca301f49b145c5848a0bb22cac4b7092d141e3e380b0893f21843f1448b8cf239c2232c08100f215ba190c08b0641083e07e903483d70bfc1b441cb842a19ca0a2c6c9051d038628386ca81af013c0b281130106083c0a64061845a00d4022815b251d017e2c68728800b017402f848b028a4524002911700c2041c07c80ff228e416480c849f094a021c8a291430b36165c8418a272296119427980ad0f921f74096810b021a053c8544061800a445c030914309521274252914d228a451c37f920080c3001488b848b007e01848a3849f095a45148a6824723fd018601f8005222e05148a4848b0936072c03082470dfe020c026804b215241642cd9083021a50342b84061a44217142738005222e126c01f848b00a2020c11f90fb0472442c0e68245224e035c80c914d039605148a4805f00ba01842cd90830b2a0c6c0f581310cfa1f643ef880b0f9608240568299010a021c82c853701c117160029117093600fc2458051010608fc87d823922160734122912708ae072c0a2914908ee166c32890830b2a17120e5c1450b2e4522002c1cb228a127c8a38005203212748a18511020205148a48f591eb6231c3658093017e0a1422691348b8b0c6c0f54595a106452ca0f819b21a1072e0a29149000a406406b848b093616eca0340d789363d647ad914d244212b4254914722860404288845708ee15a4297940f0185015e3ee87d4800b015c00290fb007a0b2c245849b01ae009c00d810b0396090c041859520b203ec8a384a522861974a00826703ed165600d849b007a122c1218083021600a40518145229203140848595228a12748a185970cba503423b45958afe05148a4848b09363d647ad84650b2916de09087288b2b090c0138029092a179c3468729060a07e20e5c49b229a488425684a9228e450c232853525c9035e00290fb059605148a481cb229a12a48a1858d01ae08dc8a684a922864884232867309e9140e086812c81af48848a684a92286115c256914700a200f4245849b1eb23d6c041846509ea4b9429786cb03a200b4394867301ae096410b82ff03e911960a285bb2291072e00290fb048605148a48f591eb6072c8a2849d2286163432e872903a617140fc41cb800a43ec2458057028a452424d8f591eb6119418985952286072c28187cd0e51140e02887270b6e471c34685e68397001487d8243091600f48ff84a5228e03ec82c81cb00ae420c05181452292126c7ac8f5b284a07dc332866f04ce442c3e687290b16452c51384f70a0650823e6c00521f617161948325226a1124893459580a2090c841803d014605148a4805f00ba3d647ad85970b1a197422b8a270e5204c40e987df03ee00b43e58267010a02aa232c00521f6090c0a291491eb23d6c23291430b1a1974394856b83a607e2232c00521f6090c245803d23fe015c84180a3094a451c07d9059039607d41339405010e05148a4848b00be017405587c90fba506a0e5c08700ae001487d80a3028a452402e806109363d647ad802b0396073c0e9910b0e520a742c585b72296289c24a84f70cca02b42e2820880af001487d81452292122c7ac8f5b00ab163c08b8729065a04e2002c14522923d647ad856b2106001402a85990b1e452c0d49419226901560a29149091648442cc90d1033e452a002c7e72286001413687cd0ad6420c2ca823d221607340a2914900ba01842cc914b09ee02cc3e487c5100a233c0f4831308ca122c02b80550272484408587ab011243423f3c56b210605142cd91488b2b00ec0a29149091647fc8a2849d0b36450a2b5c0a3028a4524093856b144e16542cb91428b2b15ac0518127280915ae00287cd04da122c2ca85030fce451424e91432526013402590a920b20434043856a8a07017c02e80070016140a3f3c7cd000a122c028826d0b2a4a4c8a1849b0106004c0a2914900be1f9c3ef941b825a043485485bf029d1f9e02e80610f96201c059846903d1165602f8061047a09248859127039a0c6c09887e103cd00163e6826d014605148a4805f00ba018424d914d244212a48a184570b36165c8418a270b2a1f2405580b3000a001c273812d08ee1f7c328880703d116560518145229212a48a185970b36289c841803f0916017c030849b0fba203c096813102160014005810d0636165485491270cfa16fc909815122160d0410547cd84da1f348a69221095a12a48a3914301f641640438457028a452424d859b0ad61654841810d0ca242a423b85bf0aba4b923e6c26d0fce450c252914701f641643e694272836450c2529147093a45140ee81452292018424d81e9039a442c33786632849509e3f39143094a451c07d9059093a451413681452292126c3288469284a1994337910b039a5082a0dc0870146017440287c901565016a028a268f9b1f9c8a184a5228e03ec82c808704da) (q (ReplayFast.packedGroup 6 0x3d4ca4540cd878a192c06686770d421a8c5318afd05960a2c17182db0dfe0d34274885116322c2457682f908021f4412888b523560e72428c34d12162424577948b08022142485c2f504a2100c1ce856d109a242c5ca8752921740d4428c4311eb113a6327864b0432242c48684e9126224cc49c8850921b243448789390cf9242e484890b06f624e67798fdb290a1d4a274c2f50cee094420186eb073a13a42b6884d12724fec5cac37308a124e6360804d1fb64a4c041851912310d36327864b0432245c5788b0b167e24540418fdb069a24e4591434d8e7e10243e8820506992bf6324864f0d4607e435087230d861934383829100722bf2531c6a30d4219dc39186490c9a24ac59e8b1705ea298c383909f15fb144c08080bd08ee522c010947b22ae22da531c649125e192c5ca892b0c9e0b8c16d808304322bf47ed825108060e7442292b70fa22cac49cc38727f503361e286c30ea21d3c380870306e652640bb84bf05960a2c17182db06f619f40668938927b1f1c0554939922e2454a4640cd88060332428c9311266020a33ec90d121e020a1bdc9091216020a066c85111ad031e46483ef07e20f14324864b04ce520c49c8b1d16862e6449e8b9f29361e4c5d592c307fe527c38182cb05160b6c58182510dd6235c422856d104a213415282a704022b2c0e180c7019a3dc476b8451015619f41bd8a62a93f192c5cf864917320f143608677293e1aac26084bd0e0e0a2c16d851916062d5c37584e8a93f01e403e82e104920724a3d549d8a1e12e423b549b8f4e2e8a939c7a724e5520e3ba83ef29055266170949784921c0aa41d1cb2906070c5fc8f310302187c6ed548383863cc40bf81830c3e307aa3fc34b1e2951be01d946ea8f319243258b99174619e45cf54778c92192c58d8b190cf22c5aa33c4b9020214442b8545f8c92192c036806b0d512326a2f88c928cd51ce7b68ed7033e0694798944f1e113d3ea3b81731e9d23261f894731192520ca3f828b080e3ea422794791f7d525608087e6a91f3fc437d8fb8a8ff51cc46483f128fe523c98c547f919251cc1f8947f290619243258079213e0b8c94b8751291f520ca4754938f222e32a3fd4731192520c1f8948b28fd52360bb8083048a5232a48c2051f21523e2039478a91751dca44d0350ea5520e0378071039251fe2038f5891930fc436186490c96193c4649483291251fc0fc829105b64a5ca4554838ef60fbc21b828b0d8643cc464877b07de0fc40e18435290651eaa3fc6c328fe0b5ca46c2410521522e3a88fcf29061e4453854898ef60fbc21b5487820215a2a42c7250c96193c03e817704320db2464c7750ef60fbc1f8806d00ea020498c91e125ee2324a42874f0bbe166431b86c10e461c942a091cb086e049406d925ca90b0fc404093191192192432781f925ee478403d87750ef60fbc36087230d861d342e494850a8210dc31982b701b6188405e8290a90b1dec31b52f789824bdaa41c6490c9e0d741c281f929060b6c16c8ef30f2229baa41c6c305220b0c01c80f51de5520612081f8a8ff1d4c3a88079048e40d4a3d547d9ea23d1418d8f08a8f73d442278f4ca8f351dc7ac547387de0fc4a398bf0a8ef51a48f3547585b61c0aa39c9ff13fa1dec20981c31eb21e4421b84351bca0b6c77787070e061a847a6909f02023bcc2278f50a8cf0fbca338b3b0eea2fc40e191cb1e62060430f8dd2a8cf0fc4a338b1517264b0c3ba83ff0c0a187c5bd94730d6a211c44f85ef09924b3c5a75473830a2b0aa33d467030605fc3ba861f183151c6124838ca8df0454a36c09124b951ae324864b00fe01f4354546980f2040c07e909ea8cf070c1f794630ee9519645092bb073d517e1f78b8f1bce1dd4a2f81c328c7472c7985461899a17baa2fc17f1855517626086ff28b7041c2b74d79871a0e5c1a087431af2051a2e8c7bf0ba151668df923aa8af08ec10d5455839e07d2a29c0ff23d14fb62ba93eca63f19d498f8670a8a3198c12191be99e315442a58cf0a89f05c4908544d81fe041c28c544b81fa146aa22c0f71b4d07f612081fc8e171c2c995d32b160d510627588c3160208e4a204b018d221c0257fc64b285d2bde2d185150b411c2e57f8af715f65114580865515de1c2c3cf8b0519161ddc56883ed15da176c860874f15fa19dc457470b8e162beaa17c5790e512bfe57f8ab2a4834b343069240a6571e4c57d4f638c8e3d8a57fc5a915f62bfc57c86330aea1954577874102821e7c2058b050eea1ddc1f68aed06ea0bcc1a9883524d650ba57fcafb15fe1e4c5834aff8c562bd42d487690caa4cac0aa81530052009c2c4830f00fe01f40b38491042e19d457f847b1ec21ca2995c65515de050432a8aef15f61da420581c31e2a42a43cf8b050eee1dd41d3932aa8931c9c2fa85fd23360f0aa23c16902a551163d38afaa88717f48d05441820e0b92420c37d108150fe18383baa87b1a2c380543b917e204aa1cc24303f950de8ab87528e1f12f423b470d8f3e2c12385c7a5160516be387870b0e1a20dc96083530b5e50d61b985cb0ea5466623d9198a8671d94a18c2ff0e5150be30285eb0c461324579542d839e085a6c1c727228a360c1e0542b89ae138423b54298af2179aa13c1752831509614b829303da0964016542188ea1692a0fc3650e51) (ReplayFast.packedGroup 6 0x54d60808513283954ce99086a4aa630af4365552f820e0bbaa96c03f02021444041801f08ed473612391ccaa57027c04e86caa4131bfc90454d582025352a94c3030059549e29c80fb0ad1549626986caaa47061c016519d8ed24672a90c303060a49e2a8fc2b12a3b03e48d9551b898e13eaa5bc4b30925050ea5b81110285201603d88048f131e2475355198ece024495094b8aa2f0c1c6d8551583761ff447d5513879e0e7aa88c09123d1543e12386ff2526145aa86c0b72a170964050450382b2140aa84c5c7029d541e0b4835f0299541633984948b6f048c2db5501810e5402a81c74b0ba50836151820caa0303a405654ff85061b2aa7ec079037d53ee07080bca9f3006c0098171097e020aa7bc4b50105034604580d09aaf04b46ab85d2a9eb070c88a54838202520a106c66704194fae0bb94cca37b008400d8013004e4faa3f6c1470fda12020a1d1bd028553ce0ba885aa9e3009c10b830b0e51197632e86aaa9df05dc1ca54ed8986179aa75d1bf03f153a607e91e8a9cf14442b454e58492020aa71c57b0c0553869618632a9bf08ec1c654dd8d361c0aa6dd40d029d53660bb9212a9af023c07a80bca9ab144405e54d386b21ca2a68c24323fd533e4ba8973010553361248396a997004c00d8082a993074c18854c7802200640414325864a1ca2a62c07700f20d64191838ca9875034a5853ff897e14d49ff54c18092115498a54bf84921aaaa5ec33122ad52ee198920aa973024c04a86ca90ff16f443f461b8ee2186aa2ac23728a9034629180d0a96f06c49f254a1806652821e8cb3d07a22c5aa5ac4550cce11fa43fc16b26bd219607a91e890b700e407e80828aab129407684f1010e21fc2aa447d893a115423e846b10b62192a59c3c70806235a158c2b10d9509ee087831b025502be13680ae84e709cc359827aa2cb12dc3379164a96305ac2de814e84172044105411f8b86047c0a754af8a7a4432a56c53f0921219e2bc85db0b45000e433928f000611f28e6c1072399031e0638776a9570a3c14a80ff017952a62d58f2ca94f025c92e546da8d251b2a40c6c3290152961c191e09f77013402793fa9e1f36742008dea9e173c2c7bb8fbb063a3c3aa40c295290a0a4a7f3c4630b453f967f28fe7094a3fc27b3d4811ece3e0aa51c31d27ad528694787df0259527e07a808f01b9526e01e80390529522e04480aaa90b192432793f69cdb188c23b448b8c92192c739848b1cd93c460b681c89e17521478883171e15521618c831b1ef1520e28980bca7c30e3c9f08394a90308bc1148f729fcb12b42548fe49007073440154798f721f6c0984b5396a619ec5a854698032019c05e4fc586664782536ca6d0f79243625a890c991b1bfc97c47bf894e1efc6464f5380f201dc1cb4f4f80fe02041cb4e9d82ce06fa749c39f03561fcc4234a63a8f21e8c5314d49a42201a4a374a8b82ca044c09c40c78c92192c06387431d262a2c0e18f511ee2352435584c30e923da26a4ce931516070c7b8824728f5351e1bc8d1a95173a4c54580c707e219dc6a38f511ea651a481a8aee9a8f19243258d490cf60df46a34d4986fa3522749ca8b018e1d0c1f886490c963d3c8f08f4524863dc47e28e930d0a194c74e8f5d0e02518e25c80cc9f8b0fc47a780c70e86490c7b88a8b1f89490e324864b04921aac03f83969f8b1d0c3248fc50e8a52649218f68a3c3192432794809f933f1474986851d393f1633d86811d2920b62b6882c9f833f147e084f11dc13ac601080bc9caf194c7ae4d55809201147924b95804204e257ec7230c9619342e4853509252bbe57787450e8e3f22577cfcb0e923fca545c7a5018d298e324864b173a19ec5cb49398d7a17c2464c6490c9e090c0fc44e984860a421a6c5750bd904a61718706819b4b3c91140c7818e1dd446483ef07e2192432780cd025201ec03c806f28d224240fc874f069a165c3248f711e8a3d743d38653172d0d36274806f28d201ec4848f710f4e0d32274c06f00f20404083909e869b166403794691e121924327807903f23d1403d890d09d23d847b2807b0d82192432680f501723bb42a084770a463d743298e5682530fc41f788c90eea031c066834d0252242497b84c312173d943208f689213192432592f9252e51ea3f3c72305ab130c25e85a282530d343a7859902520b52344c7a715910b563a787510c963dc43d38793173a2e9c16a92c31212020411d890d12163d22094c74f0ea21b0c3258f711e121e9c3c9803305aa3d3422382331eb22424040806b00e608eca468f490fce011c7b284ad01e624347b086671aaa1a2409488a50f752436325864d0b761252484cf710ea21d3c0bb86c30c92192c32781f91f9e3d14148835d00723d24484808300a22a2c485c6671ec12426324864b23c212ec7b08f5d0cce194c75842d59ee21d443a781770c920a1c1228f4505da3f3c46d8a9d1d722a7c329808309763d72066c0cd05aa1d443a787031e9e16641458f0909d313a476b42d58d460b5403782e3213e2146080870685ab192432786a303f21a8437986c30c961934133834d1e8a00d4428947b0e0e0a447a6874d0072144c05e822b1ed211dc00c808f1eba3bcc0418eed094e086c0ab804301d63d2414e82d490a30a2c37f8ed71eca19047b485991e1213a60cb9462869b))))) (q (q (q (ReplayFast.packedGroup 6 0x574e18495d29e1f101c7875639ac72595459d557184a655c2b2cc3f10eed595e0bf95dcacab0f345c856539a96151c69a56518f462e32b27c0c12aee0254301564d90125634383564b86521ca2b24c03d00760cf2abac1652ae9591eb2383e107be2e429e3c2cd278d49b632386eb040a49b2b23cca907c62b7ab22d2c70bd9590eb0e8ca5059a340ab1ed63d1a460f746f4563987c60f2c6f453efac724fba9edd3db1d4559061838429250a272492e563f87c62cea903c767240d58f61e683c71a9d58ee3c687991d5d58e61e683c9195158de3b29284ac6b06240c3925cac671e6475356318eca481ab17c7a3185158ae1e3962aac5b091c380562b87962c529dcc17f277158a61f183dd162957eeafd83c2ac4f0ec43655625860e10ac4e49448ac4710141d055bb8ab656eab10cc0f0c5a3052b0fc55b09a61462b0ec2d305a23132b0dc17f219d56dea9595b6ac33068c804483390662132b0bd585263d5856183842b07de495a40ec81d1141584e2168db0ac23031c9d0560f807e00f43314d4786fa351ab06c4e3018144de80b913b09e244dab05c403179958260e78290ac0f135c28d5605819e415ab01c6470dd2133445e5601849a0b34ad855ffa9720302afec17f035957ee12b83fcabf354a439446bb8d761c5c1ce55f7830a05fc5c355f587860efc18083fcabe7065c81155f1875644fa9c6c741271957be02780510ce957b63648290abd7094c2184bc797720b345e355e9830206aaaf3c1cf043157962158d968a0300dc0188500a4ab191c92a4c4382fe310a758c0771d61578e96386b4902f00a40158816abc31d8417c8f5f0e823f0aaefc1832bbb100c12883a0abb74adc7b155d988024d42aebc6470dd222f2aeac5810e51574e185802c8be349ac8d585f12ba31af41d04841878e2102ae7c86505860d7416255cd908617c4ae5c6b925dd5726353958aab8f060c61152558e7a4bba335c2a524aa19aaab4c3032ad157163b0889b11424bbc95d86bb0749570e0c291c2aad30954ab4421184b608440ed55c182fe06145c255bf87960f2457455bd804a00a40c54e358da21b3471a55bb89a6146aadad5b517f6100c5e555b980520652adbc5b7032956d6202840f19d956ce1088672ab6302a436f8276ab5f01f403b82e4ab5b03fc05f55ab881e56a68689083032e4062ad3c24505c956960d181a5227d568e22c84e4ab430d2c882559f87b62f62acec1992199566e12b830107d60f026cbc3eb1b2d566603c80770729565e216825d077d565628586ca9c7f10b471f5593899217c2ac8d4b90179563ea5580910529563607f80c2ab1709141ca558987be0f6c6305579aaf24482ac3c68d0ce5545e2149516a4c700949315579a0fa066c8654d119a2255e465f557baaf6357c1ba8db2ab0b0144246802cab070404a885581848e0bba688c2d3059a3442340c6811d6955fe04f80910a3555f62db818ca55301ec954557b86fa0de4690557985a23152951c2c125460b22a28c395067507d6331945103e91afe26486bf117a4aec44e90aa890f121c42355778122030241cc351054a209441c4be384aa2f8aabac113029d4e1e37882cd049a4e1aab8c2db0e060a3c33b81dd2ae155ce26b92a4aae31b54397865aaadf084c0ed556d89ae4852ab5c02b08ba4c7aab4c1ed03b54e1e266938726b5559e12b828eaacb55748a243e587b20b3412690b484f31b5c32281e5049a0f9445f881304f1263e4c784ea839707140e59563896e1242ab0c4dd2429545637780cf2a2a1df2aafc30707814fde14a93f70525557601180270319334e264860d19a555462649550859f0b3c126943b04ed556e40e88eea647180441286e5019e4d6c15586fb03fe4c8c295555985ea0f3c99b53898de24e2209fc045027d1f3608087cca8371a84a0d55538c964e2a000c04500014e063b49380a54b1da49524e778c8e39da362c6c52aa546be12391ae9aaf05846ab54c1893a53028d4c7692351471e02891c6aa8312bcaa041438362050a106c229041953c693794f0a803044ca0054438bea510a06bc03b01ad4e16308938480070574001553d895e54f2a9bc15f2a6d54b625c952c84f7057c13d55198a265462068c0ed01a102be07780aea96b12a4a5a54a38446528aa36c03928d9555e0b6941883cf08b40f353f58c124fd29e6c79d27994da63cd936891ff03cc47f554b81fe552a006c2430019555629c92daa4131304904550d89b254328dec13523794f5e11193d683d70e0c0f54f638dd23d8aa04c0e928114f5611f93d4a7d303b49f453e381e64f8a9eec16927b91f9611c87e4910709144414af18e162bc2432c08f10c950b611b942ca5cb12c4972523d896248f2914c03d2451554e2db809f032950fe215943eaa530c14a9448418e5a21029d1c2db274555460c185eeaa9f15d48e1554d913e17ba96ec24525b9552e11f828905dd55261ae81188f5f12ac07987ae9013040406141e98952194c05e91e909ce099c236880903d119762598535092d003625e865c800716ac08881468003003400180010fd2051aaa3c04502ba1ef2aa2d1bf03ed07a61148653039a07a2004c00901a5477e12f91deaa87499c31a5541846a54fe0b187bcaa7b058c3a585d6aa7703fca88553981f2369a8d3d1a70aa546be37f8861235e1abaa9bc31b0261) (q (ReplayFast.packedGroup 6 0x70c6828f552dbf0b3488a953b2a72405c82b80a9019e38bca928e52adbb5b2c9618eacadb715d430885ecadb30934166926cad972e3c3bd817b2d8a5b6426496caadb31decb6281f3194e467cb65d2cf1c5d498e9318ead082630aa8cfc60f0bde4de48cf55e587da5b12931d2631a0a236caf2466d8dd219b2af2cd99081630aa931c40f185517ce2b985f29077104caf28eac87d3186436d83e883e7498c1f78b8f03e620ec73e8c2b03860604b628d4d2bca19546cc838f06ea449c1d590cc9077498c1f781f3185635340e196c50c56394caf286550c5236641c78e6705e60dd48938741028210b41a98d05107623963fe88e4abcb103c20596caa4c7498cac7c7772d89498e12b943f1b3207cc6a6838f06ea2e3c1ed8dbf83864492673c1c3210107ce0f996591b7e3aaa63cc091005907ce180959b07d6365c1ff926314ea29cc6738e7d03e63ab4af28d992c2634146158e2f099205ec5c7860f0bde22843ff8c7903722bfe72981410c5a399a0f9c3010ed229d41f58a7324c6339c73e8e2f171e183cacd82572b1e07cc74b817b15fe13246cb83ff0bde227444f855711f61df43778d05261a55c4755526387d6365cacd876914ea29ccab98b8f2aca498c0e196d9018e3d541f18eaaadb329d4539952b0b6e00b2b6bc77b2da31dacb6256cf8c222e3a95fc3eb257d2bfe39c873b1d3e2bfc73356cd8c0a17bc26486231c5d57563b395d4ad97341446d8d98acab5a6c5a383e31c05514601e803b0675502e039803d007601c4a2852bf860259246734baf85a62eba952d061036e42c2946c1cd28164f5a935c047100549a62ba81850be5475620d8df69d4b191436b928d210937de0c284cd23ae1fdc93591ab0be61c649174ce799ce566a6fac7612ca937ce13f945299cf339c6cb4df18e021c0c08385689bdb03fc1754de39cfa18ac7294dd78c220f5c8ed4dbf8f3a3a92692c62b1cf9339e1db92a52b1e07b49344c79881e47525fad4530e0d2cfe25a8494940b2814b688df4940f025c0c54a05940a49146eb4a05940a5b2c6fb4a059bc637cc50296cf1be128166f196cd1b7e281c502879f1bea13243038bf50bd21ddc59f83c5030217bc67393191142416c3a8907b0fea18c435180831a3e41d463c4ce79bc6281c502879f1bea1ddc3ba92c3257e1d3c35186a119ce3bcc041843107160fccb0882db11c21c1a673c5e92586281c502865f1bda4afc3a7867719ce21dc31885790e0e04143b28de317ea1e7c6fa87750eee472c59f94c503023cc43944ce785c60b7c63c8ce7086222e41c18d24a57f178c3a68703257e1c0232fc69b29ba430432f8701257e1d42b66cde3259e5b32b6ac5db0c615b4e04b8194a9cb1304a724df38f4a37cab68c79f1bc55b3e3d38de2ad9b1e7c6fa56cb8f26378a156c23903aa0ab410b56c988262d1a401c22310055b1ea06814cad8b58ec75587871d595b0e25d803f009603e496e56c1851654eab5fc7a51aa15af607f82eead77134c2ad8516ace70304abb826307814dc601088e980ee04e23e1c75f25be15d43e143e7a6e20f9c0f2967311d15ae626481830c2a17bc45087f503595ade0c190e98c16518227fc60f09fd0d46b1d835121d21e34b5a87a5259e49146558e331d023d7c0c196b6a1d31e3439bc7a517250d463c683510e5a1e94b2c8d5086a3031c3b1837908021e3417c83990e6e1d0c1a087a50f464b3cb2c9245172658ac754838f1aa23a04a898183108620bc41b831f06a207740ff87af086656dc87447af84a60b6c3d756b78152183c243524f8c1e493ab5ac3cb07922baa3d7c7af05855ace08694a0917b132445e563b8f4a58ea942c76925095ac63b19430ad5f0f7cb0055bf879a56fab56c767250d48163b39204a7bf1b049ef4e358c924672367c6cf1c6955be184956ea76b1b649da4d7982ba35e2979c68b25e55aae33d8eb8ad530f3c1e98c60acd30be4b348fa6ad4f12fc2b456a58f463b32b3bc6dd2ced5a8e039803d007601c41ca833ead430be420b9336a51b131c946569f8ce619c40ff8479055614ac43c88269273105c49c569d84a20e72b4dc3cb079a2eb2b4cc3c7063d5a0e1e59682ad2f095410b569587960f1c58f569388ae11da9d9d1ab24d64ecab48c7dd0a055a262cf85a108e65a22a89c1832a254ece9d985f2ad1f05fc60e568da29606a480c4e098a9615447044d2b8aa234aab45c61f0ef158463b19610ad1304dc0415687a47a1722b42c6c905855a0e0c19350ab27183cac95681a9723e2ab3fc253058559f695b87d082a305940a8567b84ae0b92b3cc5ff254957360c18c18874b0be41d2493985f21d7c0c295c52b9a24e2958d2b1073959de1ea92b325634ac43b9567580464c7ab39c82f063d5616ac28674a497191c375924aace31b0c3b485b7282d59be24484608f131e043c48eaeacdb08144d3566b830617b2b34c205108620dc1a856678ab61c02b32d40d02a91ebea6b82908f571eac3d74795898215a23c0c7430f2a1e02b2ac2512ca93f0e26e93a0927324e41d246bd847a087235cc6bd0d723f0c47955c5882e0be40c295c4acc754ac0c956618c0a1dd2b2fd22906d959761f98776acb754ac0c548ad8ada22b2ae5c1850ec24ea4ae288432b9617cab2ac6f1098e22fa366c6cd1179594e7188e550a8e3a9a697d6531a5d) (ReplayFast.packedGroup 6 0x30ac7654201971e49cc09fcc3d1a0a30f46928e8b027e34343148e7311b636b40a0841703721fdc8d5935107962e8a09fc13f108e1ff461e8d251d1618ac72d8d0523ad04fe61e841b04a20a643b08d251d161d9c5c7813f1d7e192c31586291cb61bc406785b11c76159c26385451d4a4214b4f8eb710e621ec34787b5055607fc33a8dbf25ca124401280e51e0241b41c884f90db61b7c7ff86cb1d9232ec1428776827f30f420d82511a4a3a2c5c78a950dd618ac72d80cf104608041018e671ce615dc39e847b11121804295852d0a92153426784cb027e4b122bbcc3d1a4a3a2c3158e5b04a2106c4118201040621e4413935b019e2e3c37586470ec22a5c54a8e730e7a11ec2bb88730b6238ec26383910db6491476445b1987a106c1288d251d16499c967817b1d924ec41d045778a5614b42a4854d099e132c09f85b30b6215dc2e787aa90f330f46928e8b0c56396c0678b8f0dd62a543fe88791cce39cc23d852b0a5a15242a684cf099604fc0de4e679a4a18a47454823987a3494745862b1cb6033c37582ab1046494c33686291ce5394e17a95129b330f4c9484d25971e49cc5d18e531a4a343446d8dad1b3237e40c182f92d064e144238ec9113e399a6cccd2524ea3432692cb8f1b3239f46fc8c8b197634945d184c9233e060461e4e67971e2e8c3058e669cfb2e3c5d1860b03060f2caee884723b2227c7648e678bde13246924e539cce394c6864e6791b636b42058c3c9ca7103c61e4a2b899a2344515866c8f6f52cc3db83e49bcf2e3c6ccc79f1d9111feae891da8013018c3de886d0faa002423f4d25a59e38ea682c17f174530ae3c38ec88efb428c22790a4882b1bac12884148d6f1adc3be4b8f9e5e39f40f992451d5520ee2598494882b0a94227966883e720ec6cc81f31a0a236cb6841f3985607cc6f38b8f02fe3cbc20a87fd2da234948eb8e52907730ac5c781f31bce20ec0bf8f2f1cfa10543fe96d71d5a18a48d88e668cdb1cf433651b98ece1b0427195f8a0b31cfcb3446cd8c8a1b327c7c25126b63ef48d24f2f9e5e3aac20a889f03e6379c61581852d9a1dd2797cc2b03e6379c20a889f2d9e3a7e0c283cd23b24742717c64b0c921aaa6a6c7672d01329e2ba95ca90371014aac441583e6379c5c78ca71d56206c42396591a9a0bd49228e7d082a544a653cb8f03e6379c42383cd194e3414b2b8c2a994f07cc6f383cd0ed65b1446d8d992d4230aa40dc847194e07cc6f38f5f1b32206c68288db1d5a2e3c8dc8c2a9bc704148f3481b908e07cc6f383c9104e206c1278403059a57746f196c5171e060cb578e7d25e238ba6f1c1f31bce30ac0c2935b1bc536fe33a867308b6558a20ac40518550a9620a8fa7040a3ef41524a75848607da472c30d04c20f0a46fd4b9017507ce46f8d991b7e0dd46a6905911be2bfc53a88e52b2e3a7c6df83731b320dd46a6833703ba0f0436486c303e6329c68282cd049a451461592630ed253d4173951d047e0b940fb807b020e1ddc75586dd04ea204c7c7935b1ca61504316943d238d36fe4728aff03e6329c53a95971a0a0b340e188df1e5e35346df95992b4e445482cc1f320b2329a6dfc1f3194e237c0e188e51e5e35346df905987c24c347554dbf91ca36fa797c31307b20e3c8924e9f83e6329c47281c311be36641808d4d071e0f641ba912491cb237c6cc88e51a9a0dd41c78a75038630ac57f926303e6329c3b48b8f1ea2449c866842d075206046828e7d059a444ca8e905891cb29d40e188df1b3230ac57f926303e6329c3b4830107da38fc5c78eab1a0a1d6c36e82cd11ca434479790cb1e620ea474f9525240a394c9c38e7c9d3f2e3c57f81f3194e38bcac680a9201123960f98ca7059a093493181811cfa18ac729935b0c52209c4728e6694eb563c53a95e51a9929d60f98ca711be3664189838f06ea563c0e18c2b15fe498c5c790cd224e3d440c08439075239f4942920509c638bc06080a92029237eb658c2b171e070c57f926303e6329c3b488df1cfa06048688f31075210ac31a95251c5e23e6264919e91bf2e3c0f98ca703862bfc7758d0524c629d432592a11eb23a7c2158ead11be23e440c96c52d5e5b7253ad6cb18562e3c0f98ca707be070c57f8eeb1a0a0b34126830724c629d41e1842b1d5a1bbc9028e2f2b62204c7c791f120b348145c781f30ed21b2cb0681f3194e1da4365920509ba38bc72980a926fd29d66158b8f038607cc6538d05059a2bfc931876914ea29cc13183a92336445c86885f528a65474ad59059280206c4b7056cb98562e3c0f98ca707be070c57f8eeb1a0a0b34183876914ea29cc1e08f55219e4454131818128a6547473e84ed20ae339c0d894432802429a57fc1f3194e1da453a8a732d9639f40c48187185649745c796e5076e0eac0e183df15fe366421496df1a092bfeb658e7d2dca29cc53a8187031249741a08aff087217fc9424affad9639f45c781f3194e0f7c0e196e50756061c2168afeadcf050485356e5ad9639f45c78a7314ea061c0c4925d24c607cc65381c307be44d41d89205171e070c93181f3194e38bcabb80a920315b8e3f988ecadc3070c85456dd8c4238ba57fcca71a0a0b346cc8c2b222a56bca9c814d20ae429c0678afead975b2c75681f3194e1da45c783df2dba0edc1d5842d1856))) (q (ReplayFast.packedGroup 6 0x52941c18e73049232fc74d8d510f3a196c0638aff05de0b4c0f28f749b5b1a9c65f86490c9636b474d8ea30cf21e743d1865b171e031c1c194a515fe35440f28f829b5b1e9c65f46a78c92192c6d686a69cfb08f49374e738c92192c72dc07b00f21aa2353ccbf1cb61d443408e670d4e48dc7b846818c961a02733cfcb089e3ee2342c3f324223baa340c6810d0a19e476246818c92192c34049f18ea227c2340c6811d75396e3a880c713e232fa6f3c725056e0ad41b449f18f4e27c26dfcf551ea211247a64d7d8c92193c1438367847e07da162c367058932fe6df8cbf1aba35f46fe8383261a379a65fc3131b7e478465f80c7279132fe3248eb9197e07940e18f449bf3079465f4dbf8c92192c6fc8dad8d4a51ac6df87529afb35f46d68df98ea2282c7544dad8c92192ca358dad1b7f130c35494fd121136b66be864b0c921d4c3524d7d9afa192475c864b1d8637e46d68dbf1ab936b66fc8dad05960dcc6be86491d720c4c18f8cbf290203fc8f38f549bf336b416583731afa0e643248eb91bf20e0c6ae8e5b063f0bd4399824f03ca42d4418831e9c7712ec2d04df9848a192475c864b1d861a94100867b1bce031c17781031ee136b61cc86491d72192c7618dad1c761a94100867b1bf138ee6d6839907060fcc1cc8e3a9bf3192475c8df923c235747c181e51cb732fc71dc0c707ed37e67dc86c307060cbc7c18de7018e32fc688826d2b9e3ba26f3c2010f323b326d6cd7d0c923ae43258ec31b5a36fe1c182010cf61a947ee4d7d87920f346be4dad8c923ae436191e11aba0a3c1e38f6b197d35f665f80c71d9934963a984c3252d343608d94a69977192432586a5047a32ea682c4c30d5132ee6be86a8994b192432580790ac21aa224cc64b0c9a1484067847b09323bfa5b5c6c100fe157c0a784850a812c1e32586c10c922c1c5d586ab00f6130425b84c31b4e15045b58ca5019e2b3a652cef50e923c1261ed51707da2eb43cf8b9298571e345c74bc99416329257fc7a719552a5e3838a95898238ba507c61d24ce135c28b851d0aca5442505c7a50f4e0802501d1610c8245724f9c2df0e0527c64ca96a51d9d26563cc8b8e8f1f1e3c3c0c9950f025a924cac995171d1e3e4f88aff0f1e08024f8c78b0f1126569b48ece93235b143c9963b0f3e3b3a4c0c1032b4d234675c87a71d35196e75787a71d990ef6afd83bc8b9f1e4c4c1446993a61e4c4e24315950a1e4c53242f78af24e620f1c9271282182449141df954a1e6455540a7859a0b4c4d640a598c2029c4688677196a1b5c39981df19364b7c44e85570149077e63080a70d421a443ba877711a20f14575898107e50296052865a814f029c64d81af8bb61d3a053c8d1196a1ccc3af857525be227444d86011162139c4c980a719722c0427587510e9e37c42b094d8814f264c4cb925525c20bcc6478c6f0e021d442b08ef2814b234465a8c6103be078c399864515d61ddc1f983c50eea181c4ca89910cee1a443508cb91302326c96f873d113a228444b87c30aae1fd445382f7062a19640d7846908ce13c405280a70f5a190c2e787b89303181c26484e720b627c4a3889810fde2efc44b81810bdd27c62ed857902de05a443385c91cda122491e49818af24e649118bbf10ce049caf448d191a21e9c65f48d18eea18e443cc597218120f6198838c8caf574c39444ffa5c21d647b142738d421a8c041406593fe01943cf8a1280cb019450587a713fd01963ba82730a86181443c89f3174627c454b89ff009e006c00c8065003a01ac03685cb0c3e27ec32b8a9513ee176c27f46578c3e27ec43c89f3174627c40368a0f0bb61c0c41e875084e7181443c89f300a2012c2a0858b122e209c54b8a0310f227cc5d189f1009601442a084dd13f61b0426289ff00d2013c00d801900ca0074035806d04e6179c27fd5850d5509ce36b86450ec6013c27585db0e5228143bb870713ee0bc41e282cb0e7a23443e1889d0e6621c440c89bf2cb2260405484ff0cae09ca5d1c0510096134c94a4a97941e2a5c50586390b2e1dd254bca0f13fe172c3ba86050bb6187c31189f713f627c42a88a95952e4b7a507ca0f13fe21e44f9806900da179c316878b142d21e64ff88790f4a283a43cc87913fe2e8c34d8a94974721e44ff879f265a284a43cc8bb14261484036806710f24b3c2b44a97912e229c321487990f2284c45dc79f13fd21e64ff887911762a563d38a0a917757bc50287750e0219dc37485cb0bb6187c4fb89fb0aea466243cc9ff2bde1484035806d141e1aac96787a11be2282a41ec067107a05dc2e585e713fe1d3430392df112e229c43c86430aa21c0450548798b9627fc96f8897114e181c2a18642907b27dc4fa92dc904f14c438048238d2219c23d5c03d29a116c612692b48aef0c24394454d8f3e30fa2a4c799040114b615891b28a57109ca8a44f982b241ca267c11326ed132e02894f6890f1bc417c84010e82081433688b5117646ac3da883d1f4e49649284423890e10942118bc8890f33542138be48403080471d92cf1bcd080624384e7040237e46928e8b171e2e8c30a84cb26de219406080c309c601dc61e83552aee23c408f860289972e3c5d18487197602a430a82011bf230f40e183552045121e1008df91916379a101c3d30152121c6cc413f827e) (q (ReplayFast.packedGroup 6 0x1a9c3f3898708811f9e06487e7130f1d345b5480b9dd6569a3f3c7e70192092413786a70c92192c92186ab152a0fac03d95111dd6569c38347e78192092413786a70fce202c54a92d90e0d202e3f380c907060fda3f3c0c9049209bc01c83730d4e19242208383070e1a843f382cb01fe293c7798a8705b627544cb8a1718fe0c7a3f3c0c9294a09bc01c86a70d860a3c3838c7f02023e947798c3d059a43cc4dc444184921c94324864f24862a5419e93d50e0d09be064864b04de261c54983810fce0ccc220800d155911063278649019209bc4c38a9307021f9c0fb86a7065e4e8c4ed8fdd0882202a556c7230c92192c55686aa901710dc7f047e7819209bc4c38a930702276c36086490c961f9c40593e71c4e1aac54a84bd0a3239846618e031c860f24743cee31fa213c47eb4e618d82146463f8ee31fa23f5c27887991c8131fe1e683e118fd389e7748f831fba09c466183cd18fd202e3f3826f130e2a4c392833d04de0fe23f3c0c904de261c54983810d86192432582950662202c3f386aa96d71c8c2d1480b8d4e1b0c14882db04de261c54980c91d56099c18989db06823e0c7d08f6727ae0734400880b040e2dac1af8fe1081e100c5fe4b6b8e4a10dc1b84a938192276c36191e124863f541fa8b6b1d39261e13780c913b61a9c32494a5070a0e0c1c389871526099c1fa8e9d07c23f747bc86a115522a1c0f289d495271a9c064826f294a0e0c4c386c3187a0a4416d8a4f1cc22abc7134a4f81920e0c4ed86a70d821c8c325874d15521bfc026804b00a2275454989b9142e15042e494b31476293caed88449cc309bc06483830d8652943538987187a0a447ef8e2785523afa61ec0c90706276c353899707ea330c5548b6ba7863f724c3c6c3130e2dac14883f519864f0c38381051ea92dae08182e307ea330c9e18f54930f099c1fa8e9d07c23de4771826d1f4a040c7aa42d5910e264a137c0c90d4e1c9413784291dd6545c4e494bb130e479c06489db0d4e1c8c324864b1ee2092455482d50d552ab626185a295530e1ca0d498785be43f4429c0fb0e0d09be06489db0d4e1924325864f10a6099c137807b00f207dc4c394bf07060ff45548ed71eaa09c47a24aa993022a5e0828706930f3dc44c081050e0909be13395a704de0ff419791e712eb3b5c7a6826d1e8909be8f38ed71eaa09bc7a6485392ea0f14429497592ea03243618bad15d60a54a528799175525d606486c310a60f141f183db1986358414a829306664fcc78481a31dad214e0e180c913b61b0c324864f1ee23d54124885307d6490c4ba81f9052125d6064838713b63dc412486a70d820b8c37f82a904e647fc02589b90a8225d477680cf1475214e06483fd19860e0c3cc8cc081932a5c064947a81af08f410c40c9952e214c75b80c901ad0da67a28f51062e3d5206bc725066e2a2c7858b211ac20f8c7aa40c99d6e2a5c42986a70e4a03241458eab06d2035c1f583ab151651f44cd8b208fe3261c78445d1898638ba06bc6a70192214c75640c987f23adc54b88531f76276c353872501920ff419d80d707560da4134c23924dd035e0898f2b2b5e1b0c39283c301ae09a48bd93cf048e3dc2134c6c101fe5634a878f7081af55d4089859d01ae03fcac682e50a2658b206bcf2b22f647ec313961f0c49032677596c11d6e046c0bd86a71bce3d1c16f82dd078a2a5c4298fbb13b61c9432483fd28a20cec92e81272aea035c0c485a90bb2126c5b58e91187a09a475e8aa9155a31146618e611ee23d147a88eed1ed21bfc0f080c902c6242c2e842698e4619243f88269196a2efc65086d50e5e57a4b7187728fe3181430c86112d12389a134c6dd0c92192c7528eb51cb23a1c7a28ed70356133413495d70fe13a9636e872f0ee623b43f981aa9d3b19246618d611c060f247528f78952f2a5c75b816782ce48da583c07b00f238ba54bcfbb0d4e1c943838105152e3a741b64a978e061c1c26086490c962a5c11e81750ea61aaa54bc6490c961c1c38184c1020a08f4a0d86aa915b3e8c7bb826d1dc11966456865890a71a9c429948511921c0a429cf2f007a3eec4ed86a70e4a19243278f6b06722a5c75b823f02ca044c0fb8f0124ba0b6c171926f06d23b6421b93811e22025c5b588531ee23d541f18b0690a7345462288531cc12a5e79786a70e06090c54b4f6b8d4e19243278d7d1ed629d43814f6b9afa3cbc353870303e235f454b4f2f9e5e1a9c3a8803d1f76192432786a10d4629d4094870701063f6c75b4f2f8ea6509c35387510dfe51ea4edc67713b61d444c84f239eea194c7d54f058a2211da780c6490c9e00f411f92e303ed3b96325864d0b7e125276cceb70e4a52146be957506713b4e7b986531f293ab639282db05c20a2c9378ead06d13b3e33b87030d4d2a46548867b1549276e33b86a713b61c0a765ccc10cf632e2764c7231db1276e4c889db0d4e3f7c15486a70cee3afe38092f7020e3bca4edc6770d4e19243258ebd155e2aac763867b1d9e1c043818eef0ea24bdc08389da9d6f1c94325864f06d61f949fd4e579cae3d12756c6c305220b6c21b4eab8d860a4416d82e124dd3a9675e81e519853a2675186091d111eae12187ab1d17130c9104dad9fd23f8c2788ee4997f3b4c79484f11e451a9e65f87a70d4e192c3248dad0d4a) (ReplayFast.packedGroup 6 0x1fc04084bb119d285e50b8f60979b1a04324864b04025aac7614aad848a1b04391851b0b4203fc9164a878c921934a4e4a179e92199c7b846a7819226441c38a170e9d196e35380a50cb62a1c41ec16f1079196e32d80c915592dae325864f28ad2a1e3538bcd0cb6032405286490e021c0c7388245020e35f48f38b6b02ee395c5434aff9fc6194c7bf46a795fe05dc32d80c9014a193c32687010e061ddc7388245020e562ca6594c705521a9c0164bcd8192196c3808703020e479c7b84a178d4e285a57fc0c90cb61c0c12280a50e461d3c1ca816f0b45285e0648703014a1c04738810725ba0aa44c8465b8c92193c32d8241142e07da468c2452a5d196e32d8ea90c923ae45e680c914161d3c0bb92371301196e5e6824501921b04324864b0f3a1e9c468865b1d46031c3bb867905de2bfc441944d1dd22e4c0548e32979b285c0648bcd0c92310c75c81c31301310e3d382d319552f363248fb91e46234250bc0c7070d260672b8f708e6f11347a6468588720eea0b9ceb91bf23572064c0c90c9602943278249043619dc361864902e61a1453d8a7d1d36367439b885304e60e2c4648d51115e32ac16d82910586535c46093fc90a71b0c16f885305851cde3428e7304923aa439b8cab05de0b4c8f38f4c8e6f1a1406393cd1d5d1a160b980c90e9a192c052864f0492086c36186490d0a0b0416480f923ce242c2608c8c8d0b032434286a10e9a1cdc12486c30c960294327821b02e61bfc16180fb142e2bf44c04a1782d2532ca83498181921a1435082490d8605cc39b86ff21e6192c052864f04360b0c07d922d0e9a1c8c324864d0c6e156c23b85a28e6f1a14064874d12164fcc38346a79fbe2aba342c0c90e9a192c052864925f239cc73891e7121505ce39b864b014a193c124821b0d4e03243a6864b014a193c124821b0c9205cc1c68981130e1a144858f4909820a6c97c86ff1e99261e66c840b1799260612480a501921d340b9838d0e6e1a147ac41738e461924326807f02e605bc48585a10b46143c23b4737814a10e2353cea31a12367420494908d0b1924325868525f21a9c6f187068d4f192432592f901920e2c4c08103018e506c3cf8aae8d0b01ec8f34387a79a196a18fc2490c92192c97c88b30e0d0326325864904920294355807f0729029632786490192031c39b86a71dde07dc3ba86c10e4a029418f8fbb1d6e4c643a8875302d63b9406686ff070e09cca2680ff01f20b7c2a08685116f166419d46858d4e032498c80cd0ea63b943278649018e3bbc0fb864b0d0a3ad472c8e371b5a11ec82d8e6e8d0b1d4433b864b116e1a146ac8d331a7236b423d905b1a7d22de82d8c428d0b22e40f2844119f10e1e36087250c9200e4a288a851326274c9dd81e5088228a218fc0a50c9e192406480c70e6e1a9c77781f70d821c741c18387116e1a1438092f7020e2a1ca6394cb05ca48dc18f964113a607947a2431f870e1a9c064870125ee19247778107150e22dc1c1837305961ddc1e289871d7e285418f89d2930f275418f8a168d0b1cdc3a686a7014a1bfc33b8387070603243bb80c70c92261c3428c871302242a4c3c6a701921cdc35080cd130d326ea6391e8990f1a1464d48b78d4e032477780c71326265c75f86ff0d421d34459890b1955029635380c90e6e1c0c33b87070c9e19240638eef03ee1ddc45b81010aca041407d947b07060fcc87e8c9b12ea491465080a5190d326e6558e9b1aa222e468448b78d4e1cdc38186a11dde070ca3d8383070e532c8ab86a701921c0c35080cd0e4622dca3d4851838630f239bc8510e6e2eaa647c4c31525310e3258cb9190e326c647847b1b59214635381c310a230f6381870728f6276e1248a9490a3070c42886a713b61bfc7b849db8d4e276c3808a93848e38ba4edc1c30192031c35387010986242c65592cf2b1a38cc0548ed690a303240638ecf101621444ed81c328c6395a4edc6491d761e944ed4a3b8c92192c7658cb493b7192432593da90a31a9c33b870090171924327836688833e0476d84f11ef90fd636086490c9a39b428d8476870b3d341358f5484df48dc48540c993221104557826f01921a9c1c28aa901fe21421c2c44101920e0c6b094a504de276c353838527a6202c7ee4385888203241c18d61070e0e14557826f13b61a9ca378a3b297a0fd4010870515260404a654a9380f6158c05e4a3b8d861c947ee83c1078e380a220c26f0192276c35386c30e4a110454983831a9228ec61e8c430e0e0fd47ee83c107ba0f346944c43897212fc7648ff5290600848ab4c3d8d4e1c0c01c80ff1fbe3bca51dc0c90d4e276c137844115260e0c1c2816f00721c8c324864d0d421d3461e859f2a5a11dc38380ff07ea09cc8ff804b13aa2e8c1ee8a3b1fae3f4c2918ef8987b05bc8ab80212996520c07f870695271b0c39286490c962a4c12486ab27ce01b4a3787e707823cdc3cc8e0118862eaa549ca93155b09143814a93a7ce3f741f189470fcf1b0c392946f07825952220c991088209bc06486a70e461924326838507060e1ca96870707ea1f9c25e874d149f2bdc23b480b8e060fd607f828b2d82202c1fa444188821f9c13780c90d4e1c0c07f828b2d82569c77583f88fcf09bc4ed86a70e4a19243278fdd07ba0f8c590833d27aa1c0a220c26f0192)))) (q (q (ReplayFast.packedGroup 6 0x22de12282b7071a4f3c2188da72b3522b63c980a48d031c946be83392909126e24d8a931fc90d0e04780ba858b1b0c4f882c51cf909be3c687931d2d059e65d875081931be410040a58d020294456816707fe1b0c05288b7130e0b244f9834304de0324392840b10a625cc5ed83c306ea343478e834f1f1127ce36189ed8096013c16448b784de10240b3434384de059c204834302ce02944c343438d02059c1ff80a50d86192c1a191e5058227b440543438d02059c1ff80a50d860d0c4f988b7058127ce34089ed85b627ca1a1c681014a0d0c456c9f1132e22b21a1c0c90e4a0cec19b868102ce0ffc36182c10592012c451834290a7102c2008bfc8d0309bc0b386810802214a340c0c704de059c324864f261a07ec205868117b5214e137816708162ff2340c16704de0324205868119422efa340c649186d0d0e46c83f884df029413786811b6909be052826f0c9236940648725018e31bc40583431eee07946908f5106761a160b69236868711140b3426f82ce0ffc06480a50d8609bc66c82c113e21d443818bcd1ccd09be0528167081e2fa20b3c0c9068609bca3d8aa702ce1d4c81a8a971ce5059e052816710a50d0e0528167078a1ddc1a18db484df02940b389eb13da032413787771b6a27cc3cc8db31eaa1d4435186a1116509be0b380a50d0a36d40638aa718fe1bfc6ce8ba1152601fc261826e974302940b38775154e031c63f82471afa27ac4f680c90e4a1d4c35093070b320ceca3e8d20954f02940b380c90ea2214e6d987a51b391a1605281670d031e7c6ce434387c62cca0b3c6810d0a059c1a1899110a634543cf8d0890a727cc06487510d42091c15480a5132e214c55788b317423d42429cfdf13e60b6c052899710a603243a887531afa1c94a0d817114770cec1fe49f381921e044eac6490c9634943a849978c96193c11c821a8d03032434040f781ee3c42467cf1503623bb245bc9f1115b03243a887030f01228e01d864f0c9a025c08a802c8dc30eac1fb4277abee571c5674173849e4ac20b3c685014a031c0b383ed04ee05cc2198d1105ce3ea20b9c17304ee1a140b383ed0192029437088a313e21d42451c0a50d8635fa370c0c7019231fc3a8417384ee05cc342816707da031c1a186c10c92192c3528bcd06f23f846898ebb1c02330476282010db23d7c39f86e105a621147dc92b711460adc33486fd1e0e11e429185430a82397a13bc1730d0a059c063834301921c94324864f0eea09dc3a8875314ea22da13bc3ed018e0f1406483791a2638046608bab049e3d7c4228819115a1a043248ebb0db21b0416586ff152609dcad884bd0146146472048ad818e33041f68e01049e2eac55386491d7603243929451078a1c0c38089f3059635f416e94632b620cec7208563130205b404141738d0a059c0648fbf07da233a0b3c0c706860324324864f03f6310c7bb89d518aa059c0b98681838651ea0b9c0c70c9232d43258cb90192193c0fd8f770d0205cc33c8c7f1f951a0606382dd0d0222b466087a5195522b60648993132e1a844598f508d03031c0648fcb0ea228ea0b3c649018e032432781fb18863ddc1a189d518aa3efc3428ca10d0222b40b38702915b192432780c703f6032405286c313e231844568865058531860648167856e3bd406480a50c9210d461b83ab1e6a06c47a881671e391a0632480c70192193c0fd8f7702e60b4c7d18c7f01923f2c3a8868098ab342c0f28c5493ab310c1a18ccb13a6275406480c7014a5afc6af8c6126321d443a989f10d46214c04181751ea1318632480c91aa631843258d591aba19e41698fcb1f4631fe739958098870d0c1ba8379019202944ea8ccb13a6357c98c875113e2070c5d0c75328f624247a482df04e60d2c0b58f1493e3192c32789b9847a086a342c68503863d52467c0a508691a1634288cf018e562459083d915d5233e4678d6107b62eb2467c3e307ba2c823f3cf191e5a199c7924685814a192c0648725066e47941a186c30c92193c342806d00d6012c4dc81f70586031c16d929713e22a7a342c0c90e4a0ce41a186c30d0a0f04467876b079a31fc3f38cef27461e746fe48cf8e4a1b0c1a186850782029432580c9066e47944678cef1c06031c4058d7e8d0b1a14467d6b5018e5a6a342c725014a1b0c467868519dd233e064872528a20ce408a925d012e0294325833723ca1b0c161880b05b2133c788843b9ea251fc7a44343814a192c3278299043e32342198f91040a310c1a18fcd079a0f2476380c719710d0e325864f014a0a6410f8c8d08663e4410280c91f7e310c1a183c52d3a211440c843b1d8e031c65c8ba12d5e4b3c71c443b8c9602943278299043e32342198f9101923efc1bc88cf040a10ec6214ca186ea07947bb4c8d8c96193c0528299043e323421c8f90991b323414c80c9014a10e47df834b1eb2059c7904c8d853202946468ca108723d647d49445053a3bf2650c0a505321b0c392843907853236325864f014a0a6410f8f850c96193c0528299043e03242278f88990f51bc03395108877192c3248eb501921d4c12882f907320a64052872f0daa4ac43028c87254221fc21d8f2106963efa643c64b1d11310e502820519dd233e7628db3040a344a353c07f01020e5232dc07f01020e32064c6a70cb6033432d80a50192) (q (ReplayFast.packedGroup 6 0x1934028923d096213d423b862d121a171c57b85a107ea46d48e587010e9e1e3a068c6c10c92193425884770b3a512c69240ad800203144c386c10c92192c23c80d1054602b406985411fe2122e5b18d1116c111ce0ac96b2815b11e425e80ad01d203ac23988b309063b7a056c6490c9a12f423b84e708f202b43e4950101a611ce324864d097a11dc06286c10a823b9c28a8473123a216c123823d0ee63ec414e8f9a815b11e406284a3091602b4043877301a72a1c69440ad818a11e424584a30c92193425e847709ce192c06987d30f8e02b43b9810523ce071c03e907b0d551dce324864d097a11dc36086c30a823b9c28a891d08e62bd43b9885a891712f401f848a894712f401f82991cfa128c7cd829d09163ec2251c2991cfa12f44598483094600c476e829d1dbd120e324864b0905128e2518105053239f40218f851bc63e2411887bd206a3e7a251c1050fba010c14e84a30dfe1f148f38fa28f8b089c3de90351f691ef6250953e8947192425e864b0d521a9497c929704863e8c7ba95371e1a166c3a942a38c92192c3268f6509722a1c45984771dae139c018808701d202b43e487c5248e034c14c82a31cfa3d2414e8f4d09071bfc94b42a38fba215c0218f71094608347b4859b1e12140c78a82a31ea2057c11a87bc85470a8c1b0c36116d50a8e7b884a308f2285c7a48483054616a49ee8f58841b128c40780430e46172caa085a11ea23f147a2822f2a8e3c5408984cf2a0e0d041b08f59041a3d22068c0010a861b0423c80c50a8203440e189871eda165c4858b5e81a300040684d398e4619243268e3b08ed344633c870116c921f63b88f5481a318fc0684773847a0b0a068c6c108f203142a1854116bd000606289870d821c8c00081c31e6234e44598f6501da1dcc7b6860303363c242cd8f690c7612ac68884e7064215047b085230aa621f492380d10302392a190c0ed018a192c91e84f50a42154c2e3887d119e0c82688c8b31eca031436086490c9a11dc03d84b1018615047b080c71a211dce45985970b3a1dcc0574d399e623b5c3f8819f0b3a3db2699c069038134462918d109a530414692c1bf08e700fc39186490c9a01fc03e806900ee05d423984769a431b04324864d096211dc29a851a88e75a2439184730b4205b4a6581389a23344470786111c0d344630786191c99293e324864b0d4a2a4c38348b38c92193425c8f048cff013408d8ba080c7192432684b9150e11dc7b685110cfd000603189870e461924326800109722a1c23b85a10a22509c44acf091eda19fe0d28ed68003070c000448b848e2a4c4598069246d00060318043130e1b04324864d1e123d9407680010976165c486887f08ee3db490e8f611e2a139c28d957f034e148c0ac810d1eaa02ec7a68345110218fc2a943458066192432787dd0f7a04bc110822b062607e47a240019eca03b40318f09018a261c36087230c92192c3268f6902c200042908541096213d423b85a90b8e18b42d08af71e2a02948e58ed7021a068c0438f5507563d6478d81b727e100067b28f690956018c7848161068a03b44c387230c92192c91e8f610a46122c5d0811b0b923c542d58e451c8e1dcc7b88a170cf619fc72480010eaa0d045b547738e46192432684bd149d122e7b2864b130e48f47b0852300c63c24324864d1dae068c0d28f6d091639b448580af1c9e395433b86d50e5e3bdc3b9448b897a02be7b88f6912163442031c0c5130e00fc36086490c9a166c08a859d00c602bc7b48f6d1eca0d1492e946f2afe3b5c23b81a909e612f42588f551ee215047b094bb0a463d443aa874b1c190d167b28f69018a1b04026805119f23c542a083451ec102be2ce86c10c9219340b680af08ee47ac28d40af82da4cf2031c59d0b361924325864d097211dc288848b247a139c02187232aae34847b48ed71eda3d842d485c90062021c07481a909422a2c7aa833529763d147a8822d02c61ef403187c9112a02bc2e98f4d0e9651747b84d218086192432795571ed23b5c7b68f61010e03a40d484a11eaa52ec7a881631a4201f40b2813703f23c547a287530b56018471788932a063dc2690d55729763d440b184a1006248449af83351e2a3d142d5822d00c21ef444987c90ba602bc3a1874b1e9a46bc7b8448b8c92193425c84770a2216742cd803f0a4215742ad85351a423c447b48ed71eda3d84018808701d206a47aa94bb1ea234940b2946b1e2a3dc43aa85ab0e96122a692d4bb1ea2058c25080430c96193c908935f066a3c547a285ab045a1ef400087d506820d2c0698f490532087a690c521022a010c3918cf90b9218b4313925d02ca070454580a5031e053404294c71ed23b5c7b68f610702088401880e9035212847a88f5502c60eac3de8f590faa3c6a688c74f1a171d145c74cf98e46336602680510b91332e025937a997305c4650c4bf0bcd3236391859e98ff19243258fc898f3044c92e4b59a7ea31e45ac4b538c92192c5a94c798c16183c7184b59a7ea2e443038b5898df044ca584c6196f61e7c5c24c558a262022621cb850c262d3261bc6150c2e3892451c04b114520ee325864d10752f6e64980a91c252f360b691ea9743193c326803918f12a9e11c82b524dd2a5e2de85e693e70b0c21849f1856e369a4c3c1c31eb925ce124874d1529) (ReplayFast.packedGroup 6 0x3a143058e988a0f12fc07391e900721b0c8f78f5506424b7417081a11ee20da4a3b44a39e62002c07386c30e4a3d9407680f31dda3d34553886506863d240638f5507820d147ac8371069e0e6c6b641339e8a2a9c7a481cd00b6039c3928313066e04cc9eb88011056128c1a088b71eb1140e79888cf0c9230d2105c0390c9e1934665400b8a0e140c00580ef1e9a039c788863a8017186c28185591076141c07480e70002118c324864b06421a0c0058341132e479c78a8eed1ed23dc47a48a171ec20d3c2d58f591cd60adc72b8da71f8a1fc45b8400b8d06141c07480e700162a9c8f38eec80171a0c30d83210a06156441d805900ba016c07380010e8e479c7b48f49142e3d8422a85ab09021fb4435800b04151d1e34180e723ce3c52341c61b0642140c2ac883b01ce3adc4cb86830e8e1d543a58f508e8f3adc4cb83210eaa156441d874715de19243258da11b5236141fa80ae8e97192c7b48f71142e1d2c6d447479e221a02341ceb7132e10ec34192368ab31c8c2ac85c88d0705b431dc7231fce000230dc5030a0e03c4073800108c61c8c7b281c702da168a281c61b0a0e03c42818f648c37039c81a861a8a0705d4281461b897e141c07780e901ce000423186490c963bb47a6804b09160c845538f49142e186c96e803d130229fa30dcf711e2a192c7a88eb70ea20d2c3a38da88ba700042318c8c8ab312cc57e450783863b5a281c0e7038112ee15b9554868b023c1a244a380b6039c1a7882a877714d41dd448b8a6e0eea1fac00108c62bfc3338ed28777192c32694b6868b0adc06e43218982120a162c0f913e108363a48b8e82631594739412d8d86192c327823b0432086c909835d020e4c9a095c04d18f1032602480471f2d02ce110926f1ecd02c6392864b0c9e086410d82bf06d502be7f994a91fd5022679f8f430e963cd2003cf591e8a2a9c7a481cd0216023c07a8f090e461b0c3928f15024a0dc41a796c110563d5419e83bb0fb2200418e94a302560f4c68b40018002261c39186490c9a070c776804b015e12e454388b301f611dc7b68ed709ce04b47b880070162099c0598f690b4218f44518fc51e623d440cf8089026254f2059c0b11ee200fc361859b291a3d443a886810e8e3d3438180c881633dc4324864f03ee202c1208f4d0e063d443a880638df20b12003c0af025a3dc425c80fb11661c947a2820d0b363c24031800712ea5b0c7a8875128fa0cec3a38b1c800f166c78486490c9a11dc2738ed7007e0c843ef87cb100e02cc05880ef000e3d340f396c31ea10c86784804b0d86192c28195371e2a3d44772816b291a484c50b8ae2841b02bc0968f71150e3db47b4874f0c7a342a098c507111d04b64598ed70062192432684b908ee139c5438f6d01f6012c391864b09063d34077812d02623da42d0863d11463cc40cf948b0f921f3c425861b1eaa14e491e8f61009208347a2822b0f7a3d44151c2492459083619a88c8826322cc25c8483025a3b5c7a680ef0c92193423b84e70b3625cc7848f5100c6057c05987c90fba04c418988c928f904b6324864f04ce29d44ba40af809600fc36086490c96193c3268f65054602bc25e8a4f041a11dc06685db0bca1d342cd859709ea3d44784851b1ec248740af80f5011e0124a0d8083005a4a5c110810b1e9a03cca5040af85463d94025803f0d82193c3268f71015e1c0437b859b0976165c7848d391eda146c31f80f5011e00b4085812d1e9a5b0c7a88751058b1d1c100412d89ce3d947b884ad0c9603cc2ac88810fba04b4281815702be3c540418f511dca08ec50b8b9c85473d94025803f0d82193c32682a31ee202bc25686f70b36165c7848d391eda146c0cd81a709ce18fc0478f311eaa00b468696c102163c547a6815901e601141a2923e85473d9402586c10c92192c32684bd149e11dc066820d0b36165c2ed85e50e9a3c247b6851b09ea3d44019819b034e03d44328f61243a057c7988f552836099c02491f52d8232ec7a2947d1e9a3d240798802841b192432684bd08ee139c5278743019a3d94025864b1ed2242c3a984ab25f21bcc38380f9155a506c28a81571dae175c07892e6840f1bdca4741038c822e3a068cc7f171d02b63a282008003261c00080ad03860342069cf0b121d03463258521247a1c8c324864d1ec2148c7b284b9150e22cc23b8ed709ce00c407495010f921f7444880d10b363da425080d31e2a17242d5954702ba2dc411085d30d061d0c7178f7081a7203c76b80e90062010c062820d099e3dc41a08483058a3d347a4829d044a081c3de81cd1ea23f147a240d18d821c8c78485a10a063c542de887f0c0618c2056c001130e02b40688f6101a6192432684b108ee139c32584f500a21c8c7b2890d0b8e3da478a84ab0206145457b8f6d28de18ec1908f308207139c3608ed70a3654042ce87c92d223c22069c1031ec103464c380d301a1040e325923d11662a1c69040d1930e00fc324864b01a212f4081805109ea4d04355831f20b5040e36080c50a8219244c380d1097a00fc325891d05461aac18f907b130e12f4324864b0d52247494981030e0d0a8e06286c3048e08f47d68f9705860a7457a40d1818a1b04324864b054603442a0848b1fd50a8e06286c1054615047f586490c96122a151c03f0e461c9438e86490c96))) (q (ReplayFast.packedGroup 6 0x257401f803b10ce25644b0879f12de583c4b288db24ea4b3c322894f12a2255417c874125be1f0c4508733257625347af96591291078e06f803b007e15ec2d289610c3e1e7c4b7413fa11640840cb90d881bf01c403781bf11b6037a088c6db19a5037e3e481e3027e1eb493a803b007e502c39385a3068600fc1fc8887265e01cc03a86af0022004c0c58071072a0534037803b0072005401e803f0bce18a4316862501be16ec27389672642086c881802f0222470449d87991281044601d8039036204444bd90552072417449d837f093d00be01d8039005e43548229009213613e407494c08f93078c09f87ad24ea1d94038806f0076004c0088017007e01cc03a861f0c46065446d814d072a502c39287272586168c2f3862d01be139436582af0efb207c3be81b1219a113c865434386865a8a09fc8db027d1f1e20295bf226904fe03981e300e20e5c3d692750f8a04fc3e487c70f32279a3e3c9d70026004430f81950f8e27723e4c1e324ea1eb409f87c500e601c41cb801300221f244de8799139e187c0ca87c713851f260f192750f5a1f1400a8013062201c40a68073072e1f241fb803b007a41fc18ed0f7063a44923e4c765007600e40098011007a187c0ca90a528fa433480a907f02821ca40cb8579123d04fe3e2807300e20e5c0098011141a27344f2813f0c3e065452d87c7830a433209fc60515421cc4b3b898b110e1e7409f47c58f8a27341ba89e48f8b0de41be89ba8f7b1c9c2d247ad807600fc2d381e300e201d43c7d4290b491dceb0883f28e970f34b4a41e3a4ea078a30dd0d11a8642a2258c07100de071c009814f007600e430d41e380e201bc0e38013007e00ec433814f0eca00e446d92c307fe078c2bd85a50bf2187c258861b924e277c30d8a40896312c43cf89e6896312c40098071029e00ec01c91c102821e7c52441e380e201bc0e38013007e00ec433814f007200440ca827b03c627d44eb81412382245213dc07100de071c009814f007600e451e89dd0282470449141e3807e00ec4338631002600440ca81e30ee61e3cb3081850e96228495d86b504f625f4b41890484f701c4037807300ea596413d867d13760f14b50478f830a004c008819516b21894038806f038e436a3b9c18500e201bc0e392cf1e6250144c1898d0c1226349c1897c83c7061401f803b10ce099c1e4824f25a2211c44f8773259e078c74f85ed0aea29220f1c01300220654038806f038e00ec01c83f903c613b62768ce68ee700fc01d88670e9618142d285732386132448c860b143d1d2e2f685ef0aea132450c4747a202457c32991508dbb0614341d4650bd9186e0a091c08b5705042d74507830606044a84503a11a57cc86d44b18f3e2502245c3230eed120e269856e87a30fb47e3439b830625121b8d60f14010da617f945082e71b740b9434f954a27aca058351060228521a2c039007a583c542894503ca02a4813434385fe592213dc25329350826027804b0d920b220f4c4511b261ad20f3c4b12d2504ce0f387e104f5032e209840519dd02c63b1876907ed022e2c7872880bb0c2c092405b84fe31aa02cc7a31681014e3d28b42801f1e9459d4007800e070c78a400b80b20002003c1c30016039c00084630d821c8c36187250c92193c24180071e62003c7b280ed01e63bb47a6804b011e2a9c10594d710ca4f541a18f49024a145c1338f451eaa0f0409985991ed2014c122922d03d23dc41a284b71eb20dc47b085c907360d3c2d58d6280a73d5475b83690876345c1eb8b08801f001c79881110906002c07387230e4a003c00d8021024a47a4065808b09820a8c0058483000e3cc4088800f0e461c9409280e7004247a43b580531e9a03ac77680cb1e8a006c04580b11e920734000848b1ec2115405e84e700ba016c21d882b10b211aa045c00108c6260404540b1898208f491680b081970084a418f6d051a21f2045c00b0e461b0401094830c063db4324808b0c2e184473c408b9eda19245be86091711014e01094831eda3cc400084630d861c94324864f27aa0c8405d89811eaa0f040d0813507a1003e798800b0c92193c1058eed01d6022c7a693d506423d1402983bb001d014e327864927aa0004231832113023cc410588cf00721934027899704d200b47758bf3158a0f5c0c18f5518360a2ca8c8808801f00047b084551ee2014c02d80371e92285c0e6800f0f5a21b440694b501960822003c00b0002118c324864b0c9e001c7b285031742082c02780511dda03ac7a693d50642260450b8a808a07001c7b2800b022a128e000953500b3118c39185a4800f002c02c805b01ce192432780068907002c02c805b01ce192432784a309063d94003c0ed01e63bb47a6820b11464f544f880068907002c07384a32a22031c00084630e4654d424181150b49120e3258ba1041601b40278051151e3bb450b80eb09063d32251c00b0002118c324864f0946141c1058eed01d63d349ea83211302140c06388090a261dd2283c7230d82002c25180210e4a0494a4186031eda039c8f480c700363cc400084630c92167c09a94f90c36141c1468fc524763d541b6843b03422cc2283c0e7001602f427391e900ba016c00084631e8a141c1458f4d01d63bb42458f6108aa11ac42c898112e608f421d8f49039a20aa30dc6491736) (q (ReplayFast.packedGroup 6 0x1cc017821907da004c00881e3032600f201fc0a705a225da01ec01101be01bc06e807103920dc401e818502fe248a01ec0df219241148658a0b053a2692017c0df002a01cc9618673042e0d741b44017805e01cc13c801700e20e5c1e281e3259e4b0c1ff81c70c5a00fc01e41c7838e09ea01fc0df007d071e0ef81c684f727f43d28a0c83bf583c0ef8a7314ca2714528896114821cac17a8735194d077e3d289cd12da291c52d8a2505ea06142ba86070d05071eb0780df135226944d88999133a26844d1899f0c8a1cac17a83d0807f00fc3d289a4807f004c0088195007e1e944fe403f80de004406f80dd0f4a27145288961145a0df40c280cf209500f606f89b1141a28d44b691d514b500ee3d18a0b171d005e13c865500e201bc0e480df07de3cac039802f072e583c01c803d007e01d400b86ab0f8a44cc88990f7202a44a4136865308e5005e03980df002a085c1f78f2b005e09e4b07876300de005c03a864b25864c7c33983a90d5e1c1c36593ff11c200ec01f85a6805f09e43b180df00e201bc0098011002a01cc03a802f039203740e3864b258619541d583a7071a05340ef931f23f21d4c1b89201240611a490d862b2776162c13d84b111e2182c3038918838f00bc038806f0392037c13c8c8b1e56583c3b1807300ea1bbc1d4842b1f9e0e34354947b029f1dd438388e10d9500be13c802f2586192c038806f038e004406f80dd0b9e0f143b1801300ea0fcc0c587750c0a14bc1b8814f124e1e9c49a414f81be053c4d280df029e1e9c4d6414f81be01bc03982ed092a00ec01c897b04f21d8c06782d113962824518814f0c56295a24ac03b0072403a1b8c9610f4e25a2017c07100de071c00880df01ba173c1e2803b0072004c00a803d00e6086437783ff07e6099c0638775031618140178951129a24044a588d70ada25ec42681e312ba060c86390c9092a41ca017c1e30022004c0c5801500e6037c10c807100de071c06e803b007200f4017875d133a0dc44fe891513f223544bd8507019e431c86490090ca60a743d390dd219628242aa86ff21ad1d761ff807100de071c00880df01ba1d8c01d8039007a053c49189a32ab205fc4bd856d218e4324839884d092b0a747a5414f85ea0ffc01d803d030a431c1cf90730636211c866889f29a615cc2f6402f8022004c0c583ff002a01cc06f821900e201bc0e380dd04f2005c01e8075133226f44e1867d2cae060c6fb88d5108e431c86489c1113e088c3169551092a053c01746efa58609e235fc7332739173e13c80df278911a63b180df002a005c03a864b263e48c4248441581be0944127897687a31cd43e1427984f229ec1e887a515490f4613c8a7b01be26dc01d803f03c64b3c4338a611452293496f889d103210544e9965907a2264c50a89452d6a580220ac27903c629849678a2914f600fc01d8867149a4b7c45092bb113a2064b078a8501be26dca5983e5142a322c4c943a3a9a61ca41bdc3231f9d0c563af86be84f30e8c20a837b0f1e583c3c9877b0eba037c01d803f0eee0f1418a89a5124e1bbc0f1886714a22904264873b11ea09e44fe8c8b130510563c682d486f71e343c98b8f06f6173c3c7877b2cb211a21bdc7d30f1e583c3bd80df0072099c79583a306f626a449589c7059a1f3a1d1c78f0f264b3c50f437b87461f4c20a837a8fa71e3c06f841113660f444cc441581be1e4c16689a487471e441d1437b81be099c795878f0ef601c4037803900e601d420a837b13321f3e054930d1f3210cc81644158f1e1ddc1e280df04ce5104038806f00e601d43e7867d12624c347cc8739122a105448847cf849a1bbc3c786d90c8a037c1338f2b0ec61d7401c8011002a5abc0548813205a3b7c45f84c50d960ea413247cb89e646123e4c3a90d9514be34888c310462c0413e922b0a5e14146f847ad85e6127a239d60f13090e6e348848b0ea1077e3488fce81bf077c06f877b007600fc1cd88670f5a583c96781e3062a1e4c3c889df1482287c5288a6f0aea132444385cf124e02a430784730bd611a4450930d25763d7c4fe47ad81be1e3e3c392fe8c431cbc920447380e200e401e8073062607941ba838d204d0e6e06f84730f0e0e6a239c0df0f22077c0f192cf1f32037c1d188870b9e1ddc1f98eeb02f61e4c50f8a5111f2249a1d1c79314dd0e6e1cd8a990552077a1cdc79101bd0e4e0228472869f1a443a74345807200fc26b86210a390d0e775830724fe08547ce41df81be077c16ac793171d077e3c680df81be0d0c55281df0f462a720efc0df06860b5451481df00e200ec01f80750c461e3c2d342d581be0b541a18aa500e201cc1cd89eb069e274c1c9837706890e6e06f960f150a1f2453087ad155629ec30384c905aa221c1a18aa500e200e403980750736226c45092c125760e8c2bc8a4d0bce17349f68479038a25143558a91015240da1d1c763014a01c401d803f00ea168c2f382f7128a285439496b12d52093c0c182f107450e6e06f85ef02f63bac1cd8a148f93037c0f187ad1555078e2bd803b007e078a3d6c0df14f60d0c3cb8aa48907120c28e449f8c8a4c2a1bfc40b23610d0e06f8a7b06861e7c5554343807e00ec43380df06fe0d0c530437f81be17a431943438af6078e30f85a481bf078c06f896d0f4a25820f1c1e301be) (ReplayFast.packedGroup 6 0x328c3d287a71962510465740cd936631a45db84210e7e149464a8141137632243158c9d194626cc0668c6893771bac067847b137514965db862d0c5232246518c9d0f4a149465849bba58a328a066c7a5019919a63d3879f195e19a465949b3936632bc32a8c770cd232cc3cf8ca2936f0e0c3a849b38f4e328a4d8c2f5078e0e72334d245259e2edc3bb8775193a2b8430283c51906132465192ad11421e4c33492bb196a313cb5088db18d126b62708954819b32c41a08299192a1e7c3d38cb3195e1dd43bb92c30c0a51046568205145632245db84310cd2033464146698f261e7c3d28cb5196632c43ba8713195a19a430f8c9c8cd31814334862d191214962928ae08cd317a42078299192a19a496f873d18ee195444d930d18d220dc62d8141279526ae394859f1353118c0004669992a32742ba8c4f030a17b445092bb10062b82292c18121d222744508601256e1ffc95d85250a52313c93a88db18ee1f1463445258a86152c65792c30e020ffc5808677037632b406785250a46313c33488db0e7e31a24d2c0770719234e20582f30ebe15d40a088d3106a4f2a4d1c1a3202908ee10b823b047a1d421a1c25d0852085477583432546025c16449a180fe4ce24cfc24304920cea4cec68b237d26662ed8b8e932f0cc4545499384a65a5a4c6c24504820a5a4c5d4b929f5000e022800309424bf21b8c60516b2388427383710c3204b24c3c3c1228a1c94187895092c30b4c1668cf6909f192439447818f021e344b0441d883a213a4c2c4c90c1e17aa4c1c68d0ea11ade0c186b68e271a444618b012bde1d443a784bf02ee053a35bc8fb108e0e7c38c86b68b5b208c34884790e9e172c2d640cd87de1da4269855b2cce230412382e500f603e4a2689770a820334a9283ad24051ade34183a10e261ada4bfc2372bcd02fea5c80be92fb13042b8497789a6513407c84f50a8122f63af88bc92df21ac230496d8d361c024b4c38924592596048818a92c31e44100495dad0a1502096cb59101a39fa008c011025904ae008812a92b3004475f431f80220c7a139c01104e5255600891b88997004426546578022195a32fc0110cbd2546008938a929f0044b0b494d802256124a5c0112cf1252600895d2928b00448d449418022589249dc0112ae524d6008952092630044a94492b80224b72493c0112891248e0089424923f00446c649198022360a48ac011288524460089552920b00449c049018022463247ac011213d235e00891b491ab00448bd445f8022117a45fc0111de5052e008814a916f004496548b38022466a448c01123a5221e00891a090fb004493c486d80224992435c01124f5216e008925c90af00449094853802247fa016c0110059020e00880828f97214c3e5918909e2461a3e5c4f70f95214e819903109de40ba425ccf3059a320241dc72f247120b6336925f0dd91c7e391871f2cc920ae00884bf2579207e2bc9400901f060c6eb42cf8dca0b3a258c4b1285912662d484988e63106c7c74035806a49aa1f3c73107cd141e04e8506840f150c103480d8c1630da206c40d10a515de3278576900f088c94648038796595a0f9c30103e5036e26f80da868710a41a1480180f632923f8c0fd23cd160e2c1966e8a9315e42a447ed82de05c43ab46d38836572a167c6d3059d1f86a95920e8fa70f2cafe46c58d821b123e7c4c1235d1f16200968285130a24a9d478f888a44921b5c3e306d51d76008963525411d663c98a708e6b48cc045472b89e2408a377c5790bb6168234ac1b7215d1a4e811915d09e2454a2e7c051009a16042e4454980a201342ed85c88a5f257c30489708a4f4b7c96b92e08a0f00441309522896300448f2869128ea197c91441cd85021252099c1cd0265125629e86ca86b716f49a6411f82d2047c1ad96c688e70bfca174073904613ac32580d5118601cc15692270d9511a634a8702882b14cca0a43d1802253921b8cb5929c62dea1b5c3dd07c22b4a1b4d4d52906169a1a2c0910bf20632154c07b00f21ab2152c6690eb2149a13dc36f27560daa13cc2791d5e18545d642798c2618645c941f387d60cda0f1c1692d8d036e12f80db0141077e2a885471b89072644b856d23a1071e008808325ba091c3a8414f8022041c8e692dd0ea1037e34d925a814f5a0c963959280eb0dac3f2836c80e7158c349870080e300dc27884a5262901be3648518807f1e6c3cb8200802b06dc8514011807e004400a8a990f4e29da01fc79d002a1e7c5374039863643d2017c79d0a91005600a8039005d00f63cf81f280731e643cf8a72805f00540088aa100221e9453b401785ea52cc4169698802b0044154401389d61a44961835d0ea100463bb801500e201bc00b81c901be0fc479583ed0072004c008899d12fe245416684952026064c054834513dd0056017803d01be0054008801707da0fc41328f2b2c1e1d8c037807300ea3e64717814f0d5d00f600b80df07da4f1413c402f802e037c1f88f2b078a09e40178703007a3e643a88373007e278c4d68a890802416201fc01704f2037c1f88f2b0e0600bc038806f0392583c01f80a7135226ac33c9122814f005c13c802f014e1e9c53440a7802e0fc420a80df1e561c0c1e2803d1f321b9401f82a50f4e277a01fc0df007d00f613c801701be0fc47958703002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49442d48178c9a205a67ac1b3219d33c61698bb499cf12941c94cb1a21e44b486b813322012ebe1688bae8d5b1ab435282430cc531a688e912d089244ea544c0451961186e30d8a89208a06dc84d40eb81d631a2669c359071d08ce1d3872881d703cc075422b846608ac1188ae322e1332e844859922b932ee5718cba83a7074c0fd8cc98c9e1ca2571d45915c532ee116823522dd32d622d8490996721f43184cb18092011c85c431d809e08e40414319863a0c6418d90f8927315d449c40aba91602ac0439048992f325c8394caf806651e2656c15f02b24292653ca652811329662781c69403012c5004ca3809e020a64ed01f0dee409264bd06f036240e264ad531086132361c487549913404c078911c990732246414bff8aa2152c5ff46958d2a417a644c0f101da3fda641d01f01d2417a63fc7a70f3a30b234ac695228d31e6627808298ef012c07a808298d34fa49f1906898bb447437b912298b708fc122833a98b31e9c6f44c4f8f4e1e7453c4c4b8f461e9c5c74c4985a60b4462544bd897a115c0f3868d09252eee3798bba8907120c2b84459942a18c422c8954986f0b44624439b809652bc29f839a983715c429a853100ce0e6a5f5c0d9021102fe05f94b900ce24c21c3c6f30f220e1a5ddcc530f3658724f2c6f319e2279467a40eb81d6417a5dbc393215d26a68de89a928192eae0278baa9763010c8214147821a051a22ed2e5092211742d24bab926200b40e7833c974f05840ac90b092f30b4c1688978927b193c392954506750216042893c97430a6c14f903a96e304042b84b67a92a519c25f85a296cb171c0aa45bf896a16fc5b1c16b0bcd2d867988f511e121b0c19c8f5507820c640cc8b0b153a031c3a54b5d8eca1d9c3194b338d82146257fc32b01152bf6810819d21b12bd6196872895c72b8c57a8233044a45f257acae322e608a48c14ae3844e08d4118917695c31b2c2ff95b6957b170c38f4ab78472085a4a2c30712892ab656580a917752aae10085510a963832552c4c92b852a8682b90cf0362429a54ed3d116160f245694a99833206748004a91889e4332544c61b036a06cc8204a879ff640f40cb904894ff40ac84a819721c129ee8f39488942b538cb6a441998ba1e9c62c439b88c224c216ad65914f629bc3b082ff05aa10645948b8d15be24a43bb839b01be093c7af832317162e2442287510db24adc33b87d115f6491483d8b7b04e6580c16f887716bd1066922841905aa2b2450a8793159d285656082ff156e29bc50a92bb1ebe2ac250ad2c314f6037c1cd8a6f0ec20c0c18282ff06021c9439088a112062b145588ac708621b641278f5f108a580c55e862d12a22afc15792df11822aea20cc2d514de106418282ff0602070c53f8b2d15ca3d7c423889f0f262e9c9678b55150a2e0431586290ace278c50a8155215d2a16303938e94ff29bc20c8303060a0bfc18082f10eee0e6c3ba83c5064618143a987511f2626e4967907b20b649140c78a7f030a1a0c84d90cd219215d41a58b2494ff19dc5a68b6d164e24945bf814109fe09cc8548b5d086229de16f887685ab0bfc16a8b290f4a2cba16ac2ff14de0b5453b87750c0a1ddc1e2841905e229fc54392cf248a2a140c2839f108e227c2f784c90f4a2d3a543c7a515852a163d28b7a94ff2b9c1278f5f108e227c53f8b67150a49145c14a85899a4ab45654a7f8c5618b45c18b75159615d47ec42d594de0bfc3bd8a7f06a20b5253fc793165129ee194877694ef2ccc1a88baa94df0c045378b450eea29dc30f8b3894ef0bfc1808b2314de2d1459d87a716821e945a1839b140a596456b87770652037c59e86d906461d4448b841914ee4b3c59a4a778ebe17a426496d920b641ec578827305be21dc3184a7388de00b2537c3010f3e2cea532c29908611a763a8869d0d3e020a20cc2ff14ca29a420c841f082e2cca20ccacf08322ada534c3ff258529961ff82ff06022ae4591842525862d1a530d0d721aa19042dd90d894b7094c52bc6490d9529462bc85d90b4529368fd8637056e4b0a524c7270b3d291e0b0816320fd29063608540947b014425b82a2903f207caba4a35820212e4a734a31880a4ab40c295e2945b4d5c35a437785420ddc1004a2baab246b46644a298e7647224f5c02313d5289663381411925287e50f952722b9287e09d88f09433454427b901e879f13241e74a158542050464b8dcf04062dca506c18317ed282613b8bfc8baf12ac2eb4a0181f2020a4fec9f9158657345f849f993f22cec0c08dd293f305fc0c28b7a93eb1794a6d49f1a25e190489642038c2a05fc10149ef809a013c1b749eb80420c4211ec04f047a020a35bc599286d0f3e0c183cf2a9a1ada0e9c1d303f5279e17c8682874b093c1d249e59a06151c67d49e38aa215145b249df971a2d3c2a38b5e8ca709c432980cc93bb077c6e38de483bf077c6de854b1b6d275e5d88c7303022b5a18ac3d30629274e0c189cf8aea1a0a4e6c4c92a9d272e89390fb0636420a4e3d1490c82451a014c02900560c4218ac24f0dbe0c524e2c5eb099217b459a818117d5270e15e85330d95270653a8336937b07ac9148f8693771384271802c93670c0c0fb40cd819a32d43c98ca28cd316048fb452583864342066cca3019a313c93a866918ed03360668cad0532) (q (ReplayFast.packedGroup 6 0x14d465849b988c22faa487c4c510fa01944928a31121d08b63d38ac280131bcc3b285e30bca4b0c1cf8a1f19160fc406387750b16165c67387290a42070c5438ca5086227ac14c82532c2243cc161853b0a62075c34e8bb11a16317414680bd0e9a26e40738cad0cca417c8aa822d243e0022652c0c70eea162c39485970c0a178ca69805d06c60c243a88ca5199615c4298853500f20a04331922099cf09f414386cb0cc6136c26f853b17d610c497582d7056636ea5f5c72929a60d8c4a487118ea201ac91040ab8386389c2a183f119164f8c055843113d6094c87982c30d3a0a3405e94c50df6339a055d3e3192e031c13394d300ba0c246568ca50df6404c86580ab0e22508a543c765018e1ca41f88c8b0de62a1cb0888db09be14ec5f5828725d60b5c15986631b7748843a84beb91b6094c2a1862b038643cc161869d017a53145f586fb219605fc4fc81810aa236ea5f5c7a70df627f45ef8bd306ea438234ec25317d60a4442b869d24752a1e06387291916148437984310682534c02e836306121d446528a8704fa0a1c12386cb0cc614ec9104ca5818e51a41428950950f070c9f18cad0df6050e54390a30286432a50fc39f0c56070c2f187650c4a002c65285390a7a07341b88df9218a287c63f4df9a58618ac312800b1e4e0dc43b294070096070c13385e50bc611646fc927501b20afc1fb80830712120e37d84829bf318940058df90c4a1d941d3805f0df61e9c3e5c7cb169d329631281c3194a3b1663f8e6711e132960968a4d91e231fa22cc6fb2af10e7e96185e30de618c4922839f29624d3454c93dd023a195432586490ea23b2c1fb439f8c624914379856703864b0c1ff82670bc61d94764927507ee329402580c527fa293415f839f08b218142cb8ccb265e3b1432587251d9f081c765c99f0d513b162bd81c311ba592c1918cb088b318c42bd84590b490e7e0e183c51692151c0ef899b02fe2374178839f108e1ff40dd4ca5a48a0fdc3798567038617942f18ec511ba0c8c3a88ca504a643cc1618e9b29721b2c2708930994b0b646524ec9a48a1bcc2b38ec71d8a038c8fd8e73040d3b16379856703863b147818f3d1e5206c463f4ec596923b142a34ec78af623741d3843128660fda762c99b119e0a2c37d90ca976f487c844822d176d081ea4782070df23ec2761d5f507f131768fe8c5c86e304b41b84d939b26162c2cb8b330e51364e0058d9286530ca49944c43a9e200b21b8cb5918860dc275fc139261200848f48e789d7b46746c24ebb8c56063a75cd0b3036e418a75ad147215e06cc86b4eada22a404c0d491209d4b445480981a320f93a8e658826d22010746132843103a23e1a74fcb4918d1136626c80a09d3b06840d490089d3708f415f81089d2f0f8c1ef8c7c9d23496c8df858d06493a260c784ec9997435c80f819719953a1636085168887110c88a4e798d821472738c9b3067139be1b58ae907b22c7a539c00b1b4921b64368a7312dd26ce4d9833e9cd70eac1fc4e6796b2310c5bd4e2198921f2c5a6480d8bf21892096c80d025a18643088e209cc31d94abe485b8e4a1c8c42d4dad8332436a6acc72516c105460cd90d68227044c0a84cbb86720cfc39294fe8a8f2ffc6ac8547181d2ec60228bb08907425c8b690e5230204cc8ba422f8906147a115ccbb045645a41179182953305ac6d644ed89da2a64b0c90729cbf0f2c1f18bfa9cb302048a14e4f81160cac6c24e4d848e2802395c4ef0e5539263ce8b909c8f408c0ce90da9c8b407c0d2915c9c831e745664e3ba166452c0d990da9c733db47aa81a11e6138de0bb8f4f0bcd24364868a409c53134c28e4e27957615445614e2592ca538a706c3350521382614b8dc700a9248e232856f0ace1f8c033829726aa0a4c28e81d100be11bc0fc83051245381e90883bd07ed0a5636182949bfb44ec80f81a922b92bfe57f93089bf310c47c383f69bef16dc1d596629be319242cd80550cc5378e13f86ca9baf38247278e090a8e38a26e3c6c3052501560b880549b6f40948a081a922c536b63b294da9b53145c05e4da79b4e36a480081a9211936a60d395a52045369e80b95a5210136963b285b72cb52d2637989df13c6152c5a44da1a11e40940cb90dc896b12d424b428185021b2a6a9c0ef1aa644726c9c05f0a3d36360cb901e9b0b05c49844cb584a6367a338c7650ce232d49154d83813603925f4c40d17ba101c5f44d7f90fa15026b1c42b26d535866a08d2317a6353c306934e95572aac5c7496f92de00b218cc31920f241fc18b9080807341f401c9112996332c48444d5fa90a08fc14393290e511ab68df84c30d59357601980370062400a664d4eb0ad63322116d12d045a44025d8c049176132b6656906f02b641fa673d11321ea428c88c907d045a339a6a9cd53243e45548a8915d203e44b4857845509ee08c40ad93149ab32ffc6024d53809201148614d2b8de634bc2a58d2a9a87163ca694cbb845632ea644d1012276194c8a840f3856e547475b8430808f011c02290a081df322407980ef203d34fe01295b89a730ed43944d298f462e3a692c1d706c60c42241c4bf090534864c089750199345e00082971dbe3e947dc86531ee9344625a92d29a1b301460c860d1859342e01980372131184e3038613184133de40b849290b7) (ReplayFast.packedGroup 6 0x178c967823d189e22fa11ed2cf0caa0fdc2f281c10bc61d943a8823d1c8225544fa836516c12556967865507ee236c2f285e306da0c2c1848c4f10da543454e814f17762552500c5e50aba070426992cf0de64d345008c1b18d3157426987650a26002ca5c91e9242a343202fc6c300be1ca42c5822e94030fdc1fe92152a1a216c035945f1f9d071e63481c30bca178c00492670c624b3c3798ca511b6527c0e38a0118fd329663485e50bc60024933863109a61d949a68ce70a820144641876518d24d346528ce78096501c047885a994b002496781c3269a329263bc51b0b2e1462634c009038631a40e192c30012499c31892cf0eca34946c98d5918ee19541c18ce707f131de3b28d930de64d3463b874d1106317263bc7651b2617942f192cf0de61d4419d899f2a9631dc6524d5989a60fdc1fe9275242a354ea4f890c9a4b134c3b287250e4e0e9c1fb83f9286634369d093c4936726cca8689309a1709541484ce7851a0a1419d8725229a56543de4c57a7a20f7c62b4c69a59e306e2768a878f4e39224c9c993285a0a42500c90d1532153a4aad06721c606c485e47f98ea2534c7e747118896444a0eccd250622076416141c781fe493403581c68da715d43694459856e47ea0a8c72500160cdc09c40ab82a24572004cc4b00121bcc2f185e514021d340e180ab10c2243c72689d5153211642cc84ed1a1911663798a010e9a02ac4ea8a990bca178c726890f10c2070c00487650ef24b0c22c862b29c6237490d871109da342a388c2470bca178c98492331be20c0c08c922088b33b140968a4c8157070c500874d00121bcc055859908b218ac92285671d3e1bcc2b381c309da35649fe8a99194911660048cae815728042f280090eca4b0c055862b0af6538c95088dd0d92138422c930924661fe44aa90f308611166379856703861d3422c8c68815700243bc81c30bc602acaba8a871cce31fc388952711e12a1e0e186f3025a29345b894d7194902ae31880090ef2070c2f1800b01562a647338a870a721c42526ce47227d28063a885e50bc600243798a4d10c20914500890f1836166491b84ed19ce34363bb86250c56342e5a489b918fd339e9ee92c2983717942f18a4d0ea2091450086f310c200243b292c327ba306c65886c11997243450a4cb1a6120c9c0454c1b8bca48dc3bc85e3121e1d441228a01183613b47624c8381fe071a60dc00b0ea2178c2bd94e30b4a534c60d942a949b00243798a4d1906159c3158caf8eee1892652c54f18fd29363a885e300121bcc3bc81c325864f7464195270ace18ac29883711499320e0e18c5c98371d447488660980704b47334beb80da01a42f3452d8a7a14b257fc12d0a052ac625f89a10bcd287e3ce8ba90f422e42004cc4b0012166450f86f30eea05c43b28aff13aa0cc4122838d0caa0fda50fc0090de6287c2b385310eea1bcc2b3862b0eca1bcc2b3861302e22bfc1b888011f6e1be47fa4a7f86621d4250fc0090eca29fc3158a1e94ff00240b887650c624a8457f4a1f82e22bfc360877506e23edc37d8fee921f03fca3481c68a9f153c15f47cb85165632388d1210df64572309c4bf0ae10dee394837b0ea1116622c8b488a9f1bec4dc44839a1a184c605860918050afe86590a30362414a0a1c79d1c6100262f285e30286012c00481d181f2071a004c143121e14e42f186f30386002448482068013243c0a1853f0a724b0c0048765057e162c3948495074e0af404c81d107e50afe54c81c310ca012c96185e50bc61f2c93a80d9057e0fcc0418a89062608841c4875104861c442a784832312113c8c544838386120c16991208a9f070c077854f223a3a8c80f454f995a1bec83e8caf0c7e153c5a74711aaf21c4437d81508f971f2c3ba83f88f9718ac43281c3143e17943b28399074e017c57887cb05a244823e5c62b10ca388432a8b59261a1f2c43281c314fe51c462e4a7f9aba070c6a947cb8df618fc3e54a1faaf25874624860b0e231bec6654143921e4b0c00485e30eca1bcc53f814305ce287c93a82b3055e0fcc3ba858b0b2e1ca4b2586630d960c8c29d8711126905460a8908882871bcc3b285e3121e4b0c0a18a7f8e4a1c8c486857116e22004033875127ba235a0a1c90f258600241e2876515323294302858b0b2e1ca41d383f328660c8c9e295ff05e2178c31581c325860ffc29085e50de6036c60d869d0586092c0a18a6f073a211c44f8beb05a62ac456e8adb030a0d320a1cc8319961bec656814314fe56848e04ca58bc6243c3158a990eea2a1a5f5c1c3176f432c3d389fc950f070c31280ab1d89243e00486f3121e18c49228a1f85ce49d41fc490f8c6249142bd86f30ace00242f1890e937342bc82f81b121ad243e37983fd07f238d48ce83010c963b3a34ec1091d36215c3a8439f989e22fc4a48751047a0db2055c6f3025a11648ae8b710a0500261cf862b00122a640638625001500261cf92c30eca287c64580c70eea162c2cb87290012012c29e853f092a325423082591291002637987650bc61794961839f143e322c1f880c70eea162c2cb8ce70e5218ac0e180090156243c129961121e60b0c26f853b0a621a7414680bd01ce53145db490f818e1ca43ba860507e2322c0e182670de610c4a69805d06c60c24116890f05021b2c33182591372))) (q (ReplayFast.packedGroup 6 0x166c2c781c70b3605c408a8139012216644028beb197236a4a88946f0bfe1f846cb9662838f02442f181c70fc618ac0c641c79d0a46744b2408d80aa08bc2cc81c70eca002411780550b32166c2c78e790e524b0c1da8ebb0119064e0668679196d0236117859900aa166c28f86f30bc6516c3b28e791c9e555c0b88cb1057101566258009045e166408a81710eca0234048813928d251b4abb85e31906393c658805503e605147128192832b27043a8415189e613bc80d408d801208bc08a87650b1e0234451872902a218ac96183b52da50546004822f011a025c08a930f24ea062a046c765001208bc0a192c3022a023432587e0828716643ba408d845e00249618143032a178c37986a904861d342cc811502e21d9404681510fc1023600492c3011a39aa0cac143011a08bc2c7859b0eca213c34f8663065a4ca20a1c08d0bc608bc2cd80090b3205c43b286f30ea252ec8df8779032a077c4db8cb103862dac18b8861150e36dc37b8142862f1b0c68b82c31775077e117944f0011065619981fc8287322464e408d845e05c400486f3064a1d349618195011a1b0c73989d502ce1eac148408d801208bc19286f3258606543a6867704ce178c2c7859b0b3205c40bd87650e520bc41da84191c9e1de414b82cb10c248dc94b82470cca57bc04182d908620d049d283631d1602343158317028615443ce8d6118b20f1c89b41438f4e050a046c4310682199431884910bd2114c63f808d062e077c12889e4811b1b3c1ff8665062e1964395808c862f4404896910f22760c5c403408d83be1bd46eb89e50cb21d8491784a5108a11ac41286cd26462174153808d09a1106619682430ad50656004822f0b1e166c2cc81150eca19243468775109e198c1da952b03de065431585ff096a306a192c7650ea252ec96183251f8a0a52192c98d0b1e05c43948d43064e0e32162c21b11b60862117c22f18950ae68bc844d0e2108be004822f0de60b1425f87e30c564b0c5b885130eca002c3e683b72b6d08be192822f058a12fc00487650de64b0c34e84190c5617e42b78465001611740338e8b12960ae457044198012106493a8a72883318c40048a73045e1bcc173869d00120b1419292c30e9a1d941da83ab076e4cd4a1c86c50386162c3948f0b12ea1062362c53100161b2a34ec2c500121bcc34e85fd0c5617e4a1085668d3b0b1400492c30c6214c43b28a730c92184e1db86ca864b1d441178009058a12fc37992c30d8a184c967869d0c56157481a818f24ea1bcc46883248d3b18c42b78067129629ca309c6f30c26159c03c81050c5629cc3a885e50eca0ed421591f32aba07dc42787770b162802192ca8717763a92117c3250e9a0b1425f86f30d3a21840838247045e0bb234ec6f300120b1425f87650d3a17f431585f90b4a159c0058475259e58c49618ec712451a763798009058a0c9431892c30a6a14c434e82970486063c93a842b105250b474543258ea2179416284bf00121bcc192810728b6091417694c7299618ac93a8194864b002496183250016371c2c6c5f926650c9600482c50ea24b0c3b288ab052e1ddc4c683250b1a162c2fe86f30c6238a4309810514010c963a883250ff122ae3798009058a4b0c3b2869d0bfa18ac23283a28d3b002499992c2858b1a7416280090eca1bcc4558c6901220d148f48e730b6d22ae004869d0eca4b0c4558c6901221d942fc8345195e472c31885b7017249d406e890c98d300243b2800b0b6e1a749618c6911ba0ed44b2465993ca077c6958dd7245e1ccc32c4c6980121d9400585b7253e1a72455c8ab075616dc8e5800a9837313c4b7469d8d3a4b0c004876518d217e460d470fab7a1c3a634c1c3258600240c783ab18d232bc3bc4c69831e0eac4068a00858b0b1400487651162179463485f9068a238c2db8c83040d31de04883af031531a600482c501221d9400585b7258625943b285b7076a23740c6469d919e31da1d1c3a30ea10b160e180090d8a0b142fc877914010b1696181c3001218c4634858b0d3a243416282068d3b1d942db8729076a1a72634c7651837002c5b0c5b70fc11b169618009075629ca34ec7510bca22c431896d30d8a34fc0ca854100465414aa4869d06ba4f12539d1cb14e52b5e19183f6953301e41c64a019b4e2a1a4fac1a70336433a4aad5bf15ae0f845a248cf89ae4d1211ec2850d9508be3b289d505de5014b188630838f32e42cd851e80bf1c9439188d68013312c00492670c62134c96787650de6017caba81c70a6a14e4aab855d045e08f409a89551be2166c2f285e31962233c3a8806b009e3a2a4aac39f18fd233e3e694b918d609544b7423d8eca55d42f285e3259e04e4984801b190608f21cfc8cf1e6108f6a3d874d1ee231fc37c82be845f16642cd822e838f16642cd84d30a2d017e2f285e30012499c31881c70a6a14e42ae823d12aa1574269876500be144c634800b29721b2c9df828523d1017e2ae84d3259e1d9402f830506060c0417f93c501b6313c436405f8bca178c96786f300be0e7a4aac04d269a020c4db82431f0d0e7e26c86f3073e1d441c48c78873f0e7c365423d8012499c31881c70a7214d411e92c2873f517c42d423d8bca15740e085e3259e1d943798a010caa0fdc11e84ed0a26519c00585a529722a642be839e847b) (q (ReplayFast.packedGroup 6 0x145a765c25d2cf50d463c683508d272e3c3d186929d9305c46884ebda6ae1f12243cb6f16be2ca459d8afb090e2e2a757c7691d792e8e83a8ba31d5e506c3814ec785b61c1a762d62b1a453aee1f793949d734b3c3e54eaf81fe2e8c1398b952cce56325d1cba328d107b61fb83f9060607b419d4ea9a01e3a962278197a0fe40540cb90cc847726dc3a8838906f5075e0eb823a9d4721f44b74e2d921a18ba307ce7b0c1e38b274fc76709ae564274dcba721152ffea18966497832ffc8414b338002118c59947118e222f025f2c37d06ea2f925e0cbc308022f02493c2630141180e493860295eb371c57a82969d2f1c9439189aa9533196c4d08a990ae13a46392880b06793a2ea9788d1048e1d525ffd039036a41ca500cbff140106ce86c9149036642c2740c6490b6d399e8a490d9036a4182726c0cb17d139264e084369c8f190485744438c82435a21ec43d226a110c8924e41985a184460c4e359d72452a718d017033e433a712cf0f1bd62fc42128d6682c705740b14e23a9fe38860808e211011058e0b190a49c4331ac0704891a02222448124b498af6499cb2749e39692278a6ebce21227d32262bd85a0941f0404a0e48918cce40720c3c5d3030d2236a498b928f8f10146b7450785fe0e0cb2f93a4830f1de40c38a1888931f1cb1f42798892280a0c3c637030e2234b23913f0c66061c13c8887111a22443b38a5d0c321e1c7198507141d29763c38b929123591c3b38eaf195230b45c88413226a18dc1db95252aee468c7184507aa4a11bc283488d8c66389413c441dac522e441ed8d4e84f309e40c3841d27de44fa3e3c3cd1bad09e60c38c89083a388c0c38891111a18cc0c38e23083a224431b84dd0ece1e1c13c8e330f8e156c21b8a2993821c1a448ce691d5e32a4616889117221f1c51484350dce264452e8ea091233abc20384372269107671181870c661d9c31b8e3509ba1b2c9d08891049605ec20e8787185e032c89a441d9cd237a47578c2d1a0e1cec20e96229c47061cb1c4cc3879a58fa0c3c6331c46061c72088870c6e280c2ad9577198529ce1c58a729c83061c711913f12ab2554adf8e9692d30e2c1c48e448eaf09cc3a74187889218cc72088870c6e24540c3855f0ac226443ab85a112d2455a722c5650ac6020a720ce231c823882721c07f28213906adf895507be185c63e4e238c66388c712d5610c6d388e7118e249c6b1d9c31b8fc3086d38a612a802c9c47388c71044498c7e18f48ad443f822a596a21ec449087e10f48894449a24e112488b475785721bfc3ab4e278ca24baa661c7930f3e408c7218bad0152330a50cc3871431389689f8e238f265952710c63d227937e63c98dde9be31e1c6f54c89991237aa6ebc3cb172136ee3c38e80905f1e2c56546b5905e1ad264ec55b193a23026dbc5130e0d36b631285972c3d36a622c92db0e0d36361be872d002d358605b886c9abb2d5c3038b8286a337ac1a88d9c9ab303843834cab8c2e182c74649e393c62d525d0ce33015232aa349c78d1d510a7e30586151c450a6e5d0869305360a7c7fc46938d263ff25d0cba1032e356414d829f208d3566826829d21bd2e865d09093053a40fa6a1c00109ee13bc7734a4f949e1c0220ac0fb082934fe3cc8c2c883310646de4d2582ee4a62685c79f0f4a31024ddc3111376342a68bd5ed052209644b74d0d897e549a65bc4c3097e1c22420c001095212747f5482f908620bc4204cb180360064025804d031a266c657c39f120532963a6947a993b547c2a04c898f0e37a263fcb9507f931e63c994ce98ef0c3c1d689508f0b1e144a14c698f3e25c260dc2dd05be020a608cb9507f12eee035806705c92e5617082e301051046203841117852dae3c38c2c95c714143834ae188065a72539c389010528669e6935c883b46b420e47858f0a24a2500cc070a8a3042099cee11daa3b4476d81331db90ac688682b083a3012c0e84233816208cc1fb49f586fa2f4a4f2c2b30ce9270e2ec85dd298d270615786ca9377592ca64432984860a3419449998f4e1e445c9498da0ba42b40d890d4929716048dd492395961e3456744dfa686137a258c04f096122ae11194128577026415d486182b24d8a42ec12118ed051e0ac8146900f1d349f5458389b6160a3fcc7212639053e25f814e854b1ba4152407181e201c20f4c3c703d11f3620496d8802b445c00a90528f571b140c7472b8f4e1e4461747118812100c5ee40cb881e032a332d4b90cc91bde20296c88deb444c0af907c8d9f0fc443246cd8f4e1e8c4cc422b95c608aa362c76927251aa680281a520dd1a767fb81a520711a4e14e90288ccb08f48f446598d92076c43e456f8e421c94727451f8c6618dc26e94e285770aec90c4503a7fa527ca6b886509a658420a8c69302a22862279d55f08710156084805485af0b6416b808289d313a4279908d034241ca279c4e913ea36b2274d08113ea44fa26fd42d043e0c0c19b44d1aa76369a248c9bb29c511962818465201206948394465833e066c800445d9c8a4222229c4df2a1510666e9860d1bd10cce0bf81811bb90c965ca80dc862f236c17341ef83de198a153c9c3236508be3ba83f683bf071c37d900e838f435c6c69088811b3ef4153405589d2020a004c7650de600241178171022a166402a808d0272) (ReplayFast.packedGroup 6 0x1be60e186930b1647dc9618cd31d49114e0e18e371cb2065c9db80631b410aa634980c70c46159c29c85350a62114c31686cb2c220a0451b8ab104aa403c09f80ad05523682056c6f901590aa64be84c12a660aa403c80670cc611c433a886b188512e61fb80c7016212e414587cf850a262c38344b99f5a070c1b483f7045e031c05884b9038e1c1c380828704fa28dc16d951d0f9e231c09f8103032e0e3c94c80692586534c1ae83590afe15e432c8630918f0b6c17080c70b2e130c2c586630d5657bc96194c3172a10c42ee805d2ade32ca3e7c3f7018e02c41b481c30c6618d421b857908a6136cad48e4d072e195a25cc3f7045e188c7d680c701623ea41718287146e1f3c46388e1104e12e482786309f5308bc0e18369201e1c0c2608fa91f5623827d4c1c307ee08bc31187030982549c1b480c701624e84365950b04aa3ea4754838f299a01a4961886b29a53eb692283f69f573d4c7524fa9838610dc78d44d184f23e3a1b4c4d106d20fcc8e58faa89a30da41f9818f239606440e18fa909a23e94ac1870686d3472c0c883691f530454a278e9703160644a954369a3963ea41b48fab8ef233da1b4c18f03863ea47d280910bfe472c0c881c30016378c383870306d2201c15c4fa987ee472c76d4fa7a276040c8924f1195fa45fc22186411e213a7e2cc84af25423a7ca714fa589da17e46d34fa3827e3e7e08181c69f3b0404ac84f1d8c763c727cdc5130acd3e66072937101c50dde1bb8bd49f2f144ca434f95900a499cb534f93a0d642fc0d890ec82071d2408141a5a2b2421c0d2901c91d3008c01388e90179151e2a38c289f23499c7814f7d822a25926b0d525181130e66b0862497f33df45fc4c1f8d9a002260ec7a11559301e5fb8c1d17720f4c60343fb85163cf41fd4afd95fa44f2604d2c30c692ab65568c0917f25ae460f489191221d143a4913291232ab44488c3889eb587c26984f51939308e7b98624981b2e3c4fe874921cd2ab65568c08977f308c5fe8c0d07a62efa7c7c18f171e27f43a48f8121e13e167c087490c7a2e3a7c0d0d9033e40827bfd21709253df60c18c1e9eef06040bf8dd89eeb03fc5ae9591119e378a247c48f0b913dceb0f859d2b750af615e84949ed71d8c29a93df24053d7605b84d3229a150412a805100593d6601091570b453906720860b0c2e30827a6d11f0c8244727a5c76318aa242c3944f4795ee18927a1c1af0d2215e443385db2d0d2bfe3128afe9e7f0b9c15c4055a37e198c1438054880334dc2004ef39de63cb65058d469dc73cb48924e0186fa34aa6d9c3ab07e510061a887a50f2636cc7008401224d34de6a387932af5344e2ac890a99831e943c9957b1a263304166911286a30d445c7469394161a4a67bca0b1dc532ae12b8c6a88eb11d42d1499399563a9c3088e7a81cf52e411e845b005900e607391e32232129401c46f5838e190409f4469ad4e15a425c85a2842f11a410b40398dea00e2337c66f132611a6234821e894334dc25084a7229d17062e08cf69e7b4b3c7814f3581fe3cd22cfc5c903ce167a79ac05b2b2119be0ea960881af19bc06b498b8202262a6a3cd47171d3b1676290149e5f390c2ac93089e5b567483f49a393464492762c19d21993a7692193fa82c71da474e95668007446c80991172226447c85190cb220a00c41a3822702c6000a74ec8c929fd3a6e1188f2c9c631da4b134223a222441411190f4974f1b0474f4a4d87b63b12257ca4d1d3a38c20aecba71d36057483744ad895a12bc8cb84a923213cb61129106948f34c489d4039a20a43d401c8034895b12ac256415f948e44bc0af908a895b12942569194895f129c25791928bc30b3464f45df8bc2177c0414c5f86d6317a4d1c9a320fd3c460ce901e9a63435c0cc90889a5f0f6c7884cf7896e33da62bc3cb18ad34ae6958d2e8c1f0a7c3074d2b9a5634c2795c59d0a31016e07f805b229914262d085090b453ca6aab816d246e1c1a792c197088a56a24d2c07913493c8e0b693089e431d9427484ed0a1a1454a5c94830e021c1c351944d1bc60b9278dcf1b2b513c76a5c83689e37111c8074f198f5a226a788c3cb07c6349a787c24d10731cfc41c4d3380ce34ca41cc6eb107119b617983750cd9037e06f828729b927be17a89d2872f01ac034839713dd3c3630f8eda992332440548e109e0f18543058e1087a70f4c12780a9239d2bfea6b8afe9e0b22fc777907b010503b629180ec9e0703049b880c29dfb432c890819f2025363e8988d8f21993bce8669131033641fa6c7c19f202932164b08c8485d70bac3804d458dbe09347794cff989233fa68cc4650756289a167c0a909920b3a45ec6470dd622f24c2c9851a320de46a24839840a1024179837510711eb63a087ac930b0df46c7481d903a261277bc86b27313bd612795b11026225c2b690aa903b2074b574d8f9a8a0dd46c74ef3a8765aba053c1830802029a774ca730ea53b9e0b4940e86af0be49a892ed06ad37d612792491ebd1aee1e595de842b15b420186bb1be907ae10a81ea9dcb4b3c6ba466d8e82081420492b90cd93b8e5c78c4b2c653b8640c96ae9dbf11d40fa40ed81da469c9f24edd88f60a9276dc22f0ef13b6609d85b29dab1e645c84ed385ca3b46227900e9d9f31ac28bc0c323d238848a69595012a)))) (q (q (ReplayFast.packedGroup 6 0x351c4c2818101d50b260e18039002e1da40e382f724620e3c09f8103032d0aa6922863482371b2c29887068073005c0e180390e4a1b0c08d869303a6584ca1f948105ce0e3ca3d41d387564b0a08dc11b03a61dda13dced71eaa068c78441d3802e1da40e1803906d217e41d592c30c66074c5459211289e01fc2ac8a4e83a7005c3b481c300720da42fc800108c60eac08d92c30c66192439180c703a62944052800108c619240e1826f10a22a4c4c0411b838600e408d948118be3d5208dc0170ed2070c01c83690bf20004231880d2c3e0eac60440398072046c3bb40398072046c00b82c919ee20342fc876918122304a9284d305520ee4961827a8593005c1db83b50072203408d85f92aba070c3b495250d961f8431a8505022a50fc1c78d931d02268c9fb8d4718be45fa08dc01702360eac10dd2c30d25046e00b83e707de00e41d583af076217e4aae88e30ed230247189525092a2544413845f0a62046c38382472586005c3b4863305ee48c4247821b05920e3c0e183fb138e27c4abd878b08450fee1c781c3171e351c3c68ba120290f9e01c880d002e0eac1d885f90ed2358201cc0390ef2264496181c30072369c08a80170ed21f821bbc09f0bfe063201cc775002e0eac71885ff1812005c3b4952b1c6217fc0c6811502360eac1d881c3092a00e41174369a8e63a5a154d5391d1e0c3c6d8427b8c6a18cc2ad92030a8102c605886150c2e302a0dbc60506aa2f546188bb9187e0a841bb82f307cd02c66028619185900e601c8a27036e1aa471a40398d3a418a00bc1c3002e315c1f98f55016233dc01c801713221d94a5c8e2117e900e600b83f300721ddc67b425584b625ba01cc0390163005cb2e4039802e0fcc0e1836909da12bc2cc8a8b18ae3d5c01c8c2307f6070c57e8f57045e30347888415154102b689a8cf5214d00e600b83f303860da427684af0b322bf462b8f57132218ac93383fb0161005e0e18017015a00e2075c44321b1035e0118019004209644a84039802e1ddc13d803901d6264467b8765151607346c282a90af218b496185c901ae3cd46db40d78172035c13f8de305b6262caca870122ca10c45248a3d06d9035e05c8d590e061c1c12a825301ae28f451a843114920db2154c6311eea230213dc369002e070c25780eb007218946978a8b19ee3dcc9d18f99154208be6858d3f171d03ae00b81c3015a03ac00b877681d7005c1b48039038613b427486250a1a144c4c8876519ee378c38340ad818e34bc7aa4039802e5a2c01c8629132100e600b968b1a5e070c7aa801706d25a2c0e18039132202b43b3801706d25a2c93380eb03df33dc0e6d591020204a2075c76707f618ac00b83692d1634bc93381c315fa02c69848e431f4d02b64028e9e8073005c1b4968b24ce1d9c0e18fa500722014ac8403999ee564478e8128802f3eb4117801707ee031c05886230b2600e431a91f7261201dcac880eb1f3202b2075c8db2c2227ac40b84e4815b005c545822f0b3203ac7d683f70c4600e405880c707f618c42c985c90b3a0aa201cc017045e0fdc31180c7016200e44749469047a045c43e403981620fdc063822f002e167405681cd0a7e125412a827d007102b605883f7018e08bc00b83fb1f5a03ac056859915160da40e1827b03dd0fee0b7930883df282cb178b8e81d702b4117801707ee031c058862313424c22056c01707ee031c05880ad07f61f3a056c3f7045e188c056822f002e166454583f7018e02c40758707146e0b8416d951d0bee4f9c2ce859303de18c42e482a988f218c41b481c304f60aa43d28bf914c10aa60e189fd171e27d4602900b225a13c4875427b937208ac0bf89fd03021e946ed422ba19a040c86c41efa58610c498481170e520c24034887c82bf39344e340eb815a08bc00b859915160fdc0e1861f0b2618cc31a8707091e0b8416d93e7086e09ec20040ad87ee08bc311822f002e16641fb80c70162187c0758531146e0fdc11780170162166430f80ad01d72a2c7978630815b0fdc11780170b3a031c05885350a621b2c140825500734c2408b80691a2d005e1fb8017051a0a2c25c822f018e099c056869307ee188c05895911ea60254a348f9d0c3e140c1b481c3007203ac46d8a0b13fa351c86640399ea602540588369038618c427295a30af2205c8fb92c306c6282c4fe8a91007103ae7a9807700f201ec29084db0a7618b440292c30386057c075843129b625245d887290b22424433186af18ba12b41158a0b1d2a3bec3a340ad8162005c1fb80c7047901565058c28802f070c1b480b107ee08bc25c82a9038e49143498623015a005c02a813f0206065c1c7929911b6194202ac1c30d2634940cb80550c5a380455540558d26396440282ed11b63cb200bc1c306d2071c80795ed0df607741008017027e19044fe8d4b1852379420286b4802f070c1b481c7201e1bec10095ed03ba0fdc3118693018e02c42cb858b00aa45ac69589dd23ee26ec78d8a0b089e1cb400b842f1a0501560e183690d921a4c058853d0c5a38dc5f58453032e07bc35691bf0d1e0154796891102d60172056c3f70162031c51b83f7045e070c1b480b109720aa40e381c3201e1bec34980c701621b2cb08825504b21be409f8641015a3aa45388c291a0636841c78f4f25ea21acad5835923f1) (q (ReplayFast.packedGroup 6 0x73201ac1ef04fa00d40db8765002e0fac1f88cf705b628dc2fb86252a4a233c14d8c0883df070c01a81b70eca005c0f7832b273507be00b83f119ee00d40db801707d60fc43838765002e08bc0f7862511824b0c28293a10c620a6e239843083df472c80787070eca005c2fa85f70c5218aca1986cb274232d47ca866f0862399c14d95a908160fea01ac1c3002e0fc467b801707d606dc0f7827d006a1d9416d8a37043e005c1988d8f06561d941f583f1103e08bc22588f10e52393c2fd848f1f1d00d62328035031d07be0e181b7002e0fac0f7833108123bf42278d8e8813005c1f581b703de087e08a87652cb507be6d28464836f005c1f8899082c73cac312403980721b2c282862480b7308c60440398ece17dc36540358ece483200bc03900b61c94361801703de0f0401a95832a76192c324951100f201ec355870508121ddc1038781287e06da01ac05b002e07bc01c80c719ee1c9436183c11a92114c0e1867f287e0e3c65696130c96193c10f8267000e024400084630d82058ca428f0b00163d147a49483093600d20b1c1630e05114e06389908813000423195772b063a120f7c01703de070c02d80c700721dd462a84090caa49d41c7843d05ce51ea21ec7011bda1c1a204c03900b607bc063877518aa140c32786930e0e59343808a4f01764bc403684b7004235fc31a41ef87fa00e402d8017051626440e192c324ea0eaca4f81ef15160ee61cf822e83df00e402d8991001633dc0a1c7070e06144c54a863b0c4a18a472c405b80b61ddc0a1405b828600e400b83ef1e7a07bc0a1801707de016c01c87690caa0f9c1dc86232bfd0ee61c781c31de507be0a1801707de00e43b486932bfe4bc41a486348287016c01c80170ed2501c2048143132221240f78c55087a2a2c2cc8f91071e0ee4117443d807210240f78c5518be050c02d8017132221241c781c30ed2501c77184ad1a8e2a841ad917e83df102401c80170ed2095c8a681ee881310240a1805b002e00e40e184e919ee1da4a5c841d01fe514c6f18f751956142c2bc83c11d5e292220ec7691ab21c1c12b8e208813005c01c876900b6050c0e184e903de3c0a0a1c14300720ff4145801704ae1da46ac8cf687cf388446f87068693237c46041238c6a252c31b405b8072016c1a48777068a048c2fc87aa869300e402d80170ef20fbc967957684371da4309405b8072086c406850d0386005c3b4914d1c62016c90a8c6b076e3d4c21e421b843633da090d21524ae04841bb421b8436070c01c80170692264432a8325071e09e420e8d4722490d2601c80170ed20c94383953b1bc63dd42ff870111c6130c2ee8b94864b1da4ac18a0f04ae038210dccf7002e050c1d880392d821da46ac414399ee00e41fe80170ed2073201cc0170072050c10d81c30692266c545822f018e0c941f34349871e12b47a843259dd60c943808703020e569c75b43259cfa3a7210dc143038600e44cd8a8b073e005c39286c307861924325821b0d261a9467b842d018e1dd47cc82e706aa14e462e421b8e4a1b0c1e1821b069210b47cc8539149e01ec03f832486932a2c21c8991056e1dd438385990a72156431b421b8e4a1b0c1e18eeb0caa3e644c88539018e293c3838081279d050e00b81430436070c1a48453071e12b4893869324ea282c20443498386086c0a18039002e0d243498849071e12b41cb4349802e00e40a1821b0692070c229838f095a12e46c74453802e050c1f3c6550d250d260e1869308560e3c2568196868f0f9c1a4834721410f9e854834b2215086e1f3814304350f9e0e181430072005c1f38cf719161a4c4249597071e3cfa1f3c3e7028600e400b8453085612e41c781c31e5a363a229c1430d250f9e0a18039002e070c34984530caa0f9a229c0390286070c349846509da005c215838f08a6065a22fc29726aa20a40fc444b8d9612546c141438386050c01c80170caa0e3c22f844b095a363c1cb84b9258510265ef8409178912e63b483a7273512b65f28bcf06f22f5a225c1432586117c00b814324ea1da425c8039002e117c54581430caa0e3c0e18f1f095a112c55044b99f32547429c8706895b005c0a18655071e117c545803903863c7c6a387691c9e123c22988f0891f18f47c0445f802e050c32a838f038600e40cb8d4708be2f943d28bd688bf070c01c84ed08ca005c0a18655071e065c79284539a8e070c00b8769074e0ea436587290bee26140c085790bee18c4298858b01d5108e072951d10ee03720a1c14308031ddc4c843fb99aa333c2e68cd0872f3b1489242c98c664a1c31b425d996e2d8a0a1c99105520b241cb8a8b1322005c3b492450c6615e40a1825d275a1b2a12ec99105920e5c00b803904ba3aec922863302862a2c2bc848f07f60e3c0e187690d920eb4156951f0c3634dc96792030a824824448912e87f7491417b8632872f070c01c839707cf0e3c79243978072005c1cb830707ce25141e1425d8592264420082a91516264401c80171d76070c3b4811b118221dc383870304ba157c211838f19820fea211c39705464daa200c2c9038600e478d43e7838611944c8861f0c650b2600b83a9074e070c01c876913220aa424a811b0d96137429888270c66091c1648a8b0af2050c9f39399077234dc4f88b8f0f1a30ba1dcc1c31e3e) (ReplayFast.packedGroup 6 0x1ac71740f38d860a4419a899a80eb049400186c10e461c94325864f2586040c03a80f30e02293c6478247096e17240ae80c7279e15040e3d2450c6105760018701149e323c03d806d048e193c09292c30c961f946be8017038e057414583f924ea0b920aed2c30002118c36085190c4a20340e7862b237a49d407188d481e7005c0018725020635f419d812525860c840ae83ed0eea1664577800108c61c7432480f323960e7c4c08c3282bb000c08183210e4a193c3258075000604949618255075649d40ae425587f251d421841c78006193c09292c30c961f946be81c705165b0443283b8838f000423186c10a3a086473583ab038d086600084630d821474950812d1ed9073e1fc81c78f5e10c20aec22f2aaa0e7a092c003002e040c09283311afa029400084630e461924137815d0e02323c2d1415d8002118c190898082b73d2478a8007000200dc6aa87bb1022285c4554125802e000c08187250c9e192c03a81250e02323c485899107da0d42092c003020635f4052800108c61924190898104dd040e61e800281df3d440ad8f148113063c5c789fd011102ae4ed87068007070c0014035a48a18ba001c03500061d8c7bd4099985e101c5f8405780ae2182031c16b0b7e32842a04003895a005c28580ab039e1b3c0018099248a018a04cc81f023e065c31685bd082a3e8a031c81f023e065c31885390a7a1374a8f81c7201e040c031813f091e3682001c0ab259e142c001862d002e02ac0e786cf07da12b4239942f06560c8c0cb8415038e040c09f8c1f01322aac1bc82a081334b0c07987068007073c00b80ab07da00d492286310006137401d4003839e02ac25692450c6214f429c853f0a16148400b86cf00960fb401a821909ba547c24a80ef01320aec544812502ba0cc409a859d0b2625bca19825b192a3ad40d980030c82590a0aec0ef038e04fc807815d1e2e190425588ff0df608945368880824b125404c853d0a7e012c2cc8597100a162c1cd91b3024a095210cc0170156073c36783ed095a11941988d8f1c9e13420e7c0ab259e073a108c25f0861073e00b80ab07da142c2568035039e18a410883e701821f2c061802100ee00ec10c85c32866053210cc2bf0efa566450588db2c8500ee01d8c068423142c0e7862d095a005c31480ab07da0844195942e842316a401a83c5002e0c4c239942f060a0c8c0cb8219042216f40a6813f1c863e7a108c61b042210c210cc3fb0f4a0de45ef4211992e10fc3ec91c11a7a051c1a58f1705663b420e7c0170156073c195939b0ee9073e01a95ff006a12b428581cf002e047c0cb8bff29b62af403e807711b63b4a0e7c50b258602ac00b8035095a142c3ba83ed078a0c4c0e7842f04321c9c2fa86310a42036c2bf857d0b22162c1c0813f07f61d243a281971b420cbc1248663072a01fc03486ab042200b210cc3c5006a12b4055801707da142c3ba81cf085e108c39483230431108e00b8313248a18c42908381180e30746944381887e1f648e0897b248e06c465390088433065c00b8219248a18c406d8381027e1d241fdcaad171d0e0618283030b2e2fac75189350a6a28a210cc017062647044bd81b1201208643188521194e015c21f42198bee270475441cf802e00d43ba83ed062610c41a094330bea18c42c8858b027e0fec0e782e7180e2ebc80741cf802e0fb421883c5039e0cbc1c0835d0cc608640e387070c820b2c5f88c19180a3bd45da42198a6a157c2b086750d560b9438141cf85fe0cec1b681cf245208dc4ce821887f704fc2908c97087e259c3ec87df094e47044bd8d3d10d206c40a3900924c203a429a81c7088613c42a940ab806a005c1fc8301285e02aa131c4dd0a1902ae01a80ab07f2005c13185932339098e117803504c62194055881f0a16005c1fc8301095a38fc2118ec31c760fec6cf4423895a00d413180170a160fe41808e3f0752112a131c0ab103e12b401a83f904c6233c28d4263815612b440f8017066200d41fc822f1e3e4674727859311e23e145a4812c8157005c01a83f9060250bc28584ad006a0fe432a80ab119e098cb3285fa84c7005c1808e3f19ee1b2c13184228bf7146c1fc4547975e2f1a28dc22f0f92186a055c50b006a0fe432a96650a1612b401a83f90caa005c1808e3f045e02ac57f862b0a1b367c22540ab802e4674055822b8bea1892055cc9708ca23c4061880903362014acc822b0155142e2868991002e4bc431a84d30a160fb42568693069232744608f6b1c920cac1918f248a1b142c00b899107da12b401a83c50a1a207c3498017248a11cc31a843506a2137430d8bbf0f162ab2286c9910a16005c1f684ad006a57fc00b84730a1a10d408f8f248a1b1a4c00b924508e618d421a95a917d2186c26ec53d09b9142e4c88505a48a18ca26ec5392a3e1c1a26dc5c3233912e65008546895b12b42fc801709720fb40c744b9897200d473592c2897312b400b91cb07da2642256c4ad25861dd44c844ad806a1dd4735449b9c6a18fc34a44978842106c6b342c996ba0b22247c4c316c5114e57186ca887f325c43091c08813197424b84b70e090fee364862b0a72146c096429b8d8e10fa12ec62b1b5907560ea821683df16f412e41b7860a0bfc388861b009a2d944364035802e0fc401a828b050a06dc67b87651ab2))) (q (ReplayFast.packedGroup 6 0x12e47f741a18b3251ca0cfc19f020a000423186c10b3204d4742820b28da332a0cfc1050002118c3608d490b32285474294d712190516082814504f622544cd81658bb6058e2fc858d29c10516082874d0e4a19243278163020a1d3482d88c9020a130c361800b0bca0514967861d0c6218cc48681d1293e03d404791ef24ea0fda0a2c105098651a4a6b8c83121a1c1c739941d017a3d9401084b929620e7a085c243066d04163a98105021504c67a28f551dae194c7b8410b8ea618ec08581250e3a05bca5d8e970e9e17e43bb880d166604c447183d0824b045438e83451d2d042e3a9863b024a040c1989157021603444cb80011ed2129c3a782490cee05bc23187230d861c94325883d0256031c967861f07e60f0c21583ff014a18cc2d485591a2639dc6bc8cbf1c5504ae3a78249107a0cc48ab801b02de051497483fd06423bac0b2941b0255049638e8e970c7605bc3a7819b02d204920cdc513020251a41e84169818e3cf41988776824b242c3a7863b1f8a1b0c392816907823cc44fe9267024a03fc31d874f147a1b0c39283c11f8a05bc00084630e4651a4a6b80c32956506c5208f59274e133c1cf84b91cbe3f5a0b4c74f049205bc00084630e461c9419892e91c0e20f47ac83fd1dd610ac0b2949f147a02f45209542820b479c03d8067020a0c7c3a74163933e0cec0b1833882cb1d3c0948e7282c70a340fb414591ea0ff209bc7250c92193c53a8a3a825739cc17641258d861c1c1478e73018504867aa8f3103323c22081cf551dae067479840d19dae3db40cf8f3081571c1c73940898006005c01c80ab0112034426d865524f9022600b8003015600e404480d18eee03443b2804d103e047c2748339275e1c9c181830517fe05345b2862900ee30e476740d18eca207c276408981a206448e5881f1b4d00e60018017007202ac08180890602566c1e096730126514c20e4089807202ac081801700061ddc3b29407011203fc79a95912972514c16d827f1bc63dd490284d508e650bc2188303126206dc30d89630a5e397c8c740898e0e005c05587650072388408095910a224cbc07082530ac6156c05b800317c6040c03a84e924ce04d43188473262e253c044806b0d561c0a081c0170006034419283010caa1c1ca9d828905c24f840f940d181221d940c7818b1efa17fc182833d0512388c3834089802e000c5f181351d92166c918832d028a0a3c049896e80eb0404289959080b73dbc79981a11ead00e6001801700ea13b42578593233a000c3bb8075011202ac9618003002e13b409b84af0b2650ccac583970b321d94218805b055e00e2044c00300ea12bc27680170156164c09b94330112525c1ca408980060ae203ac0ab00ea022400185f9002e0344b38923481a31d942fc95b681770b8409b8e448157000c20040758206005c00180ab0eea369c08a8089017603442fe86290c5650cc97d8121045e126c65c807482431dd4b238da7026e00ecac5878e80eb01d401d4103800602247568447007503460c79417246902ee090821e81571de44c8408983222d8203ace350c7a4a9202dcafd1e22083202acb8f14ce19ec535403bad1a44d2001c1c300061c8c39286490c96005c01d80550d261a9467b80c707da016c367867f00ea315496180ab066216649228f4b011102ae39280ab18b65af2055c6490c961a943618207040202ac1af836113e502ae0008463127a2bbc040807d152d01d6324864b0d4a1a4c00084630e461c9438e92a11ee203447b68f310c16066c7848335130226ac60f8e8280b7005c001805519ee0fb406386490c961a94349803b00b6472c961899b099e55d421783310b3218b41738aef259e159c62e820080ab00ec001801700aa040c75c83ed018e1b04361805b2396266c198812b014203e42678de705ca5554b16405b912a31bc2e940558076000c36086c30e4a005c02d8d7d00aa0a2cb6080bb0f960fe44328ec30042541ca58833b0ba605942678c552a12499c21585410c690156001805b1afa00ec00084630d821b0c00b805500ea04ac05a81250a32203431280a11d8602ac22c412581e6028425d8ec281e720342fc858d2c3e302205ac1650256013400084630d821b0c17182db172a02d428c8163101a02ac07180a0816b158caaa880d2a1501d602a804d0e4a266c1378c5b067620340b48e4480b700ec00181ef0ba6016c03a80b518aa1c1a05ac12b016a02dc31280ab0e061e5438340ab8c4e55d203ac03b000607bc31d405b8076000c360801700b603cc4cd83f90256249c26787071dd6555202dc003007607bc2e985f90b1a016c31d40558e461c9438e821910fe26aa01dc00300ea1a4c67b80c70076015418b95c880ab005c01d8331000601d467b80c70c92192c352869301564b0c2c6899b0d9e31541cf820700a900ee00b800300ea33dc1f680c70d26049417380ab2586163415b839f04aa3ae467b80c70002118c3608519248a00ea12accf7018e4b3c9554125a8f6000a055c0750eea33da03ac003002e049403a83310156031c3ba92c30b1a266c62a8a4f087a10bc35340ab802e01d4198812500061b0c055824500160954137828b2d8203fc1fc82e5085a3b0a137c00108c61b0428c880d13350956001800b258616344cd81cf85163152055c075000602ac381415d80da) (q (ReplayFast.packedGroup 6 0x3440828107029e2344b53894304ba3f7a082c7770c92192c380814502a204141ec93d306d6064a092c0ab014a178c01a948502ee00444878294814b00d4055817725d600443bb82450002118c360944d024a1464a40814f05ca236c0528fdf2605049601a80ab02ee4bac0088777048a1d342898701249a236c50c40c9848a5af4ad6801912b100d60088dbf01561d3438180c90002118c01a8e85097e39e4008877901a21f8c098862d00120492098c703143100d60088dbf00221b0c06480350a260a4c055874d032a04c20a8c64903de2e5a092d391174904165868b1b162a51dc2a88ff0819304140558751006a12fc38180110d862dc4149819502d100d605585db015600d43a882070e0e00443bb80d10c96193459f80c9294a479409e8b8c8193032401ac7070156130c48440118156000423186c10e3a00d4008815102e204947428e79289a0c841458a7f1d7d04960088151015605c401a85db078a19243ba8163097e0c840a781d10ea20134a5d839f254231a40924163806a1dd40088151015605c40b1875114fe52ec95085e303a22a2c1cf84831ed9058e32580ab006a1dd400881510f9605c4068864909864a5c7b68d431806246c3ae8c1082a300d4005405f8c92193c1468150802302ac02f84bf006a176c3ba81050e061d440bb801102ce192c3268b3f0279017e0b18105006a00042318e850d821dd43a8800b2976017a0b1c0351ed9054619a81fa820b3294055405fa5420dc201ac0ab0b32017c01a815102c500d602f875100be02ac0828035033e1634961419f8156017c2618725020a0cec0b185db13aa02940cf85e50c3e0744716419f833e02aa082c6490c961a0412187071a0900d605585db02c6091c02f89d50e4a0cec06880352586041406393cf121a071a082d2c30e3a04dc1fb828b05b610ac12e934d1b52041201ac0ab0bb6058c123805f0e4a0cec36180a5036e031c1f983c3279e243401a41b793aa130c0cfc0d10bca1e1463f4163a8f6017e05580d10c92192c32681770e9a067c02f8163097e00442ed8f67167e21040db874d0e06059c2c692c31159058e055874d033e0344324870103de058c5cb41ef8002118c4c04125948629e45338a530c42288202fc0ab0e9a192c326805f0bb62cfc42084bf033e05dc0088f6701a2192409281b7829e0134499892f000e1f9c1fa83931e250496055874d00be04940cf81698002118c3618649052234820b3c0d102cd04963918b670a261f2c381405f8c96193405585db167e1d34380819f01a20494441805f02ce285c3d38b9c82cf2e340b1cc1f13310496055874d01931c04068800108c619241038981172d02ae05587528087010c55380c8815718ec09294bb01561d3c19087371ea904ae7a28981070a0332092c63b01563f140b381251eaa1ddc14a86c30e4a058a092c16f066204e400d81671f8a1b0c3a7832104920f4414888010256491441e83f30caa18d2055c63b015652ec7e2812512160a5400084630d8214640688b4f15be110474382711dad04c614a80010c9204c2055c0d10156242c0b486c30e4a0f043bb863b1f8a0a540d0c00108c61b0428c8b4f27de3a1a0b4c90b0002118c36080ab0a3218ec7e280d10c920cc458a8b4f171211040f28adf018e04aa055c63b12161d3c055816f01a205a44948757171a0344543419f8002118c391871d0c9209041978cc8833701b40338568832b0004231864f048255120b3c74f02de1c740cd8e9682cb0a543618725242205140b1c3c112a9051614a800108c61b0428c86491d0e3de45a88b0d03ca2b62055c0ff0155010e02480431dfd048600084a5094e3fb202fc71d009e2a9c1b0805e820b32bc02f40d18386192c3268105024205142ed8b3f0b321de40b880d1097e058c1908107063a1d447e2816482c7192c3268105024205140b185db167e068406887230e4a1c74324864f15ea06542cc877902e212fc4b98fc5002205920b1c145024204142cc8e3928de1524082812101a2192c3268b3f028a166471c946f009e1de40b182890642059600084630c92192c7b68f55142e26043b88eb282c704840a2810501a2166471c809102021b0c8f78fc51b7d05160908105028a0684198816301a105160828121028a513c64383eb1ef90516090810501a2176c0a2833102c729fc190947a828b048408280d10b321dd49508a8b0c6214e41cf8e411ed90486068814504f6128c090415186421d420a2c00b028a266c0b28104828b041406884bf18aa52547cb80c70bca2e8a068c1050bb6034209eca17143200243cf8ec081a3192c3268105167e03443a881451f8a1c040008463006e1b043279575000e058c28c81a1066226dc081877728ae228c2cc8f67121a37f40db8f611e2a3bb40a8852308fa04f4a604163833e051606881af028a09ec44a8163133505160688751020a051400581050bf2472c318863324ea354a0a2c70102423d944418145121a18c431b92c327ba499c1cf84b8828b1b0c38e949f19ce0d849ee82c081a304143a6905b020a05140cf81a102e2130c3a687250c92193caba8599026a03443ba88a3121a18dc96181670e0e07bc19b8dfd14ea3c0416d81f30c7e3db20f9c64b145e290c4d38a6b0932258a0f7c3ab031600646084167820a00243a6816727f610ec15041b78162) (ReplayFast.packedGroup 6 0x2bc76b80bb8352000c7aa40b3806a002c33b801128de4a8460180c70186563440287050d9a183c531405580aa3dc2031c03528de202495080c7180501560088043006a002c02a8cb9016a018c3ca87750c4e300a02ac03500163dc402180b304861924008864b098652fc00080b51eca13bc64780350d861c9438e805512ea0a4456c836900060cda02ac0630022192c32486a50d8251bc02a80c3018e0dc205ac0351ed902ce00885d0815f2d4c0088b5680ab00d4950800108c63a14a0e80ff00c61c12021c5d3006b010c6998034808700d403380190086031c02a85990c3e02ca02ac0350022010c3bb800300a9010e05a80350032010ca4180ae816b00d40088943127e1e5c49440af806a00440018103015717e4471405599f200440ae8051009a19243258921127e24bc499867b015d010e008803502ba02ac00180550b32010c0b1405580220574028804d0c92192c67c890b1486015405740b3a3d232c2031c011160d00d601a8777020a02d4a428011002e04c403193f3006a02ccaab8f0a816b04c4082806327e600d43929557067102ce00880f280c700d43bb80bb020a02cc2cc803501da034c031880b0b32018c324864f27aa00443258a1f15de2e7c10093a3016a09a45818eb71e92081459740bb8262041400880b3006a1c94324864f002e041c19b93d51016040c063880d017633da083c0350eee034e08280b31f8a04c40838035024202cc0b78fc50262004401a8105052a51bc28980d30c4a1e043158f9a82672b7c1e48b3a826300d43bb80ed00221c0467b40b3806a1ddc08280350086004439280b306721a0478580f3962a2c7c3cb8b1c8167041405980f2810b041c0424121848a004439293e12b4e236c4c840f3820a00d402180ed01570044090404380221c94324864f002e09ec9ea833c806b070c0828d7d0022000c076800108c6192401a80ab0b32010a031c0110002118c324804395de26045cc4035820a03b409a80430b1a018c96185f9020e0eec6be80f30c6618d42af863b0bba21fc18e803481e70414059c1070c76021625f892a80c74b0c00886928087010c0828135039e041c00886c10e461c9438e863b0c463434b5388d70b7a018a021c105026a073c008800301da00042318137008603cc00084630d861c941fe8ec318b604c449e4043826a04140088003026e073c000846301e603b40828d7d0022000c09b82db016604d40e78eab05c2099c1dd88410086000401b863b1056055c0b58177000e216c09980850f7104de0088a1f267d04d6008800301da0486380813681db04140088a9300fe48dc3258649020a004409a8777152612dc03f8321191e048435286c30e4a242c31d81450782050c9f78fd71fa63cdc0768103034103b6ac6886509ce187477c89f901d9050e361872507821ddc485814302a2040c5c884491ea9054639286490c9e4f540698336828700445c780171da9034e16d86c30e4a0f043bb80112b163d544c892c3293e0d7c0694135820a0044549807f00f60c841238649191e00042318003246e35f44858b8f171218ec0558143018e3ae43118adf169e3f0422081e5162a0fb409a82e506f22ca46f391cb11a9050e0828011152601fc91b8c8f00060c844858b9100222652082c10502a21ddc00880030e06298c0e18f70820b058c0828143002219243258f290d490516a37814482571b0c147800108c619240954145966620320a1c011028a056a082c1c3020a1ddc0088c3d0022000c324864b0d4a04de5318f70820b18ec0a18175020a32dc09b94190e0904de00893411c5d041609b863b02860044324864b0d4a0594082820f1b8d041639286490c9e04140fd41438286058a0b2c0110d861c9419e828f002e298c7dc8fdd1f064f4c1358ad282c700440adc70319ed050e09b863b0022192432584c3297e36fa09bc1370022000c0088a1f0e064cfa09bc0110c76130c71782430c961924a5f80110c96192435286c3026e26440a1829082a30044324864b0d4a1c1c54a807900fa07040a2c0110c96192409ecc3d0d4904c612280110e461c9438e93d9279e235a082c1950671034e1cf80d19cbe2b341e68ab8815709149f340a587aa05ca008c1c3002100d6420803501de3d440ad8f44806b00d411a82291f1100d67e582271f4100460528035002202ac06887250c92192c32787510cee0c84082804b121a034c19b93d51666176c48d8929124224cc27f891c81a70414034801b027200d4a4280a5020a004406880d2820b00d405287510156130c4ea8011020a1c9419c833702e23c02082c0ab0bca00d4a4280a50ea20c8405584c313aa00443bb80d1172a320c0b28f0b163e0dac0a240a5806a004405580d102ee1ddc0528105029d0296055874d0e0202947e280110eee0344543815081932a6c3cf8a70814b002c01a86490c9e004439280a5067a4f54055817701a2000423186c1019204c428c40c9806a0044055817701a20324098c14f024b1ddc082c9290f3e250a064c0ab0e9a192c32780a50706515c00880351d2205dc3bb80c903a219344868493020a0b64033800108c6219c06887010c96189495f813d090d0416055874d0c96193c1c19457006a09140bb80d1099629cc3258a17126503262f180aa814b002c01a80ab0e9a05dc97580a5024a0324a4280110eee))))) (q (q (q (ReplayFast.packedGroup 6 0xc545f88bb50ef6132c6128b6b0eee1dd426183ed0c3e19dc5e98633115e09145ef44cb8ef61a6c5b584c38eea187c0d78632897f18143ba80b0862b2dac6158bb515861dd43898c270c8e1b9c311861f180a0c5460c41eb885e07aa0fac02d08e207d225dcb4d166a061455d44ad86560512254c53904d5129e41f8f04894b57c4478436b87be0f641b58b1e89471cfc24a449b89a623040ea834b28a512663cf8acc892b1bac102866a89271d0449c448fa3f603e406e853f2ce9121e08b86b6863b3f6c18e41a183420552241c57904d10236201808d15c10f961ec83e510621afa240c55b160111ce0e18088888313342f943bf8b6a002218dc97f1f0d06ae46084d30175065e34693250b761d3a08ec68b0ce6515492d410789e60efa072c155023a110202bce131696120c70f80e519e630040e180571a5a041c7088f07090249d46dc818f1462101c262877280af2d2c6008313258610b42178057020f1e7c9228e1c80af36e41e58d712d42211c3fe87f3113e05fc1ff8e111e0e5adcaf487d3037206ec02b8ca681cb03942398e1d0532065c38992c31c2e041c6b88431261a322c6968c8110963c3a083c655020e36e20cbce130f4a386a083c48119e603943b187770eea0f1430284831c3e070c961858d1802286c32f8e1525860e645a581cd2772200c0bf8e05108e15b4315889f0fe638442f7810703561ac42b98719024e0cf40db81971a5a0c6c3bf44838f26384a240ce1d08e71e7c70940e59c321e9c709409b9b3e026c072446d88a64caa235c4050a49114e57d870d248a2bec5788af925860ffc55984530f3e2c143ba87770c0a4b3c57984c9150a28c445092bb15da4b441f88ad088b3040c3a94445a8061114223911284ef09dc5a3445383060614559444b84b238a2082c277168e04146ef444992fe0db2221c0bb0e0d1106267944706710d9ead783672b160cda01ac6450e6600d221fcec7041a14cc96a443d80c61d4a21dc90103dd108e62485e119fd107e3bb832f0cc5026e04d8150883b258461b8c84844b49840dc41cd839a5932023d0d121b21d0c3a9837306be0d641ae845102d2432402390d3044a1efa20ac6470dd61f02203c3cb2c3510060c08a0c82630fdc09883f887f73b2c0a843f5830a476a15ec18103062fea000c00105790f9e00084dc87ab000426d421b8002086a06bc00101ad01d6000807487a300044c543c98002114a1ddc00109e90d260008348877300047ae41cd80020732164c0010591098e000826287470004225429b80020a6a01cc0010071022600080888237000408d40e78002039a1cfc0011e410e6e0008f34847b000411e439780023c8a1cac0011dcd0e4e0008ef6870b000439a438180023aba1bdc0010a2d08ee000823a86e3000479343698002507a1b0c0012d610d460008c9c869700046f143458002388219ec00128610cb60008c7684670004119432580021992190c0010f550c7e00086c4863b0004a6d431780025642153c001054d0bde0008a3685b3000429642c1800257fa15dc00106f50ade00083a28563000473042af800237da140c00105010ab60008e4e852b00046d240bf800202fa149c00119290a460008668851f000440f41e38002078a144c0012a3909ee000847284e3000424a426f80024a12135c001082909a600091f681170004045425d8002353212ac00111bd091e0008656848b000417b42418002575211bc0012d8d08d600095b68453000493b42278002481a110c0012a55087e000963684330004b18421780025ab2107c0012409083600093a084170004ab04207800255b2100c00123bd07ce000952483df00048ce41d5800252e20e8c0012611073e00085b6836f0004a6941a9800250ba0d0c0012819067e0009406832b0004a194193800245320bac0012731038600080e082e700043fc416b800223720b4c0011f19045e000811682cf00049014165800248c20b1c001242905760008f8a82b700043f0415180021b2a0a2c0010e5102bea6b80ae828712f42e4413d80021d9469c413789da535c82b41358206416a005c257001504c612982db1c1a4e8a095c2ff06d902be057861a8243060447c411fa1a6435c2789008820f59ac4e2410583022822081c00102de4c6c39440f3975655a2077d2750e1503b68fd800101f20ac2069c2e72b36389a063c9b908b23ad205dc001138102d6000941f086902ce1f1959e815f054c758815480c7000408f405f956e085a02ac2ad03a9010e62b8a9c806f26cc19c40358e82234a008c55d12ed002e3b48986800f107c5154001838600d4008800108c61924325864f000e01ac027805102ba3db450b8f7114d62a0472b81f7018e2a3c30b8932800f00d4000846300aa3a1473c8101008612fc27380110d82192c32680631ee212a40058171197251bc04185a9000e38e453196bb1efe3d8422a846b10b2218c2408a17046e0c740954007808600d4000846300aa3a1425f8e790202002c0b880830442004465c80631ee212a427380370d821924325864d00be1b3472b846d10be229434380af14c624b4b5d8f7f1ec2285c2de845510ae001c0779314815f004400140638022010c324864b191e04f2005c0350015015601a80b500aa002c00880010166018c76b84f7017602ba059c055016a010c00880b31a86) (q (ReplayFast.packedGroup 6 0xdcc15d80432cb21dd430282250682236c1ae81b70ae60e246a08cfd2ab2211c0f487b321910e261cc8a4d02fe1a0c1a682f511420c5495d8802844b0e6409985a90c66596452692c30386063c0bf84310cb60e24b0885750be2486c3fb822480870aec0999245073205fc09881c3031e010c9d3838902fe0ae463388f91dc90e2615c8d88857704cc92285a9073205fc09880b9031e070c3b184b300860e241c1874d0eea0e640c7858b0576101a021c04307e6433a259c1770c664b0c31887632cb21dd4259858b036d12ce21894df25d60004b3f40b9826649142d483990c6604c431887630ea61d4400480b92cb21dd4526860520f6162c0a282f113a6294c73d907504e51256548900e817349141cc813302fe4b3c09981310ec616a418e81c3031e02e409981310ea641ec24a40b9831e16a416080b8892b04cc0e18763070a0b0423284ed0b160cf41f943159a36354446d8cc685730f2c0bf96a123ba0dfa099c315167604cc58a82f52c560ae4561840516de3b6c3028f0d16762dec4fe89ce8267596418a8b3b15be093c09982b9158610145b79245259e2dec4fe89cd169d120607290a6862b491418a439f860e05aa18ac31517261954594839f171e0de415c83151726070c5618763258618c40d096510ec61ddc98683e7055e0e3c78f439f85722dbc5618141259e2d3c6458adf0dbe2dec264831517261d7c0e1876324ea0c7407782cd0f9a2e2c38982e721450c5615c877b0c650ae615c8b9318560ae4446905b0ec615e40d786770bb6029415c8b9308261c4c5c580631ced0ae6314862d16be4b3c5a784c709060bc40e18b7b05721bcc3ba877725860b5430283a707fe2c544fe8a2d16750ae65bd8b5f014a2e344ef85670dc60ae4077818f13fa435a15cc40f019e14a4439887b23561ed49d485b11676322c56f4131802e5964922813113fa063c0e180a50006433c1ef840718e904c698680168173426c8048a2517b602a40a08d74814b02943958131017202c405286f3158618a43158009181e1b8c15c8c0509721b4418a88db274e1d3c5e28bd30cee0b441ed86fd119a232c40a82152d5e2fc4b0a8bb4862b02e40588ac3002e0b3e2bd8194857304c497880b981720b3c4fe8bf1183202c4561813111b62f1415c86ba859f029439586550161086e2ed80088163029439580a50de62b0c0588c2d062a2fc46459275176a33c45e282e7073e306410d875f07be0b3c38a881c873f029437286f3158618ac9788c0f0ace12e460284c71f663ebc6a24315816230b45ef80a50de60e643b087a3171e0c54314862b25e230540048c0f097230143a0874f0dc6131c36886771dba309c961868d0862309432283611bea2ed21b0d6110bee1dd218ac399158630644fe87c50573211c44f924f04374b3c6024131816230b205cc72b014902c63ce80a5838602e45da8099185e1d946148ac312c6022432f8c2502621ddc6168315014a2f7c32a88db17e22f143db8bd3063a141a052c1c318522b0c04481310eee30b418a8c15013230bc4b1865f184a1cbc32292c307fe02e45da821b17e2578417c8575014a3064058825d852a499a10dc1c318522b0c04481310eee30b418a8c150e820d0404c8c2f25860ffc05c8bb50eca49d45e2824d059a0974467807304360544613839f0766125404586770e9d09760e18c29158602240988777185a258c32f8c2501722ed41ef8c0501625abcaad883a826302646178c2903862b0c04492c301722ed40988bf10caa0ea493a8bdf178a097461683fd0eb60c540f78c150ae61d0415c8c2700e616b46028ee111110ae605c8bb5059a093404c8c2f12c630a432f8c250db24b0c1ff876524da13140a8425d81722ed404c8c2f185249d45e282cd049a19545ef8713261a309c41c8bd2826330a40e18ac3011202e41cc83f907e61dd40988bdf04730d840d2c58b274d04c60e18c291586022405c839907f21c4c61387750c0a0fcc04c8c2f25860ffc5da83df0eca0be47af8845256e04c40a2823b064619dc82d8c1513a63d8c60c862b181d04c630283990ae617d460c89fd0d0502e60e18c29158602242618481183202e49228c2c8173130c2408c19013230bc61492c303861d944b1876b0262073405c8ba704ba081c11e834b08621c0c55482b882632b0c1f1876b0986305404c8c2f1852120460c862b181e070c11c8c2708f6258c32f8c2502621c0433b85951ec644e445a84b30f62581c25f883a82632b0c1f1876b0986305404c8c2f1852120460c862b181e070c11c8c2708f64b0c3b2865d227212cc0d282ad0262081c1f58e4303a104c61fb8131274e10c2259d2c30eca17dc2fa8163041a10c419e83f6847318ac411869109d6230c580823905c612cc65186710fda09f413f8fa48903305404c8c2f12c630a432f8c250eca2b0c2f48631099630b41f1872f2482301424d84810775132e04c8c2f25860ffc56187770eea322cb2c83c50c0a2fc44f78bd2898702646178c290eca18b418a8c2d0eea596482d8487079f018c7a14315985202646178629183216a4b1084cd12c6197c61292c307fe2b0c1f186d50c2220ec40788eb17e24adc2ed8245035e10b41a78bdf0cee2f143e88c2681330c545b5877707e22f4c6458bf10eea18143bd80991586188c30f8c05079e306218acc2b1852) (ReplayFast.packedGroup 6 0x47a42348f1a871b01a403584bd0eee0eac1d383a909860e343ba87630ea6162c0a244c38caa031c164446b80d2019c035806d08d512f600b80de8363428482881b1219112e64bc8989059a26ba25ac25305b643ca092c1251471124e3c980a4841310b410441e783ce124c1e38a12853b0a744d7449387ba079a01fc03f0f3a124a064cc4f019112ce3cf80a4892729e452585cd1545122e02b895702822762244c7a70f2229f2242c485136900fe538803f15351216547820513d111f6522879d14950fbe52c879d14bd087e21583ee8413082410f446b98f20292234c06700d63b2c4f682e487eb18341fa412b809e0134095445b849a22f21f8cfdf0f262aba01ec79900790fbe18389c886bf15e466c412588f62a3a06fcd3301be049210bc76302f21dd206fc45b003600648f68903078a116c1af894300d2019c00f804b009a01ac03683ad08d224fc1f8867d090a0fbc48b83f305ea085c217846d1db62b8430288471252227c3d3893701be39b44b3846b124a06148ea8a85069a11f2235d5ef126618a4315892108f6247210bc91712060f1422d8051128e10dc12981c512661ce437388c5124a085c48e847b1242176c2e743ef88b60d7c4a183ef085211aa242c06700da01a4035867d00960134489838d150511ae483806700960134035846d05ca0b3415f43f187e2240a095c38302550fc61af894307da245c1f88907049e0f1422d83ff0ec624a43d382d50eea051430285730bea24940c29645234911a63d2892888b7240c1af894300960134699861b015702ac3ba43ad80a2012c026898c86bf1e7c49441e386be078a1d2c21b0ea50e26345867286f30de41ba815e86cb0bc40a24363a5be1d7c264824d24950cb61668ae4862b0b44236430b865a4cba13bc3cd07c62c8a12cc9310289091e3a582471a5e2d12123c3cd07ba34bc58541e793a20f344df41dd836e1d4a0d5c4b50b2a1d3a0cdd2c30eca06ac9e241799d8e51d410682db1186459c26088e082bf005c58e4129830a15d417c841709261dbc34140db830a2a1496383a4818f00a406380a50d12031c0528763016a09ec3ba81c30052188c112924501b618b42418567097204a41e581438f4e2fda094d13b0646416c00140db886a2fa486887931411031e3b180b504f6070c1129245018e04a431684350286036c23590d1081a104c6b74143886a070c4fc8e2521a104a606380b5248a18d424181290262122c82d412980521dd43119245018e070c11287a71eee159c86b89dd080e03ac2ed8002818f04cc3b180b504f6070c1129245025218b421a80c6825304cc05a92450c6a043e24187a705a9036e0bf81811bf1031e37b90d10f2609da05ac1430eee08943ba83f30386188c2bc8763016a176c2a4905b035e121c2d180630b92115c25e81e70c5a14d429f853b14ae296c06d861b04b202944a4815e816b005c0998a0b00531dd43118225248a15e43b180b50c6a120c3bb92c3039a070c08783f3005215dc46d830b036e0d8c04d905b002e031c14082f72a161c0c383894d0982066c2b4802d00f21aac2388662818f491431184830eee4b0c01488db08a61d8c2bc81b720b6026c1b283f3039a031c00f845b0b9217642ee8b9503b9031e922862309061ddc961802911b6114c09987630af206dc82d809b06ca0fcc0e684e5048e1c04383812905c2270c2e480eb13e2214c25d81790b3a0c5406389670c8213c4810431595960df455a42478c461d8c72181d108d20b8c0eed5ed03ba1df455c8acb1b1a2ad2014c02913d613943b98430821f0eb4191905a816b08943b1862d016a01440b38485091216ec2e38247075a005c0878923038612ca087c225016a1d8c0b384890a760544028810e848f15e432f817320b5043e3b1827b0616112cb2e40db886a10dc06d8948816b15e43b181450c5a0c541d68017248a08941c485790b521d8c0e186f7048e172414780b521060014868914904ee043c3c68d56848f0eb43bb82250eea18b400b8133038616f425985970b0615e43b183f301ae091c3d2893e89671d8c21a83e70c350eb6379847305a90e26052862d062a005c4178ace865b11c422543158af21d8c2ed85c903ab018c82d40db83aa036a15dd2c7150902e699d80b906ca133a112c777028e120c1d392c2828f49143b1863502860c3c1868777075a0fbc1d38147044a09bc104887c844b0eb41868693065a2eec08d41478a9221f40a841438af21d8c0a240b98af2167a021c399031e02e40e181330ec6101c02185db0ea60c8c0d44043826602e4b2c804302fe324c6cc8847113e4b3c731924f00ad02e61cc8f0d008f011c1cc8edb0c0a04cc0e1804302fe1d8c0c7840721a20fcc21a84312c22121c26280b91a823af468d40b982fe5564423889f0ffa4b3c2f781b91cc604ec2ed862d0af206bc0a18866808f0e6476d8763090e0d040998a4d0386010c0a3818f008e02e472986bb11320c520a3c5e901730e6476d8763090e070c021813323960e64526804710364cdc6a08d3b05e20902023c17f20e643441a086050732211c2b687f30ffa21343e981bb037203a427c81470fd61fa443787d7008e10dc14c94090a4218dc31a824106b2416a023d07300661d0c3b587630ef61ea460f8046808704cc0bf83990ec616a4922818f0c661dec96181c30172))) (q (ReplayFast.packedGroup 6 0xd46868819921050cde0e78964854f18cc31a85c70a8103ee07d82a6811b131c06786f104a21d8416686df278e0234410871707210c460c7840685db44d4941912485d308b42498ace85630be41ce4275ab361d94006822104ea0ac2172d2c301920a5216bc57920b6040c377422d814a1264052822d15920b94052822d15921dd49228ac1259e2aec96187770b1a00a455f92df114246dc44d85750c621d7c3b283c507fe2b1416b8713158e1cf417481450afa162c2bf875306e60bb4185c2cb08a10bb641f811b10ee0ea414e827307e50ba617882d5093e2ad2042c74f0ea21c04042870285cb037c3d28aca85af2b2c15bc7a50149006600c830a84b3006412c41f5803207d2151c019094d0a7600c844a8523006421d427580324afa005c0190015021600c808484e7006477440e78032039a134c0190bbd098600c8392847f006475142238032180a10fc01912d1082600c875683cf006453941878032061a0f0c0191c89070600c8c1a837f00645ca41b180320b5a0acc0190921053e00c8658806f006401b414b803221b209fc01929e504e600c814e825700641514125803209ca074c0191359037e00c865e8193006449d4083803224d2038c019126101b600c891e80d7006448c4069803222fa033c019116d019600c88b280bf00644434055803221f2028c01910d500b600c802c809f0064041403f8f3e2dda006c301090600343b292c30752233c0a840338602120a006c01906021d94019803f0019013672390b0806700641808765006600fe1488269120a1614110818c80670c043b28145003223043818707098215940198655122a00fa019c01906021d940f78ee902ca2454318400d80320c04b098655001a01cc0f788cf09be2454019400d80320c04b098655009a4514acd83c100be56bc1b386c92b160e2419b823f05ca3914a26800d0e01013696180190eca24ec025c221056100fe3b28631119e0d440f9826f007e0ea4961403f8eca07cc13080552cce12dc114803f1181010624d83ba807f0c043b291c707120d9a019c76509d618c441f91c706a1007e1a685ef0992015a00ec16b0c49006600c803312d6006e3d380a48033007400f820900d2019c0e0803300960134035803f05d2006425c80148033037c0338019007e47a400e80690382006c02088e30bfa0eac0f781391f49010600e801f041201ac0198067007e0ba403481c10096013425c82be807f00740198c8b0191007600e801f891200cc3ac8a9e803b007c00d8019031601a403381c1009a03a4019801d00d601b43b285490192188c92280bd0ae2010484d803f05de0bb4b2c88db0622122c0b4811e807f01a403381c1003600640c5804b0066013406492450082411400f85490c6201b407486230ae20194028804f057e153c4ae829c803f037c001801b0032062c0348067038200cc036812b0bce007c57e8777007d007e095806901be019c0e0804b003604943b2800301d200cc00f806b00da51a464d94950eee0ee430e8070825700cc00d80190316031c064412580661a4a086c0c70c6503a63ba8033019101c600c801b031a012c02695ef1372006406f801b031a0eb4019804b07de11f40c08125208a1e742918a328083037c0c0817f13f500e60458338806700e47ef8032807300cc3b580df00d2019c0268041038200e40748071043e04ac45d83f703ce586a074d2c3003600640c588e301570ed40b54071808201a403381c12bde00cc055807100c902ae020806901be019c0e080330ed64b0c21684b511760fe420340718f3e29acb3689e0808312cc019c03300a2037c699804d0072208c027801b008201c41bb88e30bfa02ac98282092586058c0f784850756317c88440ab81be34cc026803900e2238c2fe801b06ee01043b4803300d2019c027801900d601b4183812b0296213c09c86e1151a0fec1db91ef1f4901c6020803300a2208c53c80710caa0fc2038c04b006629e44b8804d1a66019430d8485085a0fc2032c04f009601340d84041806625c406f8d3300360064025804d1426062c203861b07f20fdc25a812b086100ce922801b015600640c5806700d206fc025804d071a11a430d83ff0066010c4ff403381be11a40338069037e006c0558019031601349228051006601944fd8181213649841af89f68067037c234806700d206fc00d80ab0032062c1d68051071a208c3ba9245009e007c026806d02fe432484d803314aa199c86e869b1cda15249678a3f017a2874930811f0b321d3437f84948067037c00d80ab0032062c234804d00ce01a40df817f21361ddc1e287750c0a07243f78813114e57a40d68033024e04340ac838d0eea007c036804110f239b2020d245071a15243188521259e019c06f8069037e11a400d80ab0032062c025817f208a03a4051804d2136186c1d687770e861dd43b186f300a2013c020806b21a618e422a849d00e204fc07592610ea61d3c6bc84a10dfe0cbc1114071878a1814027804100d6172c2c58643056e13c403885550e9a288c74d81e1049e1b6413a4469871a1ddc1e280510eea181492280df003602ac00c818b00ce01a40df8763009a254c4af8183213611ac96183ff0a92256c93089d30b160d921c6c0df00ce01a40df804d007102ae98680ab071a01a400d80df0272019c0df80191d76) (q (ReplayFast.packedGroup 6 0x73401c80a50c5218b45bd91d516bd00e60468a5d16de09440468399014a103c14c8133132a4b0c06f8431171200e458a81d913621cf44228b8b104a208c4c78b010de214d45af40398eca0bfc9d3838300263bbc18e8039055a0db40f682c483b302343978765079a0e640528299038604cc58a83f705ea1b4c5bd862b013658145af41cd9726066e3c3808c832f07fc10284eb171505ce3b2804b2b3505262d3822b0b4504863ce87a7011b04cc5c8403f96de00fc5b787a7166e04845bc814916ea1d945b987130eea1ddc30283c502e611b4128808d16b618ac1748b6d254e0614423889f003e0d241dd417382922dd45b987750c0a04845bc87770eca2cdc46d8217164a0ba456d83f3049e0b540a285730bea3f645b641498f4a2dba0a1c589005904863c98b6e811b0944201808d162252cc42288250c020ba49ad82cb0e0e150c2948b6d16de4d649788056811b596456d8e0b045a0b34046873100ae4bc45b641198ab60bac46040b18afe0c3c0a240a986f22cbc1bc837d161101660c0924e809b01643158de9009a377202ccdfb01be37bc961876500b2003c46d8dc31ada37a40268ddd09ae086422180bb18fa159438181250cee22bc693821f20f5016602c8dc31bd201346ee82e524cd01660d58dfb25861d9405480591ada37446e48de90c620e4c3a8857b036d02a696187650c52079202ccdfb25860ffc3b28bfb1ba205043a08dc91bd218c49ac839310ea1d4441b857b06e60d941a9404d8bd24b0c3b2804d03ca37ec0268dc9099a17a431880df1bde4b0c3b2800f11b6370c6b68059140a1cfc05487030e0e19dc35086a30a86159413581e1054a09a423c8273029207640d440a99ada0b6c16e82df18fa09a43a786770d4222bc1398d2680b31a44ad984eb0232230a026cdfb009a003c46d819b1b8501363168dfb258606ac218804d1b860d9cb33404d8c5a37443af8dfb01be37bc96f84c90dae227c0098a05082a09341c88c7c807b1a6c382400f801e4b0c46d876509ce013402c803d1b990166026800f2586236c3b284e700b200f43cf8dd080b3013400788db00b21dd410b808717da31c430f8dcb02422cda043d2c30eea1ddc2c680c680b31e9c273800f009a4b0c46d87651b9e00f6314862d00b200f2026c00f11b602a406f808706ee050c96187750eee16340e187650b52068406f84e7009a18ac2fb89dd0ace0a4c4dc404da5861dd43bb858d03861d942d481a101be139c0b9874f0ea61a7c41e804d083e0c8c0b4404d934a2a6418b804d0dea05045914087801e02a406f85a925860ffc46d80b11ace37940a080090f3a1d3c6f4868d140a021c6e9875f0aea065c44d85af11ce073469140878b52236c0588d670282021a054c5a911b608240548d67028208ec043c8db0eca139c2bd81c31676068417d83610c3e31d4b27808685f7003c59d81c311b61d946f4879d198618649de90a7216605e41fc423b8152378446d8d670412139c6e98575006a348c0e684191bd24b24397879d248222749de83c507c2155cab88c74839b374cb2c8c75167627f447c40a98412003c46d823b0a4218ac0548d650f4e1e7c96f8d6b1ada22843bb82170fea2c8c1e28d1f18c502a646d800f0b524b0c0a083b900921e9c3cf8dd91bba085c63981c30eca139c0d08b39039a021e054900480931b5c32281410e820ffc3af84c90aea4b7c303889d1136228443892c10b5e4bbc3ff93530b660bf417d86410092140427e84fb037a119c0439301194d0ee66ea92df11421ffc59e818106fd08ee10485a90c62139c2bd816b038608ec4ee856706ee0d84b458f0d0c3e593c195845d14dd0dde3d3879f1bf508ee00785a90c62070c2bd88db0eca0684922879f09ce37246b68393028251d41bb823b12aa429a104c5a9014a2fcc3cf8bfb038e003c3d38bf711b62f74315883f17de1d7c2ba92df11361eb45e88209073b0e2c83d4209838206bc38487510ac2079a0d7ca77024901fe139807f0411065e2ba84c9259a17acb308de882e7172c0048de51ad6373c6ec935325124b7a02cc1970af2416c2ed81a926ce018c05c85c9091a05cc312403d8af2416c0d785db0352018c2e485c1247a0c9c433400f877200f41ce83b900b2070c044800e86e30dc407d870680b30ee402c87a502610ee601e8dff16860ede0018776875b22843ff837e873b1e946f443938cee1a4427f8a0486ef1d443a7817725d62694b538708813b027493341ab8356338a0dfc1812db506ae0d58743037e11cc1bb438d8c52063c06341bf837e114c67743778f4233a20d5cceb035633bc0dfc79319c506ae0df8cdd0c5a0ddc04280df19ca06ac6708cdf0aea06fc66e8ce30ebe19dc3488a050e7a0d9c66d92df113a226c2ab838d198a4ed43d68c47199a0e4683a82a2871b338c9618765071a05141c88775034a10c21c6cce30356338496f889b01be33943228bc314d20bc417f87c30b5633321b3c6910eca01020dfcce3037e0e420f2c6310af2416c0db8430837f0e340d58ce1259e1c4c14a8cdb140a149c0148cde83574b0c21881c306ce33a406f8ce50c5633743148cdf02d6004c77782ff06b228140d58cc50ad641ec98c847b21fe44ac0f2844f188e06fc88d43918f3e33b21c6c7a719d10dde67483678f4e338a070c28501c10d7e1cc80cb2c15) (ReplayFast.packedGroup 6 0x2c8405ac793007101260248121163501260248b1300721e7c9228b1e809301240e6815e809300e4024879f163d012606f8b17027a00e496181ed161207a458c82e9016a2c4404292cf0cee2c3496f8049113a59f407741ed827a2c3c32a80390f3e1e9458f815f0eee0a8c83a83f283d300e43d2871302bd04f629085e90c6202d60f08b1f258615e405a813d018d07863cf8038839b1e9401c41a78cea558c33941a381760b9a0cec46d062a0cb20cdce25000906663b187651431065e9d381671379060e36d84c907e9036e20b80da807700ec8a5417d9a32369a0b8c26706d505be209841082cf05c41c241618b1e0e02058c7690161055e1568e0881f303e416c4153847a32ea05fc721017d04fe2f185e5009d02b6635837a810f04140568086826718b43b281d51e8504be2ed812e816b1d949228235016904be3b281a9258604061ac875280df3d043b18100806300c4037819f0a0604063b487650ece04143c38086815b1e0c07840878666021a037c0311e82067a018c06f015a12bc7b78031015a12bc0018753015a3dbc25782ad00dd03de0b394ac81e31004b478dd8815f275c0c1817f176502b607b806e810f0af4610406f83861192030c4c10aba013a022c101009d00ee84181a7226900be62d82ee8053028c01d4005838643440528029007200140e195a9099e02bc056802f224e00c60b7833103a100be0528029038600e400295a9099e00bc3a180af015a00c40bf8373088a029430d828911b20ad40434031a03200c48548045014a186c01c95a900521c9c037832b02ae05bc25491270ade3ad40d984ab0bae224c078928f00c208c46af911680c342a403090fa815f067480c4087868e359a037c32b03a100160e180a50052067c03780390c360d440028153226a02bc03b88cf064901be2678bcd0c3500be0528039002e000c017936d01ca01bc0bf8dcd1ace050485f819d0332401c8388bcd215101be01c8003014a00a4876806f033e40340d190d101ee41da037c0390006005c01780e5014a070c30d40298ed21d9c014402f807200540e18086800b00bc01c80150386021c3a1806f014a186c2de8e670b520d4489a8bc1000a43447ad81610baa05f444787db035204bc03187550652272a043cb8f0112031c3c4402f814a0054017406f8072070c00a80a5005e56a201bc037084a1084684403799a2109c6ce402f8826103c202840b1a1237ac7758d9c805327e479d401580721d9405280290532005409885790c5200dc0378017000609ec0f781a906060c1424b89f921da4fbc0439077034e068c877900d06a2527c3f8802e810f43443428bcd15e901be2bc806f031d00de00a8579007200dc037c1ef002d00de00a80390eca00dc13d8016806f2994014402f8af24d04940802f0c4a00dc2ee8d110b2e50640a5806f09b100de2d1847508de00da017c13f1e8e168200ac62900521d9400a862d005e15e4058905b03de455c1e7402fa5860a643b281e4802b00a414c80a5005e18b40e18087026600540c781972c86596476d860527820b447284197838618b414c80a521960b9c8fd9659208a416c06783731a6a371420781e8802b00a401781c3010e0a640528c8b2c860b9c86581c30c5a1d949878197002a1dda0cbc3b5035104ce14c80a51cf6392c06782d1081e010c6e98c8b05ce432c9879052810f00bc0bd80c6805f029401c802f030239fc3ce8e7a805f00bc73f8029014a18b404393c11ca900be3ce802e810f1d9430282d6805f00a405280391cf6264c9e0862d1ca100a601480390386021c044802e810f070c014803907c6029431480870ed61d940d4927520b627e40c78ad7219d021e0998d030052029401c86290c5a33f467d81810c22518444f88ed0072070c04483e301be20ec6804029826618a40438d071a061ddc96193330051021e04380a5007239fc753818103860224961842d085e063c6f48d9b080e1f141fb85db032d04ce314879d02661bcc05280390386066c6838cfd0356322c3168181189a590c17383df2196445498783ab002b0c7c2e1801483371e740999275001e37a49678dbc82671e7405286f30266066c0e68d06833702940cd81cda58618a41ff8042833718a401c80a5080a070c0bf8399031e39fc20390d107ee307c2178d9b0f8a065e423889f0eca18b43a98e55064611040a24133807204c467b408da2ae41ea01cc039171a04cc5434039811a265401c846d032e0b6c12981cd03362e4c3b292c3085e05e408d81d985ae18c20cbc1d9032e2cea0ecc1332c8e07345bd80a503860e640c2818f07f2433a0e6c1cd011a1d9c01c846d03b2089c106899505b64b0c461842f1d8e51d48b384c124490766052819716760234661803908da070c0998adf07f24b0c314842f16de2ca40a092b3108620dc62884811629065e01c846d24ea073201cc1cd00722cec052840f011a1d6c09981d90caa037c5948b89032e191436a872f03c2003413a8b4f15be591c126938916be18ac3168b7b24822dba0f0c1d901be2e2401c8b3b0caa2ca49618b1506ea0bcc1f28adf02c607845bd85ff0bee017c1d3816a83c300e459d81d90caa2ca458a837501be2e2417983e515be02943b4829904ae0e8c04683dd032e4b0c099803516de18b45af80cf035215e411981d720c907664ca808c8073)))) (q (q (ReplayFast.packedGroup 6 0x1662ed93a680a7016401c4041a5be227436f8a0508b6060a007c5a9001e0ffc92294e0803f0004954400f801e4b0c02e400f816a49140078b870072014c0fe800100820b9c922803905d2007c0348b3880a749140008add007207345c1804108da093416687a717021c4c06f870316fe2df433b88b9094603bc1018b268083491401c842d16720ba400f8230801f023402e800f015200e417481850f4e2d02007c0a9007216a4922805305d2061400784bb0f4a01045a14053815200e400082e9086206143bb83f30406014a054c17b0b5249143b1842b03860ba49868049018e0dc404280a9071e068478f40c7807200043d38a0b00b22b92046d6610aea00042f688a1257602340638aeb25a22d1a063c5750bda228495d87ff0072000492282e906fe1e943d3937d018e4b4400f8ae6818f49145a181e5164502362ba85ed11421ffc090805d08560ba401c924506fe1e945968b2f00d34c34042405d8b521412023c08d03a1000600080c70a09000613380c7248a1d8cb2c8c8b0386071c0c792c3042e011c12988db0c62000402e85e50436178c0d880f10586432ca6f8a9080bb0174023961104ce4914b2c81c7018e18c429888cf11b6322c0c787631db6121c0e187530dea269418b405d818e099c0239611119e0a6492292c307fe322c0528043030636f2023c0c7248a18c43b180d704ce322c06392452cb2071c9618431042e08ec0c78edb090e1ddc0e18101008e086c2c580f1028a06dc02e8309219a08fc02a844f01ce0bdc80740478ec6099cb2c8c8b1db649140e392c30862040406b821707fe063c243877703861d4c0ee8ef106ba15fc2be8051053a054413881db0a620a1c14686f5021201a402380a4820305a42cb810080d3188c218806912fa070c08f88070b8a1bd40ef8de4823f188c0e192450ea60e942cb80f1023e3702034c751116201a210bc0c7248a099c9618c8b042e18c41c88430838f099c6458289042e071c83a82a32789071e06381c685134b3cb2c80ef19163b6c302924502422e045aa82891681099eb2c8c8b04ce00e4967924501de08d45c18d5d16ae2d0c144c4c914620ba213dc39b09d9031e92280c71916063a134c4050db9099eb2c801684930c8c3a9423d8f4e0d5211dc763063900a601484ad144d08e62068be908261f1a113c40b1b3906760d9861b0c8214e475a416fa7f20f420a7c1c31f49032e0b780ca80274b0c3b2819505fe0e0c9d38013020a163c224833a819b0f5c20d82510c224aba02cc26706265974189805925861dd43bb83a9010a17dc0fd4059a59e0f64189805905d21e9c1aa877480b3491493a80cd0c5a4b0c13382e703861d8c02c8777044e36cc1d3829f028a44842c982c1201d01661338058819b099c17381c30ace03340a780598846107402c8546829f070cb6a8f4c819b159c17380cd033a4472081c76305ae15e4063861f0641021632a87632586037c64592750eea1ddc3898103090e021409980b1074e0ea435e8631029e07ea113cc8b24ea0b9c0e180090c623d342988226846b1e9401c87430626005a0fec7a5170507261ef83d901dd049e0fe94390ea104160f1831d0b720da200fc399031e04343ba86050eee0f141cc8405020a070c0c7876306e2049c0e481850fde41140f28431053205e41f98313259e031c1608631003e0c7480485211142426ca0492bb0faa576496887dd15aa2184af441e58eee1d8c0f241278eee0e6420281050ec6049c0f2c8db040607941f9420384721dd2093c399080a04143ba8763086205e411a812705f2319410192cf1ae5049e1cc8405020a10d43bb83c50eea1d8c2188179046a05fc30293371d26211c09387f30ffa1f4c11e804104760dfc63282031ae508f6099843484770104648423587321ddc1f987130de6063c20287610ec62c9c5bf8add05aa0be47af86470e7e051442192bb0ae61c6c06385ab007d04160e1818f21a24b0c3c9810484631e9c5c041e58722079210bc8db042d08b60d4863282ef0924a7741298e821d6c094876d02ed060e00781aa82ef0be420b85750d7249a42ba95c482b70c04147833a827b05dc3a694ec82570c8c0a2410b827a1892081d439253a1c0a066c9e3007102e605c8da30f3e365205cc0b92cb203349868d69165649149678d8b07a635da05ccb2b0eea18143bb83c51b2a34745f086231aee49146c58059099203345188c8b1ad102061e6818280db1d9496185db218206a40998753020602e2027c08100f2267c027812b021501ae3b4830101620514035806d02b648d2115c3db07c6353a02cc05926f2347a081c5930205089e3b4877725860ea40a8420988e60ba2020c7650e264bc402040af815e0b4c07840cb81960d7c5fe41fb8eca05420f6d2cf03c22ba20f4c49b2b7505c60d4832b0ddd057e1fc800d07f904f6311861d18c2078409e815f01de188c574861d02e20ff40e195651dbe07ec5088b9a82bf188c05a8bad027a00340af4041808218c209ec0390c46078409e87a5175104f601c813d007e15d431181e1168a2ba412780b5175a18141748fd9166207a45b481ed0f4e2e920f6c765002601020f4c13d0c3a1484318413d8c4607845a28ae9049e02d45d6876503520bc44aa813d05d1057e5438ba4827b2d14302813d0c5a13345b4413da55a4b1c9cf40ef8092) (q (ReplayFast.packedGroup 6 0x4c2133c7652586233c221424f8f3e0052117c79f0f0e3542027c04f191908961f181e081cb11cc04dc2670071004e01c81210f3e099c0098222807f070c89f4013845e00e401f846d01361e7c072823b01be4b0c06587b701de004c218409b807e0ac49618431045e00e401f846d0f3e0ac406a824f05d2070c05782fd056a18ac112809b2c090ac601c80e58f3e0392127c059012503963c981e6807f078401c822f05760b54151823b0f26093c0f392c311b60ffc11a82e903860ac44218837056a18a401f8141214e314407280ee856b063c15a90ce8577035416d8ec7041a094c14b88c307a24e8c057832f20b6024c2589167295e59fa117c0390f3e08ba0a5c2bb11e501c6182830300e2115c0a5431386260292190c6df06c5099e3cf87a504cd0a5e1298ec707a22152086c10d0f3e36f2147c79d059500c6018828f08c9011614b870729321c0c2608044851f0a3c478431f940600e214ec57f0afa0a740a8431795ee031a137c43504de10e20a1c76702860962079c023004e03ca085c16b064e3222000c0010215057e000815e862b0004737401d800200720a4c0010291021e000808684570004115431380021532184c00106ed0136000804c85fb00043a542478002091a059c0010165034600080d085f7000472042f78002317a177c00113250bae0008d2e85cb000467b42df8002591a16ec0012ca508ce000823285b3000476142d580022552169c00118050b36000963c825b000409642cb80023162162c001070d0b0600083bc857b00045ac42b580025702157c0012b690aa60008c52854b000474c42a380020fe214fc0011b550a4e0008d90851b00046c342898002305a139c001182509c60008bca84db00045f3426780022ea212ac001188109360008ea6847f000473f423d80022e1211dc00115d108d60008b30846300045bb422f80022d12112c00116d1088e0008ba4842f000461042038002356a0fec0011b3507c60008d4e83db000475041e780022eb20f2c00119ad07760008db483b700046f441d3800239a20e8c00117f507360008c3a838f000468341b7800230fa0d8c0011a2906be0008e02835b000473a41a5800236ba0d0c0011cb9066e0008d0e82d300047664165800237ea0a3c0011d1904e60008ec0826300041fe412580022f6208fc0011c1d04660008e3c822f0004605410f800235ea086c0011b8504260008c98820700045de4101800232a2078c0011979039e0008c34819700045cd40c780021892057c00107ed019603288e504460f0c27084e3005b0c3c0164037806e0292054c4e9066e369a049d3a7012607c417f816b027e41d4024862e81274e9c1c182ff067603540b3408d8e0e024c6f94085800208ba041c4a51c6901be0c8806e80d300c4478405398ce00043cf8c6c808f00044c84043860205ac3b483010459007e00080a50f3e1e4c622400f94320006023930d038649140c787770eea010c0078069010a007c00082e7008e49143b18053002a4b0c31881a3015e486c04187530e9e09cc0b489e5083e396a029c0470ec6014c21a819a801f003c0018101015200040428043001e1d8c3ba808d2586068c0578e8b0de902be02392450ec6176c318858b018d02a60238331015e02a43ba40af8006003a054c5990ea5010e0548043248a2eda054c043010a003c92280f12195010e0218085001e0004922877518aa02a437d80af21ad02a6000877518aa028c02387750c0a02140078001248a1d8c226844f088e02bc86790cd035a032c19187ef112e15b46cc8dd91bca0d3407581651b9d01a6098800e80870214000800f248a02bc02390090152010c13690c7066a0cbc752404381520004922806901961e9c0528c75088e010a065c069008e1dd430283c5010a00040079245015e1d8c64f8c7b088e2a441c1812b054215cc4f34069810a000403440a9810a00040079245015e1134867406998962f22023c00f002e039c054800f03860004065804709da0fcc93a8068808f1d8c08b804680d301a407380a9001e070c042800108ca403c2a3823d2c85011e3b1804682034914086406981ce491408680690002021417380a9001e070c922876324ea0fcc3ba84871d11039e0659245031e074c3bb40cba48a003c00b863302061dda054c0010ec64b3c160408d80024b3cac64085810a0edc0074085810a023403f80a9073a049409c870081531d8c0078001011a02a405681c3010a01fc3bb87750b32491496182af0e06403c3a68ea4811b01dc042877707da491405492c3040610c4081808d0c6102a692280850c6a02a403b807b248a003c3bb83ed031e070c3ba80010ec621dc2b081c104aa25b421b80cb032e56a40cd8599138d02a6154839d0151004646080110231031e0418144815320fc0f381250ea1023641f81c1035e1c0a042c00f002e4914000877707e60214081863280d3005c0074053834a0cf2024c8db0025003e000805303da0124090800f00d2014c000806d15c90126007806900a60004573823500924c341c6400f80a600040078ada80bb10145524053801e01a4029838d007d014e034805d01de08d4007822500a62dd2034c0b5001e2de40348147168d01a602e80010732597202ec05d016a1d8c0078b7900d20b540d4406993320176007805d261a00fa02ec10f0071) (ReplayFast.packedGroup 6 0x74c228883318a101563ce800280730b9496180a5003610ac1ff8299000607f401c81f106ea021402a8651246e034c247814d1e3d015696183ff085602143b4805503aa0c72042c1fd03e20dd417981ed01f219e433b86610549015696180a508560a643b4805503e2029414c8769028a0c341d381d70ce6561c33b8699054a22e4080845f293e0afc07e8a7a80ab1c9c1df956b0d2e1d4c4d28a7b057e037407b967480734b0c21580a500360a640f7959b157a0b9c00a830103fa074c0a0909d02d608fc0c080388037000c3d392c3014a000c168801b03de17f42b98769039e0eac0bd842b0532070c0c680150072024431880550c0a04b4756822905cd01563ce81fd047e074c1d685ec80374b0c1d5842b000604840e1801b0f3a1e9c0fe8015045649f4b7381d2801f55740fc400782c21d4a001c00f0eca0c4c001800705ca4b0c02a842b054203c416b831d014618240428141038642ca051c0070626000c00782e52586015421582a10eca03c416b8e65027600e202ac0550612379202ac00f05ca1d941898007000601540d482f105ae18149a740558626000c00380a3054204a402a40a3801e0c4c1cc80070006236c05180cd002504ee0c0837f268e06fa072c0e505c90206202808082731da40ad41338e9a05da08cc2f7062903c61aa831280cb47641d086b308fd009e3b28262800f04cc1898007001e02c40b58027076a4b0a013c30d06aa0562003c003277a001c0019397000612cc01382b90025001e0998629000e4d9400140278006009c9884055a72e000a013c00305424f340018225073e004c3cf862b11b602947288d0327723792003c7870007003c0019275000e088c01382ef028e066c0db936100a9000e11181650796009c00381b703860ad400185db015e09242414027804e07040b440558c5a0682013c629000f06bc0d681a100ca05a439d800700aa05ec01381a5036e104c29586ed033623ec47e83430852545c3fe91b702720f140dd81b9105a031409d81ff06de0b1c1b9830a80cb001c01386550349001e0b281a100aa009c0d281ad036e101411181912b7a01940cd8155039603c409c81690e7a1ba4376882d000e23dc0ff82032582065c9a4405580aa0932032c3cb277101560e08169004e06940d68055028e050c09c81a7040606bc0d09267023206dc970806510e605948d584050361069e02a8147038205a401382cf0349050e17281c102d201540a3862b0286069a032c42b06aa01920d3c1a1038205a401381a5036e236c32a819b02ca091c9dc8222828707040b48055028e009c0d281b7032a07ac4a0858703360abc0b28251035e06840d380cf0de207fc1558143104106be0e0816900aa18ac0a34055838205a41728027034a19540b281af036e236c0cd91d503421d9418e81bd04060bfc0ca93a707060db42bf858f1306084c9df8f8700aa0a0491441bd838205a401381a50caa05940d68575036e17a40de41af835a15d40db8027034a17a43b2831d035e080c0dec2f5078e09a41778222835f236c17f8195274e0e0c1b6858f0635065e17f833d070615cc76c836c82ab009c0d281ad08f211ec0e28138828746ac401822281e3009c46d81a4804f06dc0d68341038205a41268141032e49d40cd8421004e068406781bd0c621fec4128601278e4d6407882070231009e1a081c102d209340d6819724ea066c21081410e8218ac1aa81470286009c0aa85cb2516222c3ff81af2361055612681c3216618f4858402786b605549a5802704f214d498f4143838205a41a081ad032e18ac0a3927505ca0d540cd8765028204e41028143063a09340e390bb0452181c08c41c785ce0aa485190b7268208720e0c793049906c6aac8222835f06041114197836e06b415081650572088a0a1c6bd26861d42099d311028d04963d3801481f307b49b981fc813303e43c987910826026207cc1252586003c00f80d5080a103c2058133087e050c0d780f903b9050e09292c3001e035400f840f026610fc20584050f3e37ac6ce80f9aa2e03e409841339a121e7c0d84125a586011a08bc7a703f9040e05187a7038d03e66cb876901be065a076c4ed0025039e07c80ec8147028c0cd40a780120b12051c79f1a0502163cf81ac80170a1c005406780ce006c0db4067810a029c05181330c62019c0e880df0092236c073812504e21edc1c88102814f028c10b8133051215d4318806703a209b40a1827102ae029c08b41578ab6099a0a1c06705324f1209ac68b24e20e22099c765056e09542bc8135026502ce3b282d7090e04ca033c0a3042e1d94174820905f6037c96192750caa039c138826d02860494059837505e60f940818163098a055c0a2823300ce031c01f41578ebe15cc2bc85eb1e320a220a1d27504e20ba40518217001a07bc13a81170ae6207408140a3810a028c314862b24ea1954144827304da09c42bd816b03de075c09284eb0cda0732051c25d0145034612d825f0285028e17486290512045c05280a30386055c0e680d10c5609ca0abc34f0111034627f86770f4a1d3c12a40a38386172c25f811703a202943b2862b011209cc06f816b0bca178c2a280d101ce190c36b88a9114e21c410a91c52536546c13880a30206118c46d81c102ae05e43de40a7814e0ba2139c0a50f3e09ca158c2a303de))) (q (ReplayFast.packedGroup 6 0x7c06580ef006a00cc1184049816a079a020c1311b4d00c612981b701a6069c0d680fb058610d40aa8016801f0394005c00b0f3a002c00781170017002c0018631006201040268033806602ca020c00b0006093c31840318016000c318824f0062002c0018631003e000c149818503fa0e6402085db20b601b40c781c302d203aa020c399002900c60058003025e18c2005c00b0062195402480148063002c007c01b002a0e0c0ca83bf0ea5002e005879d022e002e00192c300ba18b40058053001e0a340fe810f0526010496f810300622274159881903ca5abc11a400f81be02e4316805d0006003a020c62d00ba4b0c001828d03fa043c149829f00ae0104190842d03c900c607b81470a6a0212007c2250e5e1e7c6ba8d8124823622005d2c30eca002c08d82572bd5002e06993c52586037c02e876501ae04a405e81630a6204a40518ecb0eca068406b801f0006070c16980c702e6002ca5583c50756020c018835b063d002e051800f00150176316876500e60404269815700220d2c0cb405780ae017c31692c3073210c40ab805700ba037c05c801f030a4b0c1ff872f00ce044403286091ae9019e1cc827680af18b496183990862055c00f83ff0eca015c0388067051901c6040801e80cf0be40e980db0296019c084405d87324b0c218801f030a18b41ff87650aea017c0fe87a702ae043c96f88a1257601c4968805d00a6019e125806680e30e641e5801280bf15d400f818525860ffc17c93b3106a22149c6943526a50066064957680074b0c3b2857b00be051406f8071002a03a40ca8303060a07ec001801900ea0964132847101761184314862b034901d602f857b0eca037c038801501d207ec0ca821080e315ec0a281ef002e02c418683b303ea138c0a8405f8386007c315862900ea01c42bd8765002a026c01c805f011e4b0c644831d0ea649d42fb8233134a058c07181191541017e0e1808f00e2005404d803906b6499c0e1801f0c5601d42bd92c324ea08cc02f85f702c604640938aa1018a038c09b89a5063203ba04dc071002a02ac961407580e201d400a8161011e15ec3b28458811f022404d407580e21d941cb40718af607bc074807500e2538c009809d0b32023a04ec1ef00261d940a28303032a070c0448751026a29d4158833e80e315ec0f7807101d21d9414d815080e301c42bd85f90b4901d603887650af605140f7812b064e16942d185f903861d9431480ed027a01d41cd808480e31d942bd819501d207bc03894e30b3a165c009808f0256070c04480ed00fe03fc3b28135068a056a047c753036101c62bd8765028a01c40f7870f0eca15ec0a2807103de023c012847700264a044588088811f15ec3b28145060a07bc0c5407180e2027410740038af61d9407c800302ee46fc0a28471011e4c4c05f825901d2034411082010141023e07c81430239021e29b826a80df031c169806e80fb4e9c00a403790ba06440a24005806e0012027c72700fa013a00bc087002e026a043c3eb00d500560e180af002a063c0c88013010e3df42fc80a8810f00540c78013015e3e9400a811503160a6c0c8809f02a1009e063851510cd005605781c3048e004c00f80cf219e3d5c0bf8015004e13b45458599154212a48bf4027803e004c0e18247219e05fc0678015002e3d5c0438027154244d4082835b00ea45fa043c0f5033e4ff4a4f808f10ca05743b28f390a72021c0d340cf8386091c009801f095e13a402d8a8b033e2a82013c01f219e3d5c0da819f20ad00560ed81b9002a1d941668181003e05bc6e98d231b9a4b0c3158dc5015e070c14781bb1ace236c0d580cf004e415a0ddc01f06ea050489281e3214d05be0098017015e070c0dc816f003e004c3b284070bf202a4905944f0ea505be00f801302fe0b340c7816e837306046dd8df1002608bc3c382c503764aec47783e9037238ca0ddc81b003d06e63b380130c3a005c16b81af0c6d060600982eb0bd2063c00f8013030205be05781c3219d0386274846501c205ba0c1c11b0c6904360c181ab0432043209ad2c302f210c2033c0d30235007e2598067003d006e379801a800704d400140b38166000a024c0490005055e0ab8002823b04740014045808a000a0dbc297000506c623980028127024c00140118022000a046c08d000501b6036800282bf057c00141af83d2000a0ccc6f3033100be379802e83471bcc0d140878de6021a03fc07f000500f601e8002801b0034001417982f2000a0d6c43f0005069e7638002834b102400141a187ce000a0cdc3c90005065e1dd8002804f009c001418d8de63e6a044c0890005046e08d800282ef4bcc0014169843e000a0b2c6f305b9056e383800282b31bcc5b341558962000a039c073000505363818002828f208c0014143a8ea000a06fc0df000504eeadd8002825341d4001410389d6000a080c8c10005035606a800281f31a2c00140f78d22000a078c6a300050376171800281a70b6c00140cd8aca000a051c2e1000502163848002805b0c34016401ba586006c21680030f3a040a02ac27b09d100e621583070581006e00187a700060b4400d92c308560a64001805503fa00e404282e7014a1da40e1801505be00240e99115028204c44d490a2810b0c3c21581fd014a0ffc12b959b078207c400a83c506ea) (q (ReplayFast.packedGroup 6 0x140048003031d002e0e18007806a001c21a8007000a002c7be8035031e00540c891cb0bfa08e401490188017001c002818f006a472c2fe800b047200ec01b8a26801700d421a8007800a06440048035001e002c0238005001e0eac035800d2416001a006c00f000a0ed41d583ff03220034017801902f9003e00980050322003c1d7800c801f004c00880050322005c12b800e802f046404c91348027011c0098017002200140c880090c6e18cc0d781890416030402040178022011c002944f2416416c31b8633030e082c09840118022001403583b10602005c12082c8802f00140c8801f0c6a18ccaae81f307aa0a4409680971c690046002806b07620644007c5f90035002e0188438800b070c0048089004203540168035000a002c00a801f01ce003c01182c8801f003c02a801702c64b0c007828b074e119400e81a9119d002e00480170146037409f807e800b002404480d50016008401680350592060c21c80050bb6160421e8010804710e40ea861a8043002406a8017001e00d40bc80e1034d002e00b802d001e0024001815b0016038200bc017004200b4007800902620a8c16c87690602070c23281a9008600ac00180c6802f002401a8021005a0b6400b82a30ed20d1405680ff007a01e403d81310602003c0d4802b01820094011847703ee0524013833a8057002401a88cf02be09ba013c133010900860078033005a009ca74809503f600d4010933110ca007c01c937505aa09bc11c8f92804f219400f802d00724dd4007803509d20b54550835b157a0c5c3b3802b004d00e600a802d007200fc00784e910ca1da400f81190326009c550403f8ed203f40564039801e00ce0e184ec805b003c00486c7038600cc01c802d09d900e601986c7001200b40e1800f00660a8c1d480992b5100ce0e180170d921b1c007800902c6083400a8033050a09f423280390006056c063814d019a05a43a980f1027d00e6007803508663934ad4403380121b240b180150386005c363800f09da09fc141815307160112016c3450119006e31a81f3018d004600f861b036619040ce8eb50c6e021c2e4400f801e164c00481c30112002406a85990ea605141938486801f00445e6800e8023004428f80090112004e00480d505ad0046004876500220b5c04440118012000c01a8113003e01a4044863100ba0b4a007c009001e04ec00881230eca0024091808900060762007c0090066003c096800329c6147c27184e1002612bc0448171035200b400a4013801200460b686852832056a007c035099e007c0e180688013312c16280390022002401a87650036307c00a800f03862af43a982a306621194070828b002500e600482c50332006c60f800f002a0a8c124829d0906233c00e4027806a030c03b8236801f006c0078014802300443bd82c480230b1400d80110c52063a008c2c50f3a05ec00483c5006a1d9400d82a3039e007c0e1927d140e062c04f87a703a607f40ed80110e8205041ab90a903fe10c405d967e802300d4113801b031e125c202810c801301240048011038600541938027058a1d940a2808b02d6164c6eb828f06220292013c79d07960b2a008c3a5058900260e18009004e17e401c4009804e002427484ed0af605640088d3080571874274402783860124004818f09d2009c01582d4805f009c00686ef0c65009e27484ed004e18ca004c2c5003600bc01c802b0bf218ac00481c3031a03b2015c01b002a00ac10d81c31d12031c18b80b700a100ae01580f280730b1400d8765007100be162801b0eca00bc01cc1c3015100be16280390436031c00d8015005e143c77885a310ce0ce4027838b0e9e0184318402f80720b1401f8483058a1d9400d8015067200d41ca92c3003e070c218818f0c62004c55080d9005d00fe16280390436031c00d80150e4e11d401f833f0eaa090c738403f858a00e4063821b0e4e142400d87652586068c03182950386004a01cc2c50072002600485f90386291a01ccc55029d00d600b8035007e4efc00a865500721da402c81c3001a369c048804d2aba0982026c05902d500e601f8035002e4efc00a9517009a046402c81c3003e13b42748039020e315443296730d922a8430e82a6807f0134151876900b205ac0d48052806b013401a813105461da401f804d006a04c419882a3066a04e46b18046806b005c0e1805702ce064401a405780ae016618382ff0029015e0e1805900fa212402b4059838605ac08a818f282e50fc02bc24502ea164c0c3404d802e013402b8015274e029c0494057809a014c32a820b0c6d014ea70842b0c65013602c82450029012600d82c4807f0ab49d340358b32016a019c76700dd005e62581b08027007c000854f033e077a008c2c5001300240928002801f09240a240098006002400d801501ca003c8e5810b0749003e933862b0006003c3ce8164801f000c2a8854b0f36047a006c5f90459002e0cd80c680030784024800d0016005409881e1047607240778121000608f4000801f0386003c01f840b226a0d041ba82bd085a0bb40198073002218c2006c00b0242000c00081e1002e004c118800d03de0b4c00f81c3001e0d040a0871f2165005e00b8a6f0905005e1cc80128017004c0f081210016000c024400b83c208f400b8121016a079c00580df02e6) (ReplayFast.packedGroup 0 0x800b0386001c00480030ed2012c002400b8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41967 : (runProg 6 (evenMask 217) (s41967,get4 s41967 0) p41967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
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
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h32 h64 h78 h79 h96 h106 h111 h112 h118 h119 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41967 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z6733 u16 16),(R u1 Z5 1)⟩,⟨Z924,Z4398,Z924,Z924⟩,⟨(R u32 Z1554 32),(R Z4993 u79 79),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2339,Z5585,Z2339,Z2339⟩⟩,⟨⟨(R u68 Z173 68),Z3691,(R Z7072 u16 16),(R u68 Z173 68)⟩,⟨Z1107,Z4676,Z1107,Z1107⟩,⟨Z1789,Z5129,Z1789,Z1789⟩,⟨Z2671,(R Z5822 u112 112),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3974 u78 78) u79 79),(R Z7405 u16 16),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R Z4780 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1950,(R Z5292 u112 112),Z1950,Z1950⟩,⟨(R (R (R Z2906 u118 118) u119 119) u128 128),Z6077,(R (R (R Z2906 u118 118) u119 119) u128 128),(R (R (R Z2906 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z603,Z4136,Z7639,Z603⟩,⟨Z1422,(R Z4879 u78 78),Z1422,Z1422⟩,⟨(R u121 Z2121 121),(R Z5474 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3265 64),Z6378,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3538,(R Z6788 u16 16),(R u65 Z28 65)⟩,⟨Z970,(R Z4488 u112 112),Z970,Z970⟩,⟨Z1570,(R Z5034 u79 79),Z1570,Z1570⟩,⟨Z2382,(R Z5680 u112 112),Z2382,Z2382⟩⟩,⟨⟨Z225,Z3741,(R Z7189 u16 16),Z225⟩,⟨Z1141,Z4722,Z1141,Z1141⟩,⟨(R u4 Z1827 4),Z5171,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2709,(R Z5845 u112 112),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z430 65),(R Z4016 u78 78),(R Z7430 u16 16),(R u65 Z430 65)⟩,⟨Z1311,(R Z4798 u78 78),Z1311,Z1311⟩,⟨Z1977,Z5326,Z1977,Z1977⟩,⟨(R u121 Z2941 121),Z6198,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z662,Z4218,Z662,Z662⟩,⟨Z1471,(R Z4897 u78 78),Z1471,Z1471⟩,⟨(R (R u106 Z2185 106) u122 122),Z5496,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u64 Z3281 64),Z6442,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R Z6902 u16 16),Z88⟩,⟨(R u68 Z1010 68),(R Z4594 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z5054 u79 79),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u64 Z2471 64),Z5706,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R Z279 u78 78),Z3803,Z7250,(R Z279 u78 78)⟩,⟨(R Z1177 u119 119),(R (R Z4743 u78 78) u79 79),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u68 Z1863 68),Z5191,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),Z5864,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z512,(R Z4042 u78 78),(R Z7451 u16 16),Z512⟩,⟨Z1341,(R Z4822 u78 78),Z1341,Z1341⟩,⟨(R Z2026 u119 119),(R Z5390 u112 112),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u57 Z3015 57),Z6280,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z4270,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1498,(R Z4922 u79 79),Z1498,Z1498⟩,⟨(R u111 Z2226 111),Z5528,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3357,Z6502,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,(R Z6941 u16 16),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z4646,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1706,Z5087,Z1706,Z1706⟩,⟨(R (R Z2608 u118 118) u122 122),Z5752,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z330,Z3868,Z7332,Z330⟩,⟨Z1221,(R Z4762 u78 78),Z1221,Z1221⟩,⟨(R u117 Z1914 117),Z5227,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),Z5986,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4094 u79 79) u112 112),(R Z7479 u16 16),(R u4 Z561 4)⟩,⟨Z1375,(R Z4853 u78 78),Z1375,Z1375⟩,⟨Z2066,Z5417,Z2066,Z2066⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6322 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z877,(R Z4344 u112 112),Z877,Z877⟩,⟨(R u32 Z1515 32),(R Z4960 u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2278,(R Z5566 u112 112),Z2278,Z2278⟩,⟨Z3418,Z6594,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R Z6764 u16 16),(R u1 Z14 1)⟩,⟨Z940,Z4406,Z940,Z940⟩,⟨(R u32 Z1558 32),(R Z4999 u79 79),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2351,Z5657,Z2351,Z2351⟩⟩,⟨⟨(R u1 Z180 1),Z3721,(R Z7076 u16 16),(R u1 Z180 1)⟩,⟨Z1114,Z4694,Z1114,Z1114⟩,⟨Z1802,Z5142,Z1802,Z1802⟩,⟨Z2691,Z5831,Z2691,Z2691⟩⟩,⟨⟨Z384,(R Z3982 u78 78),(R Z7413 u16 16),Z384⟩,⟨(R u121 Z1276 121),(R Z4784 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1955,(R Z5297 u112 112),Z1955,Z1955⟩,⟨(R (R Z2911 u118 118) u128 128),(R Z6110 u16 16),(R (R Z2911 u118 118) u128 128),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨Z645,Z4176,Z7674,Z645⟩,⟨Z1435,(R (R Z4883 u78 78) u112 112),Z1435,Z1435⟩,⟨(R u121 Z2128 121),(R Z5481 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3269 64),Z6406,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,Z6809,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4510,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1590,(R (R Z5038 u79 79) u112 112),Z1590,Z1590⟩,⟨(R u111 Z2439 111),(R Z5687 u112 112),(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨Z248,Z3761,(R Z7193 u16 16),Z248⟩,⟨Z1154,Z4729,Z1154,Z1154⟩,⟨(R u4 Z1834 4),(R Z5176 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2715,(R Z5849 u112 112),Z2715,Z2715⟩⟩,⟨⟨Z452,(R (R Z4024 u78 78) u112 112),(R Z7436 u16 16),Z452⟩,⟨Z1319,(R (R Z4806 u78 78) u112 112),Z1319,Z1319⟩,⟨(R Z2001 u47 47),Z5339,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6210,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z672,Z4230,Z672,Z672⟩,⟨Z1475,(R Z4901 u78 78),Z1475,Z1475⟩,⟨Z2189,Z5500,Z2189,Z2189⟩,⟨(R u64 Z3285 64),Z6458,(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3596,Z6920,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z4614,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u32 Z1617 32),Z5061,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5722,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z290,Z3823,(R Z7294 u16 16),Z290⟩,⟨(R Z1181 u119 119),(R (R Z4747 u78 78) u79 79),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u53 Z1879 53),Z5204,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z5869,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z523,(R Z4050 u79 79),(R Z7456 u16 16),Z523⟩,⟨Z1347,(R Z4838 u78 78),Z1347,Z1347⟩,⟨Z2035,(R Z5398 u112 112),Z2035,Z2035⟩,⟨(R u64 Z3071 64),(R Z6298 u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4294,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1502 32),(R Z4934 u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2239 u123 123),Z5540,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3375,Z6514,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,Z6976,(R u68 Z161 68)⟩,⟨Z1082,(R Z4654 u112 112),Z1082,Z1082⟩,⟨Z1724,Z5096,Z1724,Z1724⟩,⟨Z2634,(R Z5800 u112 112),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z335 4),Z3876,Z7344,(R u4 Z335 4)⟩,⟨Z1231,(R Z4766 u78 78),Z1231,Z1231⟩,⟨Z1925,Z5231,Z1925,Z1925⟩,⟨(R u53 Z2818 53),Z6022,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4106 u79 79),Z7501,(R u68 Z580 68)⟩,⟨(R Z1389 u123 123),(R Z4857 u78 78),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2078 u112 112),Z5425,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6330 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z887,Z4364,Z887,Z887⟩,⟨Z1519,(R Z4965 u79 79),Z1519,Z1519⟩,⟨Z2295,(R Z5570 u112 112),Z2295,Z2295⟩,⟨Z3427,Z6630,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z6780 u16 16),(R u65 Z20 65)⟩,⟨Z956,Z4414,Z956,Z956⟩,⟨(R u32 Z1562 32),(R Z5008 u79 79),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2358,Z5672,Z2358,Z2358⟩⟩,⟨⟨(R u65 Z206 65),Z3727,Z7087,(R u65 Z206 65)⟩,⟨(R Z1125 u118 118),Z4706,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1813,Z5157,Z1813,Z1813⟩,⟨Z2697,Z5837,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z398 1),(R Z3990 u78 78),(R Z7421 u16 16),(R u1 Z398 1)⟩,⟨Z1282,(R Z4790 u78 78),Z1282,Z1282⟩,⟨Z1963,Z5309,Z1963,Z1963⟩,⟨(R u57 Z2921 57),Z6130,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4185,Z7803,(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1443 u96 96),(R (R Z4887 u78 78) u112 112),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u106 Z2167 106),Z5486,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u64 (R u32 Z3273 32) 64),Z6414,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3568,Z6823,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z4538,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5043 u79 79),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R u111 (R Z2449 u79 79) 111) u112 112),(R Z5691 u112 112),(R (R u111 (R Z2449 u79 79) 111) u112 112),(R (R u111 (R Z2449 u79 79) 111) u112 112)⟩⟩,⟨⟨Z253,Z3780,(R Z7197 u16 16),Z253⟩,⟨Z1158,(R (R Z4733 u78 78) u79 79),Z1158,Z1158⟩,⟨(R u68 Z1848 68),Z5180,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z5853,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4030 u78 78),(R Z7440 u16 16),(R Z466 u42 42)⟩,⟨Z1326,(R Z4811 u78 78),Z1326,Z1326⟩,⟨(R u111 Z2005 111),Z5359,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2953 57),(R Z6234 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z716,Z4242,Z716,Z716⟩,⟨Z1481,(R Z4907 u79 79),Z1481,Z1481⟩,⟨(R Z2214 u47 47),Z5505,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3331,Z6470,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3616,(R Z6933 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4622 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5069,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2560,(R Z5734 u112 112),Z2560,Z2560⟩⟩,⟨⟨Z303,Z3830,(R Z7298 u16 16),Z303⟩,⟨(R u32 Z1191 32),(R Z4751 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1893,(R Z5215 u112 112),Z1893,Z1893⟩,⟨(R u53 Z2756 53),Z5958,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z543,(R Z4066 u79 79),(R Z7462 u16 16),Z543⟩,⟨Z1363,(R Z4843 u78 78),Z1363,Z1363⟩,⟨Z2044,(R Z5402 u112 112),Z2044,Z2044⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z6306 u16 16),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4308,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1507,(R Z4938 u79 79),Z1507,Z1507⟩,⟨(R Z2264 u42 42),Z5557,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3382,Z6538,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,Z7044,(R u68 Z165 68)⟩,⟨Z1093,(R Z4660 u112 112),Z1093,Z1093⟩,⟨(R u106 Z1746 106),Z5106,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2660 u119 119) u123 123),Z5808,(R (R Z2660 u119 119) u123 123),(R (R Z2660 u119 119) u123 123)⟩⟩,⟨⟨(R u4 Z347 4),Z3880,Z7388,(R u4 Z347 4)⟩,⟨Z1235,(R Z4770 u78 78),Z1235,Z1235⟩,⟨Z1937,Z5247,Z1937,Z1937⟩,⟨(R u53 Z2822 53),(R Z6044 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4116 u79 79),Z7520,(R u68 Z587 68)⟩,⟨(R Z1393 u123 123),(R Z4871 u78 78),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2082 u112 112),Z5445,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u64 Z3174 64),(R Z6342 u16 16),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z901,Z4376,Z901,Z901⟩,⟨Z1544,(R (R Z4972 u79 79) u112 112),Z1544,Z1544⟩,⟨Z2320,Z5577,Z2320,Z2320⟩,⟨Z3455,Z6666,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R Z6784 u16 16),(R u65 Z24 65)⟩,⟨Z966,Z4478,Z966,Z966⟩,⟨Z1566,(R (R Z5029 u79 79) u112 112),Z1566,Z1566⟩,⟨Z2368,Z5676,Z2368,Z2368⟩⟩,⟨⟨(R u65 Z213 65),Z3735,Z7146,(R u65 Z213 65)⟩,⟨Z1129,Z4714,Z1129,Z1129⟩,⟨Z1817,Z5163,Z1817,Z1817⟩,⟨Z2701,(R Z5841 u112 112),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z422 65),(R Z4002 u78 78),(R Z7426 u16 16),(R u65 Z422 65)⟩,⟨Z1300,(R Z4794 u78 78),Z1300,Z1300⟩,⟨(R Z1973 u118 118),Z5319,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2928 57),Z6182,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z658,Z4190,Z658,Z658⟩,⟨Z1447,(R Z4891 u78 78),Z1447,Z1447⟩,⟨(R u106 Z2175 106),(R Z5491 u112 112),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z6424,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3577,(R Z6886 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4548,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5048 u79 79),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z5701,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩⟩,⟨⟨Z270,Z3789,Z7220,Z270⟩,⟨Z1166,(R (R Z4737 u78 78) u79 79),Z1166,Z1166⟩,⟨(R u68 Z1857 68),Z5186,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z5859,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4037 u78 78),(R Z7446 u16 16),(R Z487 u78 78)⟩,⟨(R Z1337 u122 122),(R Z4818 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u111 Z2012 111),Z5372,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z3010 57),Z6256,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),Z4252,(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1490,(R Z4917 u79 79),Z1490,Z1490⟩,⟨Z2219,Z5523,Z2219,Z2219⟩,⟨Z3351,Z6486,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3632,(R Z6937 u16 16),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),Z4636,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u65 Z1692 65),(R Z5081 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z5742,Z2581,Z2581⟩⟩,⟨⟨Z317,Z3841,(R Z7302 u16 16),Z317⟩,⟨Z1211,(R Z4756 u78 78),Z1211,Z1211⟩,⟨(R u117 Z1907 117),Z5221,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),(R Z5972 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4086 u79 79),(R Z7470 u16 16),(R u4 Z548 4)⟩,⟨Z1368,(R Z4847 u78 78),Z1368,Z1368⟩,⟨Z2056,Z5411,Z2056,Z2056⟩,⟨Z3105,(R Z6314 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z854 65),Z4324,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1511 32),(R Z4950 u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u106 Z2270 106),Z5562,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3412,Z6548,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3686,(R Z7068 u16 16),(R u68 Z169 68)⟩,⟨Z1101,(R Z4668 u112 112),Z1101,Z1101⟩,⟨Z1765,Z5110,Z1765,Z1765⟩,⟨Z2667,(R Z5817 u112 112),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z366 68),Z3884,(R Z7401 u16 16),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),(R Z4776 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1943,Z5257,Z1943,Z1943⟩,⟨(R u64 Z2877 64),Z6062,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z595,Z4124,Z7579,Z595⟩,⟨(R u32 Z1401 32),(R Z4875 u78 78),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5450,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6362,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z914,Z4390,Z914,Z914⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4976 u79 79),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2325 111),Z5581,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3463,Z6718,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,Z6740,(R u1 Z7 1)⟩,⟨Z930,Z4400,Z930,Z930⟩,⟨(R u32 Z1555 32),(R Z4994 u79 79),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2346,Z5586,Z2346,Z2346⟩⟩,⟨⟨(R u68 Z174 68),Z3692,(R Z7073 u16 16),(R u68 Z174 68)⟩,⟨Z1108,Z4686,Z1108,Z1108⟩,⟨Z1790,Z5132,Z1790,Z1790⟩,⟨Z2675,Z5824,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3976 u78 78) u79 79),(R Z7409 u16 16),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R Z4781 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1951,(R Z5294 u112 112),Z1951,Z1951⟩,⟨(R (R (R Z2907 u118 118) u119 119) u128 128),Z6078,(R (R (R Z2907 u118 118) u119 119) u128 128),(R (R (R Z2907 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z609,(R Z4162 u112 112),Z7641,Z609⟩,⟨Z1424,(R Z4880 u78 78),Z1424,Z1424⟩,⟨(R u121 Z2123 121),Z5477,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3266 64),Z6394,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3539,(R Z6789 u16 16),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4492,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1571,(R Z5035 u79 79),Z1571,Z1571⟩,⟨(R u106 Z2391 106),Z5683,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨Z228,Z3749,(R Z7190 u16 16),Z228⟩,⟨Z1146,Z4724,Z1146,Z1146⟩,⟨(R u4 Z1828 4),(R Z5172 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2710,(R Z5846 u112 112),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z431 65),(R Z4018 u78 78),(R Z7432 u16 16),(R u65 Z431 65)⟩,⟨Z1315,(R Z4799 u78 78),Z1315,Z1315⟩,⟨Z1984,(R Z5333 u112 112),Z1984,Z1984⟩,⟨(R u121 Z2942 121),Z6202,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z669,Z4222,Z669,Z669⟩,⟨Z1472,(R Z4898 u78 78),Z1472,Z1472⟩,⟨(R (R u106 Z2186 106) u122 122),Z5497,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u64 (R u32 Z3282 32) 64),Z6450,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3593,Z6910,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4596 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u32 Z1611 32),(R Z5055 u79 79),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2476 u16 16) u47 47),Z5707,(R (R Z2476 u16 16) u47 47),(R (R Z2476 u16 16) u47 47)⟩⟩,⟨⟨(R Z280 u78 78),Z3806,Z7272,(R Z280 u78 78)⟩,⟨(R Z1178 u119 119),(R (R (R Z4744 u78 78) u79 79) u112 112),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u68 Z1864 68),Z5192,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z5865,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z514,(R Z4044 u78 78),(R Z7453 u16 16),Z514⟩,⟨Z1343,(R Z4823 u78 78),Z1343,Z1343⟩,⟨Z2030,Z5393,Z2030,Z2030⟩,⟨Z3052,Z6286,Z3052,Z3052⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z4282,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1499,(R Z4923 u79 79),Z1499,Z1499⟩,⟨(R u111 Z2228 111),Z5530,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3359,Z6508,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,(R Z6942 u16 16),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z4648,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1712,Z5088,Z1712,Z1712⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5789 u112 112),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R Z332 u79 79),Z3873,Z7333,(R Z332 u79 79)⟩,⟨Z1224,(R Z4763 u78 78),Z1224,Z1224⟩,⟨(R u117 Z1917 117),(R Z5228 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),Z5990,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4096 u79 79) u112 112),(R Z7484 u16 16),(R u4 Z566 4)⟩,⟨Z1378,(R Z4854 u78 78),Z1378,Z1378⟩,⟨Z2068,Z5422,Z2068,Z2068⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6324 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z879,Z4354,Z879,Z879⟩,⟨(R u32 Z1516 32),(R Z4962 u79 79),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u106 Z2282 106),(R Z5567 u112 112),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3420,Z6602,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,Z6768,(R u1 Z15 1)⟩,⟨Z941,Z4408,Z941,Z941⟩,⟨(R u32 Z1559 32),(R Z5000 u79 79),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2352,Z5659,Z2352,Z2352⟩⟩,⟨⟨(R u1 Z186 1),Z3724,(R Z7077 u16 16),(R u1 Z186 1)⟩,⟨Z1116,Z4696,Z1116,Z1116⟩,⟨Z1803,Z5144,Z1803,Z1803⟩,⟨Z2693,Z5832,Z2693,Z2693⟩⟩,⟨⟨Z387,(R Z3984 u78 78),(R Z7414 u16 16),Z387⟩,⟨(R u121 Z1277 121),(R Z4785 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1957,Z5302,Z1957,Z1957⟩,⟨(R u57 Z2914 57),Z6114,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4178,Z7719,(R (R Z646 u78 78) u79 79)⟩,⟨Z1436,(R (R Z4884 u78 78) u112 112),Z1436,Z1436⟩,⟨(R u106 Z2163 106),Z5482,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u64 Z3270 64),Z6408,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,Z6818,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4520,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1592,(R (R Z5039 u79 79) u112 112),Z1592,Z1592⟩,⟨(R u111 Z2441 111),(R Z5688 u112 112),(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨Z249,Z3763,(R Z7194 u16 16),Z249⟩,⟨Z1155,Z4730,Z1155,Z1155⟩,⟨(R u4 Z1836 4),(R Z5177 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2716,(R Z5850 u112 112),Z2716,Z2716⟩⟩,⟨⟨Z461,(R Z4026 u78 78),(R Z7437 u16 16),Z461⟩,⟨Z1320,(R Z4807 u78 78),Z1320,Z1320⟩,⟨(R Z2002 u47 47),Z5352,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2948 57),Z6212,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z675 u16 16),Z4234,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1476,(R Z4902 u78 78),Z1476,Z1476⟩,⟨Z2198,Z5501,Z2198,Z2198⟩,⟨Z3317,Z6462,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,Z6921,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4616,Z1023,Z1023⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5065,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5725 u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z291,Z3826,(R Z7295 u16 16),Z291⟩,⟨Z1182,(R (R Z4748 u78 78) u79 79),Z1182,Z1182⟩,⟨(R u53 Z1883 53),Z5207,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R (R (R u117 Z2752 117) u118 118) u119 119),Z5870,(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R u117 Z2752 117) u118 118) u119 119)⟩⟩,⟨⟨Z529,(R Z4054 u79 79),(R Z7457 u16 16),Z529⟩,⟨Z1349,(R Z4840 u78 78),Z1349,Z1349⟩,⟨Z2038,(R Z5399 u112 112),Z2038,Z2038⟩,⟨Z3072,(R Z6300 u16 16),Z3072,Z3072⟩⟩,⟨⟨Z811,Z4298,Z811,Z811⟩,⟨(R u32 Z1503 32),(R Z4935 u79 79),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2242,Z5551,Z2242,Z2242⟩,⟨Z3376,Z6526,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3649,Z6992,(R u68 Z162 68)⟩,⟨Z1087,(R Z4656 u112 112),Z1087,Z1087⟩,⟨(R Z1734 u42 42),Z5098,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2635,Z5802,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z340 4),Z3877,Z7345,(R u4 Z340 4)⟩,⟨(R Z1232 u96 96),(R Z4767 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1929,Z5232,Z1929,Z1929⟩,⟨(R u53 Z2819 53),Z6036,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4108 u79 79),Z7502,(R u68 Z581 68)⟩,⟨(R Z1390 u123 123),(R Z4858 u78 78),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2079,Z5427,Z2079,Z2079⟩,⟨Z3158,(R Z6332 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z888,Z4366,Z888,Z888⟩,⟨Z1531,(R Z4967 u79 79),Z1531,Z1531⟩,⟨(R Z2316 u47 47),(R Z5571 u112 112),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3428,Z6646,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z6781 u16 16),(R u65 Z21 65)⟩,⟨Z958,Z4416,Z958,Z958⟩,⟨(R u32 Z1563 32),(R Z5010 u79 79),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2362,(R Z5673 u112 112),Z2362,Z2362⟩⟩,⟨⟨(R u65 Z207 65),Z3729,Z7098,(R u65 Z207 65)⟩,⟨(R Z1126 u118 118),Z4708,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1814,(R Z5158 u112 112),Z1814,Z1814⟩,⟨Z2698,(R Z5838 u112 112),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z415 65),(R Z3992 u78 78),(R Z7423 u16 16),(R u65 Z415 65)⟩,⟨Z1288,(R Z4791 u78 78),Z1288,Z1288⟩,⟨Z1965,Z5311,Z1965,Z1965⟩,⟨(R u57 Z2922 57),Z6162,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4186,Z7806,(R Z650 u78 78)⟩,⟨Z1444,(R (R Z4888 u78 78) u112 112),Z1444,Z1444⟩,⟨(R u106 Z2169 106),Z5487,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6416,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3572,Z6825,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z4540,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1601 u96 96),(R Z5044 u79 79),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R u111 (R Z2450 u79 79) 111) u112 112),(R Z5692 u112 112),(R (R u111 (R Z2450 u79 79) 111) u112 112),(R (R u111 (R Z2450 u79 79) 111) u112 112)⟩⟩,⟨⟨Z254,Z3784,(R Z7198 u16 16),Z254⟩,⟨Z1160,(R (R Z4734 u78 78) u79 79),Z1160,Z1160⟩,⟨(R u68 Z1851 68),Z5181,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z5855,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z469,(R Z4032 u78 78),(R Z7442 u16 16),Z469⟩,⟨Z1328,(R Z4812 u78 78),Z1328,Z1328⟩,⟨Z2007,Z5362,Z2007,Z2007⟩,⟨(R u57 Z2955 57),(R Z6236 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z717,Z4246,Z717,Z717⟩,⟨Z1484,(R Z4913 u79 79),Z1484,Z1484⟩,⟨(R Z2215 u47 47),Z5507,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3337,Z6471,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3617,(R Z6934 u16 16),(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z4624 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1659,Z5071,Z1659,Z1659⟩,⟨Z2576,(R Z5735 u112 112),Z2576,Z2576⟩⟩,⟨⟨Z304,Z3835,(R Z7299 u16 16),Z304⟩,⟨(R u32 Z1197 32),(R Z4752 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u117 Z1900 117),Z5218,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),Z5962,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4068 u79 79),(R Z7464 u16 16),(R Z544 u79 79)⟩,⟨Z1364,(R Z4844 u78 78),Z1364,Z1364⟩,⟨Z2052,Z5407,Z2052,Z2052⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z6308 u16 16),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4310,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1508,(R (R Z4945 u79 79) u112 112),Z1508,Z1508⟩,⟨(R Z2266 u42 42),(R Z5559 u112 112),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3384,Z6542,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3682,(R Z7053 u16 16),(R u68 Z166 68)⟩,⟨Z1097,(R Z4662 u112 112),Z1097,Z1097⟩,⟨(R u106 Z1749 106),Z5107,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2661 u119 119) u123 123),Z5811,(R (R Z2661 u119 119) u123 123),(R (R Z2661 u119 119) u123 123)⟩⟩,⟨⟨(R u4 Z353 4),Z3881,(R Z7398 u16 16),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R Z4772 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1939,Z5249,Z1939,Z1939⟩,⟨Z2859,Z6052,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z589 68),(R Z4118 u79 79),Z7567,(R u68 Z589 68)⟩,⟨Z1394,(R Z4872 u78 78),Z1394,Z1394⟩,⟨Z2083,Z5446,Z2083,Z2083⟩,⟨Z3183,Z6350,Z3183,Z3183⟩⟩,⟨⟨Z908,Z4380,Z908,Z908⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z4973 u79 79),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2321 u47 47),Z5578,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3456,Z6682,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R Z6785 u16 16),(R u65 Z25 65)⟩,⟨Z967,Z4480,Z967,Z967⟩,⟨Z1567,(R Z5030 u79 79),Z1567,Z1567⟩,⟨(R Z2374 u42 42),Z5677,(R Z2374 u42 42),(R Z2374 u42 42)⟩⟩,⟨⟨(R u65 Z214 65),Z3737,(R Z7173 u16 16),(R u65 Z214 65)⟩,⟨Z1134,Z4716,Z1134,Z1134⟩,⟨Z1818,Z5164,Z1818,Z1818⟩,⟨Z2703,(R Z5842 u112 112),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z424 65),(R Z4004 u78 78),(R Z7427 u16 16),(R u65 Z424 65)⟩,⟨Z1302,(R Z4795 u78 78),Z1302,Z1302⟩,⟨(R Z1974 u118 118),(R Z5320 u112 112),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2929 57),Z6184,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z659,Z4194,Z659,Z659⟩,⟨Z1450,(R Z4892 u78 78),Z1450,Z1450⟩,⟨(R u106 Z2177 106),(R Z5492 u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u64 Z3278 64),Z6426,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3578,Z6888,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4552,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1605 u79 79),(R Z5049 u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2465,Z5702,Z2465,Z2465⟩⟩,⟨⟨(R Z275 u78 78),Z3792,Z7223,(R Z275 u78 78)⟩,⟨Z1167,(R (R Z4739 u78 78) u79 79),Z1167,Z1167⟩,⟨(R u68 Z1859 68),Z5187,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z5861,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z493,(R Z4038 u78 78),(R Z7447 u16 16),Z493⟩,⟨(R Z1338 u122 122),(R (R Z4819 u78 78) u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u111 Z2014 111),(R Z5383 u112 112),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z3011 57),Z6260,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z4254,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1495,(R Z4918 u79 79),Z1495,Z1495⟩,⟨(R u111 Z2220 111),Z5524,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3352,Z6494,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3633,(R Z6938 u16 16),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),Z4638,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u65 Z1698 65),Z5082,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z5747,Z2582,Z2582⟩⟩,⟨⟨Z323,Z3854,(R Z7303 u16 16),Z323⟩,⟨Z1212,(R Z4759 u78 78),Z1212,Z1212⟩,⟨(R u117 Z1909 117),Z5223,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),Z5974,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4088 u79 79),(R Z7474 u16 16),(R u4 Z554 4)⟩,⟨Z1370,(R Z4850 u78 78),Z1370,Z1370⟩,⟨Z2059,Z5413,Z2059,Z2059⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6316 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,Z4328,Z859,Z859⟩,⟨(R u32 Z1512 32),(R Z4951 u79 79),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u106 Z2271 106),Z5563,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3413,Z6552,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3688,(R Z7069 u16 16),(R u68 Z170 68)⟩,⟨Z1102,(R Z4670 u112 112),Z1102,Z1102⟩,⟨Z1782,Z5111,Z1782,Z1782⟩,⟨Z2668,(R Z5819 u112 112),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z367 68),Z3885,(R Z7402 u16 16),(R u68 Z367 68)⟩,⟨(R u57 Z1250 57),(R (R Z4777 u78 78) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1945,(R Z5261 u112 112),Z1945,Z1945⟩,⟨(R u64 Z2879 64),Z6064,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z599,Z4126,Z7580,Z599⟩,⟨(R u32 Z1406 32),(R (R Z4876 u78 78) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5452,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3211,Z6364,Z3211,Z3211⟩⟩,⟨⟨Z915,Z4392,Z915,Z915⟩,⟨(R Z1551 u78 78),(R Z4977 u79 79),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 Z2332 111),Z5582,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3464,Z6719,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z6749 u16 16),(R u1 Z12 1)⟩,⟨Z935,Z4402,Z935,Z935⟩,⟨(R u32 Z1556 32),(R (R Z4995 u79 79) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2348,Z5654,Z2348,Z2348⟩⟩,⟨⟨Z175,Z3718,(R Z7074 u16 16),Z175⟩,⟨Z1110,Z4690,Z1110,Z1110⟩,⟨Z1796,Z5134,Z1796,Z1796⟩,⟨Z2677,Z5826,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z378 68),(R Z3978 u78 78),(R Z7411 u16 16),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R Z4782 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1952,(R Z5295 u112 112),Z1952,Z1952⟩,⟨(R (R Z2908 u118 118) u119 119),Z6082,(R (R Z2908 u118 118) u119 119),(R (R Z2908 u118 118) u119 119)⟩⟩,⟨⟨Z615,Z4166,Z7661,Z615⟩,⟨Z1429,(R Z4881 u78 78),Z1429,Z1429⟩,⟨(R u121 Z2125 121),Z5478,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3267 64),Z6402,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R Z6791 u16 16),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4502,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1572,(R (R Z5036 u79 79) u112 112),Z1572,Z1572⟩,⟨(R (R Z2398 u78 78) u112 112),Z5685,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩⟩,⟨⟨Z237,Z3756,(R Z7191 u16 16),Z237⟩,⟨Z1151,Z4726,Z1151,Z1151⟩,⟨(R u4 Z1831 4),(R Z5174 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2713,(R Z5847 u112 112),Z2713,Z2713⟩⟩,⟨⟨Z436,(R Z4020 u78 78),(R Z7434 u16 16),Z436⟩,⟨Z1316,(R Z4804 u78 78),Z1316,Z1316⟩,⟨Z1987,Z5335,Z1987,Z1987⟩,⟨(R u121 Z2943 121),Z6206,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z670,(R Z4226 u112 112),Z670,Z670⟩,⟨Z1473,(R Z4899 u78 78),Z1473,Z1473⟩,⟨(R (R u106 Z2187 106) u122 122),Z5498,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u64 (R u32 Z3283 32) 64),Z6454,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3594,(R Z6917 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z4608,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5056 u79 79),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5719,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z281,Z3808,Z7279,Z281⟩,⟨(R Z1179 u119 119),(R (R Z4745 u78 78) u79 79),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z1871,Z5194,Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z5867,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z515,(R Z4046 u78 78),(R Z7454 u16 16),Z515⟩,⟨Z1344,(R Z4824 u78 78),Z1344,Z1344⟩,⟨Z2032,Z5394,Z2032,Z2032⟩,⟨(R u64 Z3069 64),(R Z6294 u16 16),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R Z4286 u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1500,(R (R Z4930 u79 79) u112 112),Z1500,Z1500⟩,⟨Z2230,(R Z5535 u112 112),Z2230,Z2230⟩,⟨Z3372,Z6510,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3644,Z6961,(R u68 Z159 68)⟩,⟨Z1070,(R Z4650 u112 112),Z1070,Z1070⟩,⟨Z1715,Z5094,Z1715,Z1715⟩,⟨Z2613,(R Z5798 u112 112),Z2613,Z2613⟩⟩,⟨⟨(R Z333 u79 79),Z3874,Z7339,(R Z333 u79 79)⟩,⟨(R Z1229 u96 96),(R Z4764 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1919,Z5229,Z1919,Z1919⟩,⟨(R u53 Z2810 53),Z6002,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4098 u79 79),Z7490,(R u68 Z574 68)⟩,⟨Z1379,(R Z4855 u78 78),Z1379,Z1379⟩,⟨Z2072,Z5423,Z2072,Z2072⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6326 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z882,Z4358,Z882,Z882⟩,⟨Z1517,(R Z4963 u79 79),Z1517,Z1517⟩,⟨(R u106 Z2284 106),(R Z5568 u112 112),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3422,Z6606,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,Z6770,(R u1 Z16 1)⟩,⟨Z942,Z4410,Z942,Z942⟩,⟨(R u32 Z1560 32),(R Z5001 u79 79),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2356,Z5660,Z2356,Z2356⟩⟩,⟨⟨(R u1 Z188 1),Z3725,(R Z7078 u16 16),(R u1 Z188 1)⟩,⟨Z1119,Z4702,Z1119,Z1119⟩,⟨Z1805,Z5146,Z1805,Z1805⟩,⟨Z2694,Z5833,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z389 1),(R Z3986 u78 78),(R Z7415 u16 16),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z4787 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1959,Z5307,Z1959,Z1959⟩,⟨(R u57 Z2917 57),Z6122,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4182,Z7733,(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1441 u96 96),(R (R Z4885 u78 78) u112 112),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u106 Z2164 106),Z5484,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6410,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z6820,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R Z4526 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1594,(R (R Z5040 u79 79) u112 112),Z1594,Z1594⟩,⟨(R u111 Z2444 111),(R Z5689 u112 112),(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨Z250,Z3775,(R Z7195 u16 16),Z250⟩,⟨Z1156,Z4731,Z1156,Z1156⟩,⟨(R u4 Z1837 4),Z5178,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2717,(R Z5851 u112 112),Z2717,Z2717⟩⟩,⟨⟨(R Z462 u42 42),(R Z4027 u78 78),(R Z7438 u16 16),(R Z462 u42 42)⟩,⟨Z1322,(R Z4809 u78 78),Z1322,Z1322⟩,⟨(R Z2003 u47 47),Z5354,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2950 57),Z6226,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z676 u16 16),Z4238,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1478,(R Z4903 u78 78),Z1478,Z1478⟩,⟨(R Z2210 u47 47),Z5503,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3319,Z6466,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3614,Z6923,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),Z4618,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5066 u112 112),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5730,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z295,Z3827,(R Z7296 u16 16),Z295⟩,⟨(R u32 Z1184 32),(R (R Z4749 u78 78) u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u53 Z1885 53),Z5208,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),Z5871,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4058 u79 79),(R Z7459 u16 16),(R Z540 u79 79)⟩,⟨Z1355,(R Z4841 u78 78),Z1355,Z1355⟩,⟨Z2039,(R Z5400 u112 112),Z2039,Z2039⟩,⟨Z3098,(R Z6302 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u1 Z814 1),Z4302,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1504 32),(R Z4936 u79 79),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2248,(R Z5552 u112 112),Z2248,Z2248⟩,⟨Z3378,Z6534,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,Z7010,(R u68 Z163 68)⟩,⟨Z1088,(R Z4657 u112 112),Z1088,Z1088⟩,⟨(R Z1738 u42 42),Z5100,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2639,Z5804,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3878,Z7353,(R u4 Z341 4)⟩,⟨(R Z1233 u96 96),(R Z4768 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1931,Z5233,Z1931,Z1931⟩,⟨(R u53 Z2820 53),(R Z6042 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4110 u79 79),Z7508,(R u68 Z583 68)⟩,⟨(R Z1391 u123 123),(R Z4868 u78 78),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2080 u112 112),Z5429,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u64 Z3170 64),(R Z6334 u16 16),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z895,Z4368,Z895,Z895⟩,⟨Z1533,(R Z4970 u79 79),Z1533,Z1533⟩,⟨(R Z2318 u47 47),Z5572,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3430,Z6654,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R Z6782 u16 16),(R u65 Z22 65)⟩,⟨Z961,Z4418,Z961,Z961⟩,⟨Z1564,(R (R Z5022 u79 79) u112 112),Z1564,Z1564⟩,⟨Z2363,Z5674,Z2363,Z2363⟩⟩,⟨⟨(R u65 Z208 65),Z3732,Z7107,(R u65 Z208 65)⟩,⟨(R Z1127 u118 118),Z4709,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1815,Z5159,Z1815,Z1815⟩,⟨Z2699,(R Z5839 u112 112),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z418 65),(R Z3994 u78 78),(R Z7424 u16 16),(R u65 Z418 65)⟩,⟨Z1296,(R (R Z4792 u78 78) u112 112),Z1296,Z1296⟩,⟨Z1968,Z5312,Z1968,Z1968⟩,⟨(R u57 Z2926 57),(R Z6174 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4187,Z7810,(R Z651 u79 79)⟩,⟨(R Z1445 u96 96),(R Z4889 u78 78),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u106 Z2171 106),(R Z5488 u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u64 Z3275 64),Z6418,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3574,Z6842,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z4542,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5045 u79 79),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u112 112),Z5696,(R (R u111 (R Z2451 u79 79) 111) u112 112),(R (R u111 (R Z2451 u79 79) 111) u112 112)⟩⟩,⟨⟨Z257,Z3786,(R Z7200 u16 16),Z257⟩,⟨Z1161,(R (R Z4735 u78 78) u79 79),Z1161,Z1161⟩,⟨(R u68 Z1853 68),Z5182,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z5856,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4034 u78 78),(R Z7444 u16 16),(R u106 Z476 106)⟩,⟨Z1331,(R Z4814 u78 78),Z1331,Z1331⟩,⟨(R u111 Z2008 111),(R Z5366 u112 112),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z3002 57),Z6250,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z719,Z4248,Z719,Z719⟩,⟨Z1485,(R (R Z4914 u79 79) u112 112),Z1485,Z1485⟩,⟨(R u111 Z2216 111),Z5508,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3339,Z6474,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3619,(R Z6935 u16 16),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),Z4632,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u1 Z1663 1),Z5072,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,(R Z5736 u112 112),Z2579,Z2579⟩⟩,⟨⟨Z306,Z3837,(R Z7300 u16 16),Z306⟩,⟨Z1205,(R Z4753 u78 78),Z1205,Z1205⟩,⟨(R u117 Z1903 117),Z5219,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z5966,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4074 u79 79),(R Z7468 u16 16),(R Z545 u79 79)⟩,⟨Z1366,(R Z4845 u78 78),Z1366,Z1366⟩,⟨Z2053,Z5408,Z2053,Z2053⟩,⟨(R (R Z3102 u122 122) u123 123),(R Z6310 u16 16),(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z849 65),Z4312,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1509,(R Z4948 u79 79),Z1509,Z1509⟩,⟨Z2267,Z5560,Z2267,Z2267⟩,⟨Z3385,Z6544,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3683,Z7058,(R u68 Z167 68)⟩,⟨Z1098,(R Z4664 u112 112),Z1098,Z1098⟩,⟨(R u106 Z1755 106),(R Z5108 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2665 u119 119) u123 123),Z5812,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩⟩,⟨⟨(R u68 Z361 68),Z3882,(R Z7399 u16 16),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R Z4773 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1940,(R Z5251 u112 112),Z1940,Z1940⟩,⟨(R u64 Z2867 64),Z6058,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4120 u79 79),Z7574,(R u68 Z590 68)⟩,⟨(R u32 Z1395 32),(R Z4873 u78 78),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 Z2095 57),(R Z5447 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3205 u118 118) u122 122) u128 128),Z6354,(R (R (R Z3205 u118 118) u122 122) u128 128),(R (R (R Z3205 u118 118) u122 122) u128 128)⟩⟩,⟨⟨Z911,Z4386,Z911,Z911⟩,⟨(R Z1548 u96 96),(R Z4974 u79 79),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2322 111),Z5579,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3458,Z6694,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R Z6786 u16 16),(R u65 Z26 65)⟩,⟨Z968,Z4484,Z968,Z968⟩,⟨Z1568,(R Z5032 u79 79),Z1568,Z1568⟩,⟨(R u106 Z2379 106),Z5678,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u65 Z218 65),Z3738,Z7176,(R u65 Z218 65)⟩,⟨Z1135,Z4718,Z1135,Z1135⟩,⟨(R u4 Z1822 4),Z5166,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2706,(R Z5843 u112 112),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z427 65),(R Z4008 u78 78),(R Z7428 u16 16),(R u65 Z427 65)⟩,⟨Z1305,(R Z4796 u78 78),Z1305,Z1305⟩,⟨(R Z1975 u118 118),Z5321,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2939 121),Z6190,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z660,Z4198,Z660,Z660⟩,⟨Z1469,(R Z4894 u78 78),Z1469,Z1469⟩,⟨(R u106 Z2180 106),(R Z5493 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u64 (R u32 Z3279 32) 64),Z6428,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3579,Z6889,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4590,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u32 Z1607 32),(R Z5051 u79 79),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u64 Z2466 64),Z5703,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3799,Z7228,(R Z276 u78 78)⟩,⟨Z1169,(R (R Z4740 u78 78) u79 79),Z1169,Z1169⟩,⟨(R u68 Z1860 68),Z5188,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),Z5862,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z500,(R Z4039 u78 78),(R Z7448 u16 16),Z500⟩,⟨(R Z1339 u122 122),(R Z4820 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u111 Z2018 111),Z5388,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z3013 57),Z6270,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),Z4258,(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1496,(R Z4919 u79 79),Z1496,Z1496⟩,⟨(R u111 Z2222 111),(R Z5525 u112 112),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3353,Z6496,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3635,(R Z6939 u16 16),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z4642,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u65 Z1700 65),Z5084,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z5748,Z2602,Z2602⟩⟩,⟨⟨(R Z328 u79 79),Z3861,(R Z7305 u16 16),(R Z328 u79 79)⟩,⟨Z1215,(R Z4760 u78 78),Z1215,Z1215⟩,⟨(R u117 Z1911 117),Z5224,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2762 53),Z5978,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4090 u79 79),(R Z7475 u16 16),(R u4 Z555 4)⟩,⟨Z1372,(R Z4851 u78 78),Z1372,Z1372⟩,⟨Z2060,Z5414,Z2060,Z2060⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6318 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,Z4338,Z864,Z864⟩,⟨(R u32 Z1513 32),(R Z4952 u79 79),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 Z2272 106),Z5564,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3415,Z6562,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3689,(R Z7070 u16 16),(R u68 Z171 68)⟩,⟨Z1104,(R Z4672 u112 112),Z1104,Z1104⟩,⟨Z1787,Z5113,Z1787,Z1787⟩,⟨Z2669,(R Z5820 u112 112),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z371 68),Z3886,(R Z7403 u16 16),(R u68 Z371 68)⟩,⟨(R u57 Z1251 57),(R Z4778 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1948,(R Z5285 u112 112),Z1948,Z1948⟩,⟨Z2882,Z6066,Z2882,Z2882⟩⟩,⟨⟨Z600,Z4130,Z7586,Z600⟩,⟨(R u32 Z1407 32),(R Z4877 u78 78),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5460,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3237 u47 47),Z6370,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z916,(R Z4394 u112 112),Z916,Z916⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z4978 u79 79),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2334 111),Z5583,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3465,Z6722,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3493,Z6755,(R u1 Z13 1)⟩,⟨Z938,Z4404,Z938,Z938⟩,⟨(R u32 Z1557 32),(R Z4998 u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2350,Z5655,Z2350,Z2350⟩⟩,⟨⟨(R u1 Z176 1),Z3719,(R Z7075 u16 16),(R u1 Z176 1)⟩,⟨Z1113,Z4692,Z1113,Z1113⟩,⟨Z1799,Z5137,Z1799,Z1799⟩,⟨Z2689,Z5827,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z379 68),(R Z3980 u78 78),(R Z7412 u16 16),(R u68 Z379 68)⟩,⟨(R u121 Z1274 121),(R Z4783 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1954,(R Z5296 u112 112),Z1954,Z1954⟩,⟨(R (R (R Z2909 u118 118) u119 119) u128 128),Z6094,(R (R (R Z2909 u118 118) u119 119) u128 128),(R (R (R Z2909 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z644,Z4170,Z7663,Z644⟩,⟨Z1430,(R Z4882 u78 78),Z1430,Z1430⟩,⟨(R u121 Z2126 121),Z5479,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6404,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,Z6795,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4506,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1573,(R (R Z5037 u79 79) u112 112),Z1573,Z1573⟩,⟨(R u111 Z2438 111),Z5686,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z243,Z3758,(R Z7192 u16 16),Z243⟩,⟨Z1153,Z4728,Z1153,Z1153⟩,⟨(R u4 Z1833 4),(R Z5175 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2714,(R Z5848 u112 112),Z2714,Z2714⟩⟩,⟨⟨Z440,(R (R Z4022 u78 78) u112 112),(R Z7435 u16 16),Z440⟩,⟨Z1317,(R Z4805 u78 78),Z1317,Z1317⟩,⟨(R Z1998 u47 47),Z5338,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2944 121),Z6208,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,(R Z4228 u112 112),Z671,Z671⟩,⟨Z1474,(R Z4900 u78 78),Z1474,Z1474⟩,⟨(R (R u106 Z2188 106) u122 122),Z5499,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u64 (R u32 Z3284 32) 64),Z6456,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3595,Z6919,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z4610,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5059,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5720,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z289,Z3809,(R Z7293 u16 16),Z289⟩,⟨(R Z1180 u119 119),(R (R Z4746 u78 78) u79 79),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u53 Z1874 53),(R Z5201 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),Z5868,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z517,(R Z4048 u78 78),(R Z7455 u16 16),Z517⟩,⟨Z1346,(R Z4825 u78 78),Z1346,Z1346⟩,⟨Z2033,(R Z5397 u112 112),Z2033,Z2033⟩,⟨(R u64 Z3070 64),(R Z6296 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4290,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1501 32),(R Z4933 u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2233 111),Z5538,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3373,Z6512,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3645,Z6972,(R u68 Z160 68)⟩,⟨Z1076,(R Z4652 u112 112),Z1076,Z1076⟩,⟨Z1718,(R Z5095 u112 112),Z1718,Z1718⟩,⟨Z2623,(R Z5799 u112 112),Z2623,Z2623⟩⟩,⟨⟨Z334,Z3875,Z7343,Z334⟩,⟨(R Z1230 u96 96),(R Z4765 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z1924,Z5230,Z1924,Z1924⟩,⟨(R u53 Z2817 53),Z6006,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4102 u79 79),Z7492,(R u68 Z577 68)⟩,⟨Z1384,(R Z4856 u78 78),Z1384,Z1384⟩,⟨(R Z2077 u112 112),(R Z5424 u112 112),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6328 u16 16),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z885,Z4362,Z885,Z885⟩,⟨Z1518,(R Z4964 u79 79),Z1518,Z1518⟩,⟨(R Z2293 u112 112),(R Z5569 u112 112),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3425,Z6622,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z6779 u16 16),(R u1 Z18 1)⟩,⟨Z948,Z4412,Z948,Z948⟩,⟨(R u32 Z1561 32),(R (R Z5005 u79 79) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2357,Z5661,Z2357,Z2357⟩⟩,⟨⟨(R u65 Z202 65),Z3726,(R Z7080 u16 16),(R u65 Z202 65)⟩,⟨(R Z1124 u118 118),Z4704,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1808,Z5147,Z1808,Z1808⟩,⟨Z2695,Z5834,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z392 1),(R Z3988 u78 78),(R Z7417 u16 16),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z4788 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1961,Z5308,Z1961,Z1961⟩,⟨(R u57 Z2918 57),Z6126,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4184,Z7737,(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1442 u96 96),(R (R Z4886 u78 78) u112 112),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u106 Z2166 106),Z5485,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u64 Z3272 64),Z6412,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z6821,Z35⟩,⟨(R u4 Z986 4),(R Z4528 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1597,(R (R Z5041 u79 79) u112 112),Z1597,Z1597⟩,⟨(R (R u111 Z2448 111) u112 112),(R Z5690 u112 112),(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩⟩,⟨⟨Z251,Z3778,(R Z7196 u16 16),Z251⟩,⟨Z1157,Z4732,Z1157,Z1157⟩,⟨(R u4 Z1838 4),Z5179,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2718,(R Z5852 u112 112),Z2718,Z2718⟩⟩,⟨⟨(R Z464 u42 42),(R Z4028 u78 78),(R Z7439 u16 16),(R Z464 u42 42)⟩,⟨Z1325,(R Z4810 u78 78),Z1325,Z1325⟩,⟨Z2004,(R Z5356 u112 112),Z2004,Z2004⟩,⟨(R u57 Z2951 57),(R Z6233 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z678 u16 16),Z4240,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1479,(R Z4904 u79 79),Z1479,Z1479⟩,⟨(R Z2212 u47 47),Z5504,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3327,Z6469,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3615,(R Z6932 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z4620,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5067,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5732 u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z301,Z3829,(R Z7297 u16 16),Z301⟩,⟨Z1186,(R (R Z4750 u78 78) u79 79),Z1186,Z1186⟩,⟨(R u53 Z1887 53),Z5213,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2755 53),Z5872,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4062 u79 79),(R Z7461 u16 16),(R Z541 u79 79)⟩,⟨Z1358,(R (R Z4842 u78 78) u112 112),Z1358,Z1358⟩,⟨Z2042,(R Z5401 u112 112),Z2042,Z2042⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z6304 u16 16),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4306,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1506,(R Z4937 u79 79),Z1506,Z1506⟩,⟨Z2249,Z5555,Z2249,Z2249⟩,⟨Z3380,Z6536,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3665,(R Z7038 u16 16),(R u68 Z164 68)⟩,⟨Z1090,(R Z4658 u112 112),Z1090,Z1090⟩,⟨(R u106 Z1743 106),Z5101,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,Z5806,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z346 4),Z3879,Z7366,(R u4 Z346 4)⟩,⟨(R Z1234 u96 96),(R Z4769 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1935,Z5234,Z1935,Z1935⟩,⟨(R u53 Z2821 53),(R Z6043 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4114 u79 79),Z7510,(R u68 Z586 68)⟩,⟨(R Z1392 u123 123),(R (R Z4869 u78 78) u112 112),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2081 u112 112),Z5430,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u64 Z3171 64),(R Z6336 u16 16),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z897,Z4374,Z897,Z897⟩,⟨Z1535,(R Z4971 u79 79),Z1535,Z1535⟩,⟨(R Z2319 u47 47),Z5575,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3451,Z6658,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R Z6783 u16 16),(R u65 Z23 65)⟩,⟨Z964,Z4420,Z964,Z964⟩,⟨Z1565,(R Z5027 u79 79),Z1565,Z1565⟩,⟨Z2364,Z5675,Z2364,Z2364⟩⟩,⟨⟨(R u65 Z212 65),Z3733,Z7114,(R u65 Z212 65)⟩,⟨(R Z1128 u118 118),Z4711,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1816,Z5161,Z1816,Z1816⟩,⟨Z2700,(R Z5840 u112 112),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z421 65),(R Z3996 u78 78),(R Z7425 u16 16),(R u65 Z421 65)⟩,⟨Z1299,(R Z4793 u78 78),Z1299,Z1299⟩,⟨(R Z1971 u118 118),Z5313,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2927 57),(R Z6176 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z657,Z4188,Z7835,Z657⟩,⟨(R Z1446 u96 96),(R Z4890 u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u106 Z2173 106),(R Z5490 u112 112),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u64 Z3276 64),Z6422,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3575,Z6876,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4546,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5046 u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u112 112),Z5697,(R (R u111 (R Z2452 u79 79) 111) u112 112),(R (R u111 (R Z2452 u79 79) 111) u112 112)⟩⟩,⟨⟨Z264,Z3787,Z7215,Z264⟩,⟨Z1163,(R (R Z4736 u78 78) u79 79),Z1163,Z1163⟩,⟨(R u68 Z1854 68),Z5185,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z5857,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4036 u78 78),(R Z7445 u16 16),(R u106 Z482 106)⟩,⟨(R Z1336 u122 122),(R Z4817 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2010,Z5369,Z2010,Z2010⟩,⟨(R u57 Z3003 57),Z6254,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z722,Z4250,Z722,Z722⟩,⟨Z1487,(R Z4915 u79 79),Z1487,Z1487⟩,⟨Z2217,Z5521,Z2217,Z2217⟩,⟨Z3341,Z6478,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3620,(R Z6936 u16 16),(R u4 Z151 4)⟩,⟨(R u117 Z1058 117),Z4634,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u65 Z1689 65),Z5074,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2580,Z5739,Z2580,Z2580⟩⟩,⟨⟨Z310,Z3840,(R Z7301 u16 16),Z310⟩,⟨Z1209,(R Z4754 u78 78),Z1209,Z1209⟩,⟨(R u117 Z1905 117),Z5220,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),(R Z5970 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z546,(R Z4076 u79 79),(R Z7469 u16 16),Z546⟩,⟨Z1367,(R Z4846 u78 78),Z1367,Z1367⟩,⟨Z2055,Z5410,Z2055,Z2055⟩,⟨(R (R Z3104 u122 122) u128 128),(R Z6312 u16 16),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4314,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1510,(R Z4949 u79 79),Z1510,Z1510⟩,⟨(R Z2268 u42 42),Z5561,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3386,Z6546,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3684,Z7059,(R u68 Z168 68)⟩,⟨Z1100,(R Z4666 u112 112),Z1100,Z1100⟩,⟨Z1761,Z5109,Z1761,Z1761⟩,⟨Z2666,Z5816,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z365 68),Z3883,(R Z7400 u16 16),(R u68 Z365 68)⟩,⟨(R u57 Z1245 57),(R Z4775 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1942,Z5254,Z1942,Z1942⟩,⟨(R u64 Z2876 64),Z6060,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4122,Z7576,(R u68 Z592 68)⟩,⟨Z1398,(R Z4874 u78 78),Z1398,Z1398⟩,⟨(R u57 Z2099 57),Z5448,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3206 u118 118) u122 122) u128 128),Z6358,(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R (R Z3206 u118 118) u122 122) u128 128)⟩⟩,⟨⟨Z913,Z4388,Z913,Z913⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z4975 u79 79),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2323 111),Z5580,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3462,(R Z6716 u16 16),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R Z6787 u16 16),(R u65 Z27 65)⟩,⟨Z969,(R Z4486 u112 112),Z969,Z969⟩,⟨Z1569,(R Z5033 u79 79),Z1569,Z1569⟩,⟨(R u106 Z2380 106),Z5679,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u65 Z219 65),Z3739,(R Z7188 u16 16),(R u65 Z219 65)⟩,⟨Z1137,Z4720,Z1137,Z1137⟩,⟨(R u4 Z1825 4),Z5168,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2707,(R Z5844 u112 112),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z428 65),(R Z4014 u78 78),(R Z7429 u16 16),(R u65 Z428 65)⟩,⟨Z1310,(R Z4797 u78 78),Z1310,Z1310⟩,⟨(R Z1976 u118 118),Z5323,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2940 121),Z6196,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z661,Z4206,Z661,Z661⟩,⟨Z1470,(R Z4895 u78 78),Z1470,Z1470⟩,⟨(R (R u106 Z2183 106) u122 122),Z5495,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6430,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3589,Z6892,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z4592,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u32 Z1608 32),(R Z5052 u79 79),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u64 Z2468 64),Z5704,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z277,Z3801,Z7248,Z277⟩,⟨Z1172,(R (R Z4742 u78 78) u79 79),Z1172,Z1172⟩,⟨(R u68 Z1862 68),Z5189,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z5863,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z506,(R Z4040 u78 78),(R Z7449 u16 16),Z506⟩,⟨(R Z1340 u122 122),(R Z4821 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u111 Z2021 111),Z5389,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z3014 57),Z6274,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4260,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1497,(R Z4920 u79 79),Z1497,Z1497⟩,⟨Z2224,Z5527,Z2224,Z2224⟩,⟨Z3355,Z6498,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3639,(R Z6940 u16 16),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),Z4644,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u65 Z1703 65),Z5086,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z5751,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R Z329 u79 79),Z3866,Z7323,(R Z329 u79 79)⟩,⟨Z1218,(R (R Z4761 u78 78) u112 112),Z1218,Z1218⟩,⟨(R u117 Z1913 117),Z5226,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),Z5982,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4092 u79 79),(R Z7477 u16 16),(R u4 Z560 4)⟩,⟨Z1373,(R (R Z4852 u78 78) u112 112),Z1373,Z1373⟩,⟨Z2062,Z5416,Z2062,Z2062⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6319 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z873,(R Z4342 u112 112),Z873,Z873⟩,⟨(R u32 Z1514 32),(R (R Z4959 u79 79) u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2276,Z5565,Z2276,Z2276⟩,⟨Z3417,Z6564,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3690,(R Z7071 u16 16),(R u68 Z172 68)⟩,⟨Z1105,Z4674,Z1105,Z1105⟩,⟨Z1788,Z5114,Z1788,Z1788⟩,⟨Z2670,(R Z5821 u112 112),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z372 68),Z3891,(R Z7404 u16 16),(R u68 Z372 68)⟩,⟨(R u121 Z1265 121),(R Z4779 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1949,Z5288,Z1949,Z1949⟩,⟨Z2904,Z6074,Z2904,Z2904⟩⟩,⟨⟨Z602,Z4134,Z7597,Z602⟩,⟨(R u32 Z1413 32),(R Z4878 u78 78),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5462,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R (R Z3259 u119 119) u123 123) u128 128),Z6374,(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R (R Z3259 u119 119) u123 123) u128 128)⟩⟩,⟨⟨Z917,(R Z4396 u112 112),Z917,Z917⟩,⟨Z1553,(R Z4991 u79 79),Z1553,Z1553⟩,⟨(R u111 Z2336 111),Z5584,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3467,Z6725,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41967 ok41967)
