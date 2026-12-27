import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s41132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 114361827065936) (lf 90117)) (node (lf 88255274414891845003001860) (lf 138547525812320) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 7822347327737772490804) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007725) (lf 1022413883576811558) (lf 1007725) (lf 1007725))) (node (node (lf 1384601) (lf 3309929) (lf 7674701315354766327856) (lf 1384601)) (node (lf 103915728511147) (lf 139646432886812) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502259728) (lf 1135039055815114806) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303419347153) (lf 124808529166416) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013707411) (lf 86870344515614) (lf 140750776680518) (lf 12013707411)) (node (lf 12550824083) (lf 8855247890182446678046) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 9372026969911710318676) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001689) (lf 1153029266276384782) (lf 17249001689) (lf 17249001689))) (node (node (lf 102815008776331) (lf 131948911968263) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399665325) (lf 927836086473244716) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 124805308383252) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 1044923084547358742) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3195205) (lf 972885282389688388) (lf 1204359)) (node (lf 10847144904496058220550) (lf 1144046255673950320) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 1080962874132398132) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 1022431476434206768) (lf 7584194661) (lf 7584194661))) (node (node (lf 15944059559947) (lf 3187075) (lf 8560145035292481929272) (lf 15944059559947)) (node (lf 8707709976289488486564) (lf 1135020364117164060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761491) (lf 8855401027962940342330) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 720660612170072076) (lf 974947) (lf 974947))) (node (node (lf 83418980732527781374738436) (lf 1144001175226662919) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447573) (lf 837756398552432670) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332425) (lf 1144039658134208608) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153056760913526968) (lf 882793497827508244) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 34636696870935) (lf 1080966172666970117) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341855) (lf 9371783753541599313964) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644037) (lf 1022413882503069718) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178773) (lf 1153030366324899862) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3342673) (lf 140751985180760) (lf 1351813)) (node (lf 7046832169) (lf 1144001175226662940) (lf 7046832169) (lf 7046832169)) (node (lf 14832771213) (lf 1135009369000722486) (lf 14832771213) (lf 14832771213)) (node (lf 1957999) (lf 108864268427334) (lf 1957999) (lf 1957999))) (node (node (lf 10671497359) (lf 116557158711303) (lf 990899682778251332) (lf 10671497359)) (node (lf 12819161231) (lf 131948912312348) (lf 12819161231) (lf 12819161231)) (node (lf 102762974726248130400632852) (lf 954876377143345230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1108019663920054450) (lf 140750105968652) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84023517546404981246148614) (lf 1144008872278605868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 8412670147600688250910) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1802394) (lf 1022395190134030348) (lf 1802394) (lf 1802394)) (node (lf 141304224653501) (lf 8560117993903508357140) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88521357582479) (lf 1135020364721520718) (lf 88521357582479) (lf 88521357582479)) (node (lf 1597507) (lf 9298122878036193493036) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 1022421579353014298) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490077) (lf 1044923084815794202) (lf 3490077) (lf 3490077)))) (node (node (node (lf 335897) (lf 3342687) (lf 6789194543922755797030) (lf 335897)) (node (lf 1417387) (lf 954862082686615580) (lf 1417387) (lf 1417387)) (node (lf 100949364644900102929465414) (lf 1026938369496236086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958095) (lf 1044959920871243838) (lf 1958095) (lf 1958095))) (node (node (lf 10805715087) (lf 117656670355484) (lf 1153030369009254462) (lf 10805715087)) (node (lf 11879686313) (lf 7600833264370896437278) (lf 11879686313) (lf 11879686313)) (node (lf 8117540287063797563540) (lf 9372026966613175435342) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547829) (lf 891800696679612430) (lf 16443547829) (lf 16443547829))) (node (node (lf 5973155865) (lf 1135006071070359604) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124557991190806554) (lf 9298185920734395400222) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332689936415) (lf 1044959917515800588) (lf 53332689936415) (lf 53332689936415)) (node (lf 140754603131070) (lf 8117540251321749930004) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 88521290481808) (lf 117656670437462) (lf 88521290481808) (lf 88521290481808)) (node (lf 15369576645) (lf 954862082686631988) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960214593576) (lf 15235022942) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3326247) (lf 91270203293734) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3440955) (lf 127555966599272) (lf 548871)) (node (lf 125905692565667) (lf 1035953267681312868) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 7896161325630509187124) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 1022424878693253158) (lf 909355) (lf 909355))) (node (node (lf 1138699) (lf 3375473) (lf 1153029268558086192) (lf 1138699)) (node (lf 103915460059277) (lf 102261024309276) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948559) (lf 7896134307331279798330) (lf 16174948559) (lf 16174948559)) (node (lf 141303419314353) (lf 124809066037336) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161207443) (lf 954849991481524254) (lf 1153049061915164752) (lf 14161207443)) (node (lf 31339638579221) (lf 927828389891850270) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 1080981565830070358) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577667257) (lf 1153040261392826382) (lf 16577667257) (lf 16577667257))) (node (node (lf 12550627467) (lf 139646903238710) (lf 12550627467) (lf 12550627467)) (node (lf 103916332548268) (lf 1026915279751790636) (lf 103916332548268) (lf 103916332548268)) (node (lf 1876195) (lf 103364025933844) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 1153022669743390742) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3342661) (lf 140750643003460) (lf 1335435)) (node (lf 15503532199) (lf 774706000279355420) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 8855473082258443518004) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 103366441852984) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887652997286160605188) (lf 3416479) (lf 8560172056890246201400) (lf 9887652997286160605188)) (node (lf 8707709976289488437388) (lf 1035944469373550620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 1080966172667281466) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 103364831576076) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 837764097616855084) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 9297996769550045495326) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438467608) (lf 1135039055815114848) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153055660596461752) (lf 990879888884596756) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 52231030431771) (lf 1135009369605242938) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216672799) (lf 8412643133699505373228) (lf 69823216672799) (lf 69823216672799)) (node (lf 134705543946405) (lf 1022424877619511318) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293461) (lf 140747555454998) (lf 3293461) (lf 3293461)))) (node (node (node (lf 319495) (lf 3408215) (lf 127554087092318) (lf 319495)) (node (lf 12416524455) (lf 927836086473162780) (lf 12416524455) (lf 12416524455)) (node (lf 15906611341) (lf 113256140750902) (lf 15906611341) (lf 15906611341)) (node (lf 8523735143) (lf 124809066807384) (lf 8523735143) (lf 8523735143))) (node (node (lf 113810124955787) (lf 94566925828124) (lf 108864268386374) (lf 113810124955787)) (node (lf 1071961176731369638) (lf 1080989262411497500) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311307530389) (lf 8412679181188222074958) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566517) (lf 1153049057351761932) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 927840488210939956) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 9371900839435329765406) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057749) (lf 124805308317708) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609204256956) (lf 972880883537870868) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 105014032031895) (lf 963886877550231636) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161584323) (lf 1080958476085887020) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 124805576917028) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490079) (lf 1153025968546758682) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1106053) (lf 3490145) (lf 1153022670817132582) (lf 1106053)) (node (lf 1400995) (lf 1035926877187244060) (lf 1400995) (lf 1400995)) (node (lf 114912858267791) (lf 1144031961552699446) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 1022435875822960708) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 125353251864604) (lf 1153040264614051902) (lf 11879456909)) (node (lf 16174686353) (lf 8412490003615593103390) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834291348) (lf 9298122900026426048596) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800663) (lf 87970460450830) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877015) (lf 113258623778870) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648939) (lf 9371981904228622581790) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825364418591) (lf 1022401787338113038) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304359002353) (lf 1153049057888632852) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11208532131) (lf 1080981567239487574) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 1035926877187260468) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404841) (lf 1022413883442593828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522861) (lf 882802294725836848) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 936853186835775550) (lf 286739)) (node (lf 125906229502117) (lf 1144039658134208519) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 9298113875234985246772) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 1044959919260631078) (lf 1958125) (lf 1958125))) (node (node (lf 9597722763) (lf 3539313) (lf 1153042462697816112) (lf 9597722763)) (node (lf 103915728511117) (lf 1135009369000722460) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948497) (lf 9371873833230728282170) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107210014896) (lf 140752723869788) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220629) (lf 86870479077406) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 1026907583170396190) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108004270019068054) (lf 8855473100950141190230) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443580633) (lf 1153003977911222292) (lf 16443580633) (lf 16443580633))) (node (node (lf 51129237069837) (lf 963872583899070522) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135011022429913260) (lf 1144008871808253996) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876069) (lf 1022425976996937748) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 990895282181603350) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3260743) (lf 140750777221190) (lf 1597603)) (node (lf 2751782949) (lf 927828389891653660) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 9372080995515052818484) (lf 14564335817) (lf 14564335817)) (node (lf 1974509) (lf 1022425979412856888) (lf 1974509) (lf 1974509))) (node (node (lf 774698310208405636) (lf 3539325) (lf 1153042463234687032) (lf 774698310208405636)) (node (lf 12819243175) (lf 117654187327516) (lf 12819243175) (lf 12819243175)) (node (lf 51132995624981) (lf 9371972912422530613306) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007251) (lf 936836692819181580) (lf 2007251) (lf 2007251))) (node (node (lf 7822230218758660702340) (lf 1026915279751708677) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 927828391100006430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 9371981942711529554020) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 6789140490831622602772) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431759) (lf 963883578881130574) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325151) (lf 954857685445673004) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 124804636852246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227927) (lf 103364831690778) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3211609) (lf 7231916400593078714404) (lf 1368199)) (node (lf 15637749925) (lf 1026915279751708700) (lf 15637749925) (lf 15637749925)) (node (lf 129757137731724) (lf 1144027563506122806) (lf 129757137731724) (lf 129757137731724)) (node (lf 17114734831) (lf 15235252318) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187857) (lf 8925921308) (lf 118759873036376) (lf 1187857)) (node (lf 1071961176328683662) (lf 1135033558256893980) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 121510599237781) (lf 9371909873022863589454) (lf 121510599237781) (lf 121510599237781)) (node (lf 2072821) (lf 675618015739559950) (lf 2072821) (lf 2072821))) (node (node (lf 963857191877664902) (lf 954862086109429812) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622761) (lf 9298122870339612098590) (lf 12416622761) (lf 12416622761)) (node (lf 1810645) (lf 1022418279878557708) (lf 1810645) (lf 1810645)) (node (lf 14093884496544902529086) (lf 140750106034196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 720663361889681550) (lf 1026937269984591879) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11953868501719538221060) (lf 8855464070661142249516) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129454243941) (lf 12617777251) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260709) (lf 792723705108496420) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646727) (lf 3424613) (lf 7969849215037097885734) (lf 1646727)) (node (lf 12550758539) (lf 102258474139676) (lf 12550758539) (lf 12550758539)) (node (lf 114363102445710) (lf 138546787385398) (lf 114363102445710) (lf 114363102445710)) (node (lf 13577312604388730732592) (lf 140752723673156) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027202705) (lf 131950321729564) (lf 1153049060707205182) (lf 14027202705)) (node (lf 1466419) (lf 9371720695450234617886) (lf 1466419) (lf 1466419)) (node (lf 65427317923927) (lf 1080980466318442580) (lf 65427317923927) (lf 65427317923927)) (node (lf 7986667575) (lf 1153012773601722382) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 117656670355510) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276699) (lf 810742494550982700) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690051153) (lf 103363623280654) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162371) (lf 828750302433181718) (lf 3162371) (lf 3162371))) (node (node (lf 12013854883) (lf 1144031962157006934) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 7600896326860307644468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789388489) (lf 1022421580024102948) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375413) (lf 96767761432624) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1044939577892864062) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1135033558861054054) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 9298122882434240004148) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 124807187660848) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 3473779) (lf 140750106329144) (lf 11476787339)) (node (lf 130304812884133) (lf 113256140750876) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 8855392020763685584954) (lf 14430150867) (lf 14430150867)) (node (lf 9445818463007429755056) (lf 720654015100207116) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46731190542357) (lf 1080950781048127518) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996995749) (lf 1144001175226859550) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 9372081014206750490710) (lf 1777753) (lf 1777753)) (node (lf 17248886969) (lf 792721505279934484) (lf 17248886969) (lf 17248886969))) (node (node (lf 1279072873654468620) (lf 1035930175722176517) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4228341791) (lf 837764095133827116) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280612) (lf 140752723279892) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 7969849206241004863510) (lf 3244303) (lf 3244303)))) (node (node (node (lf 303109) (lf 3178833) (lf 1044949473497514064) (lf 303109)) (node (lf 3288670245) (lf 1026907583170199580) (lf 3288670245) (lf 3288670245)) (node (lf 14832771269) (lf 102261024309302) (lf 14832771269) (lf 14832771269)) (node (lf 15906676909) (lf 104466221916222) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593089371192508422) (lf 3441023) (lf 990896384243367998) (lf 9961593089371192508422)) (node (lf 16040583345) (lf 1135024762163740700) (lf 16040583345) (lf 16040583345)) (node (lf 48933972254741) (lf 9298239979323086733370) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 140748226920460) (lf 2023603) (lf 2023603))) (node (node (lf 47832447000599) (lf 1035922481355735084) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638441930791) (lf 9298086841542593069086) (lf 34638441930791) (lf 34638441930791)) (node (lf 977398781112287384) (lf 9372026979807314968678) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1711436586065690716) (lf 1153018271562596372) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10551960982613777367054) (lf 1026933973664432206) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 21475344440) (lf 963864884700430380) (lf 21475344440) (lf 21475344440)) (node (lf 108203214782563847118798886) (lf 1022408385213284378) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162395) (lf 936836693758705690) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204805) (lf 3342681) (lf 972880884611612708) (lf 204805)) (node (lf 8560118009301034123428) (lf 1144008871808172060) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232238784583) (lf 1080980466318344246) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911055) (lf 17181728956) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 102263641554972) (lf 17181409374) (lf 3288473613)) (node (lf 7583703085) (lf 1144052852273938460) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 1144027563506270286) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 792721504877281294) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410071) (lf 1026919680013271092) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957909034) (lf 1080950779504492574) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690001999) (lf 1022425976460066828) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304358953151) (lf 8560172037099036901396) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88521290481808) (lf 1135023663256404052) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940565910847266820) (lf 9371981911925203976236) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 62129454227529) (lf 124807858618438) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211559) (lf 140748495519780) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646725) (lf 3178857) (lf 936839988267057190) (lf 1646725)) (node (lf 11068532859376786292772) (lf 125351036895260) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 1135032458745249846) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 1044959921408114758) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812111379) (lf 139647037456412) (lf 936857580453101638) (lf 1812111379)) (node (lf 12550840499) (lf 7822230222052832739358) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 9371972926716181774420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783975) (lf 7674701296663068655630) (lf 17114783975) (lf 17114783975))) (node (node (lf 32437673631771) (lf 126452763508790) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 8855247897879028072492) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1585320401457348696) (lf 1022431474152505358) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3416479) (lf 936836693490270230) (lf 3416479) (lf 3416479))) (node (node (lf 55528894308389) (lf 126452897726560) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 8486340042399976734772) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145129) (lf 1022435873675477028) (lf 16175145129) (lf 16175145129)) (node (lf 3408183) (lf 990893083829436472) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 118759873577048) (lf 155653)) (node (lf 88255274414894044026257412) (lf 139646903238752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7896134315035445444742) (lf 7896134304032744914996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 1022418281623388198) (lf 893003) (lf 893003))) (node (node (lf 1646745) (lf 3342697) (lf 7969849220534656024624) (lf 1646745)) (node (lf 97318390292621) (lf 927843783054671900) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540187664) (lf 1144046255204073526) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419347121) (lf 1044959922079203408) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161191059) (lf 86870478733342) (lf 1153049061244076102) (lf 14161191059)) (node (lf 837768498751226002) (lf 9297969747952281223198) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415303) (lf 9372081013107238862932) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001657) (lf 1153030365788028942) (lf 17249001657) (lf 17249001657))) (node (node (lf 10671579275) (lf 131950455947318) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021045) (lf 954857684640120876) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 1022407285298987028) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 140748227002390) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3227973) (lf 990899680899203140) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1144046255808168048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 1135006070466150452) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 1022435874480783408) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 1153025970560024632) (lf 9887580933094851559428)) (node (lf 8707655931444491223180) (lf 1144027563506122780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 9371909862027747311674) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 1153006176397639692) (lf 974931) (lf 974931))) (node (node (lf 83418980840614172431630340) (lf 1144001175831429150) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 8412553054010376405022) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332377) (lf 1080990361923141728) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153056760913395896) (lf 891800697082265620) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 52228882915351) (lf 1080966174076698682) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638576148511) (lf 7822347323339725979692) (lf 34638576148511) (lf 34638576148511)) (node (lf 134705812644005) (lf 1022418280549646358) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195157) (lf 936831192174034966) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1613957) (lf 3375445) (lf 120957017243740) (lf 1613957)) (node (lf 7046897705) (lf 810742494416699420) (lf 7046897705) (lf 7046897705)) (node (lf 15906513037) (lf 1144016568389681206) (lf 15906513037) (lf 15906513037)) (node (lf 7584211047) (lf 124807858847814) (lf 7584211047) (lf 7584211047))) (node (node (lf 113810124972175) (lf 86870344319004) (lf 140750643232836) (lf 113810124972175)) (node (lf 16040583335) (lf 138546787385372) (lf 16040583335) (lf 16040583335)) (node (lf 102762974726246480931749908) (lf 9298113889528636407886) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 1153025967607234572) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546408279848181766) (lf 1144008872412823596) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855638) (lf 8486457123895660675102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14765670554) (lf 1022398488668962828) (lf 14765670554) (lf 14765670554)) (node (lf 141304224522429) (lf 1153022669609173012) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 105014166282391) (lf 1135020364855738446) (lf 105014166282391) (lf 105014166282391)) (node (lf 4765294659) (lf 9371909854331165917228) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1022424877887946778) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522845) (lf 140748227035162) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598041) (lf 3375457) (lf 8560081975002093977638) (lf 598041)) (node (lf 11611234467) (lf 963869282075574300) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465358) (lf 1035945568885194806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 140752723623998) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 117656804573212) (lf 936853182406590526) (lf 11879456911)) (node (lf 11879686289) (lf 7822194193255813709854) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406036) (lf 9372081009808703979598) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443416757) (lf 936836692953399310) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893333) (lf 1144013270325116980) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559987) (lf 9371972897029367824414) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701855) (lf 140752723214348) (lf 69825498701855) (lf 69825498701855)) (node (lf 140754603065534) (lf 8560280123490093989908) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 10805772432) (lf 117656804655190) (lf 10805772432) (lf 10805772432)) (node (lf 15369674949) (lf 963869282075590708) (lf 15369674949) (lf 15369674949)) (node (lf 132506789404901) (lf 127558583844968) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375405) (lf 140748629737510) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 17181409440) (lf 155659)) (node (lf 125906229436579) (lf 1080989263820882020) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 954862083492184116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 1022425978204897318) (lf 811051) (lf 811051))) (node (node (lf 1006739467) (lf 3408241) (lf 1153030368069730352) (lf 1006739467)) (node (lf 103915728511141) (lf 1026922976333217820) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448465) (lf 927843784262795322) (lf 14027448465) (lf 14027448465)) (node (lf 132506789224625) (lf 1044959922616074328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013756563) (lf 963857190602063902) (lf 140751984640088) (lf 12013756563)) (node (lf 31339638464533) (lf 954849988058726430) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1135024762163822678) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985321) (lf 140747018584078) (lf 17248985321) (lf 17248985321))) (node (node (lf 837756402512576650) (lf 139647037456438) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1135011022429913260) (lf 1035922479140749356) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892579) (lf 124807187431444) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 855787293360242710) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3162439) (lf 990900780410830918) (lf 1597579)) (node (lf 15503515811) (lf 810734797835190300) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 9371981916323250487348) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 124807187726392) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731940491) (lf 3441021) (lf 936849883871707192) (lf 9731940491)) (node (lf 11879669927) (lf 1080980466318344220) (lf 11879669927) (lf 11879669927)) (node (lf 1744981) (lf 1135009369001033786) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 855771899526365196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136316053) (lf 954857684640038917) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 9371783745845017919518) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792317210304249880) (lf 1144046255204073568) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1024123) (lf 87970863104020) (lf 1024123) (lf 1024123))) (node (node (lf 34636696838159) (lf 1144016568860000314) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325087) (lf 8855364991469339918380) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 1022425977131155478) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326229) (lf 1153049058022850582) (lf 3326229) (lf 3326229)))) (node (node (node (lf 581639) (lf 3424599) (lf 17181179998) (lf 581639)) (node (lf 15637749927) (lf 954857684640038940) (lf 15637749927) (lf 15637749927)) (node (lf 129757137731780) (lf 1026933971449659446) (lf 129757137731780) (lf 129757137731780)) (node (lf 7449927759) (lf 120958896332892) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892706443) (lf 94567060045852) (lf 140750777450566) (lf 13892706443)) (node (lf 1071953479747289230) (lf 1135032458745249820) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 117112149942421) (lf 8486466157483194499150) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564565) (lf 720657313769357326) (lf 7852564565) (lf 7852564565))) (node (node (lf 711652314142883974) (lf 954862082686615557) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339772813353) (lf 963857188119035934) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555767837) (lf 1022407284762116108) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139544861982818492) (lf 990895282047385620) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 105014032031887) (lf 116557158809684) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161600707) (lf 1135001672419639340) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 124805711134758) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178789) (lf 1153035864151556122) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187975) (lf 3514795) (lf 1044938478783889446) (lf 1187975)) (node (lf 1532075) (lf 1080962874132037660) (lf 1532075) (lf 1532075)) (node (lf 131405666967695) (lf 125351037239350) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225344864161882050265136) (lf 1022438074846249028) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14026940557) (lf 125353386082332) (lf 990896377935134782) (lf 14026940557)) (node (lf 132503030833321) (lf 8486276979910565527582) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 9371909876321398472788) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 1044923084010487822) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780629) (lf 113258757996598) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648923) (lf 9298239963929923944478) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364353055) (lf 124805308334094) (lf 69825364353055) (lf 69825364353055)) (node (lf 17249067249) (lf 720660612841160726) (lf 17249067249) (lf 17249067249))) (node (node (lf 11476967587) (lf 1080981567373705302) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1080962874132054068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 1022418281489170468) (lf 15638257865) (lf 15638257865)) (node (lf 3244337) (lf 891809493980594224) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3375425) (lf 972881983854805054) (lf 548899)) (node (lf 6641602578041397330052) (lf 1144039658738401380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286983) (lf 9371900851529957670964) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 140752723427366) (lf 1941731) (lf 1941731))) (node (node (lf 10403029131) (lf 3359091) (lf 140749300285488) (lf 10403029131)) (node (lf 130304812916909) (lf 1144016568389681180) (lf 130304812916909) (lf 130304812916909)) (node (lf 1080978823360086160) (lf 7896161328929044070458) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8892402629997261095088) (lf 127558583386206) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 29139004465171) (lf 1026907585519583262) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447603) (lf 1035914782559354910) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076770979996205891734) (lf 9298194958719975735382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443580601) (lf 720660612706942996) (lf 16443580601) (lf 16443580601))) (node (node (lf 51129237020685) (lf 102263507648570) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150149804) (lf 7600896322462261133356) (lf 138551150149804) (lf 138551150149804)) (node (lf 64328477483045) (lf 1022431474555158548) (lf 64328477483045) (lf 64328477483045)) (node (lf 3260685) (lf 103364160110614) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 972891879459455056) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 954849988058529820) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 927843783054671926) (lf 15638077641) (lf 15638077641)) (node (lf 16175177901) (lf 1022431476971077688) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 3359103) (lf 1153049060304551992) (lf 1171471)) (node (lf 11879637135) (lf 1026938369496236060) (lf 11879637135) (lf 11879637135)) (node (lf 46734814781461) (lf 8855473085556978401338) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 972865489838211084) (lf 2007219) (lf 2007219))) (node (node (lf 954862087049461892) (lf 1026915281966759980) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 8412643126002923978782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 9372026978707803340900) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347548) (lf 846766899831537684) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551816850382935736334) (lf 963883579015348302) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139650796044446) (lf 8412670155297269645356) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892455) (lf 1044959918186889238) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 855771900465889306) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3227993) (lf 8117360116132747804708) (lf 1630343)) (node (lf 12416589993) (lf 1035922479140667420) (lf 12416589993) (lf 12416589993)) (node (lf 129757137633420) (lf 963886874261880886) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194319) (lf 127555966140515) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973581) (lf 3624108039) (lf 140751985410136) (lf 1140973581)) (node (lf 1450033) (lf 1144040757645852700) (lf 1450033) (lf 1450033)) (node (lf 134704738771141) (lf 1035941170838765646) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007269) (lf 1153003977508569102) (lf 2007269) (lf 2007269))) (node (node (lf 963857191810515078) (lf 963869285229969460) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416622745) (lf 9371909846634584522782) (lf 12416622745) (lf 12416622745)) (node (lf 16980353237) (lf 103363489062924) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902398014) (lf 8117423157731438084116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 855771900802187414) (lf 1035944471454072916) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11953940559313576148996) (lf 9298185928430976794668) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498697) (lf 15235252384) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309861) (lf 103365100175396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187973) (lf 3457381) (lf 855775194974240806) (lf 1187973)) (node (lf 1417261) (lf 113254932594716) (lf 1417261) (lf 1417261)) (node (lf 1071971074416623758) (lf 139646433230902) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419363561) (lf 1022431477910601798) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7674638256168252850316) (lf 131950455947292) (lf 8560226106682844512324) (lf 7674638256168252850316)) (node (lf 3691421747) (lf 810734797969588254) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1135023662652194900) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089207) (lf 1153018271159943182) (lf 2089207) (lf 2089207))) (node (node (lf 14563942553) (lf 8926265398) (lf 14563942553) (lf 14563942553)) (node (lf 105015911211163) (lf 6862999537914772619308) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 1022421578547707918) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195139) (lf 103364831658006) (lf 3195139) (lf 3195139))) (node (node (lf 12013887651) (lf 125353251864672) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 7822257255745224917044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241481) (lf 1022424878559035428) (lf 15638241481) (lf 15638241481)) (node (lf 3424565) (lf 140749300826160) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 140750240350270) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1144040758115811430) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028805) (lf 9371909858729212428340) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 1022421580829409328) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 3539315) (lf 7674701319752812838968) (lf 11476885643)) (node (lf 130303739076749) (lf 1026933971449659420) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 9371900854828492554298) (lf 1745107) (lf 1745107)) (node (lf 974965) (lf 720657313635139596) (lf 974965) (lf 974965))) (node (node (lf 46732801155093) (lf 1134993976442454046) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995733) (lf 7600896314765679738910) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348821) (lf 1035953265466703968) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248755897) (lf 828750302298963988) (lf 17248755897) (lf 17248755897))) (node (node (lf 1279072873654419468) (lf 1035930177802911802) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8523341883) (lf 8412553061706957799468) (lf 8523341883) (lf 8523341883)) (node (lf 107598382910851810972958756) (lf 1022401787874983958) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260687) (lf 855766398881218582) (lf 3260687) (lf 3260687)))) (node (node (node (lf 565253) (lf 3211601) (lf 140751448309840) (lf 565253)) (node (lf 3825541157) (lf 1035914782559158300) (lf 3825541157) (lf 3825541157)) (node (lf 15906513093) (lf 1026922976333217846) (lf 15906513093) (lf 15906513093)) (node (lf 2072813) (lf 124807321976894) (lf 2072813) (lf 2072813))) (node (node (lf 9961593097067841052678) (lf 3473791) (lf 104466221875262) (lf 9961593097067841052678)) (node (lf 16040468623) (lf 1144031961552699420) (lf 16040468623) (lf 16040468623)) (node (lf 51132995510293) (lf 9372026955618059157562) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859795) (lf 1153018271025725452) (lf 1859795) (lf 1859795))) (node (node (lf 47832447049751) (lf 1080958477495304236) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930775) (lf 9371873817837565493278) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832787611) (lf 9372081023002843512934) (lf 14832787611) (lf 14832787611)) (node (lf 14020088513050675347548) (lf 7231952420594004721684) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88521357615255) (lf 1035941172919189582) (lf 88521357615255) (lf 88521357615255)) (node (lf 21475344432) (lf 8412679162496524402732) (lf 21475344432) (lf 21475344432)) (node (lf 108203214782563297027211302) (lf 1022413882771505178) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244315) (lf 972865490777735194) (lf 3244315) (lf 3244315)))) (node (node (node (lf 204817) (lf 3244383) (lf 140750106165284) (lf 204817)) (node (lf 1400875) (lf 98959670804508) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 1135023662652096566) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958119) (lf 1022424880303865918) (lf 1958119) (lf 1958119))) (node (node (lf 5435957261) (lf 113258757996572) (lf 140753059151976) (lf 5435957261)) (node (lf 7583703081) (lf 6641602572536254922782) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206549) (lf 8855473096552094679118) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549845) (lf 828750301896310798) (lf 16980549845) (lf 16980549845))) (node (node (lf 5972893719) (lf 1026919677798285319) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957909018) (lf 1134993975838244894) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 1022431474018287628) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887615) (lf 1153029266679037972) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521290481808) (lf 1135023663390621780) (lf 88521290481808) (lf 88521290481808)) (node (lf 14295802051) (lf 9298239971626505338924) (lf 14295802051) (lf 14295802051)) (node (lf 108807456308923179341512744) (lf 124808529707088) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227943) (lf 103365234393126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3211625) (lf 8560118009296671146032) (lf 1253521)) (node (lf 11068532859376786292748) (lf 126450682740764) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62128917192783) (lf 1144039658134208566) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 140752723689542) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 774706006252159006) (lf 1153035867104346182) (lf 1812127763)) (node (lf 12148170915) (lf 810734800788160542) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 8855473099850629562452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 7969849201842958352398) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404098780955983101962) (lf 126452897726518) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 855787295844155546) (lf 9297969755648862617644) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1585320401457348688) (lf 124804099981326) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 972865490509299734) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 131950321729632) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 8855274923874838855732) (lf 118211393151171) (lf 118211393151171)) (node (lf 8855486620552901755048) (lf 1022438072698765348) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424567) (lf 101165807943736) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 120958896832604) (lf 90119)) (node (lf 88255274414894044227608580) (lf 139647037456480) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486430125394151096454) (lf 927840485727911988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 103365233893414) (lf 892971) (lf 892971))) (node (node (lf 1646761) (lf 3457387) (lf 855780692532379696) (lf 1646761)) (node (lf 103915460059301) (lf 954865381221548060) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716473473078722576) (lf 1144052852273938486) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057660081) (lf 140752723771472) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403111059) (lf 927828393717252126) (lf 972891875030270032) (lf 10403111059)) (node (lf 1482805) (lf 9371756724247253647390) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1026938369496318038) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798361) (lf 1153035863346249742) (lf 16577798361) (lf 16577798361))) (node (node (lf 12550660251) (lf 138547391594550) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021037) (lf 963864884029079596) (lf 139100906021037) (lf 139100906021037)) (node (lf 811075) (lf 1022408384810631188) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 1153012774138593302) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3260741) (lf 107762877710404) (lf 1597575)) (node (lf 10847144912192706764806) (lf 1144052852743716988) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14027399367) (lf 1144013269855109172) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 1044959919931719728) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 7969876246530466807864) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 963886874261880860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 1026922976333529146) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 738678309214519308) (lf 974899) (lf 974899))) (node (node (lf 83418980840616371656237060) (lf 810742499852582956) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025317) (lf 8486340030305348829214) (lf 134702591025317) (lf 134702591025317)) (node (lf 103971162662587912732344344) (lf 1135033558256894048) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1108019664322756792) (lf 936836693356052500) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 34636696870927) (lf 1080966172666970119) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705591) (lf 7896134299634698403884) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 103364160151574) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227925) (lf 1153035863883120662) (lf 3227925) (lf 3227925)))) (node (node (node (lf 122887) (lf 3424597) (lf 1044956070567280732) (lf 122887)) (node (lf 11342766245) (lf 94561624227868) (lf 11342766245) (lf 11342766245)) (node (lf 14832672909) (lf 954876376337989686) (lf 14832672909) (lf 14832672909)) (node (lf 8523751535) (lf 114361826566224) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892722831) (lf 86870478536732) (lf 972886383780364358) (lf 13892722831)) (node (lf 16040583311) (lf 139646433230876) (lf 16040583311) (lf 16040583311)) (node (lf 121510599237843) (lf 9371900865823608832078) (lf 121510599237843) (lf 121510599237843)) (node (lf 8389566565) (lf 1153035863212032012) (lf 8389566565) (lf 8389566565))) (node (node (lf 118207768879251) (lf 98964972421172) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 8855392005370522796062) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1720474) (lf 1022399588180606988) (lf 1720474) (lf 1720474)) (node (lf 139104664395965) (lf 855787293226024980) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014166282383) (lf 1144027564110495822) (lf 105014166282383) (lf 105014166282383)) (node (lf 5570601027) (lf 1026915279752134700) (lf 5570601027) (lf 5570601027)) (node (lf 135805189808295) (lf 1044959918455324698) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359007) (lf 1153018271965249562) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598057) (lf 3408225) (lf 1153018272770555942) (lf 598057)) (node (lf 12550774955) (lf 98962489376796) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929432590) (lf 1080981565829988406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 1022425980218163268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 8926265372) (lf 8560226103384309628990) (lf 14026940559)) (node (lf 16174686381) (lf 7895981169550786134046) (lf 16174686381) (lf 16174686381)) (node (lf 9002984002601856041108) (lf 963886874932985940) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 972865489972428814) (lf 2023543) (lf 2023543))) (node (node (lf 10805780631) (lf 1144013270459334708) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559979) (lf 8855473070163815612446) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364418639) (lf 1022398488803180558) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204243271870) (lf 1153042460818767892) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1335331) (lf 1026938371710943318) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 98962489393204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257893) (lf 17181728928) (lf 15638257893) (lf 15638257893)) (node (lf 3391789) (lf 103365905481776) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 882809991307231294) (lf 286731)) (node (lf 99517413531813) (lf 1135032459349426276) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 8486457135990288580660) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 1022431475763118118) (lf 614443) (lf 614443))) (node (node (lf 1812045835) (lf 3457393) (lf 1153035865627951152) (lf 1812045835)) (node (lf 97318390243469) (lf 1035930175722176540) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595473) (lf 8486430117691059191866) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419117745) (lf 140752723837016) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161240211) (lf 963857190736281630) (lf 140753058463838) (lf 14161240211)) (node (lf 11363716797751741530148) (lf 963857187447685150) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108004270019068102) (lf 1144031961552781398) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17248985305) (lf 1153049057485979662) (lf 17248985305) (lf 17248985305))) (node (node (lf 15944730714125) (lf 927843786745823290) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198964) (lf 1080958476085542956) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 1022421578950361108) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 891816090379272214) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3211591) (lf 108862389338182) (lf 1335443)) (node (lf 1035920284480454790) (lf 86865042718748) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 9298239976024551850036) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 1022421581366280248) (lf 16175177957) (lf 16175177957))) (node (node (lf 11610988683) (lf 3473789) (lf 8117540271112959230008) (lf 11610988683)) (node (lf 12819243179) (lf 1135023662652096540) (lf 12819243179) (lf 12819243179)) (node (lf 48933972369477) (lf 1144016568389992506) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023669) (lf 882793497290637324) (lf 2023669) (lf 2023669))) (node (node (lf 810731505810817156) (lf 954857687928700972) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 7822347315643144585246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764553) (lf 1144052852273938528) (lf 119311441764553) (lf 119311441764553)) (node (lf 1040507) (lf 140748226986004) (lf 1040507) (lf 1040507))) (node (node (lf 52228882882575) (lf 1144016568994218042) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325179) (lf 9371873825534146887724) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 1022431474689376278) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162391) (lf 747685509408800794) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1171591) (lf 3490135) (lf 140753058922600) (lf 1171591)) (node (lf 11879653541) (lf 963864884028997660) (lf 11879653541) (lf 11879653541)) (node (lf 120960239304844) (lf 1080977167783411766) (lf 120960239304844) (lf 120960239304844)) (node (lf 8523735119) (lf 124809335242844) (lf 8523735119) (lf 8523735119))) (node (node (lf 13892837519) (lf 98964972404764) (lf 140751448539216) (lf 13892837519)) (node (lf 1071961176731369614) (lf 1144039658134208540) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 121510599237829) (lf 8855401038958056620110) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852564533) (lf 1153002877996924942) (lf 7852564533) (lf 7852564533))) (node (node (lf 7895918115861830975622) (lf 954862085975212084) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 8412679154799943008286) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 1022408384273760268) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089087) (lf 103364025892884) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 116557293027412) (lf 105014031999119) (lf 105014031999119)) (node (lf 1017928977795809475) (lf 1144008871808598060) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 9076870067985174806694) (lf 124806382223408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 1153042461221421082) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253511) (lf 3375461) (lf 140750106181670) (lf 1253511)) (node (lf 1400971) (lf 1135006070465789980) (lf 1400971) (lf 1400971)) (node (lf 131405532684431) (lf 126450683084854) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510795824) (lf 124807723860036) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879587985) (lf 126452763508764) (lf 1153042463637340222) (lf 11879587985)) (node (lf 132503030833297) (lf 8855211861385427648542) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721043) (lf 1026937269984690260) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986798679) (lf 140748226936846) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 116557158711350) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 9372026940224896368670) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913153249393488019486) (lf 1022413881966198798) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 17249050865) (lf 747685509140365334) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013838499) (lf 1135024762768031830) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1135006070465806388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 103365099675684) (lf 15638257833) (lf 15638257833)) (node (lf 3309873) (lf 936845490254381104) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 990896382364319806) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1080990363332509798) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028807) (lf 963869282746941492) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 1022418282294476848) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 3391859) (lf 1153049059767681072) (lf 11476770955)) (node (lf 130304007577741) (lf 954876376337989660) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 954865382027067450) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 17181728862) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46731190509587) (lf 1035914784774340638) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740197) (lf 1080950779504148510) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270018969750) (lf 9298239994716249522262) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16443449529) (lf 1153006176934510612) (lf 16443449529) (lf 16443449529))) (node (node (lf 1279038238836817932) (lf 102263641866298) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 7822257251347178405932) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1022435872601735188) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 140750106050582) (lf 3162383) (lf 3162383)))) (node (node (node (lf 106501) (lf 3342663) (lf 990906277968969808) (lf 106501)) (node (lf 3825541159) (lf 963857187447488540) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 954865381221548086) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 1044959920468590648) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 882809993186279486) (lf 9961376916589078724614)) (node (lf 16040468647) (lf 1035945568885194780) (lf 16040468647) (lf 16040468647)) (node (lf 51133264076869) (lf 9298194943326812946490) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023651) (lf 990879888347725836) (lf 2023651) (lf 2023651))) (node (node (lf 954862087250813060) (lf 1026915279751708679) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 8486430102297896402974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564368585) (lf 9372081021903331885156) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756268) (lf 8560027921910960783380) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10551960982613777399830) (lf 113258623926350) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228325425) (lf 8855392013067104190508) (lf 4228325425) (lf 4228325425)) (node (lf 57731273252903) (lf 124805308432410) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293463) (lf 882793498230161434) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204807) (lf 3277145) (lf 1153018272636338212) (lf 204807)) (node (lf 15637815465) (lf 1080958476085461020) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 116554675683382) (lf 1695823) (lf 1695823)) (node (lf 1974511) (lf 127558584074344) (lf 1974511) (lf 1974511))) (node (node (lf 3288473615) (lf 9060139036) (lf 120958896291932) (lf 3288473615)) (node (lf 62125695672361) (lf 1135039055815114780) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 1080977167783559246) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007253) (lf 720660612304289806) (lf 2007253) (lf 2007253))) (node (node (lf 1253401) (lf 963869285364187188) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 1026907583170740254) (lf 101716906541208) (lf 101716906541208)) (node (lf 2072797) (lf 1022421578413490188) (lf 2072797) (lf 2072797)) (node (lf 14093884496544365527102) (lf 855765299369590804) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 855771900802154638) (lf 1080980467727859796) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926681115941660810297348) (lf 9371972904725949218860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498665) (lf 124807321747518) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326245) (lf 855774099891798052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1253509) (lf 3424615) (lf 1153025969352065062) (lf 1253509)) (node (lf 26941055082509) (lf 117653515976732) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855844044942) (lf 1035953265466703926) (lf 130855844044942) (lf 130855844044942)) (node (lf 132507192074417) (lf 1022435875957178438) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 138547525812252) (lf 1153035866970128452) (lf 1204243)) (node (lf 3959857203) (lf 6862999530218191224862) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1144030862041153620) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 1153022669206519822) (lf 2023655) (lf 2023655))) (node (node (lf 14564139161) (lf 9060483126) (lf 14564139161) (lf 14564139161)) (node (lf 102816351084699) (lf 7600869300864496861228) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800657) (lf 1022424877082640398) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293443) (lf 855771900197453846) (lf 3293443) (lf 3293443))) (node (node (lf 8338730055520019054755) (lf 125351037239303) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 7896044232040197341236) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638241449) (lf 1022425978070679588) (lf 15638241449) (lf 15638241449)) (node (lf 3473717) (lf 103366442352696) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 891820489096872004) (lf 1597573)) (node (lf 1368103) (lf 1144040758250029158) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 1026919677798645812) (lf 5973352521) (lf 5973352521)) (node (lf 130857723248810) (lf 1022424879364341808) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 765696608578928779) (lf 3252619) (lf 7969849224932702535736) (lf 765696608578928779)) (node (lf 130304812884109) (lf 1035941170838618140) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916739) (lf 963872581281824826) (lf 14295916739) (lf 14295916739)) (node (lf 958547) (lf 1153002877862707212) (lf 958547) (lf 958547))) (node (node (lf 46732801187861) (lf 1134993976576671774) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 7822257243650597011486) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 1080989262411497568) (lf 53332287348809) (lf 53332287348809)) (node (lf 15638143161) (lf 103364831641620) (lf 15638143161) (lf 15638143161))) (node (node (lf 1302559) (lf 1035930175722176519) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 8486340038001930223660) (lf 4228309023) (lf 4228309023)) (node (lf 107598678076771388835266596) (lf 124805308399638) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293455) (lf 1153025968278323222) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1155205) (lf 3244369) (lf 990910676015480920) (lf 1155205)) (node (lf 7046766629) (lf 1080950779503951900) (lf 7046766629) (lf 7046766629)) (node (lf 14027366541) (lf 1035930175722176566) (lf 14027366541) (lf 14027366541)) (node (lf 16980484269) (lf 107764756799556) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961593097067773902854) (lf 3506559) (lf 140750240579646) (lf 9961593097067773902854)) (node (lf 12819194023) (lf 125351037239324) (lf 12819194023) (lf 12819194023)) (node (lf 64327135043605) (lf 9372080998813587701818) (lf 64327135043605) (lf 64327135043605)) (node (lf 1859763) (lf 7231952416195958210572) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 1080958476085460999) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 7896161313535881281566) (lf 31339772698647) (lf 31339772698647)) (node (lf 1802450) (lf 9372081028500401651824) (lf 1802450) (lf 1802450)) (node (lf 1711436585663037532) (lf 7969822183543728963604) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88521357615247) (lf 1035941173053407310) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926021652528) (lf 8486466138791496826924) (lf 175926021652528) (lf 175926021652528)) (node (lf 131407277777095) (lf 1022418280818081818) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277083) (lf 990879889287249946) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335889) (lf 3277151) (lf 1153025969217847332) (lf 335889)) (node (lf 3020251171) (lf 837768490630152220) (lf 3020251171) (lf 3020251171)) (node (lf 52232238784527) (lf 1144030862041055286) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718415) (lf 1022431477373730878) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 116557158711324) (lf 1153029269497610302) (lf 5436219409)) (node (lf 7583703057) (lf 774706000950558750) (lf 7583703057) (lf 7583703057)) (node (lf 134704470204565) (lf 9371981930616901648462) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 103364831592462) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410069) (lf 1035926879268028468) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751532957843482) (lf 1144001175227203614) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001951) (lf 1022435872064864268) (lf 53332690001951) (lf 53332690001951)) (node (lf 140754603131118) (lf 8117504222524730900500) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 10805821592) (lf 1144030862511161428) (lf 10805821592) (lf 10805821592)) (node (lf 15369543875) (lf 9372026947921477763116) (lf 15369543875) (lf 15369543875)) (node (lf 13282128667113555558440) (lf 124809066578008) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260711) (lf 855775199403425830) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384593) (lf 3228009) (lf 1153022671488221232) (lf 1384593)) (node (lf 11068532859376786243596) (lf 131948911968284) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62128917192777) (lf 1080990361923141686) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 1022435876628267088) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 774706006386376734) (lf 972886377472131142) (lf 10134659219)) (node (lf 12148170899) (lf 8412526032412612132894) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 9371981933915436531796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 855762000834707470) (lf 16577781975) (lf 16577781975))) (node (node (lf 102815008776339) (lf 131948911968261) (lf 102815008776339) (lf 102815008776339)) (node (lf 846779546229620890) (lf 9371756731943835041836) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401457315920) (lf 140752723230734) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 990879889018814486) (lf 3547567) (lf 3547567))) (node (node (lf 88253503491431971867082756) (lf 131950455947360) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 9297996781644673400884) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 1044959919126413348) (lf 909421) (lf 909421)) (node (lf 3178809) (lf 140749837697080) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 12617777246) (lf 155655)) (node (lf 99517413499043) (lf 1035953267547095140) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 9371873829932193398836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 124807187578918) (lf 909411) (lf 909411))) (node (node (lf 7379454317793767374980) (lf 3285391) (lf 1153025970023153712) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 963872580610506780) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448521) (lf 7822347331036307374138) (lf 14027448521) (lf 14027448521)) (node (lf 141303419314385) (lf 1022438076188426328) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013723795) (lf 954849991347306526) (lf 140751447769168) (lf 12013723795)) (node (lf 31339638579237) (lf 837756396002263070) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 1035945568885276758) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577798329) (lf 972855591146553358) (lf 16577798329) (lf 16577798329))) (node (node (lf 12550627475) (lf 138547525812278) (lf 12550627475) (lf 12550627475)) (node (lf 139100905971885) (lf 94564442882092) (lf 139100905971885) (lf 139100905971885)) (node (lf 811043) (lf 1022413882368851988) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 1153018271696814102) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3293509) (lf 1044942876427747396) (lf 1204363)) (node (lf 127004935774371) (lf 1144052852877934716) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270279) (lf 9371972909123995729972) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 140752723509296) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 8117450199120411656248) (lf 9887652997285959254020)) (node (lf 8707709974640019669132) (lf 116554675683356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 1035930175722487866) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 792721504743063564) (lf 811059) (lf 811059))) (node (node (lf 117108257235091) (lf 94566925910060) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 8855274911780210950174) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691760790363645214744) (lf 1144040757645852768) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153056760108089528) (lf 972865490375082004) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 52228882915343) (lf 1080966174210916410) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216705567) (lf 927836087681400876) (lf 69823216705567) (lf 69823216705567)) (node (lf 130307497435301) (lf 124807187447830) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277077) (lf 1153040261929697302) (lf 3277077) (lf 3277077)))) (node (node (node (lf 188423) (lf 3539285) (lf 140752253616220) (lf 188423)) (node (lf 11879653543) (lf 837764092583575580) (lf 11879653543) (lf 11879653543)) (node (lf 15906414733) (lf 963883575726948406) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 118759873077336) (lf 7584211023) (lf 7584211023))) (node (node (lf 10671480971) (lf 94560953008133) (lf 990900782289879110) (lf 10671480971)) (node (lf 855780697633505422) (lf 1035953265466703900) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 119311307530437) (lf 963883576398102606) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566549) (lf 1153042460281896972) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171548823) (lf 837768495663366196) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 9298113863140357341214) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1022401787203895308) (lf 1810525) (lf 1810525)) (node (lf 1153060609204256988) (lf 882808890990297108) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 87421577519247) (lf 963886877416013908) (lf 87421577519247) (lf 87421577519247)) (node (lf 13356277955) (lf 1035922479141093420) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 140752723329050) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408159) (lf 140750106083354) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869320014184452) (lf 3440993) (lf 8560118003799113007142) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 1026919677798285340) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967751) (lf 1135024762163740726) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992464) (lf 1022431477776384068) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 9060483100) (lf 1153035866567475262) (lf 10805715085)) (node (lf 16174686377) (lf 774706003769131038) (lf 16174686377) (lf 16174686377)) (node (lf 9003002017000365523092) (lf 8855401042256591503444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 990879888481943566) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393367) (lf 102263507337270) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 9298194927933650157598) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232641437727) (lf 1022399588314824718) (lf 52232641437727) (lf 52232641437727)) (node (lf 17249067261) (lf 140747421237268) (lf 17249067261) (lf 17249067261))) (node (node (lf 2617548835) (lf 1035945570965700694) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1026919677798301748) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 1022408385884373028) (lf 16175145191) (lf 16175145191)) (node (lf 3457325) (lf 855780696961564720) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 891817190561988670) (lf 548875)) (node (lf 125906229469349) (lf 1144039658604183652) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 8855392017465150701620) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 1022435873809694758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812062219) (lf 3482023) (lf 1153040263674527792) (lf 1812062219)) (node (lf 130304007577765) (lf 1080966172666970140) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948553) (lf 8855364999165921312826) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014928) (lf 1044959922884509788) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7748434236364146507923) (lf 86870344859678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 86867861487646) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 972895731106496662) (lf 8486529212276024311894) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17248985273) (lf 720658413683654676) (lf 17248985273) (lf 17248985273))) (node (node (lf 51129237069845) (lf 954865384510095418) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198956) (lf 1135001672419295276) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 1022424877485293588) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 972880883672088598) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1044943975939375174) (lf 1597587)) (node (lf 1384489) (lf 837756396002066460) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 9372026952319524274228) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 1022424879901212728) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611021453) (lf 3506557) (lf 8560280143281303289912) (lf 11611021453)) (node (lf 11879669903) (lf 1144030862041055260) (lf 11879669903) (lf 11879669903)) (node (lf 51132995625029) (lf 8486529196882861523002) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007267) (lf 891800696545394700) (lf 2007267) (lf 2007267))) (node (node (lf 954846693886673028) (lf 954857684640038919) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424759972) (lf 7896134291938117009438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 8855473108646722584676) (lf 14564384981) (lf 14564384981)) (node (lf 1007675) (lf 6493992585651732906004) (lf 1007675) (lf 1007675))) (node (node (lf 52231030431767) (lf 954876379626373198) (lf 52231030431767) (lf 52231030431767)) (node (lf 140200551866527) (lf 7896161321232462676012) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003056068993060733092) (lf 1022435872735952918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211543) (lf 792721505682587674) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3178841) (lf 846773497975144484) (lf 1237127)) (node (lf 12416524453) (lf 94564442800156) (lf 12416524453) (lf 12416524453)) (node (lf 129756332327052) (lf 1135020364117164086) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175194343) (lf 12617277534) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600770206283894702214) (lf 98965106622492) (lf 990910677894529112) (lf 7600770206283894702214)) (node (lf 1071961176731336846) (lf 1080990361923141660) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 134705007239381) (lf 9298122896727891165262) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852433461) (lf 720658413281001486) (lf 7852433461) (lf 7852433461))) (node (node (lf 963853893275631750) (lf 954862082686615559) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 8855401012569777553438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718556701) (lf 1022413881831981068) (lf 68725718556701) (lf 68725718556701)) (node (lf 14093884496544902529118) (lf 1044938477575929876) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7010483411371519295630) (lf 1026937272199315540) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 8486529189186280128556) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 124806919094328) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 1153049058291286042) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384583) (lf 3391845) (lf 7674701309857208188966) (lf 1384583)) (node (lf 12550758563) (lf 1144013269854748700) (lf 12550758563) (lf 12550758563)) (node (lf 130855844044998) (lf 131948912312374) (lf 130855844044998) (lf 130855844044998)) (node (lf 13577312605488242360368) (lf 1044959921273897028) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14027071633) (lf 126452897726492) (lf 140750239809598) (lf 14027071633)) (node (lf 1080961228892078224) (lf 9297933719155262193694) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 1035944469373648980) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 1153011674090078222) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877013) (lf 116557292929078) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276715) (lf 9372080983420424912926) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690051161) (lf 1022418280012775438) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304291885296) (lf 792721505414152214) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11476983971) (lf 1144031962022789206) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1144013269854765108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 124807187562532) (lf 16175145189) (lf 16175145189)) (node (lf 3326257) (lf 990888685782925360) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 104464342827070) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1080990363466727526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 8855401024664405458996) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 103365904982064) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 3424627) (lf 1044938479991849016) (lf 10403045515)) (node (lf 103915460010125) (lf 963883575726948380) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 8486457139288823463994) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464106941382832) (lf 140753059471464) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 29139004497941) (lf 1080950780913909790) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 1134993975837900830) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108003719927611542) (lf 9372026971011221946454) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248887001) (lf 738678309751390228) (lf 17248887001) (lf 17248887001))) (node (node (lf 1279072873654468628) (lf 1026922978548154426) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 4228341815) (lf 7896044227642150830124) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280644) (lf 1044959918052671508) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211535) (lf 7674701301061115166742) (lf 3211535) (lf 3211535)))) (node (node (node (lf 172037) (lf 3457359) (lf 114359947477072) (lf 172037)) (node (lf 7046766631) (lf 86867861291036) (lf 7046766631) (lf 7046766631)) (node (lf 5302214667) (lf 963872580610506806) (lf 5302214667) (lf 5302214667)) (node (lf 1941733) (lf 140752723574840) (lf 1941733) (lf 1941733))) (node (node (lf 81605370651179753903570950) (lf 3408255) (lf 972881985733853246) (lf 81605370651179753903570950)) (node (lf 12819243151) (lf 1080981565829988380) (lf 12819243151) (lf 12819243151)) (node (lf 51133264076821) (lf 9371981919621785370682) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023635) (lf 87970326233100) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1035922481221517356) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 8855364983772758523934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368537) (lf 9298240003512342544486) (lf 14564368537) (lf 14564368537)) (node (lf 1711436586065756252) (lf 1153011674492731412) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10551960982613777399822) (lf 113258758144078) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926021652528) (lf 9371900847131911159852) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563847118798918) (lf 1022407285701640218) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326231) (lf 891800697484918810) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598023) (lf 3293529) (lf 7231952429390097743908) (lf 598023)) (node (lf 15637881001) (lf 1135001672419213340) (lf 15637881001) (lf 15637881001)) (node (lf 44535523139655) (lf 1026937269984591926) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718439) (lf 17181409379) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 102263507337244) (lf 140752253845596) (lf 5435957263)) (node (lf 3288702993) (lf 1144046255204073500) (lf 3288702993) (lf 3288702993)) (node (lf 134704738771093) (lf 1135020364117311566) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007221) (lf 747685508603494414) (lf 2007221) (lf 2007221))) (node (node (lf 1677910037) (lf 98964972765236) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 1035914782559698974) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 1022424876948422668) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 1153025968144105492) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 855771350710796430) (lf 1080980467862077524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940565910645915652) (lf 8855473077860397006892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243913) (lf 124807724400708) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162407) (lf 990882088713158692) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3457383) (lf 891803991993270310) (lf 1384581)) (node (lf 11068262641749675245580) (lf 6442893340) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130855776862350) (lf 1080989262411497526) (lf 130855776862350) (lf 130855776862350)) (node (lf 141303419363537) (lf 124807858077766) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1543675923) (lf 139646903238684) (lf 1153049061109858372) (lf 1543675923)) (node (lf 3959873587) (lf 7600869293167915466782) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 8855464092651374805076) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 140750105985038) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 125353251864630) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 8412526040109193527340) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12986944728738600517712) (lf 1022425976594284558) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 891800697216483350) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 126452763508832) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 837768493180338228) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175145161) (lf 1022431475628900388) (lf 16175145161) (lf 16175145161)) (node (lf 3522869) (lf 855785095008075832) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 936856485370658884) (lf 1138823)) (node (lf 10846928731713944436742) (lf 1135039056419192944) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7047094345) (lf 1035926877187604532) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 1022425978875985968) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3449251) (lf 855785090578890808) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1080977167783411740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 8486466146488078221370) (lf 14295916691) (lf 14295916691)) (node (lf 958515) (lf 720658413146783756) (lf 958515) (lf 958515))) (node (node (lf 83417800140907063963435012) (lf 1144001175697211422) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 7896044219945569435678) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348761) (lf 1135032458745249888) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153056760913527000) (lf 855771900063236116) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 17044242358287) (lf 1035930177937129530) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341879) (lf 8855274919476792344620) (lf 8523341879) (lf 8523341879)) (node (lf 130307766132933) (lf 1022408384944848918) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326223) (lf 891795195900248086) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1220741) (lf 3260753) (lf 118757993988184) (lf 1220741)) (node (lf 3825606697) (lf 1134993975837704220) (lf 3825606697) (lf 3825606697)) (node (lf 15906611409) (lf 1080966172666970166) (lf 15906611409) (lf 15906611409)) (node (lf 1941677) (lf 124807724630084) (lf 1941677) (lf 1941677))) (node (node (lf 113809185431691) (lf 3539327) (lf 972885284268736580) (lf 113809185431691)) (node (lf 12819193999) (lf 126450683084828) (lf 12819193999) (lf 12819193999)) (node (lf 102762974726248130400632900) (lf 7896161339924160348238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 1153022669072302092) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 1135001673023848492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 954849988864278558) (lf 34638307581975) (lf 34638307581975)) (node (lf 14765670554) (lf 124809066274904) (lf 14765670554) (lf 14765670554)) (node (lf 141304224719037) (lf 8117396136133673811988) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014166282395) (lf 1080977169327194190) (lf 105014166282395) (lf 105014166282395)) (node (lf 21475295280) (lf 8855401020266358947884) (lf 21475295280) (lf 21475295280)) (node (lf 135805324288199) (lf 103364428587034) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391773) (lf 87971265757210) (lf 3391773) (lf 3391773)))) (node (node (node (lf 598033) (lf 3318163) (lf 1153049058962374692) (lf 598033)) (node (lf 3959791659) (lf 927840484519739420) (lf 3959791659) (lf 3959791659)) (node (lf 52232104501263) (lf 117654187327542) (lf 52232104501263) (lf 52232104501263)) (node (lf 2089199) (lf 104460249186366) (lf 2089199) (lf 2089199))) (node (node (lf 9731956877) (lf 116557292929052) (lf 891817186132803646) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 6862963501421172195358) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9003002018649834406084) (lf 9298239990318203011150) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547861) (lf 855771899660582926) (lf 16443547861) (lf 16443547861))) (node (node (lf 5972893717) (lf 1080962875541815348) (lf 5972893717) (lf 5972893717)) (node (lf 11585104749883086422042) (lf 8855464062964560855070) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701903) (lf 124803965763596) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153061708850118846) (lf 1153035863748902932) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10805821584) (lf 1144030862645379156) (lf 10805821584) (lf 10805821584)) (node (lf 14295834821) (lf 9372080991117006307372) (lf 14295834821) (lf 14295834821)) (node (lf 13282160193960348811304) (lf 124809335013468) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309863) (lf 990883188224786470) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3260777) (lf 140750106263600) (lf 1646737)) (node (lf 97318390292645) (lf 138546787041308) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 1144040757645852726) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856689) (lf 1022438075651555408) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403094675) (lf 810734803405406238) (lf 1153040265150922822) (lf 10403094675)) (node (lf 12550824099) (lf 8486313008707584557086) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 9298239993616737894484) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249001705) (lf 1153025967741452302) (lf 17249001705) (lf 17249001705))) (node (node (lf 10671579283) (lf 131950321729590) (lf 10671579283) (lf 10671579283)) (node (lf 855786745484361882) (lf 837764092583657516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401323098192) (lf 1022401787740766228) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3383707) (lf 87970997321750) (lf 3383707) (lf 3383707))) (node (node (lf 88255274378863047984037892) (lf 138547391594592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 9371783757939645825076) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 140752723410980) (lf 893027) (lf 893027)) (node (lf 3211577) (lf 104466222415934) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p41132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d52907c1dd209548363288762a4170eec904c8a7115220528d2c653234921a637587528ef71dec43452078cbe1d92902c1dd2085480e0828152a4030dfc35f853ea3ff146c27d51f78c5647dc3a74515893a127c019450f8a2a1adc28751fd8ca61872399c72d0e6647ee8e891f98e5a1b9c32487508b77160c2dd473d8d8e1cf28fbd1d10e7147d61d6875ea3e70b6433451f190ea22e28f7c58d0b1e00ca873c47b21cd47b637485650e9d47ae33491e9914e22a444551e7a24622228f2c63f2349478e23c8474a3c319148efc72d0ea1477616c866ca3b718dc30e51d984d647228ebc5890db218d42d651d5819a09ac1d582cca3a7162431c91a4a3a3470c4594875913e21d28e7c3e90b75473617b8358a397125c27c51c9830a0dfa888c49b22211d3e396874ea38f151c29e51c58db61d1a8e1c8b51149470632d822ca37f196c8bd51bd80ce20043c3c8870f0d46ee1e38404866f010412281e9042d0cb619686b3066d46e607681e2816300f414880b0a36f128429f41038206040436051b585f20dda8d9c03f0daa1b5c09a51b18d721afc28651af807e05b404351ad8b8210a48ca51ab83d208528d4c6d7066140e680784152031409e12382450541407e80f9027082e40e28d3c6370c6217ea817cdd90822376a80ed01d205e103c813501d882a106c80e501f883e106c80f51a584ca18728d1c6590c3946560289194a343090411e8fd0a33f01441248086a33b03fc096519b8cbe0eca8ccc0ff02da04b28cbc2610c7e18728cac22d0062101a8c9c0530852021a8c8d04d0cca40ea8c7c29105dd46362c586f90d81462e14b917ea3131b5c19a518781fe0c8c09651858c7e0a828c1c3670315460607381d8a2ff00f405847cd91461f328bcc05122f145ee122917aa2fb05c40f0517b80a207a41165179845a006c0434005801e0014000806707d61e04415c8a1105545de31a86d90e9145d639686eb07521d5a8b8c433010d456e2ff873b22632294688c77f100a224c1ac860b0d5517fe2ff86050d560d6467dc897113e202263ec0fd026530a639683a722ae44e43ab4bd780f614e2403c4970a3613e23e3cacf0f8e2d9469c872d18520e5463e86eb22b634442ad8753116e1de440391710e5a156c3a988b30efe22945eb8d372262218c2a0855319f645ce28d8578a2e30e540bb818519660bdc1ad515b9a721f1c5b28acf185231f41ca872d094244a40bb8185196614f417b835b100a1dfc4528bd70aaa34da8acc66108ed44d637b85310a1944760bf81830065445645a880486c31cb417b86eb06c244e43a850eba2a215da5ebc54d17ad42ee35f854499b709bc13881df83be1512614c7c716ca34e461488130efe20144598cdb21d6456488e8cb299b71cb40bb818519660e6c8ad835b0c121a943a84c298f8e2d9469c8a17142a30a4659839b21d605fc0c190bb0abe156c66d8d11094244543b78e63217a406c1c681bb0dae1bdc360851705f644661fd8032a22b42ec69c8555223142ee69c87c716ca30a465990eb02ee0e6c1dd82d30e5a44cc69b9115217644d44038779116e1d5480b8641037a0b32875cd39073645cc8ae917122b242ec3a190eaa263151c2a59130a2e734e43b79171a2b243ba88acd390f8e2d946148cb30736098488a876f071e42f288ac61b0c32445289fc5550e8d30a60c28c2922dd4476396911d072a44fa88ec72d223a45be135837e98530be46148c7d073e45b61a483b8a2d70be419a516983a60adc0e851678a3615da8b2c5890b55458e30a874aa2c31ec444e8798a2bf07dc1698278a2bb151c2a0515b8e5a0d641ae86a502ee1d4c8acc55b225234428abc72d074e05e48aac25f06b9206e45f83bb0efb1df440d5153885a1c7a8a8d12310c51f1e69c87c70ac606748a7c1dd200d4536368914b8c761d2a8a4c13b0369451639c860506b134be1ee803297af44845eb87370e721b0c36486c50d8e187c6148d2f19f6450e10891418b120f8c2d85131a28e33ea896c6c90c561cd23e3cd39225a34e439687c7196645043bf8813114a450c69b91312289451e24d8542a28b1cdc39c86c90c5630a41c08bd6a2870e0c61483b9069231f28a0c8b31a72158c396913f8ea61bac63e47c78f8e34dc89d8acea27b1cb489e51338e5a44cc3bf88a5225e201c3bc88b7227b1d4c3aa869b0bfa1cd2897c35b0d3e44ba89dc5630e5a05e42a691330efe229439b869b0d3e1d4c1ad9139916e44de4548806a2671cb440288b306b61a943a947c78e5a44cc40288070efe1de443187c7116e158c39687530dca1ba46888acf02f206d409b84a10a2214f428c85470af144ce899913586ba0d6c12f82f517ae0e1c614513382f22b3a898c54d159d44be1ae86050e6944b61d48c7c90731e544508838a2570614894c4a10a89449e1e384230da61b541f251259026448e45a88b2a24318ac39c511f8db61d2a88ecc7d0dd60bfc50b87530e9e0e541d486410c9a2d9466d826b019a0b4416682470459445688a8cb304d618ec30e51178a861afc1be51158e5a285c50a839b222e1de44039114a22f0e6c3968d23116e155488c87530dd2445a88dc4a10a7944662ad91178a7a128468851158c76155430e825b04d209b41ae81772227150c0efc4a7095200ca0eec1dd00f6077a888c5530a79443e03d808105dd) (ReplayFast.packedGroup 6 0x4bd4966806900864adc01f804123ea472445986d705f20ccc1a392db23b21cac01f803d008225dc49988e9073e41747ab8ec304ea064c1db92092241476696692dd073e47641d08900a5bb1cac36286270e6a229c4548815007a0104021905d1d86225c1db90dd04ea4bc296dc04105f21b5c01f8333068e4b9c02192b7072a4b6c1b392e125ba23a2970c72b0c4e1b1439a92d7914e22a440a83b8916701a497a91f52392010c95b89590c4e1b1445986f512ba4b844a248b380d24bd48fa91c904d61cac02192b712b21b143138735114a22d445992cd25f64b5c03a80770d6625141aa839f0e4247e42f3895ca5f70e548fc895d0b164bda8e4c65512c64bec135898900ea01cc8e4891f03b20e746ea861ca39309ac17c91c8a5f74b9c47b92db06ce4b728fac6f323e94be61d088968fcf223c3f352f580ea0c1403b8355259a0e4c97a52f78caa179c2e482b123f54bd601f804125e7416c7a8830b21314bc62f38936a5df36046a492ed831a36d2975c3e91ced4ba631386c5112d4b9e01f80410dae45aa96fc9770d8a4b7a972cfaf1e32063475352e3a24a0ee2970c39f112d4b7e4bb89790c4e225a39bc72b0e6d4b7601f803d24454b4e796818d1d714b462f386f5257d494e140861ca4473cb475c818d1f8547ee2f3864f0d21470e39a90f1a386494a86ed0f10b2a437241bc88f106d3ed6754818d1f613ab601f803d00863c84756818d1f6927fe9118804923722c43be83b6912f1cac8fd873490db13fc36044ad843a0b22034d2d30d6a185c35d86bd0d5e27fc2f38a190b9e010c95b8a0d00ea01cc01f804100ee01e4966893f130a45e437792d110e62584199871d09ca276425689a900d24b746ea44ad8d9618a42c0872f259e0bdc4028809116a227c43688970b2e1aac25984ad1b2901a64c286b50d7601d400c806925b60eac48d814b1b3a144409d89ec90e707ec43952dd80e600fc020826b05f20b44199837f037a45f296dc07500e60eac0ec52d986061b0296ac8bf23f14b4e02192b7141a27fc2e792cd127e4b544c2887312c24b6431486550b0200fc020922113524b3c40288b510da166436589d925a60e3c19652d38e3a4b4a439c6290b021b3417983490b320c343fac873111e1fd296cc6290b021b0c36b859912c221cc1798349111e1fd418652d787260dda96ad2cd127e19544ff85e71432010c95b8a0d007e01040fd89610dae261496a83330d720be496889a9259e203c40e88bf246247e451252d5927e07ec4b086d7130a173c38e87070dde24fc0fd89610c5200fc91089a90e5e0bdc9678805101222d444f886d112e4b5496989d8a5ab160436585970d56125425984ad0d820c4c7a452d3807e010402184e50d7e0e3c19a52d1872a0e7c3af8a24a59f097c92652cd807a0104172826105454b2e1798349068133ee67d86aaa59307ec6f752c78b2a3a5a962c2311c214a7e94f8066a5870abc15b837ea583019c94f80a89e6700fc020811d07263cca95fc64f0b9127fe4ff8a25257b1bcc91852bba22a204a4ffc65513fe1a3a95bc589257527fe4ff8489138211e495b52bb8da617bc2d552b78abe193401e804308a64adc922874f14321b942c585e70c9e4ae62e486910556187295bc547256b22cc45a88630af54ace297850ca563223c43952af8c9216da3c2c89d0f0a019a93cd27900cd49fe033927f03f94ab636286270b020ccc0fb85990e6a4aae438889f11554aa60b38086a54f4a349458722a54b213c3d6c8a10f594a2e0b8928a912b22a444a86aaa54713d44d952a190a21e8e45187a2a53f1e3c3c1529d81ee04fa94dc3e91a4d4a660b4814aa52f101c23b5295872e3212949c34311721fee44f87faa523227c44b86aa90a72274429479591421e52947c39b073e31023c7c8a30f1d4a360b9928b81da021a944c4310e3d4a1e0778086a50b1e3c45187aea507011c3d7813ea503019c0ff927f8f9a1e0a93ed1370ff11e1e033878710a949e693c8784a4f7214c93cc89d107949de02682d08f9f22743e75275941e284c043527381ca021a938d125076d49be0ba8086a4db0b9432a82cc89d305640b084fa89c3138435884e8a4d71adc29e526984ce499e1318032a4cb15342bd526381de07840418492a3eb197c8fa52618e5e0e9443451c58aa6471292fc0ed03c1212e44f884aa4bb05d4129925b81e2021a92cc81d101d21de4478876a39b1cbc1d291cca4af1cbc17b83a306b1495620085c6a4a722cc40287518e5a1d443528358a4a34454452524f8a8a1adc3b2524d8e5e0e5c8e6524ba3de1872924c1dd1bc9477631291dca48f22a443251cf8b06473a922c6e70c921d3a921c0e3019d490635d8542a47f0b4c1dd523d87d216da91dc6b305fe137c1ed8032a47312242395237885e021a88bc49b0aa2150a889d113222d1ee645087b8a46b1e1c033511384de09c4889480390be200a3bfc77f0fc548ce318868e910b19143a7460f910a183a918c6510eb947f631991fca45f1ac429e522d8df61d72915c72b0dd21d4a914d0bb06fd489e2538032a44b126c29e47798ef2229a911c77f114a1cd2910c26b0c39487e13583ad0cbe1d9435c837ea43b033423a521b87c6112a90cc26b075a197c1bb86b90ec9485e40983ba8eab1cb43aa521584e206241be521380fe020c0ed52118c9a)) (q (ReplayFast.packedGroup 6 0x4d7636892af086a1c8a9adc10526b3059c0a5535784ae17ea9aac3a107714d4e887935184a60d529a7c783269b1f7c10f534b859a0b3c134822ca69305b4096534784d60dda9a2c2f506b54d0e0859341860600a40c5533f820604b299ec211065d4cee315873aa673126c2a883e309bd4cde3b98796a66b1eb43bb53338db2459291ec6f7010214cc393923d0e45486e31b921aa66318ec3a3532f812e490a996c097019d4cae082818aa653197c98653278a321c9a992c55124494c8e32f922ca643197c3b1531f8c6e1b7c1f19164a63b1b4489fc63b227d4c6e2b1855d0ac2320c632931718994c66928835ca62f197491653158c76155c3a3530181de076a8b3c54922cd4bde2ab83e4a583093410d52af8da21c82956c2550bf54a7625085450d82145c0859298a52f04140a5528b81c2021a91ec6d30bf548ee3799186a3ef212c27c518f878e101a8c3c65d0eb9456e3b88776a2ab0c0491d5145806a4b02897c72b25593cce1828f32a2431cac8fb505d8e56456a45ac72b228922a617193009147162497b4601803e4a5a2ffc6010bfd2286395912e8b5716242d5489f8dda48f244ec54d20090d861d283608b73160c2dc489b8d6e417244cc0472539224e2c192ae911f094c945488d8e5e4552443c72b2241220e0b3835490d31cb44344135807a04d243fc16d230d21f6074918e86bb1cbc1ae45978b02165a08fc037023d16de2c185b6840700e410141ff807207fa100c039040107f601c81fc87af00ec1eb43d380760f4a1e8c03b07a10f5601d83d4814b00d405240a7806a029a051c035014502a601a80a88283011c0a0413f808e04fa0a1c047028504f6023813c824700dc09140b5808a02d205cc045017102de02280b6817b011405e40bb808a02ea110c0490441088e0248222843f012410f4125806e04921ecc03b07b1081601c8204844b01241124121806e04821f6c04b07d90fbe02583ee87d7012c1f543f380960fca1f8c04b07e11d4e39687528fcb22a43f247bf91521efa437c8a910dd1e2645a87888f8b22d43e24825910e20923eec8870fb91f4644387d08f27221c3c9486b910e21fa3cdc8870f3520fe443883e9063221c418482f913a21f2411c89d10451f6e44e87da8f6322743d847a5913a1e9240ec89d105d1fde40e87f68fd320743f447c3903a1f0a426c86b10991f2643587c88f8321ac3e0460f911e183a438c88f11191fce44f87f2908b227c4224861913e21c2408c81110c120a6408882891032044441485990222162420c811108120d6408883490bf217c44047ed90be1fb23efc85f0fbd1f4e42f87d28ee7228c3b94821914620823b8c8a10ee11f5e45087d68d57226c355478b91321aaa3c4c8930d55019e3c580668f071e2403347818f06019a3bbc78100cd00563bb80148eeb1dd400a47738ee60052908c72d24210d66397835886b71cbc1ad435f8e5e0d7a39dc72b0e751ce639587388eaf1cb43ab45998b0216622cdc5810b3516762c0859ca5ab163496a5299809e4a62921c04d24854afe2c592bea627122495c51c38c62470a936c26124d9470602891c0816303a405851bb80a646ea8eac66123a9480e0279202a3db19348f651ab848a46aa8ccc03f233146b612591aca33b00fc8ce53118126462a116c0510459101e02984068817014c205440580a61012201c053080510260298408842b010410a41f58b1e07d21e6c58d079904ce01f8132825f00fc097412d807e04b22e6c58b0b9931f601f8c7c829b013c0a6414f809e053a0a9c04f02a505460278150819f01340674131807e04c20a5c04f02954c3e01f81348b5b16242d645af8b1216ba2e5c58b0b9517262c585c88b8f162c2e342138082084a10dc0410435085e02082168433010410c43e580860f92896c72b225916c62c485b0a56f18b495b52cd8c664b32893c043224d1dc63b88014a61b1bcc3ae530b880e16341e586c09d3f3a7c787818d1ed54c26360810f26054c1e30d827104de1b04982c4a3094a00ca981c61b013a47ba2dcc6490b714c0613080e501d60b2c8bd82a2a5ff1abc35a871ea5fb013402882caa5f71b4c2f7871ea4ab1bdc329858b0bce4952394c72900a6143a97bc58f0c36085c15152f58daa14dc3915153a2a6157c2ad8ccea2a7335c2b28d0a8b571b4c8a985aaa5e31bdc28886b10e454b7e37b86d50a5e1c8a96ed0230b2a3f5a94bc02b252d1ca637b850f0a220f2c20247278e4e1ab439452db82e6078a96ac427085a0f32968c16902ce1c8a95ec71f0e4205d41aa52b98ca611d2923c6d509361b02791cf251d96116c79151d99d563c7c0c99014a1bf3bf4871845b21bd47267de8f7d033e3b9a8e1c65309121a52407c25f074a4734407881d25a9229e92388a6900b1cac8e1477f8efe201282ec6b10a021c8a4ffc6c50c4e1cd639587349167162c9684069a59a195402192b7116627fc03489971266097c1cd8977239a203c40e88bf23f2281c2c585e70dea4ae2034c06913fe4b344598043256e189c36291d920ba43761cf839b12cd417639586270d8a1cd445288b5100a0104021889720ba47242f390dca3b34b343958735114a22d44028043256e0e5444b91c90b161bd497b51c9a5be24dc967899a93ff01a496688b3257a1cac02192b71356283c4a089890c4e1b144ff92ce9167) (q (ReplayFast.packedGroup 6 0x3dc0ba8ff700c6017c0328439087a3aac8ec853707ca16442d28fd50616047c3d387930fa2028c0068200a8d710342088417201e4de48065469878e145aa33c4930d0e406aa32c08b0171518e22a9017088210e4755900d081e403c2348edf011651940b4817502de3dd47fb8f1f0a66518aa32cedf0116405c2068dd528c214e438887050e3a134426286c11fee3c7ca318f75020e053aa31c06300be06b407b80b70f321ec409e833d235a3f72a30c08b00c6017c27585051eea06b405b87990f6204fc44c80f51e3e490e268812e8f771c5c80d45b38aa214e2112c0fb02f604fc3d887ba83cb115480b845d1dbe3754208900f083a404c20683c7080613fc20f9019237616fc2d086c10a0a3dd427585bd0b82014c021806300ca08947d98097021600cc0f2826928c20b243ef80e3248609543da819d010e22640b78f1e8b43168426983e4844b1044807841d202610341e38403202e14147ba841f203246ec2e08fdd09d616cc031805f00ca05dc07d81a303a604fca2f87b50f5e3aac3ef878f28c2089405181e7067a06440c68fd51fee405478f8fff063e05d4266930ea8c31034208841f201e40648dd85b30b8208847ee545f8122037c0674751a24644543a8545d902a204c89b91230ea11a8635086a728b7477ca2cd13906b1515e98294390a1a052488c5455849a085a8f5d1eb0e75514e1278214a8a30bcc186c3490619513e36385490e6d48de0219236a89b221c92892cea8974aac2cb54498d4a0d62a23c08f016d511620e8e82a88712dc09054418f06217c2f0543f9b5a13cc740543d89421442a1dc62b0d8e1cd2a1cd3050a2150de37391f923e2224aa1ac6b90d7e1442a19c10f0065463e211918ea863079c0fe542f851a0852a16d16507c2463aa15c6c50e6550a6021803d089d509e95a8754a84b09ac1be542384ca507c9fe542182de4c3aa0fc6b306f950768e88738a8371bc41ce813b0372116c27e44c18a36047424b84c0a5174a2c166541982ca0542a0bc7a30f5d50560cf8edea8271fcc18754118d9e503e1a482f3281b04741875401873a5002a05d20922d95026363933aa80f1e4c3d35405873a0452a01c11d0985500609d86f127f14ffe4338578a7fb18f41c28748a7f704140a653f986920bcc1a153f7917a22bc3aa87530bfa1a6c39d53f58c7a1d229f9c6e30d814fc632c86fd0802171a9f7c1fb0d9a16629f6c3a910d14fae3638736a7d31b743a453e78c0a1cea9f2c26105494f8e13082cca7c3098430e53df8cbe0eb43b253dd84220cd29edc36b0d814f6680d83671f854cf6370933ca7af1cec8e88752a7ab1bf436053d38dc245929e8c09100654f3e364873aa79b0bcc36493c6a797058c0a553c9842216b29e3c5830dde4a42138c27106f5450e36f9142a78b1b2439b53c384be495a9e0c78911494efe3c28798a3ff125c8ff53bd85ee0d6a9ddc16902a14e46073844ea6371fdc3554b1580fa02040ed4115962a4c6c08a939118de158c3b38c82a49706240c3837324954e469c8911102294e466378c59022a2c549dd8c830aaa14f42508c6507424e449d753bb822a1d9c98d53938daa138a9c2c49909c54e0e1ed84de822b0454912855102294dce0bc835aa6c30be419852058df61d924bec56b272504566408c5918de152408a86c7162a25f42ae8c65225205dc36b8beb0e6e22bc3e0938292fb31bc08a86ad18b2320498d8b1512fa320c9c2870b0bfa1904324864d0f8e31342e3939726c125f66408c5918de152408a86b10d5a1b1c98d8b150e1a4dcc4be8c650e6e144445281370f8a06d48f1c1770a890a6614c861c930305940a54115822a320462c8b1518de26042a492049303157488d8c6492fb0e54903411599023164363854726361cdc458877d115e1dec3e088a50f8a2c54637876f0de625f44c08a7d03ba4eec2ae856118ca313432e91290eca05dc1ca8199032e0eec1dc8115023a046411f80d9069e1ff440087ad246a050429081b30afe02cc8f153bb8d8e1cdc457877b114a1f149d285791bc2401c6328519094214442a286c1026e05dc1b581b5073230fa9dcc7a30f014ede10893b58c7216c29d9c3830e954d861f38c650dd24d829d8c6610c394ebe374851b275b1d4c8a88578a7570d9c1d9513b874e44ea8aac49b222e15440c49154a75309941bb53a785f21b029d2c6c70a364dc439b5279a4f2120a9d1c8b70ef21cea9d0c6270d8a1cea9cfc26523694e7604a917ea737081c150539982e2021a9cbc6590d621ab420085c70e2214329cac6c70dd2146c9c58578a6372c54637931b241d4e4e1d09210a53b4a7428653918a9629f29c7c62b0e694e3645583e723ed4e2e43288630ef2448c9c4c73b0bfa1d3a9c3c1dd20354e162a486c30d661b5c3698beb18ee189c39d88a5115e448c3e08755072a0e9c61f826b06fe05dc9c1ca7d023a065a9c0c49b09bd4dfe8e88734a6fb196c2e3537b83da084a9b9c6c30daa1b443698c59190231dc28d85490c4e4dca9bcc3c708054dde39a9375a4a20d6a9b9c73b26e322bc3bd8578a6df040c18b812ca6db0f9c237536ba52e15129b4c3d11052019a9b3c6350db21d1a9b2c42708521c7a9b1d041206213d47c153618a361524363849709f21cec3bc88488b5717cc2d543e18c6e0f848b2535f84d60b42999c6352665) (ReplayFast.packedGroup 6 0x18548d385c105a116fe1958fe70996010c2df90110822107c807901904aa464a2dfc04306563f9c2f190130996103421c85bf04aa021c027804d1eea3b7c2e984ab09aa3c7c07b94708ba701447ee840d0bc6404c01285a1009e3dd480a843b0e2e1d1c38e8ff7067a25bc19e89750a92261a2dfc04306563f9c265840d2072014c1e38087049a10ec2df948307c916fe81c832b1fce103402184cb00a6021c1268fd5048e3f740f382531fee406421c85e32026018c03284ab09aa3c7ca40830b28f204942e987a1099f1f5c110432b86563aac3dd84ce8b471344264853c899f406420f841b202210f4806432b8bc6404c265840d06561eec80c9039083e106c808900d087214e427f853c893f16941f2432b8656521c7ea804105a6132c20685a3005a008407a948d04a2021c24f8edf01ca404420b900d0b4a50dc1398214893f008420680410996094404380f50956027c2f19013016603cc24f900f081e40342669470893f127c2558f1f013e178c809840d1baa16fc281947723b2063426785e8a91f042c36045bf84a200b401784070b7e1c442f286c105fa085aa46c5a301ea12ac19594871faa01042f190130996103480c9039083e106c808900d099a5234a388edea91b00840728469010e4de48dd865b0452140c2e445a389560caca438fd5013e178c809840d0f76406481c841f0836404480684cd23b2168c03e8245291a3b7c23493792376140c95f8492a91b406420d900d20720cac78f84cb00c6017c206808b28ee4de422a80b90f32053c3d28f7528ff03dc09045a3a072406420d900d083e40440298041099610342d18086a8ef178c809806309d6141480b8f7501ee06b409094171131168e0728edf1e3e178c809840d091651c49bc80f70a0a3dd21e0c1ed042d0caea438fd50082178c80984cb00be10346ea94771f6602342d184d509a2132426b900d202a106c2078417032240648079011014609440298791010e208c1e085bf06561b0418e812c8b47521c7ea85e32026132c6ea947f201a106c80c8705025e0cae128802d02060cac2d18216a8ff521c7ea85e32026132c2068dd51ffe0ca4098802f07ca16942d490390206140c29c5477a90e52347ea43c1895651dc2c883d7078251faa46c4cb233a0ca47ff548b89aa04baa43c7bb04ea027c2f1901300be406481c841b201a521c26a84cd23b2522c3c880a8a917027c2f190130836403426684d523b23c7c25584cb00c61e9409080f501ee3dd4a44c505029d521e81c9019083640341e381f7081a0f94a42c63729071b4c2d6547f8a5e101aa3bc07d0bf612342978408a8e71c14360546d89d614e2a33c0ff025d50de04f85e32026018c02f84ab09aa133478f91d902421e9c3c980a88f77178c3dd9012a80f501c09045e98d82042c7d945e38826403c0298419201a107480884212032132c02f840d0bc646ec22a84691dbe10f42458eab246e022c12882551faa3f9c13a946528e602922f1c413201e108480c8419201a014c26585e30bd217b491b45e9883a122c80845e38826403c21090190b7a103420e9011083240342e080530996178c07280f1059d178e91b85e90925132e206946d2026107420984192022403c80683c7099610e42f183e5286e058c89384e2a86f1034a36901308324034209900f083a404403d8421203250dc21c901528ce3dd42348401202e3b7c0ea856f28fd178ea3690130832403420e9011081a01ec21090190826403c1e39437087240542f184690802405c76f856f28ee3dd40ea947f835a13cc5a55477a8da404c209900f08424064a1b85c11fba106480685a51faa079c2c8841d202210e480a843d02ce058c7fb8f1f23b20c2c25b9478a86f132ca36901308324034209900f083a40448c79017286e10f421c90150dee15bc28881631e3e476425b8aa6a86f51b48098419201a1034209900f2376107480884212032020424483e30bf5132ea3b8f750d6e51b48098419201a104c80783c7083a4044210901900f6103421c901528fe132c1f285e308d2119c80b87651dbe0754279856f035a2d745a58401286e2d5a2f1c4050bc6124aa3fd46d20261064806841d202210e480a94771eea1ac4209900f078e108480c807b081a3c7c07b84b728e23b7c234840528fe124c2f183e4a8ef51b48098419201a104c807841d2022017c20681630a1204249bc845508d23b7c0a9819d28ed520621e91d8a8ff0f1c20184990872138aa3cc06300ca0804a3c8124a8db51b4808841f2032105c8068411201e14cc206853728f551e63e987a8a8db05bc0b48f7528da1eeca3c547d867a079c111547b878e463c2f283e4a8f3115402f90192072106c234900d202e3b7c0d69477887a10e475591d928eb022c05b80a328e71e3c3cb54719e3e018c02f843d1d5647640458121280e028aa36c533081a51ac808946d201a106c2079019201e102403d85e7092551b6a3680310a6651ac80881691eea05bc78f80f702ea3fdc0408063087210f41ee91d928e21e443d2811f060a0c2c10b8fd4a8e305bc299946b202210e421e91d91d5651b41ee8031005610349bc900f02d23dd478f80f702ea3fdc03d808100c6017c05180a9011609cc76f8215019e3f540ce9017061613dca37c11f282e04faa36c40d0a664de481c946b202205a47ba816f1e3e)))) (q (q (ReplayFast.packedGroup 6 0x1d2a4fac397259e274695d83ba91831b849e44007808e001c76947878f0e14922e2c6110c2a0b3202bc52710622152003cd7d009601247818ef100ae17042e280070e3e1c8428294ba904b07c418145c38c72459202bc0491de2012c7818d7d00ae08b401681f1000e55b48ca814e800f1b5400343f982d2522202bc04b1e06021404080571e121414203802f029d015e0248ef10492092c993400981fa04b2003ceff00963c0c00391271e01001e4e88ecd07f2012c78185c30a0a3c2478584eb1dfe012477884b91182001c4a78009104a164419b8eef0b2a0c2c78687131de9002602785731dda3c140b280ef010e467c1228ef506163bba003c4b90012001c02a8057060a518409149d19dfe1b5c63e495b878e0f921fcc04b1e06170c2828f091e1613ac77f80491de20fe42148425084645ec7868f051e023bbc2b98595104a12e47668c7d0dc227d2412c00900aa015c29283d5104a21522e1ceff00923bc40258f03235a3c344ad8f0913a2020c042814f005a03f42e1822c93a3256c784804b1e06012477891ad1e1a2744ab5814e93a33bfc0258f03005e00b407e84070b873b340258f0300923bc42e186ad0dae449c369955d1e023bbc25c859513a1256e0258f0300923bc48d68f0d1dfe05a40a780fd0dae449c38a86d31d9a3c0477a83371dde0c2c2ca895a9dff0124778804b1e0635f477f81690a0a109c0a7802f296e17142034eff9dda0124778804b1e0655940248ef100963c0c6be8eff005e00b4083822d2ada02142034eff82ca0124778804b1e0635f40a7814b2ada070c0f88eff045a091c1248ef3076a3bd2ab6c5090a161b028cac08301024652ab5c1670e4d55a6124822caacf03f40b1814eaacb17042e2871eaac707a410953158db64c52ab0c0e922fd557e12382550b95557610b833704a21722aadc2ff04de0ddaaacc16b0259555e2d8825122c9007688b85510039555631b83dd0b61554e31f82a6803b007417c86bf0d6645541ed84e72aa305bc8ce554f81d203c4227554d8e061c3c360539181de4e42aa5c6310922552607384508d0b3ba47bf81ab202d19ee342867b0c39551e027804d03ad55160c290bb2a81550e66d837caa83061466d837eaa7f03b496d553d8dd6477aa83c76b2a0d54ee127821aaa7300b410b53fd8da24ff2a9bc64f0bce1a3aa9ac4e5088a138a3dec79b0f794fce24c93f28d331b443a446978d32184434b489f8b06227aa99c1dd1efd54c63bc85e2aa5f4e3c8f491f2aa5b0bcc37887888baf08f42eb552b8da21d9c89f55298aba04ec7bf552782ce0542a92c8ad10e2199aa91c1dd206d54869bf91deaa3f081ca74551d88021bf4286551ba6fe1d3aa8cc63b2a2f15543a5511f8aa6447a8d1c58b2345545692c88bf23bd450636f9140aa2706142a25511873e477aa87c5d10c8647caa86c3950ec9542e8ef860906b1542616c8278a3e718948f955078ca248b298dd45105e64c6aa82c2510435540e2f28724aa030fa48f68565117620dc23054ff8ece48eaa7ed2bb076d53ee16c83b6a9f3097c1ac54f78b9e0b4c33454f587c64ada8a1c63f228553ce1d49148a9e305dc2a054ef830a1502a76c3a11036477aa74c2f929d153ae3e481b4a9d345ac197816d025d539e311873890df21bc44554e58866124aa71c1732601538689191dea9bf18dc225845322ca03ac2fa85f3010d53762e88596a9b71adc39254d98a9a1ce2a6bc185222d53562a39224a9a7479c3a754d187c6139aa67c177222d533625086c0a79318e49e454cb8c46532639c94c78a8e446aa62d1e70ccd348e2a4873c8f8f1f1c69154c38bf201a404354c18926179c2044109820e0424a39c71128e550e60c8819f28e905160168027028a50e2a5fc30b03f952f620391a3080552ee0b387150e1252e60a794b78212041c36054b58122037c8bf945f296719848cb54b187d652be41a879ea95b09a4115865b059152ae268949ea95312e4a53c0f702455296308844ea947112430e54a185f60d52a30d46107a1527e0b5812e8fc316d411043f18b6a08841f888350fc152768ed83e487b31e3c41080a507b209cc2c8821aa9370c8c0985499906a1edaa4bc6570ec952563c187ed05bd175e024803903ce175c11087d70f961ddc2ec81fea927133c3e55491886610c4042808306aa1b5c38f548d81d6124aa43c13d2903004410f547982e2078aa3bc429081151c632e8474a8d701fc0f147638cbe0ec43b154638ae642327d3c4f71f4d518641487aaa86f124c04181e2a50344548f5c81307714436332910c8baf00e42eb85d12501469e250850ca073021403e8492a03317441e9500fa09640ec2b89046a01b041494c4fdd81ce4b6a4c3c4d112eb508409786d7020525be31191ea8f7710543c245e9a2da48242f1c6230ba71b2439a45bf877e19a4438881889a718f436e874a8997110c30e432b898e134c36041e586563f9c2df80f12022105c80680e91d56038c76f808b03ca104480785e32026132c80b85d328d61414a308f7503aa40540d685711661174e80b832b1fce16fc0789011082e40340748eab01c63b7c04581e5083e4064208900f0bc6404c26584750c2216f42289461231d16fe1958fe70bc6404c265840d0b7e403420d840f082e4064807901104aa1a2c8c9803d0926119c234946308a6) (q (ReplayFast.packedGroup 6 0x84a192c16d261e0c9c19256bfacc60f92b5ec41d01ba1ddab5dc6df0b5d5ae607d8140ad6f13bc22c83eaad6b011c0ad8784a7a7084c9e98214ad67169410b544381f2057c0c79442ad6305843c256af8c661a4ab56c12f261e009cb0c820d22fd5aae0749674ad5320e424056a786160492b52c0ef03c55a8e15f861cad4305bc097565f82de597c097569f8dee145ab4ec0ef25b545c612a9170ad37026c30e56998b7a119c202569785f600cab4ac6532d2718c430e569183be061c019528782ca4a1a918c76b24611d7e32f83b10ebd5a3e31895e926255a3616c938f2d1747a433656898d621adc391489b8a1e1bdc44d850cad0f16342c586bb0d6a1434b42c42508090b3e0b581d8858f0b3c30c82c6ad0714f4358874a9d9b18d47665163a36a1b748b15681916e44dc9de5673ace6112aa79c56929e559fe45692b10b3959f62c6858907c9537631094dca2a322148a8857cacf7038499654f3a7da53cc3e488bcacf31ab435c8330acef039cb3ac09322fd55061d28a76a20b1afcaa050fda2a634b2783cf07220a116c87e56738c7e45fc22656718c9e1a4ab37d12323d91ee60bd87b90f41574607b95d0acdb06fc2a05623882e0f0c22c9622a8ff055ca3f566b819e11541f855dd869e577409e56698806581c203548f821a523ab33c1932ccb022cb3251418c6e45028cac0812329599606980a2acc718dc2d64287850e1872b1bc3c32c6d15b62b8856cacc300ec20b9234acbf008400c816f0862021ab2ec427010d57fe04795feacb71c2438a8102acb30694aff5657a46a595642a8528aca720d403345c78dea171ab28c70d0e0252dab27c19f02f50aa621a9648853f0a7c30a82a88e0f1c1c360564d82825266a4c83eeac970c14091564982e657c2b23c1bd296959162e0822cac770634b1d5643885e0f92b20c429080d170e10985c3042d58fe073917eac7b10b429c563b811a028ab1cc6fb2bd958de20883eaac6b095c043563382e603840f055dd90061ed2ae8c1572bba5742b18c24906a958be0dd93faac5b022c06980b6ac5717bc3168690ac5352dc0a6520d8ed64832b13c42708055896082814eac4713dc1f556218756517ab0fc251232545868b095faac3b248c48f8086ac3703fc92147bb80961eeab0cc0190042021ab0bc1ed0605585600b801f010d46ce8d9812e864b040c0974315864a0c54360561380f601f41898354ac2304b48d9d1b30205583e37b86f5080d583602583c326d1582e130910eac1304c418b83270d81581e32c85c8ac0b140c37a918eac070c848cc5601812a187224fc42f093d558e1229562abff116c05b55fd833e02d2afdc19f288d573e01b95ceabf30704a5a548b81fe522aafbc08b014957d60b493faabe7037c8bf55f1807a039c04355ef88d618721e8c40f07860fac1e88821105957b632e87648ea30e6c12f8750abd71bac1cf834924e2477a269c38709a557a615782bb0c39579e27a813eabcb03e4185811e84fb09d4052427784ee181413e534d83ce4d32af1c7df04454a8609092a10a49490e0b7924297af01fc5eb55e18462079c10055df893214bc36a84e4abbb505c09055db892618c4229517181e245c2a8bc08f01694c9e31e86af264e545aaecc09723dd55feabf8abcabaf448c3a955d58cca376aae9c1572ba303dc09e55bf8b2a37baaddd5bb1cde105c74152c5ab7e4b146fe55cfa46a1e9c09055cd808200f415354558b12163ca2a546b810651aaae5c0dd01aa35e2ae4c1e31b9d571e0b180fd025d57160b581e2ab870ec43b255c182d6039c0f155bf847a08dc6f355bd807600e46f955bb883e106c733527f83ce49fa721c5b51c8556e62ab812eab631ad435d850d0c2e11bc6c08ddb1bb23774aca95b11bc156de1918db69c03380471282331c21380612082371c0156d66ee8de10ae6376aad9c7b3027d56c622c84ef197d56be0b295ad83860762ad5c16b261d56a61ad81970f822032ad3c13f254a1492ad2c0ff026500260b180089b6f16242c795769aff36f46db830b1afd568e2348404ab4316546eb559f82ce567635a86bb0a21566e2c5858f045956662c4858f04a2085aacbce7109723a32acacdd709723772ab9c5890b1a4c541f25327a7921d0c1c3863d264e55caac9c5890b1a13341f2532780e64c9c6f255738c7a0e1c9e487432ae5563e42f8782aae73794ac79572919b23344678086ab230cf46ce5489807e5222ac7c07300ea078aac6c16d261d562e2b88de0ab1316242c58a6b14d2174453355878b12162c67c8d010ba233f2ac2c8b7226e0d6aac1c5890b1601c403785faaae30e6cab855819bd61654717557f957e1744560557d82ea021c129957caae71ad4357957325b61c8aabec24f054555ee2fb868ea5131ad4357843325114d9635a86af26c955e62b28b30aaeb060caba4eff8ad6331a4fcc6b50c2e1aec2c5804f009a014c4fc851708ee278c77f89b6aaef093c10b557582fe47ba744cdcf1b920c2c6c04db19cee3a2427a8db0aae74c9ca3c5571873e30e2ab7c2e50d2155ae0bb955d8d761512a5dc25706a9522607f809323dd51862c4858b010602042fd53c98d7614f2993c07d01da039c451519580fa078a784c4d128413c060bb85429dff15949754ef58ed248c2778c7430a793bbe219868b1da703c42494ecd8db2) (ReplayFast.packedGroup 6 0x125c2ff435d87320d72b9ec4a70952576eb9e861ca85301e4021803d00e6576ca14578b8912113abc4c1791f615e1e1d895ecaf0b443c8dc53a9870a4ea2bc1c17303c15e061d69346aef70b4cbbd53e18c7a4c9c9f052838ee6055c941577f8df6570abbec043008216c2bbdc39d0779570e32f95c2826305b4098515f8c5a1a4c8af85acaef31cdc3fb88b0aeef0b4c349513182f206622ffc72b072e0bdc37885ff22621cd282ec2f70d8e4172bbac4212cad5dce1328392aee305e43fa576f8d8e1cac24b8ffa8d4f182c3538358a0bb125c82e576d8dee50f2bb4c5cf2ed15dae11594f686f70dfc1bd82f907255da61a38724aecf18dc227520184d64802b7bc6d32ded536e35894da9d6b063475a576586ce4012bb1c11d12c55d863308474a81f503c4c4575f84d60eac1bd54fb869253eabaec2f92dd95d6e5ea85d117b15d6635986b90e495d5e928938ea37b46f41a7505d8de24172baac349061d5d4e02880530b991f7610f87dd0f655d460fb81f4ae9f0e741dc46e18dc24e9aba6c6fb234d53ee9c7920929f55d2e32f9204ae930ed480a57478c6e4592ba2ccaf11822fe2261c0370076130aba1c58b0cb6465a7fdc5831ff55d060818132ae7f1f7c3ba459d8b3a514296cc02f00624b62b9ec26d04d200cab9dd48f031533ee39782f7259e1bc467d57378c524ac43f3973704f60f3c04f844cae7312e481e57378c52165ab9acc830feb0e5c9de459d8fea1672b99c03107ba5bdab98c027025d5cbe0df81d8a9fb53f4a7c4ffb8dda4a4279fc6570df2172279dcffb1e763cfab96c2d913e95cae16c83baa5034a049de43b7902a0edab94c02b005e062a9eec6e127b94afe37e92be9dcb3dec0d68ee4ae4f3b747b981ad200d42960c990049ff73cfc25b84bb21493cf67738f7d035a410a79dcf3b096a3cf276dcffb1ee206b476d5725843a4b2ab91cf0f1e5606b4765572182da519ab8fc26505f20e041be539f87024e7ab8eccdb2e3934be3708d2ea49f0dfc30c924ea2df0eb48b7571da1760df2b8dc6f70a215c6625d8f40ae2f10b41f2570bae163fbab8ac5e52e271bd42e45711823a3c72697c63722ca34bc2d651b5875646d2b87c06710821202b86c6d30bca598ab85cf19031e3ebab84c05307fe00cab83c0eb2ce942b62e88d3a90df18842e8950f10de4fba853c25505dd3cfe8568f3f0972429ab82c04f009a0752b81c0f105dd5c0635f836b0a85489e1bf86c1291e062491351b1a3625bfe94c8516adfb189413d56fb805e5afab7cc0e305dd48a666d92289a5f082c69756f78b62555c10956f5874215a491556f38c62194c989846f2be65bc64ad844ea43b198490e56ef873e54f2b76c26b07560dfaa74c631262657cc228545385f253a407f916b28a60cc2a74c2f929d20854040824f025e0cc2b75c6330d294e6e131939aadd35ba41cd839718b95ba664d839f186953de32d82c929ee17228dac26b2369030e0618470aa870614aa15527aa4e05440b18330adcf1bac891911523be182492656e58c62492ab71c9ff114a445489186c50c4e4ddc1ae86a50c12477ab70c6270d8a1662b6fc4a70a795b7631f8452a4af1cd49289256adb7191416c95eaadb31cd4452911507361bac92686092a415b0645286092d815b5e13086330c39469631991a48fd31fa4458568d85ea4dcaa7cc2f529f1506e2b3941aa98717dca6154df8da6537a9d1c62327454d9e3119366a69b08ec9a6560d881e5832aeec1592bb958260b69608a9831094a6043f1882a0fc29d2c54927494ebe2ad93aea617014c98551cd8dd64732b2cc6232d1957f606b9658a873035ca1c5501811e57f20a2c07502894f2e07e93caa85b1934a8046a18c6e50b2303c6070d4148f6041923c9147184c451569785ee5a5aa9ec6452a795ade20996b6ad4f0574b535287809e4a1ab6ac555229957960ae95e4abff035caff427d81b209f2af3c15b2bcd57de06b95f6a8eb034ca3a54a982b652a23f0c2370fc152fe11d94bea8f710bca3d56d38ac64fb2b59c2512d655a662149698a2c70e0c8b1548b82de522ab22c24b2c8950c61189430a93705b4a4d489f8c96227a2d0c42f0b41508e1c29422a8cb034ca3256d18a9e5022a17c24d285d4ce636f93388b731b9c2dc489982ae2262449c6e7112504d60b5813490ff00fc43f487d84a621f2af9c0912be55b3e0b59466800f0114003495b8846256aac9c42d2b25525e37c9496a76f1b849db56cd8c76447a9bcc42326f146ee21191baa35701048d555158cc2033416851cd874a54548e6569784be0e941ac53a3a74654f29bfc2fd2d2d4d9e9bf953c8ed31da4678862319e615543b48cf10c4633cc3108ced26ce5b343b38cf4ad9b1da4678862319e618945d884d3181618846768ecd070a325417a839b28b61ba4b65d11b19c94a860af92a0ad930b949f256c591621cda918c6f324615b0688a83589deb17c41f04769ad8a5b0467a86510ed25b2467947698ed25b0467a86ad1de91da6b608cf50ed244fa9f4c38727d15b263138ced2d8716248cb56c1ad923254b60839b2d855b26b6296c919e6189c676865523a55b26b6293fd8eda4ff2b63c55509a55b165d8862b19e61db45d8862919da18ac67986d9227d5b0ea2d86eb18a95b0617b8c54a8b717f4302945aa4df094c9374327849a))) (q (ReplayFast.packedGroup 6 0x2c94992847908ea11bc059809707ee06cc0c581370a222e7465986312f161a4cb3e85a1291d2e7616c8665173a1c5c6f19796b14b2a349928c97194e15243638737115e1f044cd8b253142327c4529123225205dc0cc88b10efa1dec0ee8731133a26642bd85790a42148c06d98a5196e401c6f09797071d62963a683a112fa1dbc1dd83b90cc608fc93c58a38cba11bac50c99b164a329c9929897192d627e04b932ab13b266c5928c3da7da30f2c4dc46f3133109c20351738aba45cac4bc55d2749625604b818aac5718bc3b691c4a98b1bdc392525d8c8a531444245ab8c5a17bcb1592fb0b561a3c92e8720b12303b417754ed8c8a0b64a76588b8ad64842be8c6c5271d58d621996349337329c4cd8c9f3116448cc488cb3312632dca9597d0b127156c3748884b1235f44c47c6d10eda44fac45d325192e622cc46c54b1519622e64b88631336327c28d97d10af2156ca958cb6afa3266c64f8cb5194e620465b855b2fa24c949ca8c96b10b11ec3118577114e1ceac40c3b1195d5f46be88ca6995f1bcc903499b994e62144cd98812efe32dc2af97d1195e2294891874f0dd630f2657d745192e14bc9d09339195d5f462a68a8cae8b15243638d2327424cec3118caf173a32cc2f793c52e89266e99297e913352fe60f98302933f09a49d8499b991a446c8948ca7196a2a340c181770a8e266c4cf95750942325ca2788af0f82065c08e86f717f21b5c360937f07f60f3428b84392fa1622617986cf1129621e98b8cb6aa231baca885885afd232d2c41c4990a5e1442c40d88119661914bbf8cb6b1035dfc65b864d2e7a3232c3fc0cd223a61f61fd9158b0f71bcc3b2587987422a4a93fc23124fd521e3d887db290d61de04580b4b0eb0a44b5558738a761b02c38c15102961bdca5b586f885a010c02680e324dd61b68478f3909724222c35d029208212e47965869873a2c12c33c16b23394ee60af80f92771619607482eeb0c74c9460958618cf25802c2fc6312dda1af491052338912194c919585d84d64ec2955d6e125564e82c2dc55309a561660e282cab0af03dcae75757aeae4b3abead1d72ac61722a49c23129255ec635e97d4ae671b1cbd855fd8c6e5ccaa80c08f2bf9009606a9500803b009400e414580da0512bdac6e92f691b862c486e08b771b9c2dd578b8c625e2a9f7c62927dd464e8c98087009a11c2c2ac049269d59ae11b966ab007600c9de5853a0863cac0c98eb6b0a308bc110584f891211bac26c2510659612e23c8450a78718ac9e146dd8dba4cc23b0c5cf307d1d763ae919b0ec1612631a977cb08f036c93c58458efe0d62c21c0cd22b16106438983f8c8e11ec333583d8c86199a94ec6fb25391dd642f8774a8df03dca37583ba6ea1cdac0ac6fd302960e617282cab06f1fec3055835a5561ceac19c2e52d5d60c62e784792d5d60be1728692b05b230468f556f8c661954ab7582b8ca611cac14c47b0cd9609e3228666ab4f056cad3581f8092011c1a246e38dc6137c27183df303d60963e6887ab047152c2bc58218abe4842c0fc12b010d60761e784e6a7d318f49f458198cc26062c0dc2610caa0b9416453b9a772048aa49c1e729260802c0cc0cd0595605e2a99146b02b100428b57b58c9a15943ab4f5b85ee0e94bda44b1896212bc7ad581384c20b2a147d729080909fe13f828f0c39604658d93f116490ffe25086fd27aa0ffc2865319af6205e498c580fa8b65482c06c66127c1602e0bc9376a7ab162c9ea522fa45e1d1ac04c54f1581601e0838152b00b600c1ac53c3a786600e928873aa6cf19149b354298c62010c01e978b28516006311873aafff094c8d757fd8b024f049d057fb8c8a193466a5413a82622aa1ffc2fb21760ffc88e53d589424f52bfcc25f23995fde016818aafeb01f4060934aafe71284a8e9128afe352dc0a9576b84d25daa9f3d1370ef24f9c1ac57ef8a9e4172bf6c167029d4e8e32293a2afd7097ca1d925106b1547637e84012a3a403428b56f389125bcabf4c55522355f9e7a895a51f8d5f962aa8542afc75a6c0c55409af565022bf0c61905495f7e31982a2afbb448c88a950a8b7719242dd57db85ea5dbabecc2f52782174a307c6210c1d5f5ebbe8086afab1abc2c491ab065d5f4e37d875f2f955f460e38470a2670e6c89957cfaf320d9c89457cd8df61b02be5d799233648b2be4c7510fc55eae928888c8d575eac3558cacaf8f010c01f8f3aaf8b0c6436057c3894214440e49128af8305dc89457bf873e29dabdec0e728f15eee0c296ecaf7344e43fa57b78ca6122434946078e5a181abdad45b2db11a9e39791370d4d5cf60669312aaf34904b9e85429dff3bfc2b495789dff3bfc5a557b38c8a188ca9054e1a9c22292bd8c54f0e6d5ebe56193a115795eb608e8f2c8d575eac1d08b208c17202430546078c0e1aac94892590c1722e4a8546078c16181abd5c39b07322d72910c65524415ea686990c309723d42bd3c62b2a415e9604580d301495b5e32a96d6af4710a428755db8a22143c35d84a50946014caed57a18cbe4882bcfc2f517c95e760c4818723dd5e6eb4d973aaf331bec3b057978cbe465abcac17906b95e4e36e913eaee7436477b81ad1f29493ebb9837e875f0ebc0c2924eaf230db430e54e9891253a2353c6a711295e3e1cc8358af1b) (q (ReplayFast.packedGroup 6 0x27ee82485b520592686b6f911d0a81245e2f385c687ef0104b0f4311884e0fe4282802f080509be375839f2595061e1fb89a104de061c18891b10f87061485d97ba8623061c68b8311203e2db2188ca2314420eacaa2418789421f0c69e95130da21bdc5b68a2114461284695856119c244a40c3818923de0c4436047c389422d7c894912b030e06244fd856316d61bdc8959129030e245c0c4891923de128436887c293f727ec4fe8d2923de1b4437b87c38f861b025afd12b16be2d642af8b3696bf158c2b58cd4934f013c02985168f872e74029831084df48fc1fb89a1134e12843e1826f16b2157c59b912916be54745b24b5f8f8609bc88d8547022a128437b8b5f114a448c2ddc39f23f10c4617f9119173909be3e185630ad627ec4fe8cd52252446c0c381890a8e2b048f796c518424c946788133023a1bdcbf987c7022a0ea413794cd06e20dac7a2426f822a0bcc36489fd13f61accb7f86d307ce0fec68e80330c4e09bc9e788ad115621dc3f985bb06220874ba856c589424cde36b86f7274d48fe1fb89a1134e1f0c8d8d1b1169e158c68451b18ab615a45ac4b9d8d7246c23e1d3251a021b1c5ce817715ae153c91f8c2f023a065c3e196c4a47f288c5ce8187144206248f786d705f227a45b68d17203f15746954b9d96da34ac894855d1a2d27a637b94cc934f26841fb819d134e0eacc7349a7934206144d395472a8a2e7489589e8973b0614aa395450ab627ea4d3c3ab1341269699b80b693430fdc65d89a1197232a42ad85630abe32845938c8f134a513cc7449a5894244a4c0a85a1134e268c45688a510ee448c8fc8395173a09a4c3f49a187ee32ec654855b2fd232821fbd8ed076263b4c798b27195215742b08ca1191e63741fd83f70cba4c5c37d811531ea48fc28c8b271952323c89481772236151c4d389a5134626842aa932519722a3c0ee8c990e2e14cc3638087289e327c11788af069a1dec3e0857f033211e406d927908ea107c80f82bf1bc6527291fcca9094244a4a8e911b072a1444082814b010215549928cb903163264014809b012e513c11688b105961df491f58f58cba03142458474b1bb6374894551fa3de1b5c36084a70936547c01958f3875a63b6c40974b31d963c608c8784b1df15cc8084b5fa7424f145af86e1160163b6c7698ef31e2159c68458f1b1da2d64c77c5610ab22d3ac76d8ed31d62cdc2ae8cccb1db3354c75c65d30f563a69928c98875f061485d83aeb1cf32ec5b68a23144255127d4c4ef09ea3ea2c72c33d04455976029965cb1c718f43a558e182ee637e2aa8540b1bb1bec250974d0a2e072480650c189426054bf94f4ba1823d2c25c90ceb1b70e6ca7c541f8c7a0e14132941f0e9563661d2905cb1af197423b58d58d36477ac69c425080d601617a86c93009634637485690ead633e16982c6b19b1a7c39a464b8dda192ac65d2512e65632624b86e90c0d631ea7c91392f69183e2c0860eb08b1894c229508b18b1b14b6c54598736201640298c50d3e5162c62d1df0d3620125ced843173a5452c61c3a52a7963061cc968cb17f188c39a550b917a203417b86eb2a1562f61cd9448b177094410a51cfac0202c2325c64b239d62e61ce916ca7bb06740ee8f1ca67b0e04b8f82f927ba4cf48a19720b16f024c019542b8c4e50aa354c6a90d461a74c07c39b2d83516cc0796c10e6962d62aa966ca4d31b5c020803f06650cd636b832f064a0cd285fd69324d25bca7a4cf49097642fa8c2c26507024612c59c04924fd5d3e0bc8aa6a5774b3c95d974e86e70dcc66d5391a72251e2b64c6332d9162c62ac8aa2acf706f4b3d58158cb21004c0a81c708ed62be3be974eb15b157c2ad8c88b1570e6ca9058a984765b8213dc0dd01b609eac53d11d225162961d0839f1459499ec0185450a2e5a4cb79809b02fe0fec93358a1873e21a2c4ec6271a4562361cf91f90b4151263aa87530c125122c43c4b91e895eae24b97aab07b1ac43568516b00715140e39312af57146c25f56ff8d621ab4b7f850caeef0e94c0156e387365b8aba2c6450ea9563e2e8889ea87711ec69188a722cd4eb62e8983ca6e3482c4ff4f5b8dd63d6a878c6552d2532de3118d22996b5eaca1d4cb3a1e25cca653c4792eed327e2a7873724125d3a64bc631244126762b1899c991b0e6c8ef91d1289d30f69b8944e973b0f9c10e85ba964b1b543914a8d810602042fd872690cb1b4c432499b8fe60c42432c6510de616aa2efd58f0bbd16866539325192e62344328cb70b42266c5928c3d13362c940d98cb5264a325c45e877b22e65fa464f499d87424eb24ccc54b207921960d9952b196916860d98cb50b4221943b38cb690cb266c5928563194d1686653899b10ca2c920d9c99b164a329c0d985a110cb15842ae8563191a621c64f45a18b4206cc6538999196e2194646847b19661944c50922d193d2196379886493334c9464b8ca72e8a2294891989c90cb06cc8c345a1a64a325c65385490af621943bc974483674c9464b8ca70a921b1c4cd8b25133a2664c508c9f151a1cdc45288af11621f143bd87c10efa12848948177032e066404f98a5023215842b18c8d196e58e437d839507760ee411f80d90b4215fc28c85210a221e1409b879928ca06ca2d0c2d32c720e5437d865d13365ca40bb84a103ba) (ReplayFast.packedGroup 6 0x184c3b68d8b02da56dc73d8355045e094c124919905420df4c8f8e3f1bde37e4364859518f62f54bab8cb09cf7362cadb85bf1a66198cca1858b0b1e0c141a8822d258a37e671f8def1c0e106c2ca95e1304a17826c5cdfb1a661aec35784e51cf6362c8564d839bf212e46c150ad8b1233e4adf8e3e9cf716fc2c486130b1e39ec346942f089d39ee6fd85bf0b1e162412782151b6e0d4c02086bb0d5e1394ca186170c36184c34982a501d6362c4ef848f010d37ee2df99430c2e184c38d8dfb08621a3a6fdc1751a6616fcca186170c26162c2c7858d0d5e1c6c34786910e92094c078822d2c32585403480332cba28746cbce130b6a39ea699d9431d2e1c6cca18d971a6601fc6fd4e119c925bb26fdd4791bc5365eca18e55328609241298e25049e37f47378e8b1d2e185c30d8e11215a37ec6cb84b9176e09d4c8d50ad8d761abc27284df06421d0c1c94e118b7e650c124825300fa185c30d981b0596653c6f14d33b28639bc7458419007616fc2c5858f045a384402490ad04e634ccaca959f2d5e0d54a8e8305063e365c6fe815f097249fc4ee80d1010d5abeca196aeab3f162c2c7822d32865654acf96af82e2378aacfd58706a9565630b861b009a60e2ac3c6130c36573430b808705da5abcc9882a09a67650c35d86af1a661392856d943215a34ce0b68d32a15b650c2c78589042a37f47458e6f0b7e1aec3578d9709ca12e467c89df13ba2edc0fd8c1306a6021c17499209c87390c70345bf8b1e16242df824f042a4c9c6db831f0ede396270cd91d15ad2f762c4858b215922a612997028b7f22a43b788a90b7e6494b6645bf91522f742df871b2b0e1dbc993975b05b2565470c825305de03b46e95595a64e37ecc8b825305de03b4aca8d808b7f2f7445499431cde567ccab876f0b1633f4321858919f218841a39327321216facabc8a90c26649488f876f11516496c92992f8e861dbac92c6bb0d5e1c6c26f559fb28639542558dfb1b2e12e438d8e8a9bf70c84ac64bdd9152650c2c4876f264e1c6cacf8bdd1a0237f47378e8b31f612e41a883531b2e34cea8e8e5497bb22a43b78d2b0e36567c2c48d332b0e2f746fd854b15ad2f76ca185891a66568c454876f0e8622a43b7932717ba1624699947901da039c6f79925325d567e35d86af0aae137a9b2ce971ce216546ff48a99152162c2c78253045a650c2c4858d1d2e39c46ff8e130b2a4bfc69881750b6a649c73d8b6326ca567c90e8404ab4756846f148a9b2861ad430b861b0b12184c2c5858d1d2e39c46ff8e270b2a283c6998d310cca0b6497f8e8517aa05d4a4888a9233e384c16585b52b4639ea724c17d030247ba6c5ce491c7e12e46c55917b22e388ac7dcd3331f630bacaac3971355654e30b861b0c260ba416580e50d29650e38c858b0b1e095c11686170c36650c16482d101c6654c8be8de4b2a7185c30d82d10d763794ca8c1bd0a8965360e58544b287186c30b858b0b1e095c116995132861a2c16580e5329a653e0e2917cb287654438c86bb1bca650c0b8994f24bd654638c86bb321e37948be994f837e1512ca6c7191bc9652e0779478b2931c6412b86b50b12162c3579357254e650aca3d61522fd63f62c4858f31f964962ca9924b28b1624309858d25ee1142c90c6170c261a4c71285890b1e01f407582153241650e30b86130d261c6434a59418c26113aacbd5971b3164fe9668940b27b03bc34a593b9a92373413a8dc8b273085418f82a4b26f1a2471b52eda5da3602c8fc5891862647c6f759359c2a37ac13a8d509be308ec11f8de89b1b37c4716830b1b1964ce35a86af0e4a1a1c3914e319c0616d471859318082186c30982a5041a03ac043592f9bd2165470e592d8b1616342828406b25716242a68accb2531354c835927833a497c6f2592584ea355aacfc5891426283c07882530d6a1af42c586af084a49d4937959f2615648e22880e924dd246e48d89feab4356846e450ada15a34d2c90cdfd04ea3582c8fcd3503f62f7ac8ec5890b162b4c2e88accb06b60d42cb4cdd8c86191c66e591b9ac26466af982cab22f361c25c8e1cb22b37fc71382751ac5644e0f18dccb2231ad435d86bd0d5e070c0df9308b21f16242c5990d80fe01f42fd590b8c8654bac84c2d9176d5d6e2c4858b2eb5641e216967cb20b199471359038d6a1abcc80c76f0e4163fe2c4858f051663f61268214abab378caea8dccb1f707ec5ee4e6b8d6a1abc3904dfb9bf6165473558f98c2610ac22858f78e4610d495655d9820a5762c7ac5891a661af43578dc90b2a375cb3e84d506663a24617528b8c2e186c94558f3886a17eac76c5890b1601f424685fab1cf10c42495763aec623dac6ec551222e18c42258453092259d2bf9d7f31e5949ce2189272b0833f6475c82751fe55fce0c98eb89e6f04740fd8f36aea3039c151524fa49e0de2b7fc61108e94cd620d9334ad8b18e42f29482ad3f14bc38f561f93f63f82a8ec32106a94f3e2fb85f9010d4cc6782845f21f54b2e029804d31ad3c2e883910108b63c2a91fc053009e48e28d8c053009e46c491cc4a12d3d46c60368071264a14e288cc6fb0942269a824c65300a6013491c501f9d8a3f2c0c68f5e9e8b189c92285d1308222ea37cc6570df25d4a5cec6d126612d96213843108dd2d7e90e98d33085))))) (q (q (q (ReplayFast.packedGroup 6 0x369c6d982d3056e35bc4cd83ab29fa32c26d9c4bd264e185c35d8613326a1a4434980eb0e8659d42a14da78b12163c9938219097a185c30d85931b4e6464c9a4da7897a64da4cdc4bd0b120ecc5b183671b7a067c6e7899b1b45360e2c49327097a163c10c8deb31f60b6470a8965097a1ad435d8ef1255d34ee2df84bd264e34ec3b68e369a77162425e8c2716fa162c6158c2f0ba20b6471a8e1512cb643c85345bfa64e162430d86bd0b1634ec1a48c2b12ca258c73185bf06fe392469fc1dd1ba934ee1be858b1a7634fc1a48c2a9a7f184c3578747264e1aec2c483490b7e0d9c2a14d3b86fa1d0c69d83ab249134ee1be93270711164e2c5858f049608b21becd831c76164c1be8db30d5e184c3a49327097a185c30d86bd0b120ecc2df832f2f6263f4c2c8dd28b7f2ffc5be8c27259e1db44058c2f10e2543a1bec4bd1c5616fc30d86bd06fa34ec1a489631c9207746e94593897a38ac2c98349097a34ec35e861b06fa38ac2df86170c26258c9254d3b8d7a186c1be8e2b0b7e162c3579269065e0cc4724917b1a75164e2c98da71a7e0eca2c9cdb3097a38ac30d86bd0b12184c2c5858f0d5e0cf4703822d22f6092c813832f1bde39545be8c2718622ffc2c997569b6712f41a48e2a8b7f013c02885be9b37190c3344d999b3e36cc2da8daa9b2b36e46cd833d1b79362e6e795911b95360e2c584bd0d7a1abc7158e3b069230ac197833122f6381c19e8da7279634fe0e18dd29a774f2c2df4d39869207ec6f5499b82ca497a439c3672ab916fe6d3833d1c0d1676041808506a912f62df84bd32861aec2c4858d0d5e21cc993859d0846256cab992f72d9a266c698871b0eda37246f184e331f64e44bad82d904a637324cdc58912b616342118d3a8b3b21cc25e90ad32861aec2c4858d0d5e266cab9967d25ee5b342ce8bdd1a7234c60b8835500fa51e22cec4bd0b124c9c1e7858b18fe34c45ec86291a7e30ac36681fb0b3934fe25e967d0b12163469dd6cd25ee55cc35d86af1a730c8438d84e2933721cc99384bd215a650c35a858b0d5e01fc042842b085a1c7c3b682ef28f22f74aea8d3890e712f485699430b16266c69d887300fe108ca3c8bdc9a6b37e47394bdd9b163762439d943097a266c5138bdd1a7e198c2c58d3b215a16fc96280430c2e184cb3e8873087213642228d830d26223c6ee8ddb1b1636547218455237521ce2c4858d097a59f4ca1899b144e2f7469f8c850b1634ec69a85bf008642b430b86bb0c36184c35784e302da4bfc6cc8693087a122424882a3080a021c5ef8351186207ec4398de70b6a37d26ccc68d1c1d34fe0219593085a34fa5eecd3d0ede2f7474b4d3f8c2e184c73d99230d25266eca186170c26266c69f8d990e361a3a6ccc4bd133610b4c839593215a650c35a86bd0b161abc3b78e971d2214bc9858d331a4e34e42a6991c9a7f12f44cd842d3252564c69f8043328610f473d876f1d2e3a446cc8d630326386273dc6170c261244937871b0d21266eca192ff1a7e42b4ca185bf258a12f402186170b12184c2c5876f0cc6266c21191bb12b611542448693111e360c6ee8e0f09b211146ed8e439b92372c01c80491b0235240af98469c1f094c35d86130d5e114427180e9235d360e6c18421083e39f26c1d4451d15266e3b78d3f1b06266c16983470b16162469889ff11621df41df499b8b16162469886c518fe16fc25e99430c2e1aec30d86130d5e1a4c21584392cfa138c21e849102220a8c8d78bd906a24e3c61588ab05e607ec4cd4d838ede34fc85699431b06383c6fc849128f2362a707d0ad328612f430b861308f21a4c707946b1b15383e021888f1b1537e674185b51c19365e0b891b89b17372c2da8de29b0712f46c18d8b2cf9360e2df8df50ede12f4ca183470c2e1aec30d85890c261abc6c1825306a21a4c70f8439087a138c1518d59022209d45ea8b7d17221b14179941313fd360e3b78d3f1b05365630b86130d26223c6ec4d839b06362e03f94791bb1360e35d86130d5e154488b84e3291246bc24884509a7f42b4ca186b50d76162c0278053143a2814699871b0ede144c82489f1138a15649754d339b2e3a5a2dfc5bf1b6e0c7c72c45bf849e1c6c2c78589042a4c9c6db831f2b6e07dc25e83cf3286185c309876f06a616fc6998d3f144e561c215982e9a7f189c362967f274134ce99386bb0d5e151c2718dfa8b7f163c2c4824f042a36dc18f84bd215a650c2c58a131a62561c2118e431ca912f66c584bd063e36da25ecd8b0b7e650c1a386170b12184c73d8c7b097a04441909391184e094c17986910eda34d4690992b0d925de418744bd9bf21c6c6fc85891cf631ec2c58d31142242b4ca192c52b7a362c69985bf0cc61aec35784e519f234846c28e0f292234fc6ca84bd097612cc74387431a6a513c2f088ab10f64f1c3e682f31b05524625c852328820344a3c8d809c1f36146c78e6902be510406894791bad361620d84211cd1360ea488d832bc2383c25c8d84a92337ccaf08e08a72305b4a8e50ad8b16163cab44e7b9a66568430993909bf737ec5578ad90a922b126fdcdfb19ea153c6964dfb8a9a152c6814df99b16650c30985bf0c2e1a44c7f868f01e2094c35a94910b124bfc0ba936524e9362eca186b50d5e37ec38f8d330b7e198c30d86bd0b12) (q (ReplayFast.packedGroup 6 0xe5430d82c9045a020403e9913097a01a42c58617072a186c164858f045a020403e83b52b9101a625e86b50c2e184c357837d00d237942f0872325b664f4c87406986fa39640348457190a12f435a837d0d5e1c8c03489890c261d1c2f0825513164c9c4b285f7251a564c34598ff0d7a309c0b783331d122fba2f0c37d1335115e2c4806918f60b4c9b8437d8b1601a463f858918f6115c2e785e1190a189c4ff88ad10e20df416986891b36320a1bec37d0b1201a463d85e1190a115c2e789ff115a4ac4b7081f71316186c30982a30e765224aae473b80d22a0430d86130b1231ec2f08c8508ae173c4ff88ad25625b840fb837d0546027c36286270b2e0f3c458877d115e1f0425e86bb0d7a1abc8978bef07720c2c38b819b09ca153c62e437d80d2262c2c48c7b0bc2321422b85cf06fa27fc45692b12dc207dc25e86bd0d5e2e449f78bef0666186c30b85bf0b260b2c335838f2dda2f6458c45e186fa115c2c980690b1231ec30b861b0b1e4c9c5c898bb0b7e178470d8de903f62fbc1c183b3059657cc0e2993a8bc34c9c0348b9105b21db464145bf8d1225921bec45700d2162463d84bd0d7a163c35785bf06fa32149938b913176031619780c486fb173c2c58c7f0b1231ec36292ab03ee0df416986891906190c4b745bf80d22a0403486130d5e151c3a58c850a9a31ca22bc58b00d231fc2c48c7b0b7e1744641876d18e6321422b858900d231ec64286c50c4e1ad425e86af0b1631fc39285190ba2320c39d88af11621dec3be8a810c2e184c2a6857f194e0eea2dfc0691312162463d8e610b7e32149938b911caa1d0c2f08dfd03f62fbc1c183b32cda378a2f0d3270b12163cc7f8219070607322dfc4bd0d6a185c30986af0e621dbc6f1872502e646e4b4e869286fb162463d84bd0c361af430986af06f9115e2a68a8086fb0a841978b91018b4b245f7406986fa115c03480c50bc216fc50840698bc203141be84571422184c034834d1a7e01b4c9389229a7f284430982e51102654c35a86af097a1c8439198ff0d7a530c0b78d3b86660e4a613c6132a9e113cb0a80b0942312f435a85890b161abcc7b87209103162c2c7824704590d361a68051110117861be80c50bc2162422b86b5097a1abc3b786890e4a162c2c782e7045a284416983bb102a1de461383491c5a373c0b983ab24bd309e61889ff184d2846c7f84bd0d7a1abc93483332a7e22049e58d8a9103185c30d83ab24ee0d322f0c37d018a115c3b785bf85ca0e3a062c6170d76186c06285bf0bc20ecc440994d059522062c5858f045a164c03e808103c6378a439c4bd320517861be80c510e616fa102d5f33269031635e84bd018a35fc30d861725fa0df4102834d2aba0d9c69f434d8d7a3842102c37d08ae031435e84bd1afe0e340e68d3b0bc208140aa861b0c260d346e7838f2ea2078a2f0c5cf097a1ad435782d72b79081635e84bd1afe0e3469d81cd04090b5ec948724840b173c25e86b50c36184c3578725325208141c795c1054508162e785892342568c6e68dc91bae284420d85e1040a0b6416b94408bc31f543e688810f020b742f04d7fa4d2258a69dc4bd0d7a1abc0e6833297b30ca49e58bd92be664ec07082ce97b3185c30d858b0b1e0b2c116807d01020764377cdb51b3a067c6b541cd8c36185c97e86bb0d7a162c2c7858d22f60ca416582c90766031c0e681cb28650316ab583050c36185c97e845706fa12f42c580c50dde0b241668dc122f619ac6c646ef87560e32062c3050c36185c97e84bd0b16163c06280090dde0b2c1168081233a0d246de46ef8cd637041608d948cd700fc2c7858d012e03fc01940c5860a115c1be85890b1e19ac0628081042e1bba335c305097a185c30d858b059a0b2c8bd866a818b186c30b92fd08ae0df425e8d3b018a2f6269dc58b029634ec020917b23de025c6ca4d3b9b1a35fc1b3989497b3517c18286170c3616242c5858f0032009c067807d045a085c45182c91afe0d9c1c840c5860a115c1be86170c36162c06286ef22f60b241c681d906ce36d2377c30508ae0df425e8d8d0cd735fc307c367071916fe30b861b0592164c730445797b20df42df8383264e12f435a86bd0b12162c2c786af1b06115c307822d22f6164c042807d06661c94c9492db1bc63734ad198f505b22f52307d3270c2e186c16482cb076607146f287431a75115e1be85bf17b2360c1c193270c3616242c58ad314b2386456b8a93159a1bbc321825f259e0b64312872f1016386c712887710e2183c1d985930b6e19acc0c84571545360e1c19327097a1af435798ff066625941699327097a1ad42c486af0e4a64a4a9f8d8313ea568c5ea4d838b12568c6584bd98eda2f6269dc4bd0c2e186c16482cb076657cc0e581cd038a35246ca81911bbd2f662df9327097a1ad435e85890c26163c35787470e424d7439185f93176164c199816f2486654cb0c499b897a39aa2dfc4bd0c2e186c2df8e2d1336360c5ec8d3b0b260b2c3b68de51b4f07140ee4bd9a64e16245ea858b17b212f42c782191bd6185c30d98fb0ba238d42c99461321e0b2c25e8dcf038a07826c1d3270b122f542c58bd9097a163c10c8deb1b0663ec2e889651c69360e25e99371a7712f435a876d255d266e2c49327097a163c10c85bf1a7638b41be8d391b06) (ReplayFast.packedGroup 6 0x13dc6d74d8d82ca58ba6c5cd3f0166009435a86170d76162c6f08d811b0611d46ed91bb08ba37649e495931bba56d428684ef198d266e02781051335360e21c8ddf087a360a6c2cd811bbe360e0c98d489aeb1ad42c4858b0d5e09549568689254e01b492f4d578d7616242c686af2a6a590a69fc02501fe34fc26c93c89a7f59f4041812e9a771aec8e34d398376076a653c45d08be39ca0bdc7bd02f531fe35a86bb009e014c2894c27809a4f425ecd73122fd087e1828008804b1aec29e80251b1e087c6eb8a1182d65a92335c04d0cd521ce2c5858d31a51d2e35d874a843f375c4398e671cda00946c786b50c2e1aec2c5858d02d607740f1819d00fe0384ab58d7508ea370c22e8405043e399428b8da909ee331a439ce671cda00946c786bb0ae639a43a5d61b0a89087e7338e6d004a363c01f8617009e57640dd8d7508ea117459840259bae087c70e88731c5e284410f8e1d10e638bc0ae81dd033a06fc0e181c51b8636a46ba8e6d01f21d2c09f87b30f3600925d0c1bf03b928461da8e5a843f21cc10f8e2e9337163c2c6803d316d21ce6eb994b10e525960b8935090e721cc6eb49238e860e3a439c965215a21cc30b861b059121ce088887300e601ac07380e132220772439c171215a38244b28e1d0466248c0248873006e5cbc0ec8dc3038607146d48d7502ae4efc012496f82e25cba4b2cd971bad248e73380dd01ae036c70e8d751aae02c471f48739cce1074add871d1cd11d2e275858b0b1a13cc27b8e69313239922dfc049046e1e0210fc8811c12087c0b08dd72a7e39a210fc5bf043e1d2c11a80490b12163c439942f28aa355c1828035237921ce0248df32b7a079c9a7421f843e0cf46d480fd1246375a3a5c2350b12162c2068e710e9636a419e85e10e9636a4031805f081a39bcadd841501e21a34732849308aa11a47368d75035a02eca438798843f087c6eb474b8b12162c206874b0bc239ba3a5c40d1b0a1054c968e64843f0d1c198821f0672396c19e8da90e7703b4ad743318d7a1abcc7f833128a9087e6c7815d046a37cc0f3830b043e1f5c3fe834e8b7f08d4068873b1be6079c4398e1d0e96375c3eb85bf043e36a419c81652b5a396a439c0d5076a375c6ba8da71cb51d2e3fe873b1be6016c11a8dd70e9635d40698d5710e655840138923069e0c1418595591b1d248e19e83391b52396c0b281c3029521ce1488e3e8e97375c3e5873b1be6079c068861b0d7a01343a58273264e50c4a5f83051b1e38fc0b5866b10370e340ec81c506fd1d2e02687fd0e7637cc02d82350c361af415b8e5b06720d3c71f83050616363c335837f07111cee39d8e1d01aa03646ba8d571c7e1d1e14b95f28e7763fc71f40b1812202c22f0c2550d1217ea2dfc235067a087a25ec6cd0d922f4a102c81b23f103162af8f4480d316fc0628069097a162c2c782050bc208b403e808103c20e7458283491b9d178603483950c2e186c10282d10bc216fc06284bd0d7a0e7422b891f160a0dfc1a495d91b460cfc70145e18c2e186c1bbc04d00a20b42102c069018a0ddc2df8205097a0e5c5ff8349071a38aa1bbc069072a06742df8205018a12f430d86bd0b12184c2c58377069a1d2c03c8043008200f44b1839306924b341519581255a38d22dfc4bd0d7a49a41028069072a185c30d85890b16163c2df917b05920b44c7e82e505c20b8ca17804d10e651848b89237328116fe25e86bd018a01a41ca86170c361abc19985bf273e0e5c4d685e1059a19acaae45e18b1232c41028cbd0d8a189c2c585a105a60b9465d85d10c8619a48f498be8b7f12f435e86af06660cbc1028069072a185c30d85bf00a22204166866b06fe0e3a2dfc4bd0d7a1abc199832f040a01a41ca86170c360b24168804d0e75115e1ce83971655081610280c500d2115c19c83b51c2622047134457840a12f471b4205a64e03140348395097a1af42c4858b08ae17843a39269070616846588ba1073a2cac491820531fe0732102c61b0b16081444085bf2a2a38d471891bb2b01081630b861b040a0b32491c457264e17843a3838300d203141ce8b2b072a185c30d83b506761db46c182cd1b4207046e6474788ae031403484bd0d7a1d1c6bf8bff069a61a23a3c58f264e162410c84570e8e186c35e8069072a0dfc06284bd073a1d2c69c894315e22504724474b8b12283c1a68b628e8f031425e8589196234e45d045e1818a01a41ca84bd0c361af42c4858f06ee32c45d085e1043234e45ff45e18c2e186c35e86af2f620cbcc7e82c888af01a41cb80c486fb1ad435787210e4605bc9e740c58bc2115c03483950c2e186c1be888105a2262c25e887305ca2e44c7e87470b1231ec25e86bd0d5e03123a3d8fd0d7a1abc69d86bd0e7719ac961838e8bc3115c1be85e10bef1a243b745e188ae01a41ca86170c360df444082d11316162463d84bd0d7a1abc50882e5172263f46ff8e5903f62fbc1c783330cd60dfa22bc37d264e115c2df86af06fa4c9cc7e8b910b1231ec25e86bd1bfe37940fd8bef066605ac8dc445788ae0df499398fd172201a41ca86170c362204168898b0b1231ec25e86bd0d5e37f40fd8e971caa2fbc3a183331d1e2a04af9866b1ac206446e244578b1631fc2c48c7b097a1ad435785cf0ba2320c3b6872086fb185c2c580690b1e))) (q (ReplayFast.packedGroup 6 0x2b3a05ec02500861ad43578d5d1536358c21780bc9ac7357497f4a9b804a10acb3e86bb15363574357843909c610f46be866b1d22358c0c88dc69b17184c0779548994f163c2c6804d0122329a54dc025153635760b996a51ab935d623491ba9abb564cc9480430c2635742284ca7994e00ca6aec0e702e6163c2c68d7d009a024401981db194f1aec35e81c1037a043a54dc02515364bfc2c685892c861aec3578ca7087228442714ca78b1210bc02186b50b161abc39193573292412446d4a9b953610e49e44a9b88aa010c35d86bd0c26163c2c68a9b3252564c2288d7d009a517c04881c1037a50ca54dc0430d6a1abca3592ff017b1c8c0b8994900d6078a051c0250b16028c22a91bb017a2a6cb3e842b194d34fea35967c9537009454d858b08aa46ec6534d3b8d6a1aec35e86af00d6039c9844a9b804a284421c80ef153534d60ab946e95371aec35792db09c511ce6ac845f1abd02f62c584552376376422f8de0814734fc01280a3017a37642398dae8bab185c23a44738b123764211895b0d761abc21c843d1a923784a3a81ad033a3674c9693cb09c502f601280bd087203bc21e84731ab237aca3a44738856162c8dd918f2cfa10f40778439016637bc6ca81bb0a5e567205ec0b3004a185c2c58d970166185c2c484731536185c05984730b12163401280bd2c86175469a85511b1534d6012842f0b12162c2fd88db0b9e48dcaf8954b328a151c6e145d58166185c30d82551b6102f605986170b12184c2c580bd02d6368c2398e79153a2a6c2e88a9f23721a4a05ec0bd01ce11146c581e2817b02cc6d18d911cf2356401b80bd083e185c059847301ae01142c486130b161144b329593153a2a6c3c88e750baa057c3c240bd8166185c2c58d971ce5028e69f80b3004a010c35a86170b12184c2c586af07ce34ec6de80a3017a11cc7418d3532522a7454d88db0ba22a7c392869328d6223a69ac0a3017a3a0c20a83e70c2e02cc30d8d351aba22041684d5d8166185c30d82cc9a6b364c30b80b308e6162c6ae82b11a6a2a726aec0371d0601140598e212b9609046e28d5d1cfa057c3c287911be635d4ae78dad01ea070c9ac4df3896e39fc22296651ab535760b886132b263574c834dc59d060904309879d2b26641c0b98d5d895611446ba80e72b5a36b23cec6b50d5e1c9205ec6bb0d5e10ac21c80ef2cfa02f4a3a819d0f3a5e0c271479d82d602f4a3a819d260102f621e80450166358420a80bd1a9e0354120879d1aba34e60b280ef1a713576215967d095610f46a28d5d1a8635d60ab98569abb10f46a283e70c2e64a46ae959d09ea11dc54b479d81aa10acb3e84ab087a010c6a3879d1a8a067cafd87990f4a1ec46ba479d9a8e023c12080d5082a03bc02280b3009e4a1c0b2930301ea03f46a195cf02ba35448cf824f1a9a352c0f380b90fc21f7c3ce40bd887a10acb3e84ab0166010c6f98d47011e371405e805b016e1e643d287b11aea35140279303111e03f46a8815d1a8537d627b82249be710f41f386b50c2e1aec6fa81bb1a8a145c23b8d5f09ee2a5a05ec42b2cfa12ac21e80b30086351c6e2808f017a1e643d287b11aea3514027930301ea03f40908d429b8b069c6af40a387ce10bc05180d301aa371421e8db91a9d028e1f380a30f221e64b328dc5087203bc05d8deb833a37ba6e2c42f0166185c6f540a3885e0f9c02280b30c2e028c0ce94751b8a37ae2398d5b088a362c46d95f104aa37aa6e2c43d1b8a1a1c6b14d75a8fe03ec6a195e71be5028e1f380b31aea028c0458deb1beb10e40778dee814702cc1f38d750b121634b2180450d6a02e43cb878f014637ac077843d1b8a1a1c8be92f503c137163d2858d0b12590c255842f0b1617ec9ab822f04a235446a580392d4e37146a18df3b25235726f7cd8b03b537ae21786170c3611cc6ad844511b6362c6d895f09aeb10bc0218d749b7316242c58db89baf03bc8be4dc588265ac26decddb087a352404580d301461e343ca80b89b731a2c9564d3b87ce34fc059861708f211cc69d8db9004a377c1f385890b1a2a6c6de85cf085e4bdc6e1cd9b154136f62c58a9d0b122a6c30b86131bc62f742e88a9f11021a4a6dcc0251b7211149e44db9804a34fc1f38617016611e4239955d1b7a564c35a86bb0a1a36346dc4dc189b25b3a6dec61308a136e66c78a969b67198c2fd4db184960b2a6d7c0b31b4536a674b99051d09369e03681e29b47185c2c58d9788ea46ea6c5c0430d76020c040806d00f605cc6c5967c9b2b186c04e80430d6a1aec35e86130b16163c3578053231e4c0c228848b1b2a076c0a4945732524c226cac173028934fe69f955c9b171b8c35d86af07be138c0b59619025934fe69f8d8b1b2a1aec01284450a79365601286bb0c261abc6ca98f92cfa138cb4e84509b2b02cc01286170b1610e423a91bb198e329e6538e8108b639da663c0252b26162c8dd86bb0d6a14346c68d8f087216246648ccb198e36546d185d1199a1dac6cb80689b470094ac986bb0d6a162c8dd850d0b12332421c85470b1a368c21792f7199e366e3628d9a9b473a4c74185731d15365e01280431b2d366e31398349b2f162c66586490dce162466489b30eda07746678e490c4e1b14c558c889b2b3a1474a85731d19363e6d88d8f09de13cc6d54d8f9cea) (q (ReplayFast.packedGroup 6 0x384a3c87248147009405180a501be079c22280a3004a02940f384391af204946b286170b1635040c68d691af611d466391bb08b235da06fc1e72b2604946b280430d761abca35967d095654d406f8d7303ba067410f816502e2359c6b7833b2ba1087e0f1807d00d603b494541e7824a362c0f186bb0d5e020c0b984e32cf9049635d853d09b234fa053c0a5004a16242c69643014e13646c595c4817b03ecad340a7804a02f405280a70e2e10bc09280430c2e186c6ab82cd01bf07740e181bf322234ec6d340a7817a009405280430c26038405380df03ce564c0b98451194e07820f3c025017a029405380df0b121634b2181278d761abc2a884e281bf0384026842f024a16242c696430086186c35e86130b1e05ac33584d9246e1144af9825101224c9c15080330252206a053c0a501c202f4343946103c5029605e80a3004a1aec2c4858d0d5e35ac053842f2c86037c0928719014a10e46b184e2824b16242c585e0814b009405e80a31ad6037c6c08dcf02ba376c01b85890b1a029c21796430956173c35d858b0d5e373406e823f024a17ec38b876d1bba355c271841d1a9235742a381271b92566418285931b9601243c0878f0f4602940058122824f186c35e85890c261abc0fb830b06660a8c5bd8d9b16ed04966e78dcd047e376c06e8d8102ba00dc2c685892c8612ac217804d0086184c2c7824b04a2372c6e48e89009204946ee959308a2024401980f502461e9c3d49235269a40bc19e992d1b3904960248dcd01ba360401b8519083a355c6ae927e81bf16242c680a72c86013402186130b1e64a426c8ddd024a376c228841d01be024401980fd024e04a46ce92372b32056c1178257049609546e48dcf1b96373401c833d03ce0374c2a41258b1a1624053964309b2377c3358db532523774217858b087a1a1c6ba87191b7235242fd8dd91b9e37346ae8191045e012c20981611b21029e026821f0856039405381252ffe0b5a092c125043e029c3468de3085659f421c86bb0d7a1abc6c084e31b0661bc74483332b11029e215967d01ca10f421c81251b921aec357993b071636042718d83014d0e2e21c86bb0cd6150a10fcde3024a372411e8039009a010c2c5858f1bb6107c1c599291bba144c6e695d51b2e037429587cf2d6a367407e91ef012264ecab48dcb043e50c2295c0dd0cd636d43c8883d0f2614ac6ef4793888a3524046827c8a5764a46ee85750909144e1c599290d6a1abc392838b009a16342c780431bb614ac06d8d49012200cc07e8d9d325237742228ddf0aea0acc07186b50d76162c12991af084637645ee851309ea341a295c1251b920acc6e581e701c60e2cc948ddd1bc6376c20f823d00720134021858f0b1a14ac6a48091006603f46ce815b0f2514ae6e580491bc6376c20f8dc9047a00e429587830fbe1f846e7809f1b96378c11e85890c26114426c895b2b8e2f74a3e8d9c8fc3378c20f8dc9047a372c02480390a561e0c3ef81e704a646bc21187e11bb114aec948ddd02c2056c6e78d9d04a646bc1ef95c68717378c6ed841f1b020e2c6a480db0a5624f40ae815f1b9e61bc6ee493d824a37241598dcb03ce01246f1823d0072010c3c0878f127a58ec6da493d8566372c02695d91b3a1e4ec2a85bf867e0adc6ea452b9bb60e2c6a480db1b02378c20f81251b9208f401c804d0086185c30d86131b9a5754349993b054624f429595d91b3a055ca4a452b9a924bb452a438b9b02376c02680430c2e184c2c7858d01be024401980f5071605740ab815f1b9e36746ee95d9085a564cc83986f1b6a377c2558dcd2baa1a4c3c9958b15350e2e026858d0b1e010c048803301ea36046ed8de3024a372435d86bd0b121abc29580dd1b9a0acc6e581e70bbe57646da92c30f260e2c08f87a10fae1f842df8dd887170c147448dd310fa0a443b6838a8f27063c2228dde8bbf1aec35e810f30ea374a295cde3024a372411e80391bb6107c2ef923510aa1e043d1804d0b1a163c0218091006603d46c084450a56641c25581230e363a22295cddf1b02107c6ee8575096e14aa2efc6bb0b121abc02580471bb236742dfc42312b664b4a9a41259bc6013430981250b7e373c12187931b2a3604198803702ba114406f8d971bba641c2168ddb1b9a0374aea8de3083e010c2c5852f0a6e463c0438dd9048a012c5ee85de9b2f1ad435785190e4936562df82d78d6a1abc16b47938b7e1ad435795930e4916fe6db831f1ba5049602680430d7610ac21c80e52cfa04941278db7010e05d437141258b1635d46ec8415087a352401a842b2cfa12ac2c4858f1b9e1e4c13998fd043246ac6e683051b9603646e983291b02360c0ae81250f4616fa3c9cdcf0486162c6ba8dd9082a012c21e8d490f2664a46c083311b0605746e68d9181b245123c9c42b2cfa10e435d86af09c619ac88b40bd814602f46f240a7b2523604b3e84ab1a92010c6c887a70f261f4405480a701b200346e694bf30de373a6c8cd81009a186c309858b28fe5a9c6ce8dcf325a05a4abe919f17ba294a6bec257235d358e21e842b1b7235746a48dcd01b259f425599290e3a36046e78d8302ba02a43c887a5024a0c14acc8e889abb16242c78273317664ea54dcddb1bc6107c2c580dd090a20f43d2812128fe05540ae8d9d010e373cc96824917ba) (ReplayFast.packedGroup 6 0x1d4039803f13ba247c4a088f72ec6155450189ef83c626ae2a58f289283250447b49898da64ed24b1c63f0545250648f89dd144a153c4b193eb11561fcc367940e923f26244ee89ef128228943b786c7123e64fa4a0c989007a010c3b68a210c7625043a1845292831b5c01f804122d61f844d5972d128127be4c489dd13de1b7451286c71436283c3138d3b12822a6c4d5995505ee4ddc665803f007a3d94763818d11ed34ee3638989123f5d5c4d582f9123d27be4f785551449343e1c192e693df151c4c489dd0d8e286c50793a1114a445468782f9135665543fa905d02ee44a44f74d0f93121b5c034891f1356655482e89e913dd247e1828d7f068e1b1cbdd88f7193e247a665c54f11ed33267dd84b91e25331e2ac943a994f0fa48e54997932e22044d44c2792ee22044c24b7b870a1f8254dc38125cd286e020804311024adcb8686d3144a288450d977d0b5e190c31c85cf2a5e25024f3c76d245d24f631b893c936b00f4021978b0ab615944da49e1a4ea15944dc49b193de00f4021978b1362157c4f0493d8da65df246bc6230e65220636c98488fc3098431e95cc8fbb1f74486856512091f762b4856b136517c636b9237276e0bbc31685f12fad1ea61e180672c1a20d4255946d07d5170612584290b8217ea335c17d06025bb22e4c1a52a2d16568e093e289af0204042930f025e1b5cb7d44738992135c36042b388e62a1c2ca8a8305664e5c2d042b38dae29742ca8a830daa2a143698a8b0da22a441598a8f1512627445692b10d5e17449f794b3148d0ace36a86d308e62a1c2ca8a8305662a4c54488d911ae1ac435786ad0ca649542d085c90ac6499c5174473951219ac28d84728cd70acc5498a890cd62a3cc4988b70ef22a2436886d50da62a44542989d151519ae1598a930dd22a242ad85951506194c36886d50da617245488a851516168424b989d271a245a2efc283273917261598a9315121b4436a86d315222a1454585bfa48a4744c4e459595120acc549855f0c9a1b4436a86d315222a14545989d114a448c3a785138dd629c2239c6d515090ace159837fa4622a3a159ca890d861abc3688a9105662a0c23d86472cb25e5c52342b38daa2a1454486d315161b44548989d115621142a486d714ba0e3435886ad0cba461c387870b0e1a1514ad282b32556425c1858f4e85672a2436a8a850da22a442a486d315161b5c36186ad0ba216849cb85c9150e0cdc28d97ab0b2a4162058d6ef14e1029e01283cf2b2d017605380d103c6017405880a701a20accb3a955c856701b435e803d0d7602b48f7810f02fe0772058c473014f017405882b300ba029c3ee8dda814f017406b80dd1ad63734053866b0bbd0ace3d4805c8163376c06b80dd1ad637340588dd2814f00f42c7858d184d017605380d90a260dfcace887300ba387c6d080d91c4613d40698d6d0d762a6c06c80d31ada37340688025079e1aec35784e51b0e645c552818d1b760f440de8455265901761bf8513014e034c06887e100ba22044f38d9d1ad616fc6e5405d8fc2029c06980d100ba0acca3c8d6a80bb1f841bf85e10a265674439805b00be01740688025127a279c6ee8dcb17ba37641e184f507de593441980112bc5279e2f092ff22fa1ad434688a9264e570c3b7493d86fe1784289959d10e6162c6cc8d8f18c51f861bf85e10a261e721bfc513014e036406980db01a200941e786bb0d7a1abc6ed8dad1af2388473e82b31c1a1f84719833d06fe05ac2728d9306620ccc25c8df706162f821bfce7d1b5a1ad430b86bb0c361af40f081c5037a3a04288876506fe39723f0c2b31c1a39f46d686b50c2e1aec30d86bd02e2653c0f08e5d037a0cfc74085110eca0dfe1bf84f3186e0e6c0344513814e144c06d8ddb01b254fc710451381a24b6c05380d901a635ac6e687e10bc20acc5ee8de31bb201346ce843101a200941e786b50d7616242c58de10a2e13dc68789e72b4249bc126833102de49ca1bec025079e6502053c37d014e35646a486b50d76162c2c685130a22109c20280cd1a820354a9f8d4e8a27162c2c68873243a102a239c16b01a2078a1bec0a71ab2352406886b50d760df4bc1851086fb1ad435e858b0d5e484c98540a79a8a00941e180a71a8603dc6af84f706fa55742398d41035a117c289447389ee00941e18d4900b6017c068932d08aa144c1f581af106a35543db82c10282353419e917d1aa10df627b802507860f9c6a486bb033a144c23999511a81029e6a2893d004a0f0c6a280a71ab6035c6a0866b1a8e03ec6af84590346144a053c0d116f6350406a8d4f1abe17846b08d41007e0f9c01286b50c2e1aec2c4858b08be145c23b8cc91366332c2ca85d1014e33341a3868d06f92dee35d8a9b8cd6151249ec4f71abd20f6a4c88989037017c02e885f0bb9144e02d805f0a251f8623487928fbb11049e447a98d7611042a147938b161634b4245e1886636e2289c513027d164e1e183ea8a571f7409e45138f6620c41f5421f845e0904121823d043e38521c5c7171bc90b5e2c4858f1c0250bc962421f8c361624309858f1bd264e46db40a3a15a028a06fc5890b16037a0f3c491321d049612b923681bf64cc2fd40a79a9656dc6a840a5883a120493d85248147012c0248e0a804b4f2405280a3014e009435a95930d5e)))) (q (q (ReplayFast.packedGroup 6 0x10402182f3069209bcc44830f0966046c82b85971d7a175c06c95ea80374b34186803f12be287c4bf83490fc223c43a1811d1e850066130830d002e00fc01e80190036010432296ef130a251436893270c7a2dec3f088d105460c0c4b38743023a0e6c17a8f5723f2477cc6482b9056225e437289710b9a1b0427f872280e70c1c2a385af061a139c365801700ea01cc03b80790c4e4e8445688ab114a21dc43887fb224612c42c8826110c21914b77974312f245e437388d725f249142e883951202609c2db951508b225a2430c01712fe1bac1cf96e7030e4f5a2c8c4e70b5e0c1c2a393a111561fec45291230962005c2c8893a8963005c33192cd124a249c1cf826f25d2087449b4307a85216bc18380170962249449d85e3114a448c2c8d6ef124d12c601e80432db912be3228668860f16bc273830d00ea01cc020804300ee01e4183892512c218f4466922f12ae078c2a592dd208a1c5c4724307860e16bc2579743127d12be186807500e600fc02184af096218f491787170e32078c79d834911a225cc08e89aa896312bc2d78881127616bc18684e70d96160400b872d00ea00fc021807706aa249c375839f05e60d248f097c711721c5c94884b1216112be36883070dea16bc440830d095601d4039803d008601dc03c83550e4a14e49f8849308990c1e2d7888109ce1644186807500e600fc03b80790bf60c1c4ae88ed023a27bc4fb43078b5e005c01e8041060e24944b082610c7a2dec151894705a60e6c102430791ee005c37385af11020c3427386cb007e0c1c50f89a90c4217441cd82f50c0e182c4308597096612bc7b14307802e192437385af061a139c365858100ea00f4020807706aa0c1c2e8893b12fe098431e89c705450c1e18680170e5a00fc0208043125a3d8c79a8f591e8212bc1a483072522259c1cd860a925b0c34021811d125a0d24468492da15e12ec85448f78b5e2204273830d00ea00fc021807706ae0d544968b7b143623dc493492d807e010c50f898511ef17441a490af2e3242a2440d2cd127e18a631789e68b5f139c2d7862911ee07ec18686cb0b0201d403b83551102234247bc1fb04e60c3401f80411e6e1db47994881861a005c396803f0082010c44046298b5e139c0fd8629061a1b2c2c080170e5a01d401f8041008601dc1aa897f11031bac1a4931b1e6212cc82b46dba2461fc2314c273061a005c3a68073007e010402180770cc60b64177905520a2413c79784bb325e414a2d7c5af144225822d7c4e70c520c343658017007a010c2d7895f128a1bac1cf95210c9a5e2c4a445af861a1b2c9c788a52246005cb77894489cf0c3400b804100861b6c4ac8881256e1b4c2d784e712c2257c2e789250d8e1914a9746db802e00f402088f7127a24cc36d82610c8a24b4506863d05460b4caf58976925b005c66385e291ef005c47b892d11022534b6d8984925b23dc5108a0c920f005c020804311021b4c2d7894d0b9e23a247bc041008623dc36986370b6123de47b801714165b6c4bb48f780864adc4c7897691d319148f944e78082010c4c4430d861a241c47b84e711d123de020914112ed23a648386d5008600fcaef830d002e1d3403a8073007a01dc03c86eb11ee24b44a6896d13ca282cbc589b913c219344f991210a9a23a24c7c017073e18ac89686c91156225c3fd8a0704de0874459496d802e1bac36a8043007e01042c496bb256e179450a839f0c925e9cbfc86c91346257c17c849b28e613924a6c043141a4adc50f48f78daa0104021894d11ee28349da893e91ef1b5400b803f0086188cb7788b70ef223dc39c494d802e5bbc00b88bf0efa0e7cb95492d8082010c36d92b70b6218e449d4907861a005c020804312da273c95b86d313aa16bc2d885cf0c7224b432291f323ce5bba46ec6f50bce1c7a186c8dd061923de2a388f6861b005c4b6890712da26bc45c88b70fe644dc186892d139625344c7430d861a5f444ec430da59e28940fd82f30d9a0c324e5cb7b13fe27624a6c017007a0104967892d04c24b344ea86450c4263144ec87e10c7a0e1c151894d138f0b4caf549af802e2294891932512da241ec5089cb0abe156c2b189af138e241c2509129030a60544c789d3074a47e249bc93b116624da512c94d131e28949734cc7914a448cb7789768db71b6c4994a218c7600f40218a20944b25341c1898e944315542294a1b93462dec49d42cd859a47041634a0fa18244a2501c55f0c9a546a00bc8dd002d1b6e9668a0a89cf00fc02186db0936154c27349dd8c3e189c311977d1415264e0d3819f1efd250677481a31d9d247e1cc8ffe91ef126c27348dd808600fc36a849b0aa2139a461cfb3282a3dd200bc01711ed0536363978c802f1bccae186f30032005c48f88c300ea01cc46e890703b21bcc01f803d003225044e3814d12da04ec74f490b8c46331a472c03f0086243a470cf291d6a3ef2461c6f300ea01e446189410a71230e48586f311ca570c461807500e6076c4a088e10a36157481f490b80ea1bcc03c89410a72242a4a0d5c30032005c894891fa7be062a485d52b0de6570c9ef890a921f408cb9c8f28921701d403981db007e00f400c80170316243c7568cc9123e3604793851b2f2e44a41c793dd1215247e0c684b91d65243e01f8993121e05e46648eac91ef) (q (ReplayFast.packedGroup 6 0x36560788eef07c2124a6c9c70112e93646311941d3125362e37987229b0f17bc4604d838126062a6bfc39b23be22dc89b87790e6e1a7c45a4d7b8ea21f8c4d84d7985b200d401c82769aef227c8f891ec9aeb1bdc8d348818ca6613a0e6c1670386220200bc017039935ce00b9272869b005c1a64d6f802e39226b6c017279d35a600b951e9acf005cb2e4d65802e48a24d0c0171341358e00b90be9ac3005cc534373802e0dca432c01710c9357e00b987e8dc7005c3714d5d802e464a1ffc01707fd356e00b971c9ab3005c88e4d57802e55e26aac0172bb5354600b97089a5f005c6974d4f802e55126a6c017244d352e00b96e49a8f005caa14d45802e4a1a6a1c01726fd350600b96909a7f005c9374d3b802e441266dc01719b5343e00b917099f3005caba4ccb802e537a664c0172609331e00b9154993f005c9254c7d802e4c1a451c0171145309e00b92a696f7005c946488f802e223a54dc0172225145600b8514944b005c8f741df802e077a510c017233d00ce00b8032810f005c0434a1f881e1ea250dcec104ea416a50cc6bb303a009250ac64b23e25ed2506c14703a9282e35d86b70d625fc2503c4a70942102a4fbc0170862496a4f9ceed03563e0a26bc1590279083e26b8081010a04bc987802f041e0f92052c15b09ea116c052483988ba15c40d68481107258b24f7c6c72631165e20e859684fb08e413e497582de25d24f6c0393165270636289c08983152c26040df8866037a4f3c6273189115e1cf845693cb0e94a8549b58d9e26d24d1c55b134524b6072892c8b27103c2c949e180fe63b24eec0d330ed276636b936093ab1b5c9d3432f8dae0cba4e9c16d02de1c9a4e7c6d728a5272e20a966a93831cacbfe49bb8dae549a4dcd67d293926d617a940c93631894a8449afae923fba4d5c39f2dcd26a601d960c87e308dc1f849a38a924e524cbc017086a0954946498f83764f2a4c6c28d2d5526260d6815701ee13dc00795b28b2f15cc2cb4987a036412c0d88eec930b1de489b82f50ba618141ac497f870a3b324bcc6e9301d130636784c092ef1dbc8254973802e5e749204971a48a4fb44bd496d893214bc9c9496986e2062a4b3c1ab1ef1258699283e483c301b403581e112b1257e27a8f0692bb3e7c22d8fa292b3014c02690371dd2116c81649578aea40da4a9ccb723a2624a2d5c0170caa45ec37a85e72ade558c8d586d70b55253637b8538929305bc4c343338dae0cca26dc6d709b631f24a3c45308a210ac0728492928b18c4459858b23f654dc155867a819f033c249809921e124fe00b963484fb09d413e800d03fd11ce0b7847312e9003e3cd8831016e003c1f5493d8786103c1ea493b806a036c3c14937849e0c8ca9c949a926700d40698776925b11a4067492989321bdc9594927802e1adc38f968904ae4e62492c01722e21a2c8874917819a19841d5935e920f1004c2149018ac64ad4ba248fb806e00d474d44c982de13244ba48f7802e5e74a664601812e1802478c6f70daa5a7a476c35719f207ec47687f1222a5ba4a7c48ed99f21b34a288c5c91cb097cbc748d1a0360ed47fe48c98c7e099c05682a2912f2d7458783a51641220e0b388819106218636b98708fc307249ad474982b604fa04ec26d019602722ebc017010e49bc12a87208b9b005c078917124de1c822d7c62d0bde520a2cbc15f09e606b429492a51131164600b804f2551139e0c695e489670cecae944b18c7e113a187c18d1f890c3631786d10eda1d2208dc6e902350c1e374855b2a3506ce32789168237156c3a74079910a010e8e89800808312e4c42403da22a448c2b183a72891006645d8871304d005e18680170e5a010c00c803d259a4edc54d8a2121ba01044c28a1f141a26a437596ef0b021b2c17b88b7112a44dc24b89ed00eb5f049de4041803200f454d92cd0dae0c3400b86c713ba01044d196d912fd010601e8019002e2a6c86e830d007e229489196ef23f25d0c4bc403f8d8e62fa01ec03f00320c3400b803d0d961b1c6138041132e343c17c894d24d201ce1a380768083006400b8c27073e1b5c18684ab00ea01e4bfc96e70c8a19343248889129a241c4dc8a0b140e1db42f386f524aa14e438f403d807e00f4178801905f22884020830d002e26144d4928f2ff26324322864d0c9227b450f89c124aa286201ec017007e00649348347008201cc03b839f0dd600f40218a21143e5e2c4e0864d25c6477a03bc39f05b249c4b77407394422612020c019002e4e3c458877d008201cc934834700ee259cbdd9355120101de00c9269068e005c1cd83b880e70064186801705e20be44b3839b2fd501069c788a5224618ac00c80170dd60e7cbab93670ea65e9c44b81870c9a010403982f9036649544c640738dae00f402193d52f1626ea020c0170dd60e7cbab9367271e22948918753030e1d344da89b0807f006400b8927144224fc18686c71eb624a417c9269068e2324bdd8c9f11f500662d780730032288449f401ba4e21d5200cc26100e60c1c2d7830d09ce1b2c00b8075007a010403b83550036006445d88b9116e22fc95887f30ff61df401f89850c7a2dec151896705a60e6c1dd403fa26e0c343658017073e00fc4b08b7b128e0bdc1ad98c902ee44a44a9403f802e1bac3108645061a1b2c2c0872d007a) (ReplayFast.packedGroup 6 0x16dcc1385990b36377c1e8847f08fa1a743d4855b027213ea736c3190aaa3b32735d6c7136207dc6cb98c31af71914522825f1af5376e93096d323f2156c2af8a3d159e2adc4838a9e936326c45408ddb1cd31d9c9f44ddb9cce26c453e81f71b2e39741788a4504be61124d8ce670d721af435f8315063207dc6cb96c713621d9c8bb8dda93632b5c52c877f84be4b3c3bf89b09ccf0c641864d9785f2365c54886bf1ccb155429e4d9785f2365c5444e6187b600ca6cbc6bf05f20bec72e8a711b2e2a4c73088b70ef2471c44393a1148e2a2c46085ef29ce2a3a730c8692da6156c5178e61150d365e73283b105f21afc5448d971506471c517856124622a24547862308f6380a6cbc2f906fe1afc17c91c714e21ae47338a47110e0b64458877d1b2e5e1c5174e678d7a52ca732c6b9240d3986bbf8a9311b2157c5418d5f0a89397617c8e6114e2397435c839f2b862a4a730ce5d0d72570c1cb839b1501397672e8399072e28b272ec2f9145e0e745384e5b879a00ca72ad047031e3cb2724c25f0c5663341ac4e438d9e500a432c76b10c938fe1f4889f306211926cdc6f51b3524fe0b880ef127d38ee2c486390c3938de12f88049c6b1914bfc4e338dae5f12718c65b27c135ce0268d729c5f0f0c40e882320320fb2716c1eb042538ae07d841d1b691eee121803702ba1eea713c15f02c23c6a712c45b2a0252bc1f640118022048a711c41f09050ad615a85a504fe46aa710c1730a71387e39597d892f30bd436489789c3b1b5c9d94e1b87364eba70cd42d0cca35da709c65b2e29384628d98930ab643aa6fcd8430a8a0f2c5af4c298dd215a46144bbf977e5a5c68b48498b061bb428d849707d2225442491ca845b00a46fc41f183e208b2707d30b1712101a5f7c2f505ee2fba704c6eb0dce1ba46314e0181c6021a6fec5a52a0937e601383029be7014412580869bdf1bd439141ed83da08626efc6cb0b31376e35c82fb31764aba6eac6f73105368e7e28fcb0cca3f3a609cc49074a3362476cc13176e23b464d4bd58dee5e8c38f43778c2a18441bb4bd38dd60d025e8c6f50bca5f525e7c5610aba33425e2ceff0ac6157c2ad8b2e97773fdc7ea830b1e3d2ece3068358971300bc018830296ef0214040853895d3310c1798bfe897b12f45e24a518dd215a43a944bd9c02294425e8bd317122ba45bb8b9b916e1de4b9944bd94a2152c25e83951b46376c5ea4b898a962e245cd84bd072a368c5ea912b275e2eea5c4cb89097a0e546d18bd5264a2ecc6ef8bc497132f4c9928bb30d8e368c5ea8f5b17112ea63648f5a96ef368c5ea96d3171127a62b19744939f07747ff493185f6085225ecda317aa2e241cf8ba917a224c45bb89cf17a612f45e28df3102a45b24e7cba9311e2f42498cbcf05f21b5c6d18bd5073e24c45e9862f0706556c1bc911f139d24c65288bc51b462f542a68931177644ac0ee8dd513d12f3e6d18bd51736623c5e98dc914a215345e24ba997122ea47008bc517362f3c5e98da317aa0e7c6efcdf91bb74ebcbf48bba979f368c5ea8def1b912ea65e28da317aa2e24375839f23c222dc3bc8ba9179e2f4c3118def0e712f3e17c838306f2556c6ed89ce9753368c5ea8b890dd60e7c8f088b90ff62ddc13783491bbe08745e28da317aa1bac1cf91e1117e1df445d88370c8a198c1358e09175211ec2af909b20725c0c1638bcf01ca53948504ddf9712368c5ea86eb073e478445c87fb16ee09bc10e8349178a22fc3be88bb106e19143318dfd0e3209ac7048ba91bbe11ec2af90e526a62f3e10e82c7059202cc32d84650b6a2f3a6fecb891b462f54375839f23c222e43fd8b7704de08741a488bf0efa37f4704c26b2a2a1984574977b059137f65e286631b462f545c4839f1752377c8734df789425f326f9c7791be5368e6fe8bc4926b5ee4b77493192622ba46d188b70ef2513c39c89351765368e2ad8e08926b1ba42fe8d7f29ae2e6a498c55b0dd224c449a83a10ea622e445b88bd117e212c3bc877b0f921df46d18bd31bde15e42bd851d0a3e0eec1dc87390e6e037411f86230d3a1b2491a92791002506c1a74da38742368c70886e90ab60e843a988b90ff62e241d086e929e637dc5bb83831c1e2e6a6d1c5470dd2156c1d087531172212c5c494f31b4605dc8a38bb29c234ebcb668bb29c1f05e45284e0d85ea0d62704d8a11711381e2b1904a9bfb4ca43b38bd30de6570c5748dfd177615749d28e009c0715ec45387389bfb37f49188bd09bfb1bec9ef8b9b1bfa2f4c5c482f72e960e54311912902ee4ddc3638e01a64a2eca6fec767264537e62a58a509bef04ec9fc44df8d82137c1e780249be71cdc6f7c54d14a137aeb4098c29bd35384b994ddf8b3a40e42498ddd80f60d526edc55322c505f6180817d06f1373642293fe9b930e7c37582f71356516c45287389b8f1b3c17a98c89b8b097ca2c4dc384a2095c1994dbda76e3482021c043312536ee3248d7e9b730e6c8ef9139268936de01a80d9246936d60ad8529254a1d226d8c39f25c662826d7c0fb2c9d14ae2c486d30d81003612198a8801708cca438799016a002c006852a9b5b05bc26a963c8177117405d4da3827647fa6d0c6d30e41366e36885e723f654dcba992af0e3e10c40ba85cc9b33097c32282d92f925bf26cbc39d0775))) (q (ReplayFast.packedGroup 6 0x3e0c82581ad1dd9418e06c80db21193a2e9359186879338cc1e48da1ae2e127c6d04e779cee3a2a7e6cbd731cd027604e93289ecb40ac22f8ee69d8f3f347b2818d1d8d41861b89340a0b314acb8b400b9fe63bb48288f8300163f8a17fc2ff0065415e049836b031541467fe8f83067a3f8a827c18f1f610a6e14d96bea08b199487a4f0d8cca3c327c4c15702ba3e2272ad60122fd043e72a8fc281230134a5a8091021d408e0c68ec09f5718fc1524fa59f563e1c3328fa49f8318fc13182a29f0b0cfc19e90a29f033e747c283391f113da611a906a9dd71b449fa4ec99dd63f040cf8f8092d325a481a4ec59d763b243328ec49ebf3ce47b486651ebd3ee636b83210e413c968488f39097642224b4cfb91e491b86360872106264af2350c6630b161624c798da881c7038c2eb44b18cc60e4c1c786e113aa0be42c58da91b8617ea203d1911fe50b2618c937a813b408c32e82c920a20272164c5a3013b4114811865d096202741648431080e1a84710843f0e021c349ef89231ba65e6a350c551080f027482284070d42408c32e82c9208a0274203922530f610c438084b10ece1c5c71096df2bea05dc23b88732cd20af42658395071e3aa4b938a2f146628fc65a8a28880f1c049ef42c9a08a0274811865d0592413c38b80830e021c34c3d93df08ea025c1608f3f080e5cea350c0970316043429e42c9a08a0274811865d0e021b5429a987b244a1314a3880970592042c4b442c98d824634203409da046197488b82c9086236b429c987b02d2150421f809d0196043cb51409d8592445c2a0843f0882408c32e8dad31ae21cc30e809d04d2077a164d11717ae1d9c811865d0962198c38b871b16ee1c34c3d82ef209e020c90f947108de0b0415f8f3f05921a841c7893083573df40d58ee6a0a72b949d28ae2a0a305bc827cb650a7141163b390230cc63ab61d88eac9fdb05647f650378b1e009c0ef502f8ece3dc41c75023a64a12c438b87010ece26245eb866316ee0bbcc7393df071e3d02808c6430c8e2a720f8d17b03e20cca804c61308953fc61da8fe4926324c48d44f038d9253ea730ce611e0509c6aad817d04e124c6498832c9b970d9c1c7410f8d7a1aec08744b1896202bc96d8dcb1ba65e5a7dcc18f1f713f3e6a191a89e8b3bfc0ea4dad80e201b429c44b1a64a3d140b78dad0a7210c42584f45a64a1c6c5eb8dcb0cc63f3c21898e70a723d14b0594b30662554a7a2cdcb0cbe3d148cb4fed867a002a7e7d3250cbe18fc2279907232d3de619e8fda9b974c94bcb86bb1f9e5e5c38d87171b960a5c35e8333264e1aec3578f789f9f3f2c2a24dcbaf2e1c6c9928b7717ae162c2c69899320e184c96d844f086214e40b48c63ab36162c6f08dcf1bb236746e58bdd09ee0cf46314fcb82de519a7b7cfbd0a763dba7dec42d07925afa7ddc26303bd3ed614992529f3f185c30787649ef73b4ca524f79871a1c047b8cf710c2e15141b3987a9ee31b041b58544880f16342034e0184aa38027b7c0ad015e59ca7b1c32905453d6612381f09e9f11ec46d429585060a5430e4f458c26186c1524f41a0123f9433290009e771844bf04ea99d52429478e429d853a0a2430e4f37884e102214cc28505313cd631f84509e6703ccb0a4f31ac4a0752797c2552df13c6e0f582189e23115c583839b163133763228cdc853707b4b0b852a850f0a6c1434f03806614541e64eff82d25892774c7912cc93ad631195250bc5170ea2a824d05164dec36043c18b860f047744eb19d6a3c3c0ac8f1a880f101cc514e8d9d1a037406c8eb09de33f9c7f881af1edd28663578a18944b383c202410f821e2892707c58d25b10b261648f3f0eb2383a461c1a11f61069646181a51daa06ac7b549ed882227b20f6c1ed04323ba62c786c0926724cc3ca946497d316d45f44ee380a2091c0434ed984d60eb416849f393e6406a75ec0db1d713ad60ae81571ee138060268e009d6701440434eadb1d61dba74fd19b2d453a5e19e834e9d273a4c884841521f53a4e20f8411220537d60d18df49d233bcca3a8eba9d1f0934129832c9d1b3a9c06d8fec9d173b640698ea692cf259c7714e899f863bb40cf8f8292cf259c8084e8787620752338c24d04a60cca337c6710bfa19ba742c2fb05fa350c6a883cc9d0727fc362944a9d0305647884e7f8cb65d4a73dc0530846021a73bc0d501b23a6273ac0f7028139ce0af81571ef539c60e492029cdf0f1c0194e6d8da64592735c899282e51fa733c03b26d1376e0b980e103c535ee22d95ff295e164a529c1c327950c7636b831d0d81286e50d8a53048208cc8334a539436418411b907a943708d4121823f20c526c60b48d6684e309c401949939f6a3c720d2c8c3034a068476749419362264c4a049b19daa3dac0d68fbe93132f5c96d48c7882211644c447a99de6116c84545b79e16117422c8f028b371d9c3b144fb943641fa187c30f1d7511f6199838882731db49f440859b2e397473389b12d8e021453e8a55259e496445f8ddb15810216b6389b103ee365c6bd8e6b117a1dec45c884b0ff622ec4388877256226c432296c70d721af435f831503ee365c72e82fb05e21acc375981f1cda62ec8d582150e4a0214040822f0a321dfc46384bd149e188423e8a492c0e04e4529447d8abe11ec2be41398ba2) (q (ReplayFast.packedGroup 6 0x586c2fa891d270e34fc7fe8f831dda3ae479690fb0965252637b85330b991006200865908ed20f6331800b08623b4c38885b1019a5a740ea47a9a7be0e3a388d1290cc6002c2188ed32966372a2fdc053308517d6311968b29cd1706af491588b6316c40b4850126d516c6331800b08623b4c282984289634c5c3ad8fb4879319143218b688017198c88d800b0d5e1af435d86170d6a564c1e487430ede1c6c2589129240a40bcb0d90a1328112c688d83c90cc614cc29887430ede002c35786130d6a185c35d861b0b1e163422091290eca269c817860f1ab20a8c106808709161e4c94b811888d71ad435790ad0e410f2600583c91b525a746f243c98016198ca30990f03c63792005d129001607740dd8fdd2d3a5fa41e4430f882220f2055c4111c4902a61878f38801702a438e8717001602ac89481c921d50b261e1840f07dd02ae164911b0892111489480a90e3a586c758800b033a1c4438b86f70cc611ac25094cd0a2e02ac2d885c121e911ae894800b01521c7438b81cb21d50f260c1923f2236586c054871d0e2e14bc37b843509420614258838d0c7e0f2422742c9a252002c054871d2236586c38b819d09d63fcc7968eb91f06234488181cb1dd902ae12882970591002e05487110dee10d488d86630156002c21f87a90bf644a4235969b0b7a17d23d4d11b0dee02a4388800b087e198c81c912908d65a6c23385f5a01a48e205fcee11eee067c7db400b81521c4429986f7086a002c05f9128801702a4388912d01521bdc388800b20ae44a2005c0a90e2e002c833800b0dee02a438885f50e2e4292005ce8d22361bdc05489490e3a3ac4125871700161bdc0548711225217d604b846a817f11ac04987a881571bdc0548711017e17d421a85330c6e446c22285b1052e651c0558a1f88d644a205fc0a90e2244b405485f50e2e14cc6ae8d7320ce02a46ae86370e22446c21c85b108f210d42f280bf143e1c5c37b85cf1b46488c235802b080a04626d1d011094244fc7198a3f1d6a28aa6aec0a9086a17d438885330dee1ea48944a1f8dee25223d4c46b012e3cca235d48f03160daca6640bf815217d438e87170a6614bc21a80bf1ae6122c6f9965f20ce3ac487a40bf815217d489487110a661bdc21a8d5d291e01ac07980bf03160dac47b41198942145a054c0a92d3a02a47ee81190a0a45dc88d80a91bb616dc749847121ba1bdc7dc8f5f0a6614bc762846b212a1ea43ddc19d03b91ea677985052116418c2db87a92c5a0c3c3cc81bb0f7644bc83e446ba0c6001c2358a1f033a069c94b8da2943f00dcb1694750f321e5c0c6878f1b465e940dd82d531e22cb208cd17701523e9488d8ddb0dee3ee47af85330a6213ac86e811900d64b6a08cc157008e00dc08c908d212a3bcc22e907b083e06b444c87b30f3648d4b16822f2be23b1208cc157008e00dc23580d5035a046444c8ec51fd21eca235cf0d1e0904660d69102815345dc29986f70a62446c275846b0a0a3ee42038441087202a473b901d11f63ae4796904d1fe6412c81890291dda090422f8f19223e38bc08c8ee88153101c6b9822f0cc6441422a901d11f63ae4796904d1fe640c4814911f01b238bc50f879102ba04647fe80a9049e610278cc04b0f02019c41088351e31287e0258a1e9e330f0c80c83ee88d7446c37b91771f72198c2758f19080e3e0c220843908d623ec0238eb91e5a41347f9902902ae226412080d9266911ae0ce9067087e441423580972bde24b41b685170d625e6a7f4cfe9221211142248e6d21ee598411f82392166417c18f82972a753fa61209235083611148224f19a2361bdc8bb8fb909d63e0c8528663080e11048bc8ea71f5e3c6444c87af0f661e3c418963b01a239dcc73843908aa11a47f485931fd545e67e18eb901b23ae48bc8f2c9f733ee4784517991324a14b1d51778e1a1bdc25091772f2e40ba8bbc66322e364bc88d4fbd9612157c58c4e5d85e2365c72e835a9d07039cbc14901874224026afcd5f2251131e2638fbc97df189c7414bcf8ac62f3a574cbef15d1366e3178d9a8177035c05d45ab80a216aa8b5c23128f9458e0ab94a69ceb055c73a44c98d6e13222e6c4310b99455601b93b88be309542f843ff8dae0ffa8a2ca8515121524548512f8e2a44b282bc4a10d82523c82b50e5ac024392896c53330e144861cc9878a23f40c41e890288537383c14d511d82de50841c38bd889475c5c4ad84a30a2d444e0778492a21b1bac52d43c98dee0f2419986bf28d2350a748c36721451ea684687a91d21441e8438f87067641f2882c0e531cd3a6674c81931d9509d675582751fa9440e44c90fb8f661e6c4ee50f59fe63bb406a800aa1d723447f95045a1ee411484450e7a97a07bcb344daf811e36ba872c29d22fd4376883910d2125430636f94d0a17f0a5c8c5807d0429413ea2f980d2be53ade8f091e7095d3a862c6858b0c2e626a171cde1296a410c7df81911d6d0b8617182e1010d3a6e78e904f200939568218fbf031e3caa042c32d010a46a2221c4431ca923864708e9b1d42064c7894e9b8322063c74d50afa9a619b2854c6210c4a12f2853c931043542967e18f830346412a7b2c0ef31cd3c2e7b290428b6f16dc9988f0aa1470e3c1c682970665428614b83330c1d41ee06b80dd1de541aebf99046a0cf) (ReplayFast.packedGroup 6 0x361c55e4d619c5e358464e8cad1d262c826b0cd611c5e3ad45738b5d16b60e6c2a0922502ee32d459f4eb59ac238bc7708eb529d23ae275ad4e929e23ad2770ce2f1a163a4c6964ed3916e392689b87791c91358671786331ac23b1675c8bc5200d3ae66868cd916ba159c8034eb5978a44ca749c569200d20f61a9883c9cef0d4c1a88e769d1b5d641974e79a07a410c2b990349a9309a433a49579a92255a73bc491091e021a730c1eb049a4f4a717cbbb2009389613180329bc7090491a4bbb9776401a6ddc0ff2fc5360682085752075255e4ab903e9ac31504329853d021a5f8a50fca1f209535262b7857120650cd61038334977715bc8014a1f8ade41024d7cab114ca2a244bc8ac48ceb19dc33a4861af7e2b12079c49101e51c460568e60843f02bc248821e8ddf26bc7fc40cf81ca033a348cca9073634aa33ac6810c3919c66968bef1a41175e21a84310d2d1706012841b081e39e210fc63110c100f601e86bb0a7a155410f44b199f244a210fc03d0d7614f491f852f007a087c298967d0c2e186c35e86130d5e14cc37b85d70e2e12c41c7838d0b821a4c22084910546083404345d78c261abc338954f0bad19c630b86130d221a540f394c289631bdc91f88f72251087e10f803d0b1e16342588e250ce1087e297803d0b1a163c2588025007614c4b3e86170d7a184c2998671245a44a4902838f0e2e1c6c0ee8fcb0c1e09cc85183331a92378c6e78d81089e0a2c106841b043e05746b98e771ad6011494f97a48ce31dbc92444b1a47e358201ed7e90dde00f417284b10a6214cc377803d071e46c4235403d8cea128401e852f0dee002c28c8cf10ce20d5c4ea81871c4a1dbc4ba87108ce300f400589fd0dde14cc29886708ceb1bbc2998531247e44ac338c2e1071d170e45b875486d30134029847081c71b9c6dd403d8dde14cc37b803d01c6170c368876d070618bca66935106d21c8433a861c8b87038c01e86ef0a661bdc29884a113aa48fc235839289470e8480b40e3807a1bbc299852f0dee14c400584a30da225d41c1953f0ce21284a6685c327b64d441b1830122564a6408a92010e86038c0d28b6d16020e7c5dd46718ece47d2251c03d06ae1bbc00581872256128c712897689631bdc25089d5072500f601e9507007a54ac01e86ef0a5e1bdc2988671071a0e3c36b912d05220a2c250875d0a2e3ed438b966312b612c47bd4671aefe00f2258c4b12c7100f6bf4803c85d3062c0d2403d807a1bbc29985310ce10b9e17382e9010d19c691f85c1871e11ae17582ed010d04662aa9014807b5fa437782d30a5e002c33881191a0232645a283a10079046600586ef05a619c408c852f0a32152436385c108d63d6c08a41199a7a32e45b58119007b00f490b46718a32002c29786710b811bbe50f86ef1c4b1bdc25097cf0e1a3dc250fc6ef143e376e3b397d2943f287cbbf86ee930f15349e246ef8dde623c4c3427584ea3f9a669ca9919a61b9c6f44a1f8dee287a6aec3a10ac6357250fc4a1071a0e3c36b8e331192287a4c3c6ef192e261a6d1cb051482504458c4d5d8a9215e43bd93f6987b1b246054a0983aa0d9c0e849878dde2526b6b838e91a3470c38b88a98c625eda430d4a50d2920f61a880868ddf45c43774745869236c2377d7e90a6614bc00585190b8219c40ee86ef06ae061c825471183ba1c4456097ad18411c4679687110a9230f2388cad5023a30b2377c6f7071a1b5ca6683b3022a61c418988d1220d19c637b912902ee06141c6838f0dae533488d82f10a8e19c41cd835b24b222fc8fc97430f8d19c62358cb88b8314bc00585191a5634f46808dfb15ae5ccc45288af222a1dec2bc8187225205dcb9a45b18c4e12f22d6c0292fed13fe7ad8c6e88d73264654944f115e1dec0c3857888031524c0442d199720e94640411999720e9c5b5400b8232002c1688025079e6504c3a912885a35fa4005843102321ad435d86631da60b444d396390d7a14bc29989f72252183c7e5867085a35a74331800b08623b4c08c85e101e211e401283cf31fe1ad430b861b0d7a1624309858b05a601a43228401264e1c4445490a9255e3b8c3a1866d0a5e114c4449875223a5584af991230666009c1688389072a0d348f091f925321bac3778b128803178401283cf0cc61dbc9b285e10b12162c357846b1292014c6998a088233446c08c87430e8a44fa071c04d01c5046608c800b080219842378fb509fe170208cc52f0231119e0c2838c82331004005866308ce12842e0829305160a4408c870d0ede1c5c2d686fb1ee244a4b949717089d0466233800b22524cbc25085c1094616c47da8987023117061c99337071d0466894846700164cbcc3a8401294a10b432d91bb0b6e241437b853305c2046443083928b63372c15c9196894705cc92f44678016119c15d912b232e0e3a233c401001654fc894912b30ea0e3c149844f085a119cb8281d502d20b82233c2ad0015100600584010c7657a4331800b08623b4c2d884010c761c4441e8d0f13ee09348eb8d5d0e861bdc29784a308a6473c23385c09abb1b444a4483d80a64562156c2ad05721872388d80d221d100641e8663001610c476987112c721dbc2d88401009a11a4c1e89488803198c2188ed32c721dbca7189f308020f24078847905a6446c89485470882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c4a734099b1020262140d04908d502662d3932505022a9c6d682bb06be146414a85450952129c04c865324661aec2f78d6281331c5c380868d0cf21a0c4a48b65257211bc30e809921ce00ca14acab1158a1ba47a58a9923da22e442591cb07ce440a140c2bb21720d7c9928dad17ae169cc6f85450d76132432a969319b60a041c7939d13250a0614082951325169e15d988f13f2169c15d90b912ed175e1c6838f05f6081c19945a785760d7c34189f92172169a15dc35f21720aec2eb8dad22d205a429c8435189245a42a284a92fda40a2624c1690e021c3466a45d7a22e0aee1af90b9030a27e4624932517ae2ddc17785d717ae2ddc1779743232e52cc79b864105763f342db8cc119b2335c6698c8a989327e41af90b90ede44445eb8b7705de175e31e85a7855a57a47a2435f8b4e0d7c99290b91892175c29c816903a60744c6f8f050bae14e40b781750a8a1afc468900b244658848514c498b4e0d7c85c8c491e0b2ac42a284a711a23d2cb138a99220640b2624c35f0a82169c3b6835f264a151435f8dad1292364c38b871b217231244c989b10cee19d466d838d071e0a6419949b18c6226c2624c5a7173718c422089b18caa1a4a2d3c5a706be637a4a4c6bb20e5169e9928dad0b4e2b145588aa715822b0c32286e90c461b1cc558a891a9e0e54a9045a786be4c942a286bf0d761324bdd876f2172402c3b78bd71b5a0e342d3871d107a3ecc21884068b4f428c911435f8b4e05dc992818506be2b145588aa715122524c478ac292930e6c8728f0486bf169cc4789f90b4e42e41af8949200d0d7e2d390b913f20d7c4bbc94920150d7e2d393251b5a27e41af8f0d13410d7e38687010e2e169c99288d1030a40dc87e89f902ee151cc3982f112ee19d412d835f24b222c4b9987690e7125de81a90f0929306144a445a792ee4c744fc818312ee1b449928bd71b5a1c5c2aa89a12a3218ec29e85a7133e3f322d3d673085a169a4bbd32512ee2b145588aa715862b0432286e90c461b1cc5590f692ef42e44bb90b9264a2f5c7e5876f1b5a06144d8900b20d614f41c7838d26221ac435f90a30e3a20f42188f6e936342e4992876f13f2060c5bb8dad0a7626c40e590eb02ea1c2438e87150a721b0496a8d43257926c62a390b9264a06144fc876f02ee26c480594b3071d26c63b78b7717ae42e47e68b9b21fa40dca7388a5222a1fd462489b103aa0e5486e4c498b6e3122669c39b19a5440e0d983e9157d43ee5618ac515621ba40c28a8929aa35fa87bc185151143964bc96e31d691b8639083510dc127e603489f919f14376a7388a52246433c6868cad18e6417467a50cfa3c254f43748c5e9f6734a4678854f1f65427ea108f09228d42169ba94e6a06f327481b8cac8b4f14ec25384c707ca4c442d38450a0e733e42a24f9b93560d248f54efd9dfa427c8428f9b20e63fb606a8feca18f185c4398476a1734b6c9928bd6a1671b5c8d490a98d721c827dfcfbf19c9304e6098c9d206f15946454c1398263d6c2b28c5e99ab52e481b814e973734ac5608d091a5233546788b9b23d940a635886b70e413ece6958d091a5233c463798d91951112622490e49f633ec40d18f728343068480b4f6ba0523ecc0d78f6aa14f3b740d38fb0a14339cc793509781a63bb2831d4e727d62d1282fc6d72fe1137e35786bd0d76137a82bcadf072e2b72822c23f0482425a109c24f042540f6041807b09253abe81990409267094485340b991522204a3d978a800b24cc05c80051d5d1c4e2178df28e0f1c4c38350358c2a18643495033a09615cc81d411f82be047a814c1a303523dd27f8cfff1fe23fd280ec7030e1e059cb144daf8d1a1dba3decdaf0f7a57ea7ddcfbb23f9135e19d84d6a03314549c180329e973d2c5625015a17646a27dfc11d18293d2e558856515313d1e7a38f4a9e932f146868b5d0ace33620d5c1ab202938d65628a4f15122b0471a8a769e8f3d2425a84b71e8d110e075844283433efc0d08f7ea02318ec2284feb8dd23fa63758a749f731984b614fb78a9a152c67f4fa58e161bfc3604217842e0a7a7c8c49b2725006600c97449c1338243a74f7b98ce146c62d4f77b0c255827b8c6551aad16c631585b095374f2454d4f5f8dd21bac62f4f3395822994b6d8a769cf35fe4637495792ae39e254dd6d51535266628d89988d4f0bd43534c3fb14230fa762c317248d3ae62a78dc5a64a325254dca9b1b031dbc8054d498c4619146e24cfb9b02411a50fca1f208d2a6e7178cfb153606146a48ec49ac31b1c5534d49a9d233ec54d81851c5e46947624cfb9c5e3ae46b096d719f62e6464e8cad1956435c44388a5224647b4645921d1a92268267dceb91c5e5b5c7258d611ee234346968bcd29d233647999379256e3d7c6908cf50d8a125c67d8c729ee3433c7b890d50a8237241cd90b903923e442798c5e9ee30e6c85c90cf1a16150486a81c909e63e427afc6d527013cce86381b325353c6610485ae9dd31924770c62b1b893ae67178d612dae3ae46558a890a9e3254c6e91171e1a0f6c6ac4eb9adae38bc7708ee91d713c3613490f09dd30e6ca7493250a823ba40bb854f1e0b32d45274ee997621da4660864d1c6d3b866858d2d1dc253a466b4ee197960e6cbda88b7226e4b3c6384eb9a64a37ea75aca651d27) (q (ReplayFast.packedGroup 6 0xe5427e460785f25eea27ec1852a8e353a15ed0d31f2a13cc86c40c18182623c15e8cad01824c9464a8ca90c8a1b4464e84970dd202643038b9905b2189461c95712dde01dc75b88bb11720d1c2e7887110961c9433686f508f2168490e9037191628541f4833d09f9181e06096c7057a32a46569325192a2fdc61c96ef0db6504215ec0c1311e181c9928cf50182026469582bd179a0b644fa8c728c9722443be972a857b155468684970da201a439784d3184a0bd436782bd2e8652cc6938cd90b061bb43c4878b0fe221dc4da9769113d0af639786e518e60e5c15e46078182623c99280c10c96342467286450cce15541cd974309a62d9460a8db905ea1b3c0bb86070d2312542a1464ba64a030431d85550c961b2cab886908d9727f44bb86412ff6355c4fc899f13411a4637491e1116e22fc89b877d2e562e1cc7087f48c970e6c99391970c82155426994b32e861ba48ef88bb117222dc43b884b0d22125c2018c21183e30145f283e90c9615948e684fd0c1a0cf470c801a8d2333c462a8cc1181633bcaf591cd09bf183470c4403892e332a1fec65b0b8d0af617b86cf282234443f8414d8d6a137a060c0c1029a32b464e8cab057a32542a793eb114a448c8f6973d19150af60a68cad1956030404c83fd2ae20af44ca8cad25d2100c2d043fd829a30e46568c9d0dd232ac0608bf72ae20af44ff92e9115616843fd972511650af6a7a8ca4829b03040a68d0b1a5a1ba415e8cf318e20e9417b89ab3192516c3f186c30d9e1b2c32a8c231a3e16242d785ef1b0e07dc5e597f904be457c32682790886335c16980b8857b05345008d2d0182026463883a507fa100c69291f9117622dc41b8877226e5a5c5e58261057a445c4fc91fc857b0b9469686490caa0af468543fd89361b546388d2d074a280404c83fd1a4a47e445b91371b890af687e8cd71c7e2854059821d3025053615e8d0d18e61a440a68cf48d230af406094f518e60bdc69086270d8a0e5c33844038daa22cc0d985e70dea22d21fec8b30366179c37a822b0e4a383c1fe859d080519c6a679376857b03043488395057a2d9499289c10ce10af634880c10b1622cc15e90f08d23030404c8f5f0d22307460995711383317c3638d0718aa33bc6c386491381304e36b8f5f1166179c37a821d0e4a55c41a38c1318aa4b5cb994c1daae2307434880c11ebe317ca7a86c51a36387c8fc4c5f9eb631b432492e92f4e31ac6c38b86983b1a4406080990dae22cc0d985e70dea014445ac22b116a1c92609c2f7306e2f4a45ac6f50b161b5c24d924707fa0c5c9bc84e487fb0ff4c2146918182304c45a86910bd622ac7ad973318a922d67af9571116a3d6cbcf96c09827304c2f58f5b1839304e06080991825307662f897917c9304e45985e70dea1b54114872506aa55c41c681711ffd19c62f586710c0a17f46598768916b53d460e4671ad82548417a8649183d13b617b8be4818302640608dbd1a1a19c46568d2b18e6349c17b932509d919c66968d2b195a01a41ca876f18e60bdc37886f50bd2309436b88b50e461c7c69085cf0b021b143388c130bfe0f3c67a84951d8a13926dec0c1072a36f46548c9d1956191437491df116e1de475c94e69b7b03046de8d291cfe34941ca8d0b0dd2478445f877d116e44dc638972b0fea49345e581770c1a398c6fc8cd69cc719146bb8e191cc657ac6114e7f81820e546de8d291a161ba48f088bf0efa5cacba18bca9b7b03041ca8e7f1b7a1f1c8fc88b7226e1de4b9988a1299e33c26dece7f1a120264637897913ce36f273fc0c1072a188c86788b70ef2539c2a391370c8a3d7ca90869f29e20d6a73cc4790cdd398e2e785d13059387e45b877913fe44dc6838c6b074a3716a6793bc9b7b308468e88b58dae1bd42f2876f0e3d13b66968cf51bf65dbc45585a68183030404c876f116a34346568d2d18e60e5c85e90ef21d20e3c1c684ef09da43842ff918f0d8a36f245ac76f2ae242f473190ef071e22d487e8661019a3ed49f148b59ebe387c3228623219e548445b869f0d8e44dc3bc8dc5114222d40bb915c9c3f4c947d94d6389da30f63648e1e98271cac363849727825cca4e0d7f917611a462f58f5b18be2f9463697db18a9199e62f97f9177117ae3638c3c818302642c586f50ede1a4473f865b13821b5c38f85cf0bd6179441e80c11826199c6958ca918de279c68e4c139a1634b46558c711a3e4a3c17b90bd0626491c6098cf28ccf199c6868cad18e634841cb86c521de43a427685fe8ccf188c7af86450cce1b14652839b1c6e3adc25e82d327c5270604c838d217a434c4e0958d2dd23d4408e84b71f7e308c5fb8c2531b22f924e0c6d50e3e52ec0b8855115351a463b786f501321c8c36b86d5071a42f434889c1251e34b2609c6cb3191270604c8cd51a0e304c6868cad19ea37ec6398d21092e1bc417b89c09a0f1b1c3628cec982719147af86230dea39fcc5f86672a42546c45685cf182621c49be94db2ed60ff61fe8d590a89199e3228f5f0c465484c5f951b182622b4438866708f2487260ec6c90d8a307266ac6f50da6540a669c73d2445332e36786a685030a044684c498caa0b94b754b658dd21b9c68349779cf22f2239ec8e10e86264a2d3c6230e7911be1c298e286bf0e6cac2875485770f8c6654295a4b2) (ReplayFast.packedGroup 6 0x2eba0cdc11d032e066c0bb809f0a8a1ac424a86b70d765d047218f51079e5e2c3b7478b9912636c5d245f38b864c940ca80990ab60d348a98ce9023a22042f945c3832a170c3b7878b032a02642e1876f069a22043a28861264a22d49e288a522464454c5e8c3323da30da45acc5b1a0e319a430c1950132170c3b787450a9a319c0ca80990a9a0d344408b8f18824a3cc638c4e8b8706541a6839321b10d362e18195013222d43b78861069a4362430d4d70c7e09940c283570abe156c0c38545129e1aec9d8915309fa311c364839527450d363a2834c903315342a58c5a869b535c1a697bb232e5d0cb8086411c12151c45b88bd0ef21dec4c38f7b0af1170e46e93252e7a065404c894b0a8e25e42e1811d1032157c8a98861191120661c688188b8732fc6498ce90abe193417a839b0d924f9c2e149798ab6341c3a2897923da22dc3bc93c518b525e664389791985252e46e8195071a02644a5894f1c9a5b5a4a7c54d0a9633a24a5c38d0ab6341c86a86330a9a276c4fe8f7091bb06541c6876f11ba3964a5948dd832a1dbc9928195071a026480595ab1ea2047486c855f0ab632fa0cac1950131219e0358da6903323748034195b11e0654376c18531bd06560ca863b0aaa5a0c1c493270dda306c68b8ca32966334423d881908ca33ac2a5811d1e523d7407794369033306c88b8177176631a2376c63b0aaa5a0c1c49327032a1bb44aa8c1717ea0e6c9928c090a9620642af89a1133e300a40cc645284e11eca598c028ddb18ec2aa9683071206543769325192620641cf8c368ddb1554993839b10321bb4673911702ee2ecc63248198aaa12ac2a5811d08ca3422376c6ed0abe4c94a598cbe8ddb191417a94f106bd065640c8cf9032a4c9cc31854b0dda52cc60346ed8a3615642bc8867109610dcba18c2a886f1bb46534195a64e18f40ca8437073644445fd826127622fcc66c8bf0886f15542ad86e90ea64ebc45b88bd117e1efc3bd877d0af615e41dd83b908f2037428e823f2022027c0cc819b02ee455488b894e832b152c0ca911117e506562a5855b0dd20e6c3a988b7226e0654607911717d605dc3fa41958dd2156c3a988bf0efa0eec1dc823f264e0b74a5986450dd2156c3a988b70f7e22ec2a58555033a26248a8851d0a3e06544a7894b18021ddcba18795086e30324c4c47b244a300240cc5551a1a20649128c9b08ca262240cccf91a1a1554993863d2222119440c89898a96146c08e8f2913123d825d9c39706924a0240cc2f51a0209849d891972e8633143208cfd0ab211ec1f496e918ba0d241dc8819102a20dc89b8bb308c134362ad87451a1a444461a8d078a96341a686c55b0dd215541cd8753116e44dca7893449a133ca4c5a8f529a0f130428d8dcc99f30e24b6a4cd988f638422a9c76d0c9e366a0cad11702ee154c31485191f2204448ce903d2022027c0ca4465ab4a04cc2548542886f20dc1f4846108ca10dc05a44f189e2358a66bc6eb186d332e13583ab116a0dea440c6310912412499292b911025bcc06485890da63bd4afe85ef142a583c8734cb38ede0e4c83f4bbf977e31922f9c76f07265f9c7a88177213e5634b44854487c31b4c2f983e0994b13bc27b8f8e993b4de42254c239f5e3fbc0c88ea68fe31fc41c98c22991750446424c6da82231a262fc63108a1308e0c290bb1a8d307e1cf8c3288071ba41cd97b5080622da60ec39b1b8d3056336809f3095304e947929493f31b5c4fc4c059d8643b40c98f568bdb590423842278dea17b41139606942b35640ef4229845217b4b8949f9907a1c8a4dac16729710d1617b93bd24fa0d121c8c2a3072126be3268d7e90c3218465f4995a19243142798f8c91bb56ac7a648618d8e3d6c623480f84225b12365d32517e504e61d898ea81831d9c9904099b10203044308139101e02644da8a648133203c09c886101822ac456280990e5a265454c91ed11721b2c55386d10eda125c3678a7711ba0bcc7fd8abe901f04e4407886107060be406088e71a8d203e0608861158a04e44078f33149d203e0c288e713f104e64d78861142a03045448ac5013204e452786d70eda237453b880f157d285643089af142a0e241864a1590c226bc99396d6935f03044d78a8901822b145588a1510c1196632c9712942b1ba4560839b23c222fc3be96c72e56293a4d7c0c1151229945628ac10c8a2ac4374839b1b7247840bb88b70806445c5534861935e181c43049af942a030456189af149e18ac5448ac5073638dc326973d153128560608e35135f0304544886115862ac44738ac5135e28541cd8c051e9625248fe82671f75301691588b70ef227fc7494a15935e03045448ac3158a2ac43748ac10c8a45746bf49af818205dc5448ac315622b144d790e5158126be0608ac3158a2ac437486450c4643ec6b098aa90c303045618a65142a26bc43083932ebd2d9635c872290c303044308a7701821b24562936715820d243f88f4b1b6128560c289ae93fb33e4b6b49af818226bc56149f9870a356a4e0cf19256e0f74019449d893a4e0a4dac383061926560c2862f0ca6151427e86bb0c3a0d941864977830a5d7a333c66723bd22d61a696d68fe30614aae91a48f170d3464b478981ae5aa4a2346e587061b5ca8c40c18f86030236dd6db18a91b2e0c298168ccf))) (q (ReplayFast.packedGroup 6 0x14444bc809917e6590420592ff08aa175482795f317ea1dbcaf682c105ae252a5fac6170c2660ba5f9c127004a0f3cad84bf18972048a4e4cdf11c29228e2c7858d03123502053c6b50d5e1c7c3918257114620f405389c89147228c1c94bed863e0a8a4a5cbed00ba00941e795bb00765c3c73e943f12952fb602480471b3d2e6e11c82331bcd27f635a86af1f965c8439149af820a360a4a7c02100da04ba494d365322a12f2476cdcf02b23672461c655269522d6a0b91628d1b3e0419d868c9103186430a8dba89c71454271486d84d61a0c30e4861887e5e42412ce991dcd1fde7ff88c31ee5171683a8f851f3911962aa84648853002c04e434d81da0b3a175ce2d23b6086a074c2eb1a6203a2138cdd511e224a42148590832b09c40c0803281d30654074803d0b8903a60ca86f705d603a41a686d10e3e095c436943c869b1fdc0c280e906991e2e7c48e8085d70bac074931c8e535694894468d867e41a2175c19505d644ac1c642eb8d1a0654175814723721712175c68d05d603a40ca953f25e10bae074819505d61712386d0b11e86064c75f470b8e16435a132c26527391c2e76081931ea11bf67e38f51031e435a346c0e9032a1bdc37e868d007a0e3417587230376070c385468d8dfa03a43fb90990d1a41fa37ec19501d2171437e91288e171acc927468d837e1a3237ec60f21d51a361da90bc8b8b03a4805450d87c61b7c27240f381e64232281c5c5135d12460c78ed488d73e6477d909d20e23fb484142eb807a4bc2079d08b1de642246bd8fc481d3065407980e904a621b438d976c85371bdc29d85108507090c7b440e981d21fdc45a80f30d061a243468679032a0a0c0278149028e00240e386f70942061425892b90c3a0aac95f878b089e46ec28691350e1a11ac14d428381d21fdc45a80f30d061a243468679032a1bdc6ea84a106fa144428b844f0c3a14c43868beb078e07acb5f40e98fee22d407986890cf2065407496ab05060bacb49923f11da1e7212cc25910c103ce0798880891f1ab49c241458dee00246ea8144888719dc221425989320512079c19501e622d43fb8259038e4c4c37b85e70e2e12840c2870b234d096607981950dee1c5ca1e40f3916a18c40ca825901e646543fb81bf037a06ec248848f0cee5a749a586fd1aa9123e0dd848e892301444fe967681e71fdc12c88b5032a2e6c2488147038e0724079894f0eda06141c68ff08923065412c87f700a212840c2817f09621242247cbe3091e48e2248c6f70a2e1444412870d0a05123e4548631087259c48dd425984b21fdc0e381c9058d096645a86310caa1a4c24784390922065495f88a91cda1ca491f84b12d265b5c38d88ed1e360962423d003108e401a5f5c053078e35625f1c631089d22d60ca88b52fd21dba512d0170ae6404a3c3c5730f0d1ab635686b10a21276e22e9446935f09844aa82a290db051c1aa45038a0621b24c4cee71fbe3df47fc8fed1fdd25e673990a102b63c3a4bbc41d082e40824aad3e3237e0b1a4a8c63f11923f04737844e929f1674510494bacae5dd420c90f291db14cc298808691bb0e7c37592932a2117ce99385f2916b5dfc0ca4881a2360652430c0091e1214423c3c41d0f0d0516987813328420512385c70b08522892423c57320011fde89481948fe306ec894478babbe46ec49445f384ca18f479d861c8bd3126c27145dfa1a213d47c945a981d2177ca5144f180fa37720cad88103290da60b294b8869b0e34805419b82ea14e20cac1950132066c1a68c1b18620da46038559274a618a1b4c34d03361f0c0ca838d00d25cf43b78c2f201652cc5be82d92f0a32ca1a6c1950132066c1a68d190a9a4f1445587f3264a31b4675434d833602642f9854d278a22ac45888450efa13041a6818509fa0e548b6911718b90d360ca8099069a15642f9854d278a22ac42284c1115e1dec0cd838d06d201a49928c9b29664874b9e8bb708f21dbc315857f1cae13c21b4d3c511621df46488c51072e45b21a6c195013217cc2a693c51156211426088af0ef6066c2bd84790b5206141a6911706d213f43f8839518ba17a4680434d8a9a4f14457877b0af622ac42284c129ae331423d834d1a0116a60ca80990be615349e288af0ef615ec23c819b00d20e342d4836921b2401c3b7878b257116a604c85f30a9a4f14457877b0af622ac42284c1115a1f9c0cd847900d24c94662847b1a025b5c878865511da2edc12d85ef256e16bc2d4862b22bd17ce2f9819b032a445c0bb849b2a2632f45d98c848be7066c0ca80991a06130442387f719150d360c28cca8337066c0ca8099069a157c2ad9325180630644aa8c09129e513c45291230be62fd427e87f1072a061ca9e8be28be737245f1434d8336065404c834d29ae17cc60c8c09289e229489198a117c517cea6b85f30a9a535c0c293a51b22617c60745f39822152c9d7839f17d90d360cd8195264a0d3460c8bf518125ccc2e1c8a522464454c5e434d832a02640cd838d069a4c942f985c31ca2401c86c93a50ede2544989878b910203240de8fba8be71ba41a693250b864e945f989af1801170e5fe8e1b18210d362a3854d0a964894608419b832a0d341c98977032a02642e1855b264a253c2af834d072617cc9e288ab114a22bc42291150f821e2c0cd8c9331b6) (q (ReplayFast.packedGroup 6 0xea4a9e45e19b9262320cad55b0329175631686928b9b18cc13082e51ec65b220b6c00502da4dbc38345c1800a57a2099c1332b4a12a42a245a79dca40fa258c4b1200d168e1cd8a708b1f4784c688fe88b1b001417c954d13b1162eb778b0883433dac0d04589800a0a4c15644c7849607c2147d497225258e414744b183623b721c8c54508ea5bfc25386190721128e890847d873628ba23bd1df23f21bac53d440b800a14ec9ed43c18d662d921c8d1a30bd909c613892de8717158c251437db00e26ea198c3470f150bb62a785a6843f0bb410f406982b201a202ec53100b90b5e2aa901085231ac426342298cb608a20bac2f91ad1049e35f8e8481bf1ac449340a781b620e2052c0d70149028e3158e3680d308d474b405d8d5a2f52012c0f1086234fa00bc1c127950016053801700d64b6c0024017814600166e993c9000a1d2c6f28743000a017401e84790a8e037c0128017013a1dac4798ac1156e15744a48a3c804b151c23c803d0e86037c22080690ede4c9401283cf1b5a2524bc58bc481bf146400b858901be01a404e876b15822b2456a8577114e27fa06fc58901be162c9228ac7157e2ad456885770dd21b149c540df916e22f43bc877b0aee5eba02ec05d0d7a049c19883330d6a1abc06f87210e8600941e7861307260a4422741278c26185c06f86930b16163400286b50d5e0174390803d31321d0c00b86bb02ea5574093809d159e40bc258820d2b362f720bac6130c2e037c3498005007a005c01283cf0b12049c04e95a31591049e35a86af00ba037c39087430c26185c349876e81bf0e2c002405d800a005c35a858b0b1a1abc38d81750e3a037c856803d313201742e68bdd11dd0176220871d00ba1c6c30d8613054600941e785891251037eaae80050e3a017438d8017004a0f3c30b85890c261a3c06f8ac91b5261d422740df804a4b1c6ff405d804a0f3c35a86bb0b121abc127831f0781005e05380172d3a0df400b8fdd014d005e6e98025014e00f400b816f01be10c429c84d100ba0f3c309845280bb029c00b816f01be10c401e85390956162c2c69899004a03ac16b94891336580cc3a931100a2017447681271352376216bc017014e05bc06f8431007a14e42689240802f374c06f80171b0a1aec16b93272e0e150a16bc0a701be10c401e80171432066c35e8d851b5a25cc8514017814e00f406f84310c2e0b5c9778de1002e1d0c98683910c2647146d68948872301a499386170d7a1624309858b0b1e16345e291c50c0236b45bb819b1a82085423e4017814e00f400b89490aa236b200bc0a7002e1c5c38d82d71bc24bbc2c5858d007a626406f86b50d761af435795f508ee0ccc1c8840b205d0e460538717007a0e4223bc58b0b1a029c01e98990c2e12c40348bc508ee0134451838c89631ad47cf401785ae378497780df0c2e4c3403480a7007a005c04c89490ab6157c02690c71365005e30b930d00d2162c2c680a7007a626421886b50d7a1abc5e28477009a0394451838d107a1c8419985e1002d0b5e22080de829b3f2cb0d922481bf037c05386bb0a8a00941e7961b2011037e05382d7004a0f3c309844f029a03a405386bd0b12163caae8093096255740a6858b0b1a029cc4c80e901be1ad430b86bd0c26163c357868f0e424c341a895691a661f1c350887d131a4622258c71b235242fc199414d814e0b5c06f80a70d6a185c35e858b0b1a6264750814d1ba636149778de12bea2f14034930d0eca1c6c3a1860f1b960ccc205c20d18c505360538ea10b161634c4c80df004a1ad430b861b0d7a184c0a6871b2aba266c02e88ed081601a43b3876b013a1d947488c6300fa08bc5bb8dcf2cea12ac81389a9022a382c19e8daa88172f146f0414d814e185c986814d00d1037e053871d086a1c5c06f816f0816168c29c440b8d764b7c4fe854481bf029c38b871d0c2e1af42c486130b16037c05387170c2e4c34034814d05af00f46e9414d9d422f1474a40df81d2370c19998f306621a52053c0a7000b001401283cf0d6a185c30d86bd0c26162c2c7858d0d5e0534aae80ff05ae1c8c3ce837d01be64cc21985e100de020481c825108a60a8c019919d0c020cbcace93cb1ade248a16bc0052aba580c6e9414d800a1ad435d955d2912266c02989a7129e363c0a689e3088256d2093cb9b1391001600280a783ba219c4a440a392920772002c6bb0a7a557435a86af05ae374c20580a70e86049c392800518fe5674258935a800b0b5c6e980a70d6a1abcaae840b0e86049c39283471bc2009401d86170d76186c2c486130b16163c43980a30b820e443b2902f072a1f84307805d12f2363c18f956905464b1416982b70f0a3a1c3cc85d50f2615840028d6a8f272d349708b508bab341448d8d0a872301a43b78daf11522f1404c894903cf156c2af89b2824f186c35e86130bc21c6434380df2b06370c12888a30721029e2058de11ba6557435a86170d5e4c3438f87232512095c05381272b3a5a1c4f08590824f4c9c2c4858b26ae01a409380990abe25242ad90491365049e2c4858b26ae01a430b858f0b1a2f1430089e12092350441e8388814f162435a86af0e3e162c391840b25124d5c12b85e105ae374c09391c303ce5a1c3c985911b1e029a205c37d05af557435a86bb0b161634220899b2b6a) (ReplayFast.packedGroup 6 0x424c20c8ef31422423422e85730f112ec64c78fc501fa2ec436b89812ace28440ce81c10fc2424c8468ef3211616dc2b884110f112ec607e816502592cfe0ce81c11de641ec047845d02f705ec05b4aa7886637ca4edc43d2111273622e878892c304140dd898092bb064ca039666891f110484887bb02ca04442a38f870a32424c2b784f30686123c04c8b4a91ef41ec4ed48b592ba3b42317c62f13a91fe62a58e1a8fd35d948e4477f807a53123b4c4b70a4907a68bd81e92382171a2cfc59f12c11d7e21a808704ae613239acfa321560cf483c46db8f264a6234cd2d117f9190e45a88988bdb18ac9c787e904f114fe35c87670eb90e9e37987670ebe28da1a1c53f19e60d0c55380e9167e0e9c67a8c0b041632541358c1919e2178c45291230bda315229fc53f19e218bc10589d5192914fe1058c950a7e0e145d88343074e33d436d8c0a8a7f0d0c55380e9167e0e9c67a8c0b18aa0d241868cf12dde62bc45f4343874e33d41058c9506862ec417c86d704d62944bdd8ce5167e1ba4a768c1919e10e9e1058c95068b0eb465743438416325462a82f907025e0467a91b5167e5c7c0bb86d7139a53cc67286f711ed082e62a834319ea0e9c67896ef116e44dc9678bb10a7e302c36b820b1a0e33ca105cc550686082c67a434398aa620459f83a305ee0e9c678853f18161b5c34c8ce5013a1bc409d83451b160d1c1a187f9226e5dc45534345b1022cfcba7876719e6620459f8c550d32339409d86f1074e33c404e86f307460bdc29f8c0b0dae1da41ad834526ee202c404821d0d8a21c43fd8ced0686384c1a3865f19de1c9439a86430b9e33048f98fb917611a6662a9881167e0e8c17b83a719e25f041ad925911621a643b394cb19e51cd61d38cf124b222c469b8ced101621c432387350b9e47ccb618bb08e6b31541d38cf10a7e302c92c88b113fe33b44608bb10efe07dca4246998de662041ab875c874f1cd434c8c550417279c67683a704162cfa34cc53f181633cc317876d0aa61a649f48cef17621cd43248c2918b700f462d4c29954e339404c8c29167d1cd69188cf48a7f0c1429f8cf507362a9c0748b3f3182496445f87348a7f14fc6a645d386924b8cc61453f860a14fc6998b3e8a7f1da46a78cf30ba6229429f8cf505ea445447289a91761353e3b3839919ea1cd46b088b69a9b353c59f83571a9a20243fd8c5528025f2c6724d61a26e35326a7c3051a653536c608aa694a31bdc5634735a3f2622c6778cc1141e294467243a7874e1da429f88a50e72151c39a9259117e5bd4b654735ae9e2282105c20b114a34fc67a853f93563152105c20b0736620467a420bb1021da439889cd19ea1cd439c869b0d3e17ac2a3860b0ff621d44d0820b05f609a462a970d0b5e07d46778cf10ede08746f585b917a605dc2e78347205214fa6a3d1b701313506379876b230d34febbf80989a6f1b14c5f4d3381d22a9a693c39b1f35349637b82f9158d17f61d486eb0d92349439a85fd23be348669088be9a4b0ea4a054d218efa45b268fc56124c9346e322839b04be5174b954d1193d23436892972a9a1749143e34d098dee1b5424c86b49a0f0e1ca8c4d0586360022681c3bb102a204c89b9123289133f62a6888699ef0e7c56e4ce9a71e0b649054ccb84ce38920d3cf2b1d96069c789400f81ae116c0074cc38a8e150a65fc39720b932ce54983971501329e36386c519ed329637b8cc91251325e1d9901a99170bd408e95a8932b05dca1245df932a32942ef4c878de61d7263fd729005531b61628bdc98c7041494b93592479316e37b86d70e460c4c56345ff8bfe2a02300cfff0c02401a430c0e5265909c647892df04ae09c2002c00510c10bae00282ea91030014440486d800a21b261bc0052f2116a600285a8853b001414e4443800a110a1b4c00506d126d600289b49863001499f4449800a1122370c0050dc11c1e0028706985f001480e431d800a0c72615c00520bd267e002899e983700147864c19800a43c260bc0051eed30460028fa4866b001419a4675800a19d2606c00523f93026002954c98070014bf142ad800a0ab2600c00527b52ff6002962897f700147da4287800a0a1a14cc00505312fd60028e3297e7001474f4bdd800a5a8a5eac0051bed0ad600282b4839b00140e64b9b800a364a441c00511052d960029646969b0014c2e4acf800a325a13fc00504fd033e00280ce95930014be644c9800a1322239c00508e525d60028974958f0014a664a19800a61c24fec00530e52786002929c93ab001491049c9800a5a6a4ddc0052f4126a60029796934f00146a6499b800a4ec24c6c0052d2525e600296d692e700148d24325800a0c924a5c0052d292526002968e925300144ea4927800a584248dc0052bf123b6002948e914f0014b284315800a0c52451c0052c1121ce002965a907300148d9467b800a19ea3f0c0052ad91e7600293f28f270014a5b478b800a52d23b2c00529791d2e00291968213001408446c1800a51ca195c0050655132e00284ca8d7b00149234103800a040a35dc00523c91876002861c8d6b001436046af8dee27e21dec34707791ab600294b28d4319143248d368d1f3fac3a7461b8e9e49143748ab48c2f1954c19461390d65952015c02b0062077a300c1af1ee512c62588ffe8bdb)))) (q (q (ReplayFast.packedGroup 6 0x3b64010801f009a013c448818b1282231244ac64d1dc12246026804f1d0d21ce323982890df18b45a642ff82160bfc0c5485b8c6e39b2412c94911a11ef633194ff0f373ab43b147939c1a49341a747898dae350c35a47878c7e098c30e476d8c7e187214ac25f052a0d6239fc54d2416539a36dc6f327e2027439246a59b2e1af2336c8b10a8e221a335c651131916ce2b19426844f158c922421b9e6e51dc38f4219901622eca2441ed8c8a189416c87511b32222460a411395e22c14520866305b21b442d98b6303f607744378b690dea19ac0898fe51fa20cdca9d81ed0432541410d85cb0796089c3bf962729b5044e37a86d1221e4b041148c311fa63c5cb7c98650e8604740898117104a3a944ae8fd68cd7029c9608fd88b672db42d9864117a20f222d9cb0516da2bc416c81dd02ea19ac31285b3167611ec33688910efa0efc1a48b188cd72c1452096cd1fca2d24887811d261e3c722d9c635169a0e222cbd13711c9154e1d08c428a7f0ecc7ff452d873a0e5c5934403812e5c9a00dc01b26390dc6368979917aa44a41b8853e832b03341d5866b30fa0652184d7e90131006eb6a876700362a241848177158a1db456083a7873637ac53b401b803606741c1838514ee299452783a7158a5b6c3b68ac08613006c3a18d4680371d0c3b3876d15821cfc5628175080614b45628ab10dd205d41d084032e8a22dc89b872d0c8a150429e911102ee12541a1855315120e0c1c2836714ca56945278e5f1eaa1b3c16c88950612006a2a9d345111a29941c38a4e8a5b19142508a5105e2150cb80817706be2a22277cf011cb9100e2b4911b1561069e4a093cb034d0fae37d879285db1b6c28393ba82eb14b45ad8b0f05da13bc57383eb080628dc4889733115622943f9912328225bbc57d8b5d0dae0be41c0971f0de623b490a81748a5b13bc57382ed06b70e14b6a42ed85da100c2968b5d112e2c84c6f81770aa50bb69928343080614b45ae8645112e28dc5908b5b05da37a445286a50dd244541ad97c11695154e6f58b0e8a5b13bc4d48ae685db2d6c2018a3705da0faa277c40305b213bc59089f5161d13be201834516ba189416c84ef16ae2c3c37580772db60e7c296834715f63adc37a83831252173c4ec84c929b513be1a284ee8a5b2d6c2018645146e0e7c6f483ea89df2d7420182d9161e08161cf8204891f0eb4c3d440396b2100c9188b5c88072d6424784030a5a2d2c277897316622d6c51b91ed116e1de4b9983ea89df100c5ad8b2109de2bec6c38b5513ce2c3a296c40316b61bdc250852d1b0e24a45aa8b0f13ce2c82296c40316b628dc57d852d0aa60d0cb9988ab0fe650445874553922214bc6638d088a5b100c277cb2116b61b247ad8b0e88070c342a993fd070e2d5c5908afb0dce1924b1583431b7205dc20191291695100e201980d1661123e5ac848f159e2c82247cae7311e2d6c51b8b0f2d2e496445896d107d74c941a143d187365caa1e1c099146d08f601e8bd684630c8cab140a79fe6029c0ee4225807a16ca0a1c08d044903cea589446814f029c7f940a986361ad2053d0930f123e1c4ed819d0286423c0b980a71f8a03ec0548ef3009a03846b981c51ace021c8469087211610b427b90892c46207441a885b0f6e2ec426b8899047a4242054c0a71f8a050c84781730f123e1c4ed80f309d613dc8458053084e359cb248e2101a203bc04c908d0ae2156484887bd09a202a2079c0b3014e050c847819d046210c4216842701e508c63c48f87014e3f1407d8143211e05cc4ed819d0462021cb24969d01a23aec846845d288e50e43cc90910f6204fc44c8159047b3ce483e8873295508c605387891f0e3f1407d819d00a601ac845845f04621ecc5f8947920f908c63cd88312c5a57fc2c984ef1d75029e0a1908f02e61e247c389db037a3bcc118908d08ba08f479c961b2d9e4244a4584ab0ae2422404c841709d614b405383d11d76422c02995f0847b06f47798231211a117483d81bf210e050c84781730f123e1c4ed819d02ae03dc463908b00a6109c6b396491d7658b43cc87a50f6204fc26b84eb20fa2f5c27884ab2c9508c60df81bd0286423c0b989db01de10c461441438f123e1c0ce84f304623f140de8ef3028605ac79c88990b2e1ecc846879b047a3aec2478441087a3c9211ec19d13b9050ea35886704623f143c48f8709e6056c02389db0786050c0f195f12d9e28440688ebb0956423401a878684631e247c384f3033a08c484687891f0e03ec3a487af0f4605dc28c8a1107d63ce4a21947f212210e4c36423189e615cc715414380ca06fc3c48f8709e6056c0ce83c30462441c0a187b710b22844a31852884630f0cb67878910fe415411e8231212a4194028893f211a15cc6ea8098878706fc0de8ef30f123e1c4ed8f3901ee165c84680ef078630a675982c6981700f45bb4bfd811a06446fa4bf18f123e1c0ac819d027e13dc8494bb1833a15b484584592125276e8ca8ff289df276c84643eb9f8a3ce40c780a9088242421e1cf39081a10c42158425211e4224c36908b02be0f0c22f84ef07d620b43d1812117e22cfe18280e88f1305940ee81e30f123ce40dd8fc501f2424c07380ef01522cfc84647898f12341483f4789931e3f1407e8bb1212252aca4f84d9211e4f2c844819d0382) (q (ReplayFast.packedGroup 6 0x1b403581a480df02fc0358071092601bc2b380bf0bf62462037c06b00de0a2403681a583c65c12037c0bf00d601c4249856925960a2423c856700da0144010801f009a01bc0c5891d2c3a069432298cf0be915a605f806b00e2124c029804d31ae01ac05f828900a201340378569273e0bbc1634569817e01ac03884930ad21ab41c94569817e219c6c04289817e01ac03884930bf60a221bbc54d1b210a2605f806b00e2124c14484790ace01b40298021003e0134027806f1232062c0ba836731ae587499287dd2daa232c484850f1c222432144c86705120ddc05f806b00e2124c2b4900b0d5a0e3a2b4c0bf00a60134c6b876e85130134027828903a215a22abc0230882155c46a456980da00842b495b90be515a62b380bf1232008c035801f00de134c8bf82ef11fa0b64611428986ee008c0368021025a03a42b483890be62384144919b099517ce2b4802308821d0c9114377872a0dda2b4c0231326110474d4377809a013c0e88567017e008c036806b004201bc2b4812d11fe0ddc2f982ef2846507c220873c8be718d41c2941f088217ca1bbc567017e2464036806b00de01c448e86c906ee58749b389028c6b159c05f8919004601ac00f917f11fa0b649724569809a013c0e88567017e2464011806b00a6008400f806f2e3e45fc47e82ef05b23f949728c230706490c48e850f0e7e237a1dec0bf13d60ef44df45678ace0674036806b009a013c0ed88911281159e2b38053009e46c428792cb0c6a15a42ae8a048c6b278c2b189f08acf014c02791b10a1e067405f806d00d601c40ed849311b218d42b389e311b63aba2b3c5670aba26da46cc06b00e202fc249806d033a076c029804f2362143c1c547dd80da01c491f85388c6b06743ee89c50ace27c205fc867017d11ce23991a8817f412446c9325017d0e2e029804f205a3dfc81f8959254502fe31a80bf02ee0e2c029804f247e36b40f3903f226640b47bf84f51322061448641e783ce237a46cc635017e412446c889091c7154409748d98ac615ac4db48918042007c0ce818b009a013c80383670d0918d69189049138a008c1c58a050a9a18d488d89f10ab2410a31aca050aa2277c91f89f11b5a156428d903e817f02fc471804d009e25040ba41a58046153c88b8908817f2394011838b0a9a238c918806d00d60134027806f00e20694b0e898b017e22442da86350caa3b244a185ef14261b149e189ad04d6236497e41a5834a0e54472802307161534471804d009e1b9c324942b23be22dc3bc8987110e239c05f88910b6a18d476485ef0979239e48988ff1b0e23f20d2c8e500460e2c2a688e3246201b4035804d009e01bc03881a52c3a48fc486855b248a22dc3bc8987274223fc4898d87110e23f2472c8e324620e2c01180530366287448a856312e222dc3bc863519fa24e2471c04d009e074246fc09902e9236e0ce8053009a635c02781e112d654a44d9438ba462236c0278867009a623c48e89410042007c0c58a01144e0e2c2b18367200d236ec479231144e0134433804f03a25c1402986351b96401c91f984322a523663448e8891230144026804f112123564a78cd291a3191485748cf8ab61d34c498d0a919b18849d648cb923a152448448c580a6013c44bd10b1f524402448cf6d1dae067c7d6463584c20b9432a92fc86ef0eb41bb89ba82831eb43eb9481028116a63a8888911d1078637c805303c2245488c890d0ab20fa487c847b0ed624621dec3e9142d07862b081e085d3257c87c408593d6146c4eb402390ce225c47a88c500463bac462889711ea0c3447988d5118a225c47a806d00d601bc03888d10ece23e43228085119a271c473889711ea008c31e88c500a201349f29813088219847a79000854f098415082a7057216a2042c8c505d2008c44b88f500da0084042985b025d0ba601188d5118a225c47a806d00a6014403783551cd24fa4186870311f21c6447988e71182172cb7788eb11de22ec31085d110e260fc35688da8047231444b88f5061a235444888f90dd6232c46282e9072a23ccb7782d90c4a5b6c45f8eb7119e1df42e783d11b2e0ef436b889711ea01b4010802300de0214197812f042a3b3431a84d922c9234644b914d11e9231646288d111b20ba41ca889711ea01b4035804d009e01bc03888e311960e1c46688e511be22dc89b934502ee0742472c3b105d1238e46a88c511a2236417492cf24b222fc1d888df91aa0ba41ca805311f25bbc47981b323f223ba468c3ab05d123161748021003e460c02788c5009a2502174c06d00d6078c4688021003e0134027970505d22312468c8d109fa2312468c19d00da01ac026804f00de01c40ec88d1119a23541aa83491db5234644b86e511e9225e468889711be2314035806d03b21cc4026804f0ede419a46fc8e311ca237c46a48e391aa225c47c88d111e65bbc45b87790bc6233c46f975d11b1237e46888f3112e23e4b7788b70ef2178c46786451dc2279c01f88cb11d6450c46f48d1912e23e4473805300a20134027886711a223142b190671efe3f8481681b3247e23bc47189fb09ea1c5c2d348d190ce225c47c804d009e23440e8970511de05dc1ca86e70c92477c45b91370ef22284472c18511b1234602981b2817f014c026804f017d225e036806b03c62246028804d0cbe) (ReplayFast.packedGroup 6 0x2eca232c64506b611942cb85a9222230d41a18be105ea05e42b1835e8b530d6c232859707425bbc45b88bf226e1df41ad977107720d24365459786b611940748f110b2e16a42dad325163916a67888f9b264a2c2a2cbcaf515f22bcca678dea88cb03a41d981dd08ca05d4788854b0231119625580e903ba0e8408c854b0b2e04742328f1e8b2f2fdc5f281791bd5069e1718e550222069a256c8ed1b050d760bc835d07322742186c399061a33a440a869f0b2d11f632285a8861b0e64b95429582d2219210cc30d147a086451f88f1114a448c14a88f514810c361868a29043228fc47888a5222a0a545208a2d2d2e2b3c517430d843228fc47888a522460a545208a2d2dde25e451e421982ea0a5452082190ab65fa451a4219843228a43668a2f11e628ac14a8a410736636c1c49259117e0c34ba28a3c843318f413084ad043228f423e894b146111f631e8261095a086451e82e50b6a11f4c0d8bdd059511f63668295148218f413084ad11e628ac23e921111721fec10e826f145912b60ba82951482157c47e4219852a290432285b504c21b344798a2b043211f43aa88b90ff628b41d984ad04dd08660ba8295148219143668a2f11e628ac169847d04321d5443888b7226e3834356860510e628c22dac6cd0c82196c51d86611462195451e8295148205d4373855f0e9e22dc89b88b90ff622ec438883708f623cc5158a2f05ea28b41d28e0d04de516c306983f0b6a1182366c175052a29044818a290c7a0e140ee98a50d9a25fc3178a3d11fe1984518855f08f61b649f289058882400236cc6d90c7a0ab46ca90e291ff240c51491d30d9b28e447f88f314561b344818a29070a28b41a4829514826294179863d0c425bbc45d88b925621fecb418bd3043a241415381f70b32173c2e88a3b1213196cb894905920628a451688f314560bcc1a4829514826294b7788b90ff62f4c10e88bb10e218840ba864504d64ea435686b9146253dc23d93ad1475240e14a8a4111e628ac51696db11ff18bc51e48fd933628c2479c8f32d8e28a247ad6ef145923ce31d855511e618a451e48f3852a290470e81ed145d23c60ba88f1110e4e845148a3911e6450ca278a3291e74f1451548f18a9223ca0b6c6f702da23c200ed1170312007400f4295a6520a5447a435985ee0d6214ad52b03ba23f43799207072a05d44d48a29147e0d14517838f145a0bdcbf582951466151c2978e2e91fb4ca43799207072a05d44d48a292a5628fc47e869f0ed628f40ee809d068a28bc1c78bbb052923f69188a3d135228a4a958a3f0de6481c1ca8ce891f31b5c8948ac702ee397247ac76b147905b624c86d525be05b44b648f3a64a28ca1b8c63b1806637a17fc76706e104c60818130803f007c17f4789803e1e223afc01f0ebd065600f819491df007c66548eb803e3292473c01f18fd00ae00f802a804b007c01246af803e1aba472c01f13f1238600f893e89c7007c27148db803e254246cc01f1429235600f89c08577007c15d48cb803e5ffa462c01f1ced22d600f90188e23007c388483d803e20f2448c01f15350b9e00f82e685c3007c170488f803e3f3a093c01f024d219e00f8e5a824b007c09240df803e037a432c01f13ed1f7600f96488e7b007c4cb4735803e249237cc01f1af917c600f85f08dc7007c6b64635803e35922fdc01f13410dce00f83728be7007c6af45cb803e21922b4c01f0dc50ffe00f83fe8acf007c6ad4557803e356228ac01f1aad0ef600f8d2e8717007c4d34377803e352a174c01f1a850aa600f95f08513007c15441e7803e34ea0f0c01f19b5077e00f8d0e834b007c66440bf803e327a043c01f18f9021600f8c2680e3007c5bd406f803e223a036c01f0a2901ae00f81de8067007c0194053803e021a028c6d717a9013e02694ff162d01363988a2d162e19740ba987b072a1cfc16c874b15b9008e2a694e6803f008c0278767009e0134029801f08e2159c02887631209014691f856711be013c91f80510ab201c404e806c80a3013c91f85670ec62432027c567247e013c0268053003e11c44f881e7247e0134029801f08e226cc4338958809f0134029801f08e2013c4e28567009a014c00f847100d648fc0f38051247e01ba028c04d00a6007c23880510e2e1c042e588672c3e26f2035c023009a014c00f8471247e159c0f388c5262a36b2027c01f00a601342db80bf00d6288c91f856711be0694027406b804648fc00f856700a601342b2806b11be021478391111b59021691f80bf264a0212035c565009f48fc00f856700a6014402788df08f601b487c871b0e2e1c041f487350b9625ea011d23f0ace237c011988100d501be0268053003e11c4433838a80db007c029804d009e11ec17488b480d701bc91f8023013a0134029801f08e2159c036806b03b624140f08eae834b0134029801f08e248fc2b381e713e215644e2402380de0134029801f08e248fc01181a5136627141bb89c2834b02fc00f8053009a1dbc2db406f809a014c00f8471247e02fc4f589bf0b6e01bc2ac876f00e30134029801f08e202fc4df804f116a159c48c923f00a21be41de898320ee0cfc1d890de80df02fc2b38919247e0262010c54d208d007e05f806b00e2124c037863b169a0694036806b00de076c010801f0316155c2a041a58512))) (q (ReplayFast.packedGroup 6 0x495c53b43a38746151c88d809888c73d6c53b43a384ba2a2412f8a650ba61b241b08ac10c46601499d88a507462b144d58a76874729dc12e8a89074605d4bbf83c284bb09741a28ac484bb0974527836100e62b0212ec3611582174c1a28ac508c64e7c12e4463868a2b141b08ac10ba609741a28ac506c22b043228a770dd60e548ef88bb10e24ac42e98623267a2af436284632afe19a4337859888c7196c35d436186c2174c5678a89073248c45628463149e22547708a990c922afc5078ab11da65bd2231c36124622b145678a890732174c1308c0d1532622c45b8779130a27fc75a4361a4622b149928175078612842a28185151255040ba83c3094215140c28a89030605fc0bb83430ba6446c2a39409149e2354b718abc85c30e6ca13427b8c9a157c231427785c2098431f8fab054202bc106805284bb030c532420982064d220f3c073149506560c290ba8187178c452912301635bbc0618645032a02c41cd87552dde29cc2af8a76832b079cb77819483cf5bbc322874d04f21ba48ef839507361a3c25141958b46283c3228476818719140618219074225f4c688a7514e6191410c83a1141e11da061c645030a199c8948fea80e701cc45b825c80e7030c0ca80730dd2079c3228ee104320824257425d8c8a0654770807301861ba40f384af043108260ca8779271e1a743f28d7913fe178c23e80c300e61ba40f382190c4a0b6432288bb117222fc438884b0efa477423c83bb072a234c10483bf09d2159427e852a8413082412183be8413107c1df834f0ffe200440187cd246a24ec13d827704ba08020f3c2d903cd01ce0ca807305b229d40f3c39f06c1065603980c304320264039819504122ae20cac07301860f0c31282d90dd2156c468847b08f2065410c852b075648740c281e72fca2a82295c0c3043248741e88a82832b030c10c86451026448c3a896ef032a1ba4257d1df072a1a3a0cac81322465bbc0398a74818701cc32283a10186204c891858e81870e84b954073818608641d080731a1a47e2039c0c304320e84039847d0b9e0b640ca84af06c30eec322881510261de489198d5271d065606182190742344400d40c3818622fc3be88bb10e20f4432291dd08f201cc90e912b1505030e039847d04e6198cb778361073629cc066890714e229ec48b91d5032a1bdc2e882471eb20bbcc489703141229e4295850901850d868fc86450eaa5bbc03984eb06c229da257caa127e22b42039c4af043225f445d887105b21894439856b08fa173c322866314ee1bacb6d801b00e61d3431e86c30dae546c536463d8dee6402257c645225612bc5388ee12fd229fa257c62505b21914a8888bb116e21c489b8873259e2a2223ec62505b212bc23e888922465bbc31e897d04321a4c8958a708d2747b453a463d8c4a0b64257888922465bbc23e863d072a0e8410c868f89fa29c231ec62505b212bc44491232dde222c3bc8eb72e8a47e434d86e9271e174c1b0c56306c20864539890714f5174e00d8ac28b3712dc0c9947e89df249c7c842ab833a15748a742798ba6166c1558a87157209e42778a748b370aac55d8a870de61d9c36885d3013a1c8c1a3865f0b36086453a92bb0c79174e1558abb24622ada28ac4a900650aae28a8ab7311e145455b89790a2a2adc3188ab9150e293432a8ee1112a192454b8ab50912179c45986930556263228ac645150e14543018a4d2ff229d228aca8714c60e6c2e98a748413082428a464183ba381a302c65d0d7509e645285e3007e27fc5318aa5156609e48a18a4c84f322944ff8ab3007e2a9431187e305b2097c13c81f7228113be1cb8ab91576445496786f30c0a4b5c31185e30e7200fc5318547154a126c27786bc8c0b293455c834914c6190401f89ff0c0919061a3809d0692298c36b8ab10de61c942e78a4d1572188c4568871307e1902301c603273e0eac1ad8ab08cdf0b4c30dc1f7230906260c480328c072ac4543860315723524526864514ea3fac4f38c8d0c0b2acc8a18aa48c072a1c1b088b714ea44dc96796c7149917565318361117617541048ab88bab0d84a9888b68a2b22ec1b0d6ef14e908261b0887110ee0d6c55a8a750412224c1f385d5149a1454c218a968bab21dc55a85b9043a21c441b835b0c8a1ab454b847b0abe60fc337861b0c0a180c16988b708c644dc05982c707564934543420994ea2ad4373858306b61cb42e785d115664ccc8eb96ef116e22fc98f83dd0efa2a942ea8a4d118208245319889092a15542ab85428a2b191423d91dc86c318ec322865b0aaa187428a825b04d605dc543836114e917561e896db150e298c1c191b486b71a3c2ea88bf0efa0d6c54383d1149a29d469396c714c50d6e34786cb06b62932365c5d5117e1df410c8a7507525caa347c2190ac61d34331876f241d19063568a968c7b4f8452642b185625c4a2eac2190ac61914347436f85ca0984bef41fb960a07ec578408786de021a2d4c47b0dce157c92e45978bde175223ac7671955032e065847488cb03a40ee835b076611942cb85a9188631cc1cc81190a964c9462e45a981d20d6c22b8465076607743688fff02321d0c2d48bff195a0d242a58ff719361c6c88b91990bd116a6074835b0766077423284570232165c0bc8bb3184a152cc31459781d22c645828b2b31c2) (q (ReplayFast.packedGroup 6 0x1424723841900b60f5441388210fa6214429285731c8a1094aac8d45060a0c7411783a680b700546c480fd00b63742055cdd1002a3624ab384eb01fa012471e85830b020b244168821127a016e255949e802b37444b08dbf02ca012471e803b0b0e161407c80ab033a07046b88045011e1dc43b9881f0f2e0f0c723805b095600547108237084e3914aff8e40802b012471e8585007637444b08dbf01f202ac0e08d71008a161c0478771103e0f0c7238015106a160c275850505923902055cdd11c9e05940248e3d00aa160ca0c84eb015620b442882c91c8214147238419097214942b993011c8902ae0248e3d0b0a160441083c31c8e1414720840f07a501266e880bb1b7e02ac9e58d89039a385c0b29419130200bc0168027020e0124729812504aa38a444787d12d661e9c6f684e72302354a024c0ab283203cc9e58d89006e073470b80491c8a0374120815b1c8e15cc72740f381564f2c0248e45039a385c2c185811ba250644c0810701e621ac3e882551ca6090420f86650bb50956013802d005e36240928e29111e08fc23a96b31bd903ce0558dd11302041c013802d005e506405d8dbf279636243d380f31ca60494714888f2d6637b4af284e7031e0952092c4a50e0d03ce42a80ab1ba2506427593cb1b1200dc0e68e170092391406e80550482107c0ad85291c8d02ae05580bb92c23742055ce4f1b7e012472280ab1c8e10740ce85731ba207044e68d70815737440ce80491c8a161c2c2858312c2070c0e08dbf1c72393c6b880ab008a023c72080bb07f21e5c07a80fd0ee600dc6c44049839a385c21580491c8e37446a28961045e36fc14a819d038235c406a808f016a1e6440e87cf0fb604947028249048a092c7148ded1ca611d407995671b110a562158b151a8901260248dd0844700d425741ef878e5a6421d964503de1872092c5870b060882024c42b039a385c02a85870b0a05946a2896101de08bc6df8223283226049e584eb004e03d46c48037052a38a40928a211ca63814210804908ee35c406a808f22b511de2c3892d1396390214acd890b06160414a8e5304a22a9c6f684a31c090a566c48dbf07ae21ec3d1944308f9088e4b08dbf045e05940e68e170b0e160c0e181c11c7235c406a85c90f321f6c41782211c0a09243898e2907ae394a0e6c5870b06073421580f108ee38a46e881651a8a077c771822f049a394c7028ded052a391c1eb887910f61f5c3e6822308ea0ce46c48a531c710a560b28295029e229c72b447d8872392a14ac169052a077c117824d1ca611f46f6447784a611da257c43d1aa50a0e210861307ad07360e68dd084ab354c2228e4a839b073471485830b020954723842d0e7a01c41198e53050609347028ded08fa559c6c484a38616524a23ec0390b061604079815b103620ca12ac0ed02ca07347148e450b0e160c23e8ee300a6381411782551ca60f5c267887888fb161421784231ca639041eb887910565adc72741cd9c8a16142c1816704a611f473d8e411ba225840e68dbf1c72220c05581c11ae111f60768dd088ef10ac0788590878710641e144758b0e1604185820087af160c2c08243084217721e1c5850b0212e41ea4237886214e2119c24700e1056e2828e410096015407984152ca503ce2c2858309d61414720841507dd018e216873d2d6637f412881eb0fba3eaa030c233046e385c39e8e5280b716142c083d680ab374403180610b0a160402a89611b4a055c0ac8d891c525b3c1e184ab0faa20a423a405580b6018c2c28dbf00aa38a40b0815d02b2391c6c48da52796559c727819d038213ac2828d711c82016622f80f280ab36fc02c80550b0e16140ad8d8902be055c07c8e471b4a11dc43c8771011e02346b8891b1aa511de38e8e5300c60184231c5830b0217720adc0630b0a160c231882d02b63694ab3800909d61b5c18b83ef0fc239020adc15b1c8e1c6c72b446380c601842c285810f9a208423180092b1a3694255847582b60f5472384d51c79118e2c38581060a0c8c1d343c38b0e1604c33887f060a0e9e1008dec86fb405c7ba8eab035a1e2c76f4361873a31ca12ed8872169082e12e820b2efe05d437d803f27be48c46378ca92ee24964458973313fe0d0c68e84990a5e37549e5850c84bb082c9918767246234a2105c20b04ba1bec99193df08e9097610583452e960e544d4932517320d0c3638ce884170974311873106ae5dfc0ba803f2e960e541b086d7071a082a1b0d11b17aa151c178873924a24dca105d77f03ba5dfc0ba803f02f20d5c37d97890b5a082c36a8d0911da0c0a105c20b0bd6153c64584ed26ed09761ab8ddb2efe05d401f8179073231c43fa911510260eec16c89a9179500fe12e83611582174c311803f114a532201fc03f04ba1bec1d1911511f1097601f825d00360df44d4838e86fb097454483c307320e9c527836115820b6404c81dd15620e8c53b837d02765c9c7f282b71f150e9e4d4803f84ba2a241b08ac1158a0e9c53b836115822b1432283a304ba2a242e998c32ff222dc527877908c62af401f91430685118e1b08ac1158a097454498c3116e1de445c86eb05ee05dc2e9872b0b021b149d092910a8e1a421d1c3a3149e26a42e98a650d920974544846315890e8e12e8a8914ca174c36483611582188c12f83a30432) (ReplayFast.packedGroup 6 0x48d46db80d11196385a032c0030072000401d8e3d002a369402385870b0a160c0328e291ba203bc0b596cf0e2636fc70280fb011a5cfc8b54065800223846e840039ba212ac01d8e3d09b2392c0308d53000636fc0248001085600546d280550b0e160c2c080ef02d6619c02983051c9e08bc2b780651bda08043e587d50fae216429284211ca623843898e2922d63812032c22f009200e400a8da5008e0154128824d1ca6385c06c97748007012401c80151b4a011c2c3858501f602343b987af00061d22030c03b1c7a10f40004039807638f411180019ba200ec71e80011c8e10b472280151b4a011c2c3858502e600e46df80fb00c2354c01a80db011a1dc43c680891ae2038402980652c763622044c0151b4a03ec0cf80a480cb16142c380151b4a00e46df80fb00c2354c01a8047011a1dcc3ec8e4501b600ec71e80011c8e10b402a807d045e1e04048841f1ca501860008fdd1c8d00e60008e4700723f746a940398002391c01d8e3d00c2133472584ab002a369401c8d8901ee05cc2168e45008e01542c3858301b6064c4ae81211ae21e8407087d700a608bc11095cf1c0a107c3898e5280c300ec71e80011c8e10b403084eb1c41018600a8da5007638f40008e470072362407b80371c8a011c2c385850f7622643d787b30ee601840448e4112b618dc0328451007638f40008e470072362401b842d1c8a00546d2804700aa1f745b2822f1ae2035c91a4065807638f400a8da51c8a000472380391b121eec0448e41078e22643d7878f0f6a1f4c2c3858100ca107c729873d093e385c6f681ff04fa09ccb3b8d52811316142c1830e80c305cc0968d7101c206f40ed403989aa5b3a000cdd10f760002001c1a31c9d00066e88e45007638f400a8da5008e01542c38585024a36240008dc109b21114a4f8dbf1aa603d401a808d0ee61ebc024813e8003374472281251b1205ac20e80151b4a015472585750002000c07d8dbf2d9e619c255830500c215d420e803b1c7a00546d2804700aa213c428885510561e3c41f80ab1c82108c01c82a91cf6354c06880ed01c248d470b8d71090a0b54bd2403990ae1f4c42c80151b4a011c02a85870b0208bc033820101ba37b41268e168003391472585751ba204946c4816b083a00ec71e80151b4a011c02a80891ae2038402487492b4e00e43d987ad0956000441896cf015636fc720808d1cf6256c6a9822f026a5af410785f11c2d00e60b5803b1c7a00546d280470b0e16143a495a70f5e1ecc2558773106200e401a80ab1bda056c6a940899c8a392c2ba8dd1024a36240b5841d007638f400a8da50112029401c80351bda354c07380490e92569c3d984ab001e056eb5684231c81012600a80491b49029606b803b1c7a00546d2804700aa161c2c28773027a1ebc22a845b027e390427593788113392c2ba81251b12107428c803b1c7a00546d280890116023c6a98dbf2d9e03fcb3b84ab09ba22d41ef83db088e569c052826309d61d947204125824a393a09ec5870b0a2692096c03b1c7a022c2228d52824b00546d280f7083a13cc2b98db481e7216429440ab8b0a160c27a83ee807716142c0803b0156391c20c83d281775db404c40ab8b02161401d80a11ca6106c1e940a18e2e395a01dc03b1ba1024600a8da50b0e160c0b786f91be638a4c728e0480c31494024c4f31c9d00ee41387df0076028402484ab00c2391c25c8d8902d6519cad580ab1b7d018641387df0142208c3c88829103e00ec00a8da5008e01542c385850122391405d80d101da038407380671c2e35c46a98061047e08e4afb808b1c0a38a46f682730ee208c407b8d88817702447228173104e1f7c050881f105600ec00a8da501763904b118e4e817720a441380151b4a011c02a85830b02109c6b3822f00ce035c06e8d711c2e380440d8e52812305cc41387df01420124255881f1056217c00a8da50b061604077843100a6388411784eb0bba0b247298e4111c237cc04840a1802a36942c18419082e106c2078e471c8a394c720817301de2a9c470809187ee016e7028e2922d637b2024c8290f56208441d881f105600ec00a8da5008e161c2c285830092362407b947f22c61dc4182808901d2016c6df80911aa6022c0508d712cf6038422a83ed1c8224b47278e45090215ccbc18e468123012441487ab002a36946c4947f0b0a00ec40f80470b0e03dc3b89163060a03a402d8dbf00aa2d94b3b8d71230205c4714830b1bda0a3470b823f01aa019a02dcd89002a05dc0c6808f1aa602446b84049903e1eb401d80151b4a011c02a85870b0a05ac02480f501fe1dc46df808f011a35c46a980e10f1606740e2813f027a393c71c84f706760cfc2798e411c52381472382491acd012601d816b104e1f4c414949f025a012472380ab1b7e02ec6a9805b103e1e540ce81bd13ba35c205dc3050b0e1604073967704e6080c6f6820d040e359c38840ab860a207c3d688270fa600546d2804700aa161c2c2858101f61dc4047808d1ae2354caf9878b04e606740e28203027a38e46f6833b064638a2024ce4f1042214400a8da500aa13cc024852480b700546d2804700aa0b3c1a680d11c2e019c11f82391c520c8c6f640498ae62844722401580aa161c2c28581009238f46e88e4f002a362407e956709d602ac72083f90a16))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7ca805b033a402c0de81bf1dee42f406b88c72196109c04780e9060a458c3d087a70f5a12cc045408f80ca3d440078f950112433402d808d21b2402c0de8ef701ae231c8658427037e42f40ce80f702ae0484ae887a70676022e031909880b7402cb1990d9011a0224866800f1f2a01947a880f702ae3bdcbb980d7118e11740ba90cb0ae2402c86b817323025e0c7608b1501da022cb16805b0f321e5c26687a50f1e430c09195f7082e0c141ec84fa811b402c3dd8089001e3e540328f51011a10b421390cb011e226427b90d8811f430c866800f1f2a1ecc418962321b102362558089219a003c7ca80651ea203dc0ab8037008e402c71084eb027e1ed43d9880300c64264001806920da08cc05380dd047e48d420890cb232a016a031c00f1f2a01947a88157006e011c037871d014e436c06e841f1bc5000e182800f1f2a01947a88157006e011c84c92f30006029c06e823f246a598420f90c300c6436a044d69d20150196805806514224332032d00b011a02247e380d101c23bdc032808e812346b4836408fa1a6003c7ca819f01f6436415e845d22c21d22032d00b011a039c76080e11dee01fc0448fc7001e3e5486c845d2872435c2688064811b57148054089a01601c699296ce80cf15cc86c406582d625344ba4017a6f2463c893947b2aca1962009c4392185003e80590d900ce4334032800f08ba005c77b400f80ca4f2c032898f1f8e03f400790d300ce433420e90d90ae6004c275819d03823bdc06b94470f321e7c40e8853102215b486b949f09b6556426c84ab21861494b1b81612196426418b87e080cb004c3f880711ea205940ec80e720460192038c00f21a6019c86690d90ae600fa033c0131a7244a2025c4692195004ea0c8d8d1f8e003c86990d9033a070477b808f2ace3d44009804b219a016403384412045019e7a880f921a6057c047819d0f72048202cc4392f51012e2b9809880273f1c7a880f921ae1bf43dc9442801f0594038800f002605249804013801e10c46a289611f8e01c4283850509d6059486c814b0382070c77b90bd0122004c7a894ab236d004e77b808f033a03bc21890cb0222012c05380d5016a004c3cc84150f4a436c470875f04a2426407495e520b5012e86582530e7a3a3c77180032abe426486d906d25e60ce45f44013806e3bdc047822f009602dc02c879900261e140ae909904ae092486d83f120d9003e4b08fc700e2141486584eb21b24334208845900ce06740e081491dee035caff800f0f2e21743c7856d21ae52ac7ee8f512c763b02033d0d900e2141486590cd08b210444b0804b0a02141c275929905da4f2c01781071ea2022439d80a701ba02348618593106a00dc0848715208a42640ae8066811b0cac82c4089a1b2432c86684591f8e42f4bcc837903521aac044963308e102267de8b3b074a2c6a038c165029e4eec6c68fc700e23b0404680fd1ea2408c07a90d9033a07040e1817d1dee034c0444091a1b2115422f83112195022601f82790ab205ea038c0e702ca078a032c9611f8d018684c823b20b6426411a823f048641b483f82b521b5016e2138e210a0a3e542758173129a43641548d671d8203bc07090cd1dee5dcc22e962d0f321ec444c89751ea1015639a86ad1ddd012653d8a81148a1924051403b8866122c02940398aa218dc36f83e32aae4c7c229844b01d645fc2199947005214dcb7b812b09c100960f582853175005633190388007093403840019ba207740ce80151b4a000c6c480f7004a391c02487490f5e00546d280031b121e8c0128e47007638f4000843d1aa6166c23e40259ba200e40128d7100b639040308d53007638f400080151b4a0154b3d84391b7e392c5fe8e4e807300040128d7101ca016c72080151b4a000c6c4803b1c7a10ac2c385850b06115472784f707e620cc41a87df0f6e22640d78dd11c7205cc160805330a23812012c0151b4a00e40018d8901ee01846a9805b1c82393c069845f0049016e0308d53002a36940018d8901ee00e401d8e3d008e161c2c283c71c9e016cb1384eb00ca35c404581ad25050196044803b1c7a0f1c0308d530002393c02d962709d600546d28065033a068c4308dbe811301846a980011c9e016c06c80d31ba2385c6b88f65055e19ea032c0031b1200546d288990f5e1e3c6e8963b2cf636fa012c0470049016e00a8da50006362407b80390002011c22a84691ae2034c012c08b035a04f2001c03b1c7a00042578025007638f400184d500b6394c20a8e412c0a25d202dc0a1000500960328003007200546d2804700aa02243eb80251c2e03643c1885f00b60284729405b80ca118a012c00302de00ec71e8001085600546d28583004a03c44328ee3049a016a044c065000600e400a8da5008e01542c1858110f21ddc06c8dd11c2e1cf42ee8e5280cb00ec71e800309aa05bc000822f10ca385c11f8241047238a47298ded0b4a24da001c001007638f472380611aa611f400180651bda02240328ded1c520244001949f1ba102460018039007638f400a8da5008e161c2c2802f01ea03fc24f8dbf1ca602343ba83d681130c8cac64065807638f4000842b00ca08e411d8e171c5203c4465406580ca15bc7274065809201540328e5308420a0c7149655007200ec71e8001085600546d2804700aa) (q (ReplayFast.packedGroup 6 0x43d207ed199269204041bc40f9a02663bc80b40c5a63e0f8c31b921b08a610cca4640af8ba23ada056cd09063625b203cd7f914f901b636b849d0c7e1b5c9cd806d04ce23bc09484e280db18fc9cd82a1054a083405680af00da15a2020c01b008229bc062807914da18a45358073301a290a03cc0c50e6203e4535803f00f2489453040f9808229bc992811e818b0104537855514da03142a8811e818b1554535803f024a01e65368623003601045378d2312a622945319123141e03e453482270431006e03c8a6d003601e45368555008229bc52f864d0abe1b443148a6b016211ec03988bb116e290c41b913708de297452d8935249a05dc3068e31236e118453483e914c501e603c80c514c603f42a8911a818b01e4062862b12f2290a062c04114de297c01f91ed116e1de4691812080f329ac52f804114de00fc2af81230272299c06286c514d21bd409e807914c104f6a6b801d0d7904e609c8a610936154488b93392aa2430209cc04114de157c36380798a92443403c412394be29ac01f8a5d008229bc326812314d25d0c52197f914b5048e0208a6f0abe188c32686e7018a16a4a8d8a670b9e1b1c09141358e621dbc096c38d001d0106090812d007e0104531876b0ece29ac536890b0a9232dc52f88af0f361dec8b98218825b48c4535923b025a2e7453686f314be1d8c020809d14c600fc0ee8cfb121640f42778a60825b48c4535804114c61d8c04e803f03ba410428d81258aa22982091d31f14c104869928a60808300fc91897e914da048452f977f043215840ee8a6b08f60514992952322363cac53084390a8e1b1c0209024824358e41ca865d225205dcbf4932514da298436381210c0a0ddc5218ce914d504869928a6114ba32d43568a42823f00fc53080fd1346298a084c5af0b2e07ac13f832681fb623c5368a61007e1bdca838a6f01fa297c07c9255043229a42b19245116e1de489484a1313a4c4c412851114ce21bc04740fd94da00fc537854901fa2974895821912fa22dc3bc93ea81fb1b1c7ad8a5a81f70aec29b933881f329b436380f9141e29a407d85330a6200fc2a4873311ae18ac5358281148503ee52d8a6d01f21bdc363911b0942151c28893a3300629aa07cc39f14b503d612f835c81e7321c1d9405d80ba20f2078c1bd03b9036e34182ac81af16c439c40d382ee2232068c4a70799033e5728ae315de2b74bf78ade817b1acc854406582e20192026c139009902de1d085b2816b44a41c840ab86ae304a052c683182d013e09c804e81470e649b940a1885e167a048c24503d1023e0e3989e811b24a43ae408b9fea3de47b940898a6a14dc029406784ba42da032c1731519018e2ad827880c3571c96f956680bf1a342e2405b87821acc35c873d0e41016658b854f1615015e0a583eb02a1012e17487890f3a0cd40d240378dee00f4391401389e20762007d00b002600dc77b80d31d82035c866805f0006434c0078f9500ca3d4407b815721b20af4bb987490f6e2164025844121ad012e2b78768806f004c02f800321a6003c7ca80651ea203dc01b8b650f163f1c0ce90d9057a1d243d787a32886435c2208445219a5ea42b980bc806f000c0078f9500ca3d440ab8ec1057a07740ce81bd1f8e408c0a140138006434c02d801300ce4332009c01300b6000c869800f1f2a01947a880f702ae436415e97730ade1d2486b87af0f6e01643d1885900c6149a009c05b0006434c86c8573219a00dc009840d0826012c06740138006434c02d90d90ae643342b790d700ca016400190d300b643642b990cd006e15bc86b900b001e0af4030845508d2432c02b85930025015e001800f057a434c7ca80651ea2055c02b406180ca3d440078f952cf6517c7e39023034639aa01bc00321a6016c86c8573219a0394805800f057a3e540328f5101ee055c01b8047033a1d243d787b30f46018c91a806121865ea4a548b3f02410186215806080c7000c869800f1f2a01947a880f702ae1484031812080c308bc030817100a5016e001800f057a022402d80630006434c0078f9500ca3d4407b8db52016003c7ca90d92ee6068c0d780e11f8e25bc85e408980b6018c00190d3001e3e540328f5102ae00dc02396572132000c869800f1f2a01947a8815700c2430cbd48525109e21443d687a31cea0d2ca5440638006434c032841d08324334861843d08721c2a02dc00321a601947a8800f1f2a03dc02d811f060a0e8a02dc00321a6019402d80632f523d4425b90d70872433420e800f1f2a055c07987aa80c7000c869800f1f2a01947a880f702ae4a84090841d0832108420987a1219a430c86d90cb0f5a39d40f7906d067a4264470900a80b7000c00782bc8007003c7ca80651ea203dc0ab808d00b63f1c047900b0006048474190228007022486690d9001e3e5402d8fc70346023c0ba900b011601947a887a10f4e1eb444c84f70ab2156c865842700c6000c57b923b1609023e0078f9521b2016c7e381a3011a022486680651ea203dc0ab900b011603a40908e6b2ba21e843d384f70f2a1eb4865842700c6426426b833d217a41b40e2823311ee3bda045c00f1f2a436402d8fc70346023404490cd00ca3d4418291630c861e843d384eb09ee1eb486595d3084e018c84c90b3067a024202dd0d9011a022486680651ea2) (ReplayFast.packedGroup 6 0x221445e877b0a3615f20d3c54b19b106962aa863b03da0246048809586120302048d325018218ec2aa968301220614b8096ec81230244a958a93012a18ec2aa988f2d062b5c55797e91576125c0a18aa302ca2a0408c86f114b20e1c00d86cf0d4e0d241db4095812254ac31d8555311e5a0c56b97e915762abc0a18aa305b229641c383852e86006c5498ae915a61b3c3978230812354ac06080e90dae546406080e902860e1c2aa8629012251ac8ca98b52226624416b963f2be600a404a82cc8123155431497e90c7644440a1809108a60b5c4a39379085640f429c81eb0a823c2ca33854b30a6156467540918aaa18a406080e9070e0e0c8888143012240f4a46843d01d610c45ec820d18ba340464d972d176d024606080e9070e57cc2aa86292f265fa431d9111033a050c2258c9d12ae1c6c5cd8717047a2ddc216967505de14e42a189692e1605a414881a50122069c7918491131107ae662899919a1069e22d847b2056152c68041a5975a0b64670414586260f02069c5552e025462060c1a703ba089c06981eb028603043688a51028a444412985610ac60bfc5518c07198a152cb88811d034a3c7c1b18c9084a7030411386d114a212840ee81eb202e1514085906081835b54c6f81dd0286034c0f580c12a564eaa060c0c104a6405a0d3c5552236050c2aa952b0a821b44a8c803f03ba089c06981eb04a6405c29e83670d6e069a113c2570dca089a12bc6e501a60ecc0ee81eb0286405cbf4825284ab077464b4253979e3d22126c20f0c3a300c089c26d04d201aa069d52b2daa07740f5814301a6044c2aa854106ce446c124cbc5202d044e06983850706044cc478b6c81a7623c0ba81eb028609241c380d316362c9c08c8ade81a709241c3817503d6050c0698b6d16762bc408cc64708f6192c8ee40d3849208640ee81eb02320e1c06981750a96346c8888ae281a705d40f58143166e2bb4326855f0eaa22dc2aa913701a61502124c1eb02860e24124824d16022db47cd8114849b08640ee81eb0766119480d424982ea2bd45958b1b0abe1d1458341eb83d65b52121c52d022907ae1ca80c103821b441ca863506d629441c283830182050c88895a51cca14ec0ee8a0b03d605d410c8243178a0e7c821854b161507ae0ee839507420e746398a8118ba152c0f54243822618bc5b64241969a0eca039cab700e62aea11acc092351080637b82008287155412081430a7a12a433083708383115c78883990aa5050e31481c10286134cb6f911b0bf608d4b369195312252b45af4235846a07040a186dd0a7a1afc88d85fb04861d044cf42438dba07144484241973a1b445a68741229504661d98118846f2b5c5478c1d1555070611b826b038108de182980d19f108d63b38e8a846715748a44179901a04ec2ae817929d503ee2a880fa8463156442440af8dce02ba117c3a52d2e44e443441a781d207740d391112b4a23b46c19852844f1d9c64341718712003a039c073149901960b88def00c9088e1c180e900e503d616c80f484430e8467b420d841a243c81084b71e41083e016802711da01aa106c90f096a12ec7934207a09606bc7c141eb9e7a1e2c0f591d9035e3df2101c1750a9615345a34201a34e0fec250912903ff060c3c441fd98b6003a027c04f161107be32391dc83d703a4c2995a505c507a6074803e83b718643088bed054902a636b80a883b313242a241cd8dae0c4c35a40bf817e300a0e2c7010e3611ca0e1d3251495070631d899a818b24144c9403b818a00ec90d41bd8ab662c20d2c179191501b603681c118f101b60368c61034a31dc0e28c6b038629e407481bd0c0e30ea0dec1a518ee06f44bc84bc837b29e42a68887114a4454891806d18c20e6cc5e91f9037a31d20e1cb11039a30ec63581c318f644ec53c41cd834a2b3c63b41c5aa0e31ea036cc6b038231e40e18c7b0dd229e42a689a318ae0714588913b2dea26741d08c3b116e22fc28c87790efa221c4c383bb097a2f9c16983810aa201b20e2c1c318f6070463c8c6b1346315c0e294d7187507160e18c7b038231e463589a318ae126c2ad91e32265070e0d2923118ed07060d2988f18ed06960d28c7b265207043b38c788383069463d86f303822c449ef8c3b061a26a425e41c1834a620463d41a594f2069463541bd941e312c2af8c6a834b069489198930352318458881bd073644ac61d41bdb1263184ba291f90abe31d45078c4a834b1d3440981bd0a9a152c0d28c7918ae2c4498a96cd07425cac25e838708c906f640981bd16220e84480972b08f612f43568c4a834b03a42a3854d18f2134c0d284bc837b229440980e90dae539c63c86e518760f4468384bc83530e844f441a581d25e4c0d2876718f50696074863b0aaa387461d81ed18ee306c2fd41a38ce619f430e419f812e24b428741918ed6362a0c7ceaf013106360b7889082fb0e7c53e417b871e003a0b2ccb3073e168a0afc3630d79004e0b8801282bb24a4473878882b722ac42284c10431056645588b9271105464218845224622ac9c4414ba3522764498810b0c5a300a008c85710a21f4c3d1801103f90526331903c828703a4020413f8dae1c9437a81f0827315d425b8342825306440c78e9c824b03a40ee4123814e1c341da8c04802703a4009412184a20a2208fcf8302b2))) (q (ReplayFast.packedGroup 6 0x124c09c8966820f006c1c640138036007c1c6801f0e061c3c38d810708160db410c801327be04c202cc01b00b104c600d81750ede19d44ab4107a43e021e00d8acf0edd007e698801f2dbe1c3c38181a5026205f438d87191c5e0d0c7a3859d2d7d01ce74d84ad1d51007e69881930e1e1c0c08380870e3607ac00f801b108e40f421f879b0cba093200fc10703261c3c38181a5026207ac38d8719003e1284253853b108e11e403982790b3a58c44da96690bbd007e00d810703261c3c38181eb010e1c6c6048e0f045a0d5400f879b2072211a00fc01f0a890696387871b034a15442f441eb8e061c3c1058d3f185e237c0d381ab9f62401a0d3c8ed0806062a0d2c7030e1e08220c9c01b010e1dba0bec01b010e1dbc381870f02fa23b408381930a76585c6044193803605f41278107010e1c0c387871b0e32064c9bd82132ac6302456381a48327041c0be87030e1e23b4043871b0e32006c88d853d03260cdcabb81a59e7e16b4074879b1a7e09e45038e2f0376177a0c9d6df11de197c71d417d8036093c043876f02fa32bc3ad82ea82fb021c381870f02fa006c3b7875b050e00ac107827f031b23bc7d5417d8036021c657876e82cf0b04b9341078036021c90c876e81fb0fd48d34087810e1c6407e89b10cf221b207ecc19020e09a407e4107810e1c6481a935102ce1674037876b0e061c3c4768615055a0abc0e781c11ffd03f61818c09094e05f2043c76b0e061c3c38d86770d021874278808701fa041c0c6817f28f222445fc89fc831b19dc34081130c3905f61368032820f19dc34080fd0c3a06140f040fd8ed6375c080868113a9021e27886810cee18743b587030e1e29440f980fd1bae021c1328101838214fa07ed12922562e242ab40879bae07cc080808706020dd407e935902f9040618183b30202042c083817d8fee05f20c0cc910ab2328a0bec993043105ee0b5818c82532fec34182ee81c7006c1c940b78fd206aa026c1291e2a064c7514023970e02dc0d280232a0e2e32011c01b171e29142a680b7034a008c02693172c720e54250912902ee372ca739219114a22bc5bf91150f825a34051819716e20bc40888234816f006c5c7817b00362e4405b80e316fe2e3c2e1817c81c7006c05b8b7f03022e142508b91171e157c5c0853d141e151c0718b8a816f06045c284a1172202dc2b1951315b902de0c08b85016e44ac56e40b7803606045c284a1171e02dc45b8779148a261c37b892916e102de0c08b85172249145c5826b141e2e0405b8c191719060627581811489069600d8b8524622e345c78023009a15743cd801b0de607743d490068303006c5c88b8f170a15340c08b8123da22dc3bc817c807300e425e418197222e140c093251705060600d8b8f0a9a156c37486c712a6146c9c58159171a15dc425865308f24db4403417d910e4e849f594e7097a2e0ca7a8b8c816f2e4423d864702fa02da011d881004505f600d8b8f02f71534522402380362e0423d8b8f15ba008c457877b1a3e2912011c01b171e008c5224143ad86085a096c01b02f5034e00d812c818b059c50c407f80f601fc1ca865505ce5fd2060c8711cf25cda04acad707362a3a048c17d15ad01e632e876c80e7031474d404bae3e06044754029806200a4025401bafd2030403980e90dca034c03980790036025404881430c7615540d28c89172e157c23d862505b2335c46841a58c8a07b45d2855f08f60b842a59225175d034e06081eb00e701e400d988f012a02443a697e90baa180c0394079afd20244069839b00f2030407480950036623c3a68143199a157c90888b7226e15542698bbe81a7030403c80e90036623cbf486e5194101e600d988f2fd22ada00dd88f0122006c069864d034a069c0f78a5500f22a3a0f7c1a7034a034c00d8091012a156cc4791ed116e22f489b877b041a07bc5cf8bb5222e05dc3fa8b8c83df025404880d3034a623c00d93250ab647b445e877b041a07bc64c420d8a36608a0f7c64d0ff25fe462c41a78182069c0f5d6c701d1069e00d988f034e5b1c53541a78122034cc47801b034a2a3c32686e90e9a36e4a678236834b1bb406040d38036623c0608143153e03a406986e5191d034e04a8091311e050c00d80c1153e03a4374855b073615543a984d3116e2eac89b96971899006e04886e9012a156c0608143110a22fc3be801b0aaa034c0d28a8301d2134c5c98c1f2e55069606986d12a32155404880c102860e0c237822301d22922069c6d10182069406997ba834b025423d80910ab61ba444288bb10e207bc00d9325034a291c0d38b94834b4c942aa801b012202542ad86e9110a22e442580c109a603a4542851b086e5d0c2d0401b812203040a181eb034a03a400d820d073605dc6e39117152906960d281eb0aaa0254048814309a629243fc8ba3222e05dc49a8b8083d74c940f5420d8122191437480c1028603a46dc801a83d71b44a8c8357012202542ad86e9110a22dc89b88bb10e203040a1839b03d60834074801b07120bd4706945b0c1a5d0c4398e19155108360f580910aaa06941cd809508f6156c3748885117e1df445e877b116e44dc45d88370182067418284d3125e24ac68183b90afa0b7416d851f0a3a1e0c3bb88030f2a0d3c3c993bd0c1a545c13d41eb8122025423d855b0dd2) (q (ReplayFast.packedGroup 6 0x29c1018953100a2aa426f8a9480c7018c9928aaa80c7513c45281090432620488a9123008605f456b8095001e034ca248c5b00c504260ce8049135205f41d9819d22424e1a024c049007e070c08442a988f617d2024c12d02fa010c00086b70dea059402491c70565070e09682a902fa000437a83b32e7a070a154c39505ae010c17983b104320aac154827885e71dac09642a9843209bc1548a55022a4b3c88d92590cd90aa6250830d00460bdc88d85450a8e05dc842426f85120a94b9682a882130b5c02198810432077448f407983ba4012000c0790ed60424000826f12f2070e0b2803f0086012415985490386097c1ac9259117e0bcc171d32505c50bce93091f90abe2a72137c001021201e43b58165008609bc16b80490566151c17983b3139d0bce88d96df16bd0ace6e4944d14b100064bc800084df0984606400183660f9c03c876b116608ac10e82290bce042432a81650086000452c8a8104be18ac967975705ee202c40486c30d361b1436387e70ff60d045668aaf068e4adc8af8cd5011214bc246937880030b5c000803f008609bc52286a9112a18ac53993f104f23fac2ad82b3187a0102159c6d703b2071428c82f123ee182a137c03f1eb637243638547038608bc2b185fb0431042603c876b02ca00fc021827b054a1bac17b97dd13ca182c431884d0ff60acc2f388b3043a2f4c137834700820424154822f0abe156c14693f104f104262f386d70e4a14640d983e700f21dac13d86eb007e042430b877f08f209e42ad91cb0aee535414a42b3854a01e43b5827b00860a4432497f9054325e4154410984c25b2432a82f280f325e40964043807e04240218a9300f23504547407980862a4c37981090f7a0bfc15982a12bda083c473839519d2291c477807885ff010c54982a10d921b1c0208a850de61a92084c04315260a8437982ff02121b2436380410d4a2a1217fc2a10c46189c54785cb151504260218a9306fe2a0c08482190ac2010c54986f305660a841938549196e6214456851910e21d840ec41099506010c54982a102122a3c9928a8512165dfc13c4109808648c45494043a64a0a8454282ff0d8e144c08482790ab6010c24b851b271605448b38159151e12fc23c884b079e201c1f38631066a113c52395f3267660ac452966f150504261598a850542144c5288d9706561b1c19a8a470c56280c54186531296122408496f2866b0a8454286c705fe0cd413c804312f22a3a19ac97906570acc1508a511b2e1d3409a4327a64a2a12191c11504ba2d145a7824320b90c76071800e863719541308c4909960dba014c38100510bce26585e70c2d0b061c080408497132c30b420384f62abc36384970bfd07aeab7812c83b31c94009871e835b0bccbaa4195ac360762026c04d1d8d064e1458954831706b476f4139849647043a540fd8e46238438f4093842e0bdc11a4013802626a40be89790027004c381870f0e36024c2a881948127004c381809302721c3c38d80fd02fa07ac0c9843f0406062c1b9875b0c39080eae1865f049907ae0be8139068a0b5c0f5419382fa0d1406340fd8126004c1a9870302721c6c38c876b118a03f40fa8193159e031a0facacf0765064ebe1809881fb062c16b80c71ffe1aac04c8c1b22521aac04c8557183203f41739034831724a429d8634818f0b5c42340a5857e0b0406381f50405024e38d8703002604e418d876b01261504b6f8c5f0cee1a044e487890942224433a836d05ad024e38d870f0e06004c09c831b0ed60c7438c95f3014a110c81a89570a8214f410780930942026446f818b136a064a18ec3210206228c2508890863704e400983530e061c3c38d817d10720c6c1a282d71c5e01cc01f431b86a20d4c1d785fb29422b1c04c82d71c5d080e28a8788832b1af418b85e8827307740ca801306a61c64a3c91b901de40d409c4195983204e6c40817c816f1cac9e64013803e04e40098195016e1afcb764195802604e40ca8c088037006c1014313803618f2067c01b019d0c4600d86a0861f006c2fb430b80362062055c01b01550c2600d85d68607006c6d7430180363eda168c01b05a10bfe00d914485eb006c85142ef8036372a175c01b0c1d0b8e00d8dfa85c3006c1bd42d780360e3a16ac01b18810b3e00d8c66859b006c5a842c98036333a15ec01b16710aee00d8b16856b006c69442a98036295a152c01b14fd0a8600d8a90852b006c556429180362b42146c01b15410a2600d8ad4850f006c616428580362d1a141c01b18e10a0600d8d2c84fb006c5b7427b80362b62134c01b189d099e00d8c8484cb006c594426380362d9a12ec01b16d5095e00d8d1284a7006c68c424f803632f211bc01b1a2908d600d8c808463006c66f422d8036338a113c01b1a79088e00d8bde842f006c65c421380362c0a106c01b1781082600d8aee83e7006c5ed41ef80362d820f6c01b1595069600d8cfe818b006cae181a4816f006c23340138e1e04e400f80b7018a004c0ee801b06ce0e4c4a082c50d7502de00d8139003e18d41c984f1016e04c6356932c816f006c00f813909e245f431a87030e1e167460084a1185e102cb01871b0bd20e4c00980b70b4e5c8c09881a592f21dba0c9c0b70b4e5c8c25b817d0cea255c1a1417d80361dba09cc01b071a007a098c76b2bda) (ReplayFast.packedGroup 6 0xe943a988b7226e4b3c0f997430ab60c44a67835e84930c04144423f8276620412e41eba64a069209dc2370276067415a855d03d654ca11dc4fd00010886901900d0e4e318c2de889a840f08fc11d8fe704fe3f520a9c545033a12a4894820702a60682103c19d17e618fc16b4203887e31b20aed67902b907f613f8e6083db251420441eba406282c2a241e18ef253644784043808a406c7c18ffd0086412a0dec55918a103ce04c80f280071c6c3848003007a51e4b0986bd17ad06ce0ac827c82c3227c0a841598cbe123c4d48265041248c412e972d057504f637a813c82a34c940a881591675054615e817502a22cb465b88a52246162a0acc34502c1054615e8b3702a2056400d9507167505660a886f702c212644948af716122cdc0ba82bd069208644c388b10efa0ee41ca839f241a2cea0a8cb37165e4c94596849702ea146c0f08b3b0dd22f140de82bd0a92056442584f907ce0544bd583cf256e06cc59985bf166907860b0920d0ed6003c1b2866a837b0af436286c716662cb40de94f5166d06f60b082bd0d8e2cb43648af705f234245978175043215346c88b3b0de61af20dcc54d1b91058615e817502c22cb4a2788a5222a152458d8b09197e1fd4be08b2e8353504410c416182c22cec58d8b0905ee0e5c15e81a91666189c36286708353197c2e58b372e5a5b0c570416196360e6c99282bd02ea2cb400d944f165e2f1445286e92bad0356684801ba25205d406a84a100360374458877d115e1f04452912302ee08640cb86f7125205841cf85bb22da608457f8a0f15ed0586585811d15e5006e00d821881bb513c4ff8b41278a221c8318af91b0e2b8a06ac17501aa22dc89b8779289e2c741cd88a102ee12846618dc9161503560ba874d1e2247e4c1080d50d8e152406e8b1b1eb62c2206eca0f0bc22c4a06acb43141e2cb2022c207203500e636b86b105d61512006c01f037a0e8401c800d077100e600f81bd074220544098779224644f4c4591f92dea158c0d4400d803e06f41d08045068e00e425e89ff25d222b445288b12562448c3e2877d001a622cb7a83bb0352158cba296d301ba05840f0852710ae213c3f687ad05be03540db96b903710786210841917dd03764ff88af0ef615f406e82df0fde21042418e23082e2fba01cc0390196070c28c81e083871b4c0ec81c30e45078699281bd008a007c1a1856303c200f48a741e1808a0d0c0de801f175e1ba44ce854d1495070e2f7817c80731ae406581c303ba1bdc01c8995020100e600f81bd0742011437a802329e62ebc01c8bbc83870b5c00f81bd0742032c0ee81c302ee0d9c1b693d902fa1bdc4a582488387038c16b8095003d06f602280cb264a2eda022c045289e5ccc01f4045803e032c457877b008a070c2a4917317861bdc25080cb14b2077406b889d037a2df412c9710837b07740de41c3808a032c5e64045914a448c00f83a1311647e4b7a8045035307845dc4045874222c43be88af0ef622943e291231156211436385491aba06a42b181c307720eec29185210ea6037411f86a305be130c3f58045292907865d38a0f178d070e2a485630af50116b5a8045037106f6494810081af035c16b416583ba2892084c1652789035e49480e2803f033c0ba802301ae2b6c1a481dd01c63fd400f800e81af2bc411080230dae08642a68dc915be0be452880d715ca156c82940d789361ad437a8aeb00734ba401c40cfb102032e08483450002153406580cf29ce035c2e58aec819f0d1409682d703ba032c82b8fff0eb22b7c0118001114a44543fa8177225242ec35e80ce8197008c084834505ae077480388e700022274096855d0ac20e747ff919b0eb206f436b824d0c3e536445291152ee22e5c5c984a1087e032c3c441bd82da15345b98b752ee249646a088b129ce2de20b6c98702cb4824c5c410982ea0774011820b068a2ee409d839d007e2e6416b8fff2f1239c47b9404b81d20002014c04b0dee00a204ac6d705f244a42a286b7033a077404a8699214902560f0916f183205f2031d4db0a89010e19d8b190033156c586400180c6010c01f8019012a05f413d80010dee09e4152855b24c222dc89b92cf0541025604a82792e9600643ad876b00c6010c3a5826e812b018c00c876b05121bcc01f84eb013a620410c81dd0aba40fc28d82950d7a601ca9482a480334ca40698063054a010c031827b07360254096825500321bd41488165051207ac13082e50212173c2d58d7730320a320b2c16d1aee05920b6c5cf0ba223040f6401980c600fc13d8043012a04b40008289003211ec0b2c6ad0519006617b839b0dd2156c3a988b90ff622ec43b86d70d5a0a3400c85cf0e4223041a381ed17a6563c10e8909052100662ad80191aee1884148880f03d90256031827902ca02541524165810601ec29986ae812b09e437b86d7025a025439180370a6209da04ac063007e09ec021839b04aa067417b82790dee00041448645060a04b41a388dd1a6a025431f86f70d5a0a342af8165064a3d9a0b2c6f7093205b40e68315054d025637b8f57062e34241924063807e012404a897900c5042632a826106360dbc37f824a812b02544d48048812b198c09a817d03fa010c024866302fa1ab413c8095037a05948774095ae863374331817d001e188c1ca93250b12)))) (q (q (ReplayFast.packedGroup 6 0x1bac13282f702b20e7c305887507660b4c11082630c925fe48e6801f04b604d41378235043a45ec2dc82a30b9e0a34a2f4221836605d412a82092ff208bc326855b02a2283c166403b8cc600ea0f6c663044100a60f6802883eb07d4014407f80fe00a2032c66300c9068e0d1802885bf2f8c0144191832200a20a5c14b00510b464618028858f198c18940db81b600a215ec36f00510ad633188ce8567173401440b9817200a2155d03500510aa660d8028854f306401442a1918a00a214ccc0d00510a5617380288523361c014421f843e00a2146c8a900510a2633198e6850f198c797427f8cc6624213ec663321909e6567802884ef1b8c01442718b9600a2137d81b005109764ea802884b32634014425592f200a2128d23100510936a7a8028849755ec0144249a5f600a2121d2b7005108fe9068028846f22cc0144235a4da00a2118c66324c5089e331887c842f17bc014417d8cc605f2108c5e7005107ce3b5802883d71a2c01441b78d1200a20dac687005106be3418028834b19fc014418b8cfa00a20c3c679005105e6339802882db195401441658ca200a209dc64f005104d63198028826718c4014411d8c5a00a208ac5f900510426331849281c7198c88740dd8d2a00a2067c697005102be3ad80e280f3153403c409582ea06cc154815081271884057406582e60192048c1af031501ae29d806a803f007c104401da9ae007201cc395058d00a601c8091019e4c9406e8029155606741ab818701260d0c0be81dd02da15343798c0f208624a429d809481bb00a4555839d033a024c1a181dd02da402c80d8c0f06ce0252067c09106ae061c01c8029019e0ebc06e8d01314222dc3bc81850052024cbae94ef181e151c9e240dda9ae0242067c029264a2d12048c02931d2033c01c8243012200a49928ce7168a0d0c00081792ee1033e992809100020264049854d007200a464c8dc931023402048c039264a0242059c4a10dee14bc592892909e209c2048c0b3019e05f4007912b005234040498c9917520242067d77f0167024c0148b450166033c60794c70211033e37d8029168a0e7404984a10dae44a449489e1159223b40bb911b19320bc43fa854724b24454c1d88b11026329c44383bb176a0b4c9db8211088a10e446d40b3812600a4680817d0bfa003c048cc5b181d022662d80e880eb105c20f8bee80734c9462c8029807202440598093095600a42a480dd114a445408a808906ae090c03a40b3812612ac01c80910052152408e8088812362040448091012600a42a480b31a2e32fc64140b3812605f4007808906ae316c09a4091812600a42a486c70e6e229488a91230e9a0e6c6e498bd304247e42ad87c718ca283c6264089812205dc0c38089007200a40499129019d02260c38089012205dc0498029075e44a40994089812600a42a486c70e6e229489181870166024c01485490d8e1cdc45287c3007202245b64133a74a3282048c1870072024c0148549095602445939063114a02245b683ad2e96033e9d28b4e8123061c04980290a921b1cc408737114a448c04880b3987e32ea048d88102fa5eec17c80e9075606140488fc8807304ec0998039012600a42a486c70e6e22c43be88af0f82229488a818706ae0e6400083bb016644c44f782d3019e027c12d8faa827704cc01c818706ae04de4d482d6826700a401c85610ac605f4670800f030e0d5c35682d68073024c01485490d8e1cdc457877b033a15e42bd847903ba00e40be9032807306740ee9007005204cc0498549033a1b1c39b88af0ef615e437988b10efa0e541dd82d30af611e409b875b0072083c01980e386ce025435d80e280670b5c4738787053223240194137833a07748194133812600a42a486c70e6e22bc3bd85790a3206742bd8165033a501208ec3570645022689198a1022900a604986c7007e022408e817511be34fc0748d2b005213fc654411d807e024c08e8c6f31965dc208ec19d011200fc2558ca9030e07748038381184204740998f2a811300fc0498bc92da222948919115011204dc6959157030e34acc508c6e826f00fc5e486f301664f7c65440b384be5e52044c093179218ac04486c702ea237c69f8d2b012644a4895817718de5ddc65440898802024a01dd141263e09441f186370076138490d845301d6022201dd141263e0944095803a812702cc0c383570276097404984a1026e089c37d8115056a15841189129223619740bb8bb3050e1b5c4f08a5107f60ba41268097087e51c209bc0b3027609742b182b48167024c250854502ee069411381eb0462193409d825d022a45d445e87c9075206dc0da80b3026e05f40ee906683d706941138093141e0c4488d8547225205dc09d825d022a0ea48ba82b5117a1f240db80b32ec211e42d941a58276024c0ee8289223615440d2912904ba04541ce901703d60a1c39482eb2e2107ae09d80930942077412e8115073a405c37d808d12521d6c3a582d7200d04ee144813b012603a436b823503d6089c30382d10dd6085c8948a5102ee0bec2f982310c9a5a043ab41ebaefe024a09dc0932efe024c11382b50abe08c414480e90dae294417d85f2812708d4049813b04ba181c0748288812704ec12e8099047e089c11b8217012607ac1d293ae812708fc1138237042e024c12486f10ab6) (q (ReplayFast.packedGroup 6 0x197c01092970c3a4c3460880e300eb10fc7a040738022026c15f932b2e4d013e02582510765010e00e8043020a013c02cc63f0559013e025801d2e52041c0c64043820e007402580112e4e0adc79d85ad028601f409840098096007407f98950012041cb93801080771ac435b853b00e5008602593430039007e04881b11d9d0076083801f003a401c00fc12500010076000804b00223ec485380090f16264a00dc0110756006c0be812c80370ec4008401987ce3ea47d388968023007c00c801b0022007402c8b1e803b007c13c401180360084008801d00ee05d45828b4916a6056ca27401b80ee05d4010801d00362d24a2788ab0fe600446d14021803e07cc010801f03e6003c11f816506ca096200ec01f003a07cc0078011020e007c00e823f03e6003c379815e803b086401d801d008601dc0ba839f002215340278075027a2bfa03ac03b003a0e7c00f807700224ba41268afc809f502c9e24043873e007c008801915ea502c021401d80322c1c00f824d007601b403b89ff114a448c00e807702ea0354586811b0c922c4c37a86bc80772c6403b8011160a1b241a4803b16c627fc45587f328a207ec0fb801f00ee4b841ca82350f160af201dc24d003f007c1a2817d00ee004400f834500762c142f188ab0fe62c6402781a91691013e03b801f068a00ec0088b051632178c45587f30d9206b4a2881f7115a21c495889210c4612ac10c811722822d8c0fc804f07922da405b85d1119a53741e2866900ea0b74733404f8076007c1a28011160a01dc2f188ab16321b243f9945103ee06b4088914116c6160436a8349114a1cac37a8229257a173c5f783cf2bbe2d4ca96849509ca077438e8ffc807705d403b8623002200ec3648af32dde078445b403b80ee007c1a2817d02ea191431198bf060e229489196ef161a02cc00d401f8022007c0be80d2803f004400c8af500ee1bcc32f8b071352007ca868f028043034c008c01900420234595804f00ee0064010803b164601e400880950b9e05d400c8021011a2cac01d8b2300f201dc4ff88ad10e2543c2d086572e26171c16c86230dae21cc0a898110db602740099564812b0b644ff88ad0d8a0304304952e80770064010808d165601e400886d700ee05d405485cf1182007c16c803b07c25d1ca428b1d07ba07dc36385490bda096c30480950cba26e2054c019004202a42d085e5101e007c03c82d90032008400880770076521458e81f70d8e54bc30485ec81530064010808d165601e400880770cbe00ec58e86c732165b0c00f408d8e9a01e4010801900ee2c1c0e093670d8e16d203cc01900420944595801100ee05d402c8b1f003608640ee80ad1139016602188a5224605d400c855b31422c1a021c07702ea00644ff944f1646093458e4021802201dc10c834502ea077444e854d004205f400981330a820d9c61b81870ddd004636b80431a4a016403c804300ee0064595801b0a5e126425586f702fa077427586d7060a0ecc0e0810103ca404c16b81cd01522fd43bf8e2704e63fdc78f8fd502f2149c103801080f301642a3807703e6539c458877d0cbe1d2cc3d801f072a5caa02cc04300921bec02886bf011901261d981c1270d010e2a3807702ea07740218049003e0b5c096862b110e040445688b110e21df437981f305b25cac43983952bda0542024c9a90032010c58f817500ee2cac4d185511639010e0ee817505f20d14021971f070214ec00781c50b1a05f442384410565010e03b8547003e221c458877d03ba05d413c82d902fa5cac1df80a7072a09ac1a380e305c24fec02140198032007c4d4932500f2012400c801f06ae01dc0e08b1900362c3437497b3026a040c02c8218820701dc6bf864d04c2099203cc3970032007c1ab807907664e1c049c17d04a9012603b86c70d921b14024809315f1012600c801f00f2012434f869b06ae07043058875264a01dc36386c51682006c31c88c1101e2cf4130899b0b9e05845a1409381f62bf203cc019009f26a400f404980ee1b1c36486c516922d8c8a18b04803301dc12f804900322c64926925911620b8c443401980ee05d41cd80190d361a7cbee88a519fa086200cc0770736392445b889502a23ba49c79757114a2c4c88a8a0f003262f2024c049009e07cc007404f84e60d5c16b404980ee05d40248547110e229488a92cf0c560b64456887110e6013a024c17504e60d5c03b804905ae01e203bc15904f20aec03b81b304261bac1cf8d2123c101de99281b305761bac1cf91e1117621c4958821d03de18840ac82850126062413180770b9e23a408141898c42543c2e88103803e186c6ef407782b20be436b81b30576087437a865b03125c4cb8f8209235601dc1a383330e4a040cb5041898dea1b5c47682f90d6a196c1fe9713079608ac0c4409382b20be436b81b305761bac1cf91e1117621c410e81ef0c42191416980931d6e098c2e786f504ba09acbb5838a84bb0ae4158421d8576097410e820903661bac1cf8d0d23c109760ac811d04b909964cd8150843b056415d933d04260d241328219043a1fcca08824d050909960d982bb0dd60e7c8f088bf0efa056499e916d042508760d9839f102e0ee20acc159043a0aec0d9839f076608be0be9386844305f4007421d857609940d9839f1356204c1dd81b30576) (ReplayFast.packedGroup 6 0x3a436b82d70c7e113c22485bd08da086a02ec427032a00040748551225242ec015854517ae066cb13902900c646a405a80c900b9014e29d81fe80970094017900b032a11e4012802f007200040748551047a302c0258445085a20f4029815500c615140c1817f00d61ae43828333077a5c5c01882150516101c067406b8306061400080e90dae1e245fa86e100620004074830505ae09cc09c90311d7a3f8c4f68fd880c71afc35b84a71b420cca025c039004a00bc00080e918b61544605823d032a1b5c068803f0d7e1adc29d8fc300961c84199843500a605a40e8874725a5017629d86b70d7e0004074819d00d6017431a971f22fe006c16f405d800203a462d830900971b5c4da831f03a602940e8403f832a00040748545030a060c2ab87890e120c2201cc039002200bc012803f008a002413c801d26b600240f686bb063900fe004803f003900e600e853b005e009401c89290dee480c007803f86ce402a01cc02f004a00cc00e80110202316c90183b3008900be019802f003a14ec0438009002605f41538255110209b416b815c805f000407486d7004a1544019847902fa004c01c84fd008202640178b77032a1c5c380803f041e060c1de825500b9010627e801302fa000407486d722522944020943507fe531404781b7022a0b42020c17d0e2e14cc29882a7052a0aaa01cc03302fa04cc23c80390dee5f0c15682a70e2e0aaa01cc033002605f400080e90dae00942a8847900722ddc0ca87170e02083c3e1803f03060ef4062805c807f04cc85d802b202a0bd416b844f05225c5a01cc099002605f40178373030a068c031402f82fa0954063402580021544019804103ba51ac0748e21005e00e40be8013007e06fc85d8545202a0ccc35b94db038600940d1403f80261544a358e2100020774074919509fa024c16b91a912621ae40e14039805e01042a8946b1c4200040ee80e9013206748ca8479009613f403e853b1b1a03c401f86b90dea04b4042947923520ccc0f8828b0072010e0218efc810b039c0768502807f1b5c4728723007e02140738315053e04b203ece21000203a436b85450d6e037c1b480e103ad012e00081dd01d21b5c0ce946b232a06fc01585450d6e5a2406f808501ce012c00d824907ca0b7a017c1dd0aa2527c017802d004e236202bcc890592311c0dc8cd0808300cc23c803b0942077489481bb2e3500ee2a8803b047a4b6a01dc003094200040ee9129030605fc07481bb032a223c96d8fdd0dae00c437b851717d6354416f976704fa0b1a019c479007600ccc4081dc80671bec1288345041644a401984293102002436b8011201a069a019c6fb068a002436b820f225250f4ba68eaf3102015c041808100f60a3c423875b017e04a4019403f8dae051435a403b807662041a280090dae1bcc2a2801103ba30ac4d480d7034d00ee128809d068a11e435886b7094e12a40ec9881003a360c29d845101421132007c0450021000600782790001003e000800f075608ec007c00f00020d1401f803b06b62aea01dc03f002215740ee807d2095003e007803b04f600fc03e80010942544c3208010801f003c03e80b30001003e311803f00fa00ec000808d155e348c00788b10efa316c0208a81317244ac008408d8002188c01f807d016222dc3bc8d2303ce030c160800e80fb00ec0be4079974201e4004807d12ca0774a9f83af00ed01f69a3800880f3077407681e32a7e51e40b591a90d72570c03bc3c1061e5d6200cc019112e3e8427990fe80eb1afc29e407380120b5c0a5406d87420e741334023802200749d5804505da480c9ad87e1113500361a280090de61b5c006825100ea0d140088001004601b4185807900ee0bc46228ac7312e311a036c345187203d403940238c460d1437986bd05e201e461c839901ea602c01186c50cbe5b0c03640798c461534a6c8077114a30cc88a80a280ef188c23d85611c0501d61a282d504a20034008839904d20a0c08c80739352008a006c6f304a20d1403995ed072a01d4000873f05b21ab4006407584a20d140398c39002226a406580f5007d01ce128834500220b54356802301ea0a9200fc01f0d090176491893080b30b5c8d4401d8a8a128450581dd0022429402e856703ba004400e80af00b101760ee80111282054c0d5405982fa07d202ac1571ee9007e00f80911ee9013e31f96f08087010c2b9846a80873e5c8378ef921023fb484d403d861217ea01dc3450001008601087271dfe00f4007402192c2072487580211dfe0154757402192c2072487581c7141a077c757803d2015005601d801500360674118906710c2429200ad3290076052400a8355004201640254021804200ec0a4801506aa03ac144805d28f2224450f838101e5008601d8149002a0d54ca584410086012c010801a8097076c3a54043887e0ab201dd94b0076004c91d848b090e20f4021843f04820eac3568170808748ec50f81e90022419c852819f2756224201dc0130862122c41e86ad063900861019066803b06840e980108013012c0ee8009020e012c00e80110962023c3004009820e012c00e8011001226bc3c597268013013c00e804b0002041c004803b002201cc0109727056e6254162810b0c3a402c7548c1100e90086025801d020e00040048073009e010c754803b0442))) (q (ReplayFast.packedGroup 6 0x640bd401d8006007400f81af034a274a00fc00b05ae00241a986d7000600740b78191002a01e403b832f002205b452880991122211c21c825903d607f200ec003001605b416b801500f200241a98081126246a4039811d04e201dc15681690b82075200dc333051646a200cc6f7028e50f2008c0170766005c00a801901fe62549e5801f0021006600b83b30036005c0088019003e1e2c00488fb003a0df47ff8f1f1eea0c7c0238fd50046015477880d904720082011c01500064cbc157829905ad00860f2878b00060b4c13a9494803b005c0e0401b802a005c0088019003e62540868009012e000c0ae825505ad006600a80172e52000c8068105252e480c99580830136006416b81350532300c09d84051ae900660808017800609e200ac00302da000c0898258801f000c150400d842e24ca005c00304a9001e1b2826105ad00161288003800a005404c800b0d6e001c07486d7060a000c006817d002e003c190831f136a0064bde947901de009480f4019a44611142208227080e40ec053871d08fe25dc7e18f831fb24104796986b008e08e48aa400f801a000c00280e90016001c0be8017002a1afc8149689086a132426283331c42003c91140178d7e005c81496890992043c02681210665005e190810f2f7a013200ac4a10015003e002819d0006003414b87470036073c0b4814f005a009c85f917f01f608f2005c0030a89001e00286f3068a003416b80e90dae000c015820f0c7e23bc32f861c800b0074001c00d000a1d340be8003002207749d583a12035000e002874d02fa003c00680e9000e02640058015000641ac80784312e0e03ac1c0883d0079000e0df953f00063f740914015802a00143a6817d0016001c50f8098802b00143a6817d01d200340a2800b0dae003c00a926b01f900560c282d7008a3cd2005c007013203a4002874d02fa003c0068551030a0b5c31f8015028a006402280210016005c22740218dae10e407793b700ca078a00cc1771d5e10e4825986b0ab6324c49a8c52802b15440c28029000a1d340be800d047a4b6c81d800d05ae10c43568108801702640c2818f037603c400c85b708e2015a003c0e9000a1d340be8c5b0019001600a800d000e002c0be8021004600c400881dd03820d842a69041208e0a6c819935b03da0012018c00d000e05f40444023801a001c0be802280430084011c08927564e1a010c26700da0e5c0088185049d001e0068007002a05f4010824f004601b40c2801080470d9c0c293868043001c00a828104ce094c0be800f02ee00341ab80ab0fea0b5c40691150ef61f24409826104660ee41dd8011068e0b4c18480210046406c02f80f1232a1652011c1bf03963e0c828904b0bf613cc16185590a8e1874116857f08f25bfa00ac0150019001e0068007002b0d1409b400782fa008c311800d29b222c43be88af0f82229488a854d001e05dc0cc8197006a00c40ce80e9060a061401982d7072a06fc73881cb0e7e0ee47c180071dda425c82582d305b60d1c19880f713ba0054aee811f1f7245643cc87f5196246b43c285d9209900ce006802302fa00c431194d9114a44540c282d70066003416b80e90c46536445787c102ee15340cc809f02fa003c078946b0326140c037805b066500ce0c2817720961ab400ac0150fea06f463440318022077490180388047003404c88df004600c44d493ab045d00c64d4836080470b5c177834502fa31cc1ce9386802b62b40c0400f801a00541b383452c0605f40308023273e03a4c33800e80470034b01814d002a0d140be87272d1201841b380d70dee008c018854d0066061400883a1270d00c60069603029a00541a2817d2d12035c37b872700c20d9c04c88df03ba27cc14390ea80470034b01814d002a0d140be968901ae1bd437b831d0dae1c9c030836706d60444018809903ba008a018c34502fa00c4a738033006e0834167825705b2081201bc177056a22dc3df81968067088c133825305b2017c0538247235a09fc9b1403182ee22bc3e08196802b003416b89a9001a580c00486d7029a05f401b8061009201c404c817d01fe287c01880cd002a063a018c2d702fa026450f8009065200c414982ad03a900c6130818f0882258a00ac14911c5003600683450441003600a800d00120c5c0188220801b0884019801531024f2c008800d073a3ffc0b3808a806700540b582210de64c9441c40318de61af41924015802a26a41104015802a08841a280090062004c03a91a8802b088401986f3002a400411095c303b900561108345001210fc00a86bf05fa088437985450062481c1a2801b0eb606746014031868a321c0189320802b0d1400486d70de646a40288013136a00549904045af7a0bd201fc5070a0a03440294039a7560112018c19d003500be15380db055500a601280010aa211e4017803901d21b5c0148eaf031e0d0c25091290dee5c6c8d383ff18b60804be1872300a61c7cae383f523760d4418a883d2aaa36cc03f8066805311e4012802f00720004074804b084e017401883c70052402a018d60f00a500a62138551000203a462d819b181608f40bf853b030a065401f8031005202f442d83332622013c10a4029800203a41fc8427033a1b04382831900c6075490e86d7043600a42de801b17f60a7446d40638002) (q (ReplayFast.packedGroup 4 0x5d648d4826f05ad008e00180e500fe03e2010c011001a006400e8099000e00540058f30800f007c00a81cb000d007e0048003003e045412297590665007e004800303e2084409f4007800605b400482cb302604b400380c7235206d4bac401d80121b5c00a80030dee5314391818b02f200740e48d54803b000c00486d7298a1bdc39181b702f2084400597f504ed00660068011001600544b08ba101e246e40f180ef017606740048003003246a4bac8211098e01fc0214019800608d416b400d8022003400a800b061200642ab853b25aa089200cc011007a0032008c1dd0021003600491a905f617ec2a8800923520bf400a82fb0d7e0cb400580030306155c01492d50a720064433801d0e2e003410f83f6803b0024196800b23521afc00a82fb0aae4b5429c818300520064093917b007e13ac00190b3003a11040178040803b0024859800302660c1422783032d3a286c7fa8eb11fb63dcc19e806902821ff200cc43900764002005c009002a000c040835300160b5c00c8931235209c410b82fd2eb205cc00881830779006600e801500f6002cb3a82d700120d4c04086d7000603fc0b5816f02c604ac0c88011003214ec14d8183013202e442382a90872219c12194c1042a3a3200cc00906a6002c16b816b02de1b5c00181910022) (ReplayFast.packedGroup 2 0x400b8015000603fc0059325025d000e00280070012000c0b6800b0266004c06e824b052900260028007001e0022003c003001a001c00883c1036e5d62008c00900360162003c003001a007c11b80110032007404c800b0012001c010802304ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41132 : (runProg 6 (evenMask 217) (s41132,get4 s41132 0) p41132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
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
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h87 h91 h96 h102 h109 h111 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s41132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R (R Z7447 u16 16) u30 30),(R u1 Z4 1)⟩,⟨Z888,(R Z4668 u112 112),Z888,Z888⟩,⟨Z1808,Z5363,Z1808,Z1808⟩,⟨(R u53 Z2723 53),Z6402,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3799,Z7654,(R u68 Z171 68)⟩,⟨Z1104,(R (R Z4812 u78 78) u91 91),Z1104,Z1104⟩,⟨(R Z2052 u38 38),(R Z5504 u91 91),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2899,(R Z6662 u111 111),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z421 65),(R Z4062 u91 91),(R (R Z7831 u64 64) u111 111),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z4948,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z5785,Z2219,Z2219⟩,⟨(R u124 Z3084 124),(R Z7015 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z639,(R Z4355 u91 91),Z639,Z639⟩,⟨Z1531,(R Z5091 u91 91),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6110 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R Z7200 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7463 u16 16),(R u65 Z25 65)⟩,⟨(R Z940 u23 23),Z4718,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1838 4),(R Z5399 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),Z6470,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z230,Z3866,Z7703,Z230⟩,⟨Z1124,(R Z4857 u78 78),Z1124,Z1124⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5555,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2920 57),(R Z6764 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z462,Z4119,Z462,Z462⟩,⟨Z1326,(R Z4972 u112 112),Z1326,Z1326⟩,⟨Z2253,(R Z5842 u112 112),Z2253,Z2253⟩,⟨(R u124 Z3100 124),(R Z7074 u16 16),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z717,Z4405,Z717,Z717⟩,⟨(R u32 Z1563 32),Z5114,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2600,Z6186,Z2600,Z2600⟩,⟨Z3412,(R Z7277 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3696,(R (R Z7482 u16 16) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R Z4750 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1965 102),(R Z5429 u91 91),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2806,(R Z6541 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u87 Z315 87),Z3935,(R Z7744 u30 30),(R u87 Z315 87)⟩,⟨(R u87 Z1172 87),(R (R Z4885 u78 78) u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2159,(R Z5710 u112 112),Z2159,Z2159⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z6847 u30 30) u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z517,Z4186,Z517,Z517⟩,⟨Z1363,Z5015,Z1363,Z1363⟩,⟨(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),Z5954,(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125)⟩,⟨Z3199,Z7126,Z3199,Z3199⟩⟩,⟨⟨Z736,Z4546,Z736,Z736⟩,⟨Z1659,Z5163,Z1659,Z1659⟩,⟨Z2649,Z6258,Z2649,Z2649⟩,⟨Z3456,(R Z7305 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3757,Z7567,(R u4 Z155 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4789 u78 78),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1998,(R Z5475 u91 91),Z1998,Z1998⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6594,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4014 u78 78),(R Z7781 u64 64),(R u68 Z365 68)⟩,⟨(R u87 Z1209 87),Z4910,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2184,Z5749,Z2184,Z2184⟩,⟨(R u121 Z2981 121),(R Z6939 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4306,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1473,Z5045,Z1473,Z1473⟩,⟨Z2410,Z6022,Z2410,Z2410⟩,⟨(R (R Z3260 u111 111) u125 125),Z7163,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4594 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u102 Z1750 102),(R Z5317 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2692 u60 60),(R (R Z6338 u16 16) u111 111),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3506,(R (R Z7420 u16 16) u111 111),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R (R Z7451 u16 16) u30 30),(R u1 Z11 1)⟩,⟨Z897,Z4676,Z897,Z897⟩,⟨Z1816,Z5373,Z1816,Z1816⟩,⟨(R u53 Z2729 53),Z6418,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z175,Z3826,(R Z7666 u64 64),Z175⟩,⟨Z1110,(R (R Z4819 u78 78) u112 112),Z1110,Z1110⟩,⟨(R u102 Z2059 102),Z5533,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2903,(R Z6678 u111 111),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z428 65),Z4084,(R Z7842 u64 64),(R u65 Z428 65)⟩,⟨Z1291,(R Z4955 u91 91),Z1291,Z1291⟩,⟨Z2230,(R Z5798 u112 112),Z2230,Z2230⟩,⟨(R u124 Z3088 124),(R Z7030 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4366 u91 91),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5096 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6129 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R Z7247 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R (R Z7467 u16 16) u64 64),(R u65 Z29 65)⟩,⟨(R u87 Z950 87),(R Z4733 u78 78),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1854 68),Z5408,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),(R Z6493 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z254 u38 38),Z3875,Z7710,(R Z254 u38 38)⟩,⟨Z1128,(R Z4863 u78 78),Z1128,Z1128⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5568 u112 112),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2928 57),(R (R Z6783 u16 16) u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z476,Z4134,Z476,Z476⟩,⟨Z1331,Z4977,Z1331,Z1331⟩,⟨(R Z2267 u60 60),(R Z5848 u112 112),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3104 124),(R Z7078 u16 16),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z721,Z4414,Z721,Z721⟩,⟨Z1572,Z5142,Z1572,Z1572⟩,⟨Z2606,Z6202,Z2606,Z2606⟩,⟨Z3418,(R (R Z7291 u64 64) u111 111),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3718,(R (R Z7486 u16 16) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4757 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1970 102),(R (R Z5457 u91 91) u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2817 53),(R Z6550 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z322,(R Z3978 u78 78),(R (R Z7751 u30 30) u111 111),Z322⟩,⟨(R u87 Z1177 87),(R Z4890 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2166,Z5719,Z2166,Z2166⟩,⟨(R u57 Z2953 57),(R Z6883 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z532,Z4270,Z532,Z532⟩,⟨(R u32 Z1395 32),Z5020,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2360,(R Z5970 u16 16),Z2360,Z2360⟩,⟨(R Z3206 u125 125),(R Z7132 u30 30),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z743,Z4556,Z743,Z743⟩,⟨(R u65 Z1694 65),(R Z5174 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R Z6294 u16 16),Z2661,Z2661⟩,⟨Z3465,(R Z7369 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3762,(R Z7587 u64 64),(R u68 Z159 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4794 u78 78),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2010,(R Z5480 u91 91),Z2010,Z2010⟩,⟨(R Z2881 u64 64),Z6610,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4026 u78 78),(R Z7790 u64 64),(R u68 Z372 68)⟩,⟨(R u87 Z1218 87),Z4915,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2188,Z5759,Z2188,Z2188⟩,⟨(R u57 Z3011 57),(R (R Z6943 u16 16) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4326 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1478,Z5050,Z1478,Z1478⟩,⟨Z2420,Z6038,Z2420,Z2420⟩,⟨Z3292,(R Z7172 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u65 Z840 65),Z4606,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R Z5322 u91 91),Z1782,Z1782⟩,⟨Z2699,Z6354,Z2699,Z2699⟩,⟨Z3534,(R Z7426 u16 16),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7455 u16 16),(R u1 Z15 1)⟩,⟨Z908,Z4691,Z908,Z908⟩,⟨(R u4 Z1825 4),Z5380,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),Z6442,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3832,(R Z7684 u64 64),(R u65 Z202 65)⟩,⟨Z1116,(R Z4824 u78 78),Z1116,Z1116⟩,⟨(R u102 Z2072 102),Z5541,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2907,(R Z6698 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z440,(R Z4096 u112 112),Z440,Z440⟩,⟨(R Z1313 u30 30),(R Z4960 u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2238 u111 111),Z5807,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3092 124),(R Z7052 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z661,Z4388,Z661,Z661⟩,⟨(R Z1551 u78 78),(R Z5101 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2560,Z6142,Z2560,Z2560⟩,⟨Z3375,(R Z7253 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R (R Z7473 u16 16) u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z4740 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z5417,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6506,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3879,(R Z7729 u64 64),(R Z275 u78 78)⟩,⟨(R u87 Z1160 87),(R (R Z4869 u78 78) u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2143,Z5576,Z2143,Z2143⟩,⟨(R u121 Z2933 121),(R Z6787 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z490,Z4165,Z490,Z490⟩,⟨Z1337,(R Z5005 u112 112),Z1337,Z1337⟩,⟨(R u124 Z2276 124),Z5856,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3158,Z7084,Z3158,Z3158⟩⟩,⟨⟨Z725,Z4518,Z725,Z725⟩,⟨(R u87 Z1599 87),(R Z5150 u112 112),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2611,(R Z6222 u111 111),Z2611,Z2611⟩,⟨Z3425,(R (R Z7297 u16 16) u30 30),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3726,Z7504,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4762 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z5463 u91 91),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u117 Z2834 117),(R (R Z6558 u30 30) u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z334,(R (R Z3990 u78 78) u91 91),(R (R Z7760 u30 30) u111 111),Z334⟩,⟨(R u87 Z1181 87),(R Z4896 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2175,Z5724,Z2175,Z2175⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6914 u111 111),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4276,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u124 Z1435 124),Z5027,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u109 (R u102 Z2379 102) 109),Z5986,(R u109 (R u102 Z2379 102) 109),(R u109 (R u102 Z2379 102) 109)⟩,⟨(R Z3233 u64 64),(R (R Z7136 u30 30) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z753 u111 111),Z4567,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1734 u38 38),Z5179,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2667,(R (R Z6309 u16 16) u30 30),Z2667,Z2667⟩,⟨Z3493,(R Z7399 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3778,Z7600,(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R (R Z4799 u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R Z5492 u91 91) u112 112),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R Z2885 u64 64),(R Z6626 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4034 u78 78),(R Z7796 u64 64),(R u68 Z379 68)⟩,⟨Z1235,Z4920,Z1235,Z1235⟩,⟨Z2195,(R Z5770 u112 112),Z2195,Z2195⟩,⟨(R u57 Z3015 57),(R Z6970 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4334 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1485,(R Z5073 u91 91),Z1485,Z1485⟩,⟨Z2456,(R Z6061 u30 30),Z2456,Z2456⟩,⟨Z3317,(R Z7191 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z851 65),Z4620,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z5329,Z1790,Z1790⟩,⟨Z2704,Z6366,Z2704,Z2704⟩,⟨Z3563,(R (R Z7431 u16 16) u111 111),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7459 u16 16),(R u65 Z21 65)⟩,⟨Z915,Z4702,Z915,Z915⟩,⟨(R u4 Z1833 4),Z5388,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z6454 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3839,(R (R Z7696 u30 30) u64 64),(R u65 Z213 65)⟩,⟨Z1120,(R (R Z4852 u78 78) u112 112),Z1120,Z1120⟩,⟨(R u121 Z2112 121),Z5547,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2911,(R Z6716 u16 16),Z2911,Z2911⟩⟩,⟨⟨Z453,Z4108,Z453,Z453⟩,⟨Z1319,(R Z4965 u91 91),Z1319,Z1319⟩,⟨Z2242,Z5816,Z2242,Z2242⟩,⟨(R u124 Z3096 124),(R Z7070 u16 16),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4401,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u32 Z1556 32),(R Z5108 u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2582,(R Z6166 u64 64),Z2582,Z2582⟩,⟨Z3385,Z7260,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3689,(R Z7477 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z4745 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1961 102),(R (R Z5424 u91 91) u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2786 117),(R Z6533 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z304 u23 23),Z3883,(R Z7737 u30 30),(R Z304 u23 23)⟩,⟨(R u87 Z1164 87),(R Z4874 u78 78),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2151,Z5582,Z2151,Z2151⟩,⟨(R u121 Z2938 121),(R (R Z6792 u16 16) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z503,Z4172,Z503,Z503⟩,⟨Z1346,Z5010,Z1346,Z1346⟩,⟨(R Z2290 u112 112),Z5865,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7117 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z730 u16 16),Z4530,(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5158 u112 112),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2635,Z6242,Z2635,Z2635⟩,⟨Z3441,(R Z7301 u16 16),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3732,(R Z7526 u30 30),(R u4 Z149 4)⟩,⟨Z1018,(R Z4767 u78 78),Z1018,Z1018⟩,⟨Z1982,(R Z5469 u91 91),Z1982,Z1982⟩,⟨(R u117 Z2844 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3996 u78 78),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u4 Z346 4)⟩,⟨(R u32 Z1197 32),(R Z4903 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2180,(R Z5737 u112 112),Z2180,Z2180⟩,⟨(R u121 Z2977 121),(R Z6934 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4290,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1469 u30 30),(R Z5038 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2406,Z6002,Z2406,Z2406⟩,⟨Z3244,Z7150,Z3244,Z3244⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4582,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1738 u38 38),Z5186,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2678,(R Z6322 u16 16),Z2678,Z2678⟩,⟨Z3500,(R (R Z7410 u16 16) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3793,(R Z7620 u111 111),(R u68 Z167 68)⟩,⟨(R Z1098 u30 30),(R (R Z4807 u78 78) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R Z5497 u91 91),Z2030,Z2030⟩,⟨Z2894,Z6646,Z2894,Z2894⟩⟩,⟨⟨(R u1 Z392 1),(R Z4048 u78 78),(R Z7820 u111 111),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z4942,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z5778,Z2210,Z2210⟩,⟨(R u121 Z3036 121),Z7003,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z602,(R Z4350 u91 91),Z602,Z602⟩,⟨(R Z1496 u125 125),Z5084,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6078,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3331,(R Z7196 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z879,(R Z4656 u112 112),Z879,Z879⟩,⟨Z1799,Z5335,Z1799,Z1799⟩,⟨(R u124 Z2710 124),Z6382,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3574,(R Z7440 u16 16),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R (R Z7448 u16 16) u30 30),(R u1 Z5 1)⟩,⟨Z889,(R Z4670 u112 112),Z889,Z889⟩,⟨Z1813,Z5364,Z1813,Z1813⟩,⟨(R u53 Z2724 53),Z6406,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3800,Z7655,(R u68 Z172 68)⟩,⟨Z1105,(R Z4815 u78 78),Z1105,Z1105⟩,⟨(R Z2053 u38 38),(R Z5505 u91 91),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2900,Z6666,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z422 65),(R Z4064 u91 91),(R Z7832 u64 64),(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),Z4950,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2223,Z5788,Z2223,Z2223⟩,⟨(R u124 Z3085 124),(R Z7021 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4356 u91 91),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1533,(R Z5092 u91 91),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6114,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,(R (R Z7201 u16 16) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7464 u16 16),(R u65 Z26 65)⟩,⟨Z941,Z4720,Z941,Z941⟩,⟨(R u68 Z1848 68),(R Z5401 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z6474,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z250 u38 38),Z3868,(R Z7704 u64 64),(R Z250 u38 38)⟩,⟨Z1125,(R Z4858 u78 78),Z1125,Z1125⟩,⟨(R u121 Z2123 121),Z5558,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R Z6778 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z464,Z4120,Z464,Z464⟩,⟨Z1328,Z4973,Z1328,Z1328⟩,⟨Z2255,(R Z5843 u112 112),Z2255,Z2255⟩,⟨(R u124 Z3101 124),(R Z7075 u16 16),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z718,Z4406,Z718,Z718⟩,⟨Z1565,Z5138,Z1565,Z1565⟩,⟨Z2601,Z6190,Z2601,Z2601⟩,⟨Z3413,(R Z7280 u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3707,(R (R Z7483 u16 16) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z4752 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z1966 102),(R Z5430 u91 91),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2807 53),(R Z6542 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z316,(R Z3974 u78 78),(R (R Z7747 u30 30) u64 64),Z316⟩,⟨(R u87 Z1173 87),(R (R Z4887 u78 78) u112 112),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2161,Z5715,Z2161,Z2161⟩,⟨Z2946,(R Z6855 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z518,Z4188,Z518,Z518⟩,⟨Z1364,Z5016,Z1364,Z1364⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),Z5958,(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,⟨Z3200,(R Z7127 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z737,Z4548,Z737,Z737⟩,⟨(R u1 Z1663 1),Z5164,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6262,Z2658,Z2658⟩,⟨Z3458,(R (R Z7306 u16 16) u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3758,Z7576,(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R Z4790 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2001,(R Z5476 u91 91),Z2001,Z2001⟩,⟨Z2859,(R Z6598 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z366 68),(R Z4016 u78 78),(R Z7784 u111 111),(R u68 Z366 68)⟩,⟨(R u87 Z1211 87),Z4911,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2185,Z5752,Z2185,Z2185⟩,⟨(R u121 Z2982 121),(R Z6940 u16 16),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4310,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1474,Z5046,Z1474,Z1474⟩,⟨Z2411,(R Z6026 u64 64),Z2411,Z2411⟩,⟨(R (R Z3261 u111 111) u125 125),Z7168,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4596 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u102 Z1755 102),(R Z5318 u91 91),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2693,(R Z6342 u16 16),Z2693,Z2693⟩,⟨Z3527,(R (R Z7422 u16 16) u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R (R (R Z7452 u16 16) u30 30) u64 64),(R u1 Z12 1)⟩,⟨Z899,Z4678,Z899,Z899⟩,⟨Z1817,(R Z5375 u112 112),Z1817,Z1817⟩,⟨(R u53 Z2732 53),Z6422,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3827,(R Z7672 u64 64),(R u1 Z176 1)⟩,⟨Z1113,(R Z4820 u78 78),Z1113,Z1113⟩,⟨(R u102 Z2060 102),(R Z5535 u112 112),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2904,Z6682,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z430 65),Z4086,(R (R Z7847 u64 64) u111 111),(R u65 Z430 65)⟩,⟨Z1302,(R Z4956 u91 91),Z1302,Z1302⟩,⟨Z2235,(R Z5800 u112 112),Z2235,Z2235⟩,⟨(R u124 Z3089 124),(R (R Z7035 u64 64) u111 111),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4368 u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1548 u96 96),(R Z5097 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6130 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R Z7248 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7470 u16 16),(R u65 Z30 65)⟩,⟨(R u87 Z956 87),(R Z4735 u78 78),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1857 68),Z5411,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),(R Z6494 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u102 Z258 102),Z3876,(R Z7720 u111 111),(R u102 Z258 102)⟩,⟨(R u87 Z1156 87),(R Z4864 u78 78),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2136,(R Z5570 u112 112),Z2136,Z2136⟩,⟨(R u57 Z2929 57),(R Z6784 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z482,Z4149,Z482,Z482⟩,⟨Z1334,Z4978,Z1334,Z1334⟩,⟨(R Z2268 u60 60),(R Z5849 u112 112),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7079 u16 16) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z722,Z4418,Z722,Z722⟩,⟨(R u87 Z1593 87),Z5144,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2607,Z6206,Z2607,Z2607⟩,⟨Z3420,(R Z7292 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,(R (R (R Z7487 u16 16) u64 64) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4758 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z5458 u91 91),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u53 Z2818 53),(R Z6553 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u87 Z323 87),(R Z3980 u78 78),(R (R Z7753 u30 30) u64 64),(R u87 Z323 87)⟩,⟨(R u87 Z1178 87),(R Z4892 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2171,Z5720,Z2171,Z2171⟩,⟨(R u57 Z2954 57),(R Z6886 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4273,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1396,(R Z5022 u112 112),Z1396,Z1396⟩,⟨Z2361,Z5974,Z2361,Z2361⟩,⟨(R Z3209 u125 125),(R Z7133 u30 30),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z745,(R Z4562 u112 112),Z745,Z745⟩,⟨(R u65 Z1700 65),(R Z5176 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,(R Z6298 u16 16),Z2663,Z2663⟩,⟨Z3488,(R Z7387 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,(R Z7595 u30 30),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4795 u78 78),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2013,(R (R Z5488 u91 91) u112 112),Z2013,Z2013⟩,⟨Z2882,Z6614,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z373 68),(R Z4028 u78 78),(R Z7791 u111 111),(R u68 Z373 68)⟩,⟨Z1221,Z4916,Z1221,Z1221⟩,⟨Z2189,Z5760,Z2189,Z2189⟩,⟨(R u57 Z3012 57),(R Z6944 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4328 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1479,Z5052,Z1479,Z1479⟩,⟨Z2421,(R Z6042 u16 16),Z2421,Z2421⟩,⟨(R u124 Z3295 124),(R Z7173 u16 16),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4608,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5323 u91 91),Z1787,Z1787⟩,⟨(R u124 Z2700 124),Z6358,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3547,(R Z7427 u16 16),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3614,(R Z7456 u16 16),(R u1 Z17 1)⟩,⟨Z911,Z4692,Z911,Z911⟩,⟨(R u4 Z1827 4),Z5381,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z6446 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3833,(R (R Z7686 u64 64) u111 111),(R u65 Z206 65)⟩,⟨Z1117,(R Z4825 u78 78),Z1117,Z1117⟩,⟨(R Z2081 u112 112),Z5542,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2908,(R Z6702 u111 111),Z2908,Z2908⟩⟩,⟨⟨Z446,Z4100,Z446,Z446⟩,⟨Z1315,(R Z4961 u91 91),Z1315,Z1315⟩,⟨Z2239,Z5809,Z2239,Z2239⟩,⟨(R u124 Z3093 124),(R Z7053 u16 16),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z670,(R Z4394 u112 112),Z670,Z670⟩,⟨(R (R Z1552 u78 78) u96 96),Z5104,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2575,Z6146,Z2575,Z2575⟩,⟨Z3376,(R (R Z7254 u30 30) u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R Z7474 u16 16),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R Z4741 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),(R Z5420 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2783 117),Z6510,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z281,Z3880,(R Z7732 u64 64),Z281⟩,⟨(R u87 Z1161 87),(R Z4870 u78 78),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2145,Z5577,Z2145,Z2145⟩,⟨(R u121 Z2934 121),(R Z6788 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4166,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1338,Z5006,Z1338,Z1338⟩,⟨(R u124 Z2278 124),Z5859,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3179 u64 64),(R Z7085 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z726 u16 16),Z4520,(R Z726 u16 16),(R Z726 u16 16)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5151,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2613,Z6226,Z2613,Z2613⟩,⟨Z3427,(R Z7298 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3727,Z7508,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4763 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5464 u91 91),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u117 Z2835 117),(R Z6561 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3991 u78 78) u91 91),(R (R Z7762 u30 30) u64 64),(R u4 Z335 4)⟩,⟨Z1182,(R Z4897 u78 78),Z1182,Z1182⟩,⟨Z2176,(R Z5733 u112 112),Z2176,Z2176⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6916 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z545 u91 91),Z4278,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u124 Z1436 124),Z5028,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u109 Z2380 109),(R Z5989 u30 30),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨(R Z3234 u64 64),Z7141,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z754 u111 111),Z4570,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1735 u38 38),Z5181,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2669,(R (R Z6310 u16 16) u30 30),Z2669,Z2669⟩,⟨Z3495,(R (R Z7401 u16 16) u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3780,(R Z7602 u111 111),(R u68 Z164 68)⟩,⟨Z1076,(R (R Z4802 u78 78) u91 91),Z1076,Z1076⟩,⟨(R Z2026 u101 101),(R (R Z5493 u91 91) u112 112),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2890,Z6630,Z2890,Z2890⟩⟩,⟨⟨Z384,(R Z4036 u78 78),Z7806,Z384⟩,⟨(R u57 Z1239 57),(R Z4937 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z5772 u112 112),Z2196,Z2196⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6981 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4342 u91 91) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1487,Z5074,Z1487,Z1487⟩,⟨Z2459,Z6066,Z2459,Z2459⟩,⟨Z3319,(R (R Z7192 u16 16) u30 30),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z854 65),(R Z4650 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5330,Z1791,Z1791⟩,⟨(R u124 Z2706 124),Z6370,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3566,(R (R Z7433 u16 16) u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R (R Z7460 u16 16) u64 64),(R u65 Z22 65)⟩,⟨Z916,Z4706,Z916,Z916⟩,⟨(R u4 Z1834 4),Z5389,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z6458,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3841,Z7699,(R u65 Z218 65)⟩,⟨Z1121,(R Z4853 u78 78),Z1121,Z1121⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5550,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2914 57),(R Z6733 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z456,Z4114,Z456,Z456⟩,⟨Z1320,Z4968,Z1320,Z1320⟩,⟨Z2243,(R Z5838 u112 112),Z2243,Z2243⟩,⟨(R u124 Z3097 124),(R Z7071 u16 16),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4402,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u32 Z1557 32),Z5109,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2583,Z6170,Z2583,Z2583⟩,⟨Z3386,(R Z7262 u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3690,(R (R Z7478 u16 16) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R Z4746 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1962 102),(R Z5425 u91 91),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6534 u30 30),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R Z306 u23 23),Z3884,(R (R Z7738 u30 30) u111 111),(R Z306 u23 23)⟩,⟨(R u87 Z1165 87),(R Z4875 u78 78),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2154,Z5583,Z2154,Z2154⟩,⟨(R u121 Z2942 121),(R Z6828 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z512,Z4174,Z512,Z512⟩,⟨Z1347,Z5011,Z1347,Z1347⟩,⟨(R u109 Z2328 109),Z5868,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3183 u30 30),Z7120,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z732,Z4534,Z732,Z732⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5159,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2639,Z6246,Z2639,Z2639⟩,⟨Z3445,(R Z7302 u16 16),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3753,(R (R Z7530 u30 30) u64 64),(R u4 Z152 4)⟩,⟨Z1023,(R (R Z4784 u78 78) u91 91),Z1023,Z1023⟩,⟨Z1984,(R Z5471 u91 91),Z1984,Z1984⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6570,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4008 u78 78),(R (R Z7768 u30 30) u64 64),(R u4 Z347 4)⟩,⟨(R u32 Z1200 32),Z4905,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2181,Z5743,Z2181,Z2181⟩,⟨(R u121 Z2978 121),(R Z6935 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4291,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1470 u30 30),(R Z5040 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2407,Z6006,Z2407,Z2407⟩,⟨Z3246,(R Z7151 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4584,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u102 Z1743 102),Z5188,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2689,(R Z6326 u16 16),Z2689,Z2689⟩,⟨Z3501,(R (R Z7413 u16 16) u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3794,Z7641,(R u68 Z168 68)⟩,⟨(R Z1100 u30 30),(R (R Z4808 u78 78) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2038,(R Z5498 u91 91),Z2038,Z2038⟩,⟨Z2895,(R Z6650 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z398 1),Z4050,(R Z7822 u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z4945 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z5779,Z2212,Z2212⟩,⟨(R u121 Z3037 121),Z7004,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4352 u91 91),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1497 u125 125),Z5086,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6090 u111 111),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3337,(R Z7197 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z882,(R Z4658 u112 112),Z882,Z882⟩,⟨Z1802,Z5336,Z1802,Z1802⟩,⟨Z2715,Z6386,Z2715,Z2715⟩,⟨Z3575,(R (R Z7441 u16 16) u111 111),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R (R Z7449 u16 16) u30 30),(R u1 Z8 1)⟩,⟨Z890,(R Z4672 u112 112),Z890,Z890⟩,⟨Z1814,(R Z5366 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2725 53),(R Z6409 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3806,(R Z7657 u111 111),(R u68 Z173 68)⟩,⟨Z1107,(R Z4816 u78 78),Z1107,Z1107⟩,⟨(R Z2056 u38 38),(R Z5508 u91 91),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2901,(R Z6670 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z424 65),Z4080,(R Z7834 u111 111),(R u65 Z424 65)⟩,⟨Z1288,Z4951,Z1288,Z1288⟩,⟨Z2224,(R Z5796 u112 112),Z2224,Z2224⟩,⟨(R u124 Z3086 124),(R Z7026 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4362 u91 91),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1535,(R Z5093 u91 91),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6118,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,(R Z7226 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R (R Z7465 u16 16) u111 111),(R u65 Z27 65)⟩,⟨(R Z942 u23 23),Z4730,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1851 68),(R Z5402 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),Z6486,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z251 u38 38),Z3873,Z7707,(R Z251 u38 38)⟩,⟨Z1126,(R Z4859 u78 78),Z1126,Z1126⟩,⟨(R u121 Z2125 121),(R Z5566 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R Z6779 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z466,Z4126,Z466,Z466⟩,⟨Z1329,Z4974,Z1329,Z1329⟩,⟨Z2264,(R Z5845 u112 112),Z2264,Z2264⟩,⟨(R u124 Z3102 124),(R Z7076 u16 16),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z719,Z4407,Z719,Z719⟩,⟨Z1566,Z5139,Z1566,Z1566⟩,⟨Z2602,(R Z6193 u30 30),Z2602,Z2602⟩,⟨Z3415,(R Z7282 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3710,(R Z7484 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4753 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1968 102),(R Z5454 u91 91),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2808 53),(R Z6545 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u87 Z317 87),(R Z3976 u78 78),(R Z7749 u30 30),(R u87 Z317 87)⟩,⟨(R u87 Z1175 87),(R (R Z4888 u78 78) u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2163,Z5716,Z2163,Z2163⟩,⟨(R u57 Z2951 57),(R Z6873 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z523,(R Z4254 u91 91),Z523,Z523⟩,⟨Z1367,Z5017,Z1367,Z1367⟩,⟨(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),Z5962,(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125)⟩,⟨Z3203,(R Z7128 u30 30),Z3203,Z3203⟩⟩,⟨⟨Z739,Z4552,Z739,Z739⟩,⟨(R u1 Z1668 1),(R Z5172 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2659,Z6286,Z2659,Z2659⟩,⟨Z3460,(R Z7342 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3759,(R Z7577 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R (R Z4792 u78 78) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2002,(R Z5477 u91 91),Z2002,Z2002⟩,⟨Z2878,Z6602,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4022 u78 78) u112 112),Z7785,(R u68 Z367 68)⟩,⟨(R u87 Z1212 87),Z4912,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2186,(R Z5754 u112 112),Z2186,Z2186⟩,⟨Z2999,(R Z6941 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z577 68),Z4312,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1475,Z5047,Z1475,Z1475⟩,⟨Z2418,Z6030,Z2418,Z2418⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7169 u64 64),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z811,Z4598,Z811,Z811⟩,⟨Z1762,(R (R Z5320 u91 91) u112 112),Z1762,Z1762⟩,⟨(R u124 Z2694 124),(R (R Z6346 u16 16) u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3528,(R (R Z7424 u16 16) u30 30),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,(R Z7453 u16 16),(R u1 Z13 1)⟩,⟨Z901,Z4686,Z901,Z901⟩,⟨Z1818,Z5377,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6426,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3829,(R Z7677 u64 64),(R u1 Z180 1)⟩,⟨Z1114,(R Z4821 u78 78),Z1114,Z1114⟩,⟨Z2066,Z5537,Z2066,Z2066⟩,⟨Z2905,(R Z6686 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z431 65),Z4088,(R (R Z7852 u64 64) u111 111),(R u65 Z431 65)⟩,⟨(R Z1310 u30 30),(R Z4957 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2236 u111 111),(R Z5801 u112 112),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3090 124),(R Z7036 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z657,Z4378,Z657,Z657⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5098 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6134,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,(R Z7250 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R (R Z7471 u16 16) u111 111),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R (R Z4736 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),Z5413,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),Z6498,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u102 Z264 102),Z3877,Z7723,(R u102 Z264 102)⟩,⟨(R u87 Z1157 87),(R Z4866 u78 78),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2138,(R Z5571 u112 112),Z2138,Z2138⟩,⟨(R u121 Z2930 121),(R Z6785 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4150,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1335,Z5002,Z1335,Z1335⟩,⟨Z2270,(R Z5852 u112 112),Z2270,Z2270⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7081 u16 16) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z723,Z4420,Z723,Z723⟩,⟨(R u87 Z1594 87),Z5147,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2608,Z6210,Z2608,Z2608⟩,⟨Z3422,(R Z7294 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3722,(R (R Z7488 u16 16) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4759 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5460 u91 91),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u53 Z2820 53),(R Z6554 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u87 Z327 87),(R Z3986 u78 78),(R (R Z7758 u30 30) u64 64),(R u87 Z327 87)⟩,⟨(R u87 Z1179 87),(R Z4893 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2173,Z5721,Z2173,Z2173⟩,⟨(R u57 Z2955 57),(R Z6900 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z541,Z4274,Z541,Z541⟩,⟨(R u32 Z1400 32),Z5023,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2364,Z5978,Z2364,Z2364⟩,⟨Z3211,(R (R Z7134 u30 30) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z748,(R Z4564 u112 112),Z748,Z748⟩,⟨(R Z1706 u101 101),(R Z5177 u112 112),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2665,(R Z6302 u16 16),Z2665,Z2665⟩,⟨Z3489,(R Z7394 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3775,(R (R Z7596 u30 30) u64 64),(R u68 Z161 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4797 u78 78),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2022,(R (R Z5489 u91 91) u112 112),Z2022,Z2022⟩,⟨(R Z2883 u64 64),(R Z6618 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4030 u78 78),(R Z7793 u64 64),(R u68 Z377 68)⟩,⟨Z1224,Z4917,Z1224,Z1224⟩,⟨Z2190,(R Z5768 u112 112),Z2190,Z2190⟩,⟨(R u57 Z3013 57),(R (R Z6945 u16 16) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4330 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1481,Z5053,Z1481,Z1481⟩,⟨(R Z2423 u45 45),Z6054,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R u124 Z3301 124),(R Z7189 u16 16),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4614,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5325 u91 91),Z1788,Z1788⟩,⟨(R u124 Z2701 124),(R Z6361 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3550,(R Z7428 u16 16),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7457 u16 16),(R u1 Z18 1)⟩,⟨Z913,Z4694,Z913,Z913⟩,⟨(R u4 Z1828 4),(R Z5383 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z6450,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3835,(R Z7687 u64 64),(R u65 Z207 65)⟩,⟨Z1118,(R Z4849 u78 78),Z1118,Z1118⟩,⟨Z2083,(R Z5544 u112 112),Z2083,Z2083⟩,⟨Z2909,(R (R Z6706 u64 64) u111 111),Z2909,Z2909⟩⟩,⟨⟨Z447,Z4104,Z447,Z447⟩,⟨Z1316,(R Z4962 u91 91),Z1316,Z1316⟩,⟨(R Z2240 u111 111),Z5812,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3094 124),(R Z7067 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4396 u112 112),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1553,Z5105,Z1553,Z1553⟩,⟨Z2576,Z6150,Z2576,Z2576⟩,⟨Z3382,(R (R Z7256 u30 30) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R Z7475 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z4742 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R Z5421 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2784 117),Z6526,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z302 u23 23),Z3881,(R Z7733 u30 30),(R Z302 u23 23)⟩,⟨(R u87 Z1162 87),(R Z4871 u78 78),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2147,Z5579,Z2147,Z2147⟩,⟨(R u121 Z2936 121),(R Z6789 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4167,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1339,Z5007,Z1339,Z1339⟩,⟨(R u124 Z2282 124),Z5862,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7093,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z728 u16 16),(R Z4526 u112 112),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u32 Z1611 32),Z5153,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2623,(R Z6234 u16 16),Z2623,Z2623⟩,⟨Z3428,(R Z7299 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3729,(R Z7511 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),(R Z4764 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,(R (R Z5466 u91 91) u112 112),Z1977,Z1977⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6562 u30 30),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3992 u78 78) u91 91),(R (R Z7763 u30 30) u111 111),(R u4 Z340 4)⟩,⟨Z1195,(R Z4899 u78 78),Z1195,Z1195⟩,⟨Z2177,(R Z5734 u112 112),Z2177,Z2177⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6917 u16 16),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z546,Z4280,Z546,Z546⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5036 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u109 (R u102 Z2382 102) 109),Z5994,(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,⟨(R Z3235 u64 64),(R Z7142 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z756 u111 111),Z4574,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1736,Z5182,Z1736,Z1736⟩,⟨Z2670,(R Z6314 u16 16),Z2670,Z2670⟩,⟨Z3496,(R Z7402 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,(R Z7604 u64 64),(R u68 Z165 68)⟩,⟨Z1088,(R (R Z4804 u78 78) u91 91),Z1088,Z1088⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z5494 u91 91),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z2892,Z6634,Z2892,Z2892⟩⟩,⟨⟨Z387,(R Z4044 u78 78),(R Z7807 u64 64),Z387⟩,⟨(R u57 Z1242 57),Z4938,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z5773 u112 112),Z2198,Z2198⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6991 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4344 u91 91) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1490,Z5077,Z1490,Z1490⟩,⟨Z2465,Z6070,Z2465,Z2465⟩,⟨Z3325,(R Z7193 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z859,(R Z4651 u112 112),Z859,Z859⟩,⟨Z1793,Z5331,Z1793,Z1793⟩,⟨(R u124 Z2707 124),Z6374,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3568,(R (R Z7434 u16 16) u30 30),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7461 u16 16),(R u65 Z23 65)⟩,⟨Z917,Z4708,Z917,Z917⟩,⟨(R u4 Z1836 4),(R Z5397 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z6462,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩⟩,⟨⟨(R Z225 u101 101),Z3854,Z7700,(R Z225 u101 101)⟩,⟨Z1122,(R Z4854 u78 78),Z1122,Z1122⟩,⟨(R u121 Z2117 121),(R Z5552 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2917 57),(R Z6747 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,⟨Z1322,Z4969,Z1322,Z1322⟩,⟨Z2247,(R Z5839 u112 112),Z2247,Z2247⟩,⟨(R u124 Z3098 124),(R (R Z7072 u16 16) u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z705,Z4403,Z705,Z705⟩,⟨(R u32 Z1559 32),Z5110,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2585,(R Z6174 u16 16),Z2585,Z2585⟩,⟨Z3388,(R Z7264 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3691,(R Z7479 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z4747 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z1963 102),(R Z5426 u91 91),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2788 117),(R Z6537 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z307 u23 23),Z3885,(R (R Z7740 u30 30) u64 64),(R Z307 u23 23)⟩,⟨(R u87 Z1166 87),(R (R Z4883 u78 78) u112 112),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2156,Z5586,Z2156,Z2156⟩,⟨(R u121 Z2943 121),Z6831,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z514,Z4175,Z514,Z514⟩,⟨Z1349,Z5012,Z1349,Z1349⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),Z5871,(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7123,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z733,Z4536,Z733,Z733⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5160,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2645,Z6250,Z2645,Z2645⟩,⟨Z3446,(R Z7303 u16 16),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3754,(R Z7538 u64 64),(R u4 Z153 4)⟩,⟨(R u53 Z1030 53),(R Z4785 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1986,(R Z5472 u91 91),Z1986,Z1986⟩,⟨(R u117 Z2846 117),Z6578,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4010 u78 78),(R Z7775 u64 64),(R u4 Z353 4)⟩,⟨(R u32 Z1202 32),(R Z4906 u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2182,Z5746,Z2182,Z2182⟩,⟨(R u121 Z2979 121),(R (R Z6936 u16 16) u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4294,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1471 u30 30),(R Z5041 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2408,Z6010,Z2408,Z2408⟩,⟨(R (R Z3258 u111 111) u125 125),Z7159,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4586,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u102 Z1744 102),Z5189,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2690 u60 60),(R Z6330 u16 16),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3503,(R Z7414 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3795,(R Z7642 u64 64),(R u68 Z169 68)⟩,⟨(R Z1102 u30 30),(R (R Z4809 u78 78) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2047,(R Z5499 u91 91),Z2047,Z2047⟩,⟨Z2896,Z6654,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z415 65),Z4052,(R Z7824 u111 111),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z4946,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z5782,Z2215,Z2215⟩,⟨(R u121 Z3039 121),(R Z7006 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z637,(R Z4353 u91 91),Z637,Z637⟩,⟨(R Z1498 u125 125),Z5087,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6098 u64 64),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3339,(R Z7198 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z885,(R Z4660 u112 112),Z885,Z885⟩,⟨Z1803,Z5338,Z1803,Z1803⟩,⟨(R u53 Z2721 53),Z6394,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3581,(R (R Z7443 u16 16) u64 64),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R (R (R Z7450 u16 16) u30 30) u111 111),(R u1 Z9 1)⟩,⟨Z895,Z4674,Z895,Z895⟩,⟨Z1815,Z5372,Z1815,Z1815⟩,⟨(R u53 Z2726 53),(R Z6410 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3823,(R Z7659 u64 64),(R u68 Z174 68)⟩,⟨Z1108,(R Z4817 u78 78),Z1108,Z1108⟩,⟨(R u102 Z2057 102),Z5532,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2902,Z6674,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z427 65),Z4082,(R (R Z7841 u64 64) u111 111),(R u65 Z427 65)⟩,⟨Z1290,(R Z4952 u91 91),Z1290,Z1290⟩,⟨Z2225,(R Z5797 u112 112),Z2225,Z2225⟩,⟨(R u124 Z3087 124),(R Z7028 u111 111),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4364 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1544,(R (R Z5095 u91 91) u112 112),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6122,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,(R Z7237 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7466 u16 16),(R u65 Z28 65)⟩,⟨Z947,Z4732,Z947,Z947⟩,⟨(R u68 Z1853 68),Z5407,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),(R Z6490 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z253 u38 38),Z3874,Z7708,(R Z253 u38 38)⟩,⟨Z1127,(R (R Z4861 u78 78) u112 112),Z1127,Z1127⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5567 u112 112),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2927 57),(R Z6781 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z470,(R Z4130 u91 91),Z470,Z470⟩,⟨Z1330,Z4975,Z1330,Z1330⟩,⟨(R Z2266 u60 60),(R Z5846 u112 112),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3103 124),(R Z7077 u16 16),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z720,Z4408,Z720,Z720⟩,⟨Z1569,(R Z5141 u112 112),Z1569,Z1569⟩,⟨Z2605,(R Z6194 u30 30),Z2605,Z2605⟩,⟨Z3417,(R Z7286 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3715,(R (R Z7485 u16 16) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4754 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1969 102),(R Z5455 u91 91),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2809 53),(R Z6549 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u87 Z321 87),(R Z3977 u78 78),(R Z7750 u30 30),(R u87 Z321 87)⟩,⟨(R u87 Z1176 87),(R Z4889 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2164,(R Z5718 u112 112),Z2164,Z2164⟩,⟨(R u57 Z2952 57),(R Z6880 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z526,Z4258,Z526,Z526⟩,⟨Z1394,Z5019,Z1394,Z1394⟩,⟨Z2348,Z5966,Z2348,Z2348⟩,⟨(R Z3205 u125 125),(R Z7129 u30 30),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z742,Z4554,Z742,Z742⟩,⟨(R u65 Z1689 65),(R Z5173 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R Z6290 u64 64),Z2660,Z2660⟩,⟨Z3462,(R (R Z7361 u30 30) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3760,Z7586,(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R Z4793 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2009,(R Z5479 u91 91),Z2009,Z2009⟩,⟨(R Z2880 u64 64),Z6606,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4024 u78 78) u112 112),(R Z7786 u64 64),(R u68 Z371 68)⟩,⟨(R u87 Z1215 87),(R Z4914 u112 112),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2187,Z5757,Z2187,Z2187⟩,⟨(R u57 Z3010 57),(R Z6942 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4314 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,Z5049,Z1476,Z1476⟩,⟨Z2419,Z6034,Z2419,Z2419⟩,⟨(R u124 Z3291 124),(R (R Z7171 u64 64) u111 111),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4602,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5321 u91 91),Z1765,Z1765⟩,⟨(R u124 Z2697 124),Z6350,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3531,(R Z7425 u16 16),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R Z7454 u16 16),(R u1 Z14 1)⟩,⟨Z905,Z4690,Z905,Z905⟩,⟨(R u4 Z1822 4),Z5378,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z6430,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3830,(R Z7681 u64 64),(R u1 Z186 1)⟩,⟨Z1115,(R Z4822 u78 78),Z1115,Z1115⟩,⟨(R u102 Z2068 102),Z5538,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2906,Z6694,Z2906,Z2906⟩⟩,⟨⟨Z436,(R Z4094 u112 112),Z436,Z436⟩,⟨(R Z1311 u30 30),(R (R Z4959 u91 91) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2237 u111 111),Z5802,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3091 124),(R Z7038 u16 16),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z659,Z4382,Z659,Z659⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5100 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6138,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,(R Z7252 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z7472 u16 16),(R u65 Z32 65)⟩,⟨Z970,(R Z4737 u78 78),Z970,Z970⟩,⟨(R u68 Z1860 68),Z5414,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),Z6502,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u102 Z270 102),Z3878,Z7728,(R u102 Z270 102)⟩,⟨(R u87 Z1158 87),(R Z4867 u78 78),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2141,Z5572,Z2141,Z2141⟩,⟨(R u121 Z2932 121),(R Z6786 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4151,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1336,Z5003,Z1336,Z1336⟩,⟨(R u124 Z2271 124),Z5853,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7083,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z724,Z4514,Z724,Z724⟩,⟨Z1595,Z5148,Z1595,Z1595⟩,⟨Z2610,Z6214,Z2610,Z2610⟩,⟨Z3424,(R Z7295 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3725,(R Z7502 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4761 u78 78) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z5462 u91 91),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u117 Z2833 117),(R (R Z6557 u30 30) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z329,(R Z3988 u78 78),(R Z7759 u30 30),Z329⟩,⟨(R u87 Z1180 87),(R Z4894 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2174,Z5723,Z2174,Z2174⟩,⟨(R u57 Z2956 57),(R Z6902 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4275,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1418 u60 60),Z5025,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2367,Z5982,Z2367,Z2367⟩,⟨(R Z3232 u64 64),(R Z7135 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z752,Z4566,Z752,Z752⟩,⟨Z1712,Z5178,Z1712,Z1712⟩,⟨Z2666,(R Z6306 u16 16),Z2666,Z2666⟩,⟨Z3491,(R Z7397 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3776,Z7599,(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R Z4798 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R Z5490 u91 91) u112 112),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R Z2884 u64 64),Z6622,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4032 u78 78),(R (R Z7795 u64 64) u111 111),(R u68 Z378 68)⟩,⟨(R Z1234 u96 96),Z4919,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,(R Z5769 u112 112),Z2194,Z2194⟩,⟨(R u57 Z3014 57),(R Z6958 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4332 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1484,Z5056,Z1484,Z1484⟩,⟨Z2455,Z6058,Z2455,Z2455⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7190 u16 16),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z849 65),Z4618,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z5326 u91 91),Z1789,Z1789⟩,⟨(R u124 Z2703 124),(R Z6362 u30 30),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3551,(R Z7430 u16 16),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R (R Z7458 u16 16) u111 111),(R u65 Z20 65)⟩,⟨Z914,Z4696,Z914,Z914⟩,⟨(R u4 Z1831 4),Z5386,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),(R Z6453 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3837,(R Z7695 u30 30),(R u65 Z212 65)⟩,⟨Z1119,(R Z4850 u78 78),Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z5546,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2910,(R Z6710 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z452,Z4106,Z452,Z452⟩,⟨Z1317,(R Z4964 u91 91),Z1317,Z1317⟩,⟨(R Z2241 u111 111),Z5813,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3095 124),(R Z7068 u16 16),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4398,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u32 Z1554 32),Z5106,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2581,Z6162,Z2581,Z2581⟩,⟨Z3384,Z7259,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,(R (R Z7476 u16 16) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4744 u78 78) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1887 53),(R Z5422 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z6530 u64 64),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z303,Z3882,(R Z7736 u30 30),Z303⟩,⟨(R u87 Z1163 87),(R Z4872 u78 78),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2149,Z5580,Z2149,Z2149⟩,⟨(R u121 Z2937 121),(R (R Z6790 u16 16) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,Z4170,Z493,Z493⟩,⟨Z1340,Z5008,Z1340,Z1340⟩,⟨(R u124 Z2284 124),Z5864,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7094 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z729 u16 16),(R Z4528 u112 112),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5156,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2634,Z6238,Z2634,Z2634⟩,⟨Z3430,(R Z7300 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3730,Z7514,(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R Z4766 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1978,(R Z5467 u91 91),Z1978,Z1978⟩,⟨(R u117 Z2843 117),(R (R Z6565 u30 30) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3994 u78 78),(R (R Z7765 u30 30) u64 64),(R u4 Z341 4)⟩,⟨(R u32 Z1196 32),(R Z4900 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2178,(R Z5736 u112 112),Z2178,Z2178⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6933 u16 16),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4286 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,(R Z5037 u112 112),Z1447,Z1447⟩,⟨(R u102 Z2391 102),Z5998,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3237,(R Z7144 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z757 u111 111),Z4576,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1737 u38 38),Z5183,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2672,(R Z6318 u16 16),Z2672,Z2672⟩,⟨Z3498,(R Z7407 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3789,(R Z7615 u111 111),(R u68 Z166 68)⟩,⟨(R Z1097 u30 30),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z5495 u91 91),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z2893,(R Z6642 u111 111),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z389 1),(R Z4046 u78 78),(R Z7817 u64 64),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z4941,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z5775,Z2207,Z2207⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7000 u30 30) u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z599,(R Z4346 u91 91),Z599,Z599⟩,⟨(R Z1495 u125 125),Z5082,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2475 u64 64),Z6074,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3327,(R Z7195 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z864,(R Z4654 u112 112),Z864,Z864⟩,⟨Z1796,(R Z5333 u112 112),Z1796,Z1796⟩,⟨(R u124 Z2709 124),Z6378,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3570,(R Z7435 u16 16),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7462 u16 16),(R u65 Z24 65)⟩,⟨(R Z938 u23 23),Z4714,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1837 4),(R Z5398 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z6466,Z2753,Z2753⟩⟩,⟨⟨Z228,Z3861,(R Z7702 u111 111),Z228⟩,⟨Z1123,(R Z4855 u78 78),Z1123,Z1123⟩,⟨(R u121 Z2119 121),Z5554,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2918 57),(R Z6749 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z461,Z4118,Z461,Z461⟩,⟨Z1325,Z4970,Z1325,Z1325⟩,⟨Z2249,(R Z5841 u112 112),Z2249,Z2249⟩,⟨(R u124 Z3099 124),(R Z7073 u16 16),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z716,Z4404,Z716,Z716⟩,⟨(R u32 Z1560 32),Z5111,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2598,Z6182,Z2598,Z2598⟩,⟨Z3390,(R Z7275 u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3692,(R (R Z7480 u16 16) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z4749 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1964 102),(R Z5427 u91 91),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6538 u30 30),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨Z311,Z3886,(R Z7743 u30 30),Z311⟩,⟨(R u87 Z1169 87),(R (R Z4884 u78 78) u112 112),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2157,Z5708,Z2157,Z2157⟩,⟨(R u121 Z2944 121),(R Z6838 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z515,Z4182,Z515,Z515⟩,⟨Z1358,(R Z5014 u112 112),Z1358,Z1358⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z5935,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3197,Z7124,Z3197,Z3197⟩⟩,⟨⟨Z734,Z4540,Z734,Z734⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5161,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2647,(R Z6253 u30 30),Z2647,Z2647⟩,⟨Z3452,(R (R Z7304 u16 16) u111 111),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,(R Z7566 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R Z4788 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1995,(R (R Z5474 u91 91) u112 112),Z1995,Z1995⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6589 u111 111),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4012 u78 78),(R Z7779 u111 111),(R u68 Z361 68)⟩,⟨(R Z1205 u23 23),Z4907,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2183,Z5748,Z2183,Z2183⟩,⟨(R u121 Z2980 121),(R Z6937 u16 16),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4298,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1472 u30 30),Z5043,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2409,(R Z6018 u111 111),Z2409,Z2409⟩,⟨(R Z3259 u125 125),(R Z7162 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4588,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u102 Z1749 102),Z5192,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2691 u60 60),(R Z6334 u16 16),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3505,(R Z7419 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3797,(R (R Z7651 u30 30) u64 64),(R u68 Z170 68)⟩,⟨Z1103,(R (R Z4811 u78 78) u91 91),Z1103,Z1103⟩,⟨Z2050,(R Z5502 u91 91),Z2050,Z2050⟩,⟨Z2898,Z6658,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z418 65),Z4060,(R Z7826 u64 64),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z4947,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z5784,Z2217,Z2217⟩,⟨(R u124 Z3083 124),(R Z7008 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4354 u91 91),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1499 u125 125),(R Z5088 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6106,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3341,(R (R Z7199 u16 16) u111 111),Z3341,Z3341⟩⟩,⟨⟨Z887,(R Z4666 u112 112),Z887,Z887⟩,⟨Z1805,Z5339,Z1805,Z1805⟩,⟨(R u53 Z2722 53),(R Z6398 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3582,(R (R Z7444 u16 16) u30 30),Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41132 ok41132)
