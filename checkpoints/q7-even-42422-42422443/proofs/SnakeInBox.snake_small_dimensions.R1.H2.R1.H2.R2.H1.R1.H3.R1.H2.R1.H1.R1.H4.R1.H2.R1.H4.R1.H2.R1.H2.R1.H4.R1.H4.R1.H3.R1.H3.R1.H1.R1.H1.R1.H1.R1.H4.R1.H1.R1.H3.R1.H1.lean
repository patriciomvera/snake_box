import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s18838 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1022413883174158368) (lf 155659) (lf 155659)) (node (lf 8781505959233624260750) (lf 846759199626461206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14832836769) (lf 3473717)) (node (node (lf 3288473613) (lf 1022438074846249028) (lf 3288473613) (lf 3288473613)) (node (lf 4228243487) (lf 1153022670817132582) (lf 4228243487) (lf 4228243487)) (lf 1941613) (lf 3375485)) (node (node (lf 4228128799) (lf 1153022669072302092) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 1153040264614051902) (lf 1679437) (lf 1679437)) (lf 2056371) (lf 138555109113976)) (node (node (lf 7046832169) (lf 1153003977911222292) (lf 7046832169) (lf 7046832169)) (lf 1098999269854576788) (lf 141304358953199) (lf 9150548944137946316878))) (node (node (node (lf 1384593) (lf 1022413883442593828) (lf 1384593) (lf 1384593)) (node (lf 12550824083) (lf 1153049058022850582) (lf 12550824083) (lf 12550824083)) (lf 130307766132933) (lf 3375437)) (node (node (lf 12013707411) (lf 17181728848) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 8560145030894435418160) (lf 1613893) (lf 1613893)) (lf 15906676909) (lf 125354929586206)) (node (node (lf 52231030431759) (lf 666610816484802574) (lf 52231030431759) (lf 52231030431759)) (node (lf 1062970472097415308) (lf 1153049061244076102) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007269) (lf 9150548917749667250206)) (node (node (lf 11745468587) (lf 828743700665794580) (lf 11745468587) (lf 11745468587)) (lf 1108004270018969750) (lf 17249018097) (lf 124803965763596))) (node (node (node (lf 1206988890464952330) (lf 1022418282294476848) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 12416516248) (lf 8560118000500578123808) (lf 12416516248) (lf 12416516248)) (lf 136905372803301) (lf 3391835)) (node (node (lf 117657945956498) (lf 639588119208902668) (lf 117657945956498) (lf 117657945956498)) (node (lf 117661570236615) (lf 846777890384609336) (lf 117661570236615) (lf 117661570236615)) (lf 17114718415) (lf 1966192)) (node (node (lf 1297054836638023696) (lf 6936714440123032567822) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 62127843418185) (lf 141303956054201) (lf 7896134307331279798330)) (node (node (lf 103915460059277) (lf 140747421122580) (lf 103915460059277) (lf 103915460059277)) (lf 16711884953) (lf 3162383) (lf 124804099981326))) (node (node (node (lf 113810124972175) (lf 140752723574840) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548349) (lf 8560280130087163756576) (lf 1548349) (lf 1548349)) (lf 909355) (lf 3391851)) (node (node (lf 12416393367) (lf 6789122472035066576908) (lf 12416393367) (lf 12416393367)) (node (lf 14564270277) (lf 1153040264211398712) (lf 14564270277) (lf 14564270277)) (lf 1153054011731837104) (lf 136353267253326)) (node (node (lf 125355601207458) (lf 855762000834707470) (lf 125355601207458) (lf 125355601207458)) (lf 14564352197) (lf 68727329235005) (lf 136355548954736)) (node (node (lf 1433647) (lf 738672807629848598) (lf 1433647) (lf 1433647)) (lf 1810637) (lf 3244315) (lf 140754333892628)))) (node (node (node (node (lf 1597579) (lf 1130507970812559392) (lf 1597579) (lf 1597579)) (node (lf 11216124826914795094032) (lf 855766398881218582) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 14765719712) (lf 3391803)) (node (node (lf 5436219409) (lf 140754334285892) (lf 5436219409) (lf 5436219409)) (node (lf 140200551866543) (lf 140748629082150) (lf 140200551866543) (lf 140200551866543)) (lf 7584194605) (lf 3473789)) (node (node (lf 52229017165847) (lf 1153029266142167052) (lf 52229017165847) (lf 52229017165847)) (node (lf 51132458639373) (lf 1153049060707205182) (lf 51132458639373) (lf 51132458639373)) (lf 9224480056518695862450) (lf 102265185058846)) (node (node (lf 12416524455) (lf 8117288049742616723476) (lf 12416524455) (lf 12416524455)) (lf 52232775721031) (lf 1153061709118619886) (lf 9372062995410194464846))) (node (node (node (lf 1646761) (lf 1022425978070679588) (lf 1646761) (lf 1646761)) (node (lf 4093943829) (lf 6494001599448057430048) (lf 4093943829) (lf 4093943829)) (lf 9003074085041039229092) (lf 3211601)) (node (node (lf 945853788350218387) (lf 140752723837016) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 15369543875) (lf 1153029268558086192) (lf 15369543875) (lf 15369543875)) (lf 925807) (lf 131952938975276)) (node (node (lf 105014031999119) (lf 6936651389728249266190) (lf 105014031999119) (lf 105014031999119)) (node (lf 52232238784527) (lf 17180639312) (lf 52232238784527) (lf 52232238784527)) (lf 2039929) (lf 7896134299634698403884)) (node (node (lf 12550791339) (lf 1153022669609173012) (lf 12550791339) (lf 12550791339)) (lf 1549304248486395928) (lf 3383707) (lf 1022398488803180558))) (node (node (node (lf 112711552835723) (lf 1022438073504071728) (lf 112711552835723) (lf 112711552835723)) (node (lf 136351858360472) (lf 1153024869437767712) (lf 136351858360472) (lf 136351858360472)) (lf 136905372803273) (lf 3342685)) (node (node (lf 1677910037) (lf 8559955859918876213260) (lf 1677910037) (lf 1677910037)) (node (lf 5436416071) (lf 1153025970560024632) (lf 5436416071) (lf 5436416071)) (lf 1974385) (lf 113263388508236)) (node (node (lf 88521290481808) (lf 792711605111881742) (lf 88521290481808) (lf 88521290481808)) (lf 12396716465226540187664) (lf 9187586568371679461560) (lf 117661569302606)) (node (node (lf 103915728511117) (lf 1044916484390502420) (lf 103915728511117) (lf 103915728511117)) (lf 104576584825608357357961290) (lf 3326223) (lf 1022405086275698708))) (node (node (node (lf 113811198828687) (lf 1022435875286089788) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107757) (lf 828752496758816804) (lf 8389107757) (lf 8389107757)) (lf 2056429) (lf 3457393)) (node (node (lf 14563877013) (lf 738667310071709708) (lf 14563877013) (lf 14563877013)) (node (lf 6107537483) (lf 1153049060304551992) (lf 6107537483) (lf 6107537483)) (lf 203417839370322) (lf 131955757547606)) (node (node (lf 11275657378) (lf 1044913185855504398) (lf 11275657378) (lf 11275657378)) (lf 16443482329) (lf 14020088513050138345532) (lf 8412643151291691417676)) (node (node (lf 91277957943850287122169894) (lf 792716003158392854) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 69825364451415) (lf 3244321) (lf 1022424877619511318)))) (node (node (node (node (lf 106663500726410) (lf 1022435873407041568) (lf 106663500726410) (lf 106663500726410)) (node (lf 132503030849681) (lf 1044917583902015510) (lf 132503030849681) (lf 132503030849681)) (lf 140752254075040) (lf 3547567)) (node (node (lf 10805715085) (lf 124807858077766) (lf 10805715085) (lf 10805715085)) (node (lf 139650796044446) (lf 7231952435987167510576) (lf 139650796044446) (lf 139650796044446)) (lf 8389500973) (lf 3408255)) (node (node (lf 2080563215) (lf 972854491634925580) (lf 2080563215) (lf 2080563215)) (node (lf 121509793800333) (lf 140750642348100) (lf 121509793800333) (lf 121509793800333)) (lf 8389566565) (lf 119857371365406)) (node (node (lf 15637749925) (lf 8560027921910960783380) (lf 15637749925) (lf 15637749925)) (lf 12617996333166656897094) (lf 1148555360443678910) (lf 1022399588180606988))) (node (node (node (lf 106507) (lf 1044959919126413348) (lf 106507) (lf 106507)) (node (lf 4228325415) (lf 792721500716531744) (lf 4228325415) (lf 4228325415)) (lf 196819964198982) (lf 3342673)) (node (node (lf 10201768082) (lf 140752723869788) (lf 10201768082) (lf 10201768082)) (node (lf 1026932878649893058) (lf 96763332132912) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1040495) (lf 117660227125306)) (node (node (lf 104464343359630) (lf 1153003977508569102) (lf 104464343359630) (lf 104464343359630)) (node (lf 131405532684431) (lf 140752253075548) (lf 131405532684431) (lf 131405532684431)) (lf 1693419988130136120) (lf 119858445107246)) (node (node (lf 26941055082509) (lf 855765298430066708) (lf 26941055082509) (lf 26941055082509)) (lf 16711885015) (lf 3260681) (lf 1022408384407977998))) (node (node (node (lf 918828891648401546) (lf 1022420481854636088) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11585104751533025091626) (lf 1153025968949411872) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1080992018976014504) (lf 3318163)) (node (node (lf 2214797333) (lf 7305586270103599759372) (lf 2214797333) (lf 2214797333)) (node (lf 5973286981) (lf 891813887597920312) (lf 5973286981) (lf 5973286981)) (lf 141303419363561) (lf 131955086458956)) (node (node (lf 12013854883) (lf 6936804512115580141582) (lf 12013854883) (lf 12013854883)) (lf 1794259) (lf 1040507) (lf 131955757547606)) (node (node (lf 130304812884133) (lf 6789122477532624715798) (lf 130304812884133) (lf 130304812884133)) (lf 1126020867820241098) (lf 3277077) (lf 1022418280415428628))) (node (node (node (lf 927837191354318991) (lf 1022424880303865918) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16912982202) (lf 891802891542118436) (lf 16912982202) (lf 16912982202)) (lf 2056431) (lf 3539315)) (node (node (lf 6107389983) (lf 792710505600253964) (lf 6107389983) (lf 6107389983)) (node (lf 14698520779) (lf 140750105477180) (lf 14698520779) (lf 14698520779)) (lf 2007251) (lf 131956025983066)) (node (node (lf 2751782949) (lf 1044913185855619086) (lf 2751782949) (lf 2751782949)) (lf 16443449493) (lf 9445872513900345131228) (lf 8855401037858544992332)) (node (node (lf 105015240155279) (lf 6936804516513626652694) (lf 105015240155279) (lf 105015240155279)) (lf 69825364451359) (lf 3195173) (lf 1022438071759241238)))) (node (node (node (node (lf 335897) (lf 1044959918857977888) (lf 335897) (lf 335897)) (node (lf 1080961229026328720) (lf 8560280124589605617686) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 57731139018789) (lf 3342661)) (node (node (lf 1543675923) (lf 124809065988176) (lf 1543675923) (lf 1543675923)) (node (lf 13356277955) (lf 8560118009296671146032) (lf 13356277955) (lf 13356277955)) (lf 16175177933) (lf 1294366)) (node (node (lf 6375596047) (lf 5903624714399380570126) (lf 6375596047) (lf 6375596047)) (node (lf 990904631520952460) (lf 140750776565830) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712114405) (lf 138549069316126)) (node (node (lf 8560118009301034123428) (lf 8117360107336654782484) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1108004270019068102) (lf 17249067249) (lf 1022424876948422668))) (node (node (node (lf 13624254603) (lf 1022425978204897318) (lf 13624254603) (lf 13624254603)) (node (lf 170428463513638) (lf 1153018272367902752) (lf 170428463513638) (lf 170428463513638)) (lf 8121032805) (lf 3227993)) (node (node (lf 118208171548823) (lf 140753059471464) (lf 118208171548823) (lf 118208171548823)) (node (lf 118211393167559) (lf 990888681353740336) (lf 118211393167559) (lf 118211393167559)) (lf 8523735087) (lf 1687630)) (node (node (lf 1297054836638023696) (lf 720654011073822734) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 130855776895118) (lf 141303956283625) (lf 9150548926545760272430)) (node (node (lf 103915728511147) (lf 8560172037099036901396) (lf 103915728511147) (lf 103915728511147)) (lf 1777865) (lf 3195149) (lf 1022425976594284558))) (node (node (node (lf 43433863667727) (lf 1022435875017654328) (lf 43433863667727) (lf 43433863667727)) (node (lf 1126004373065261234) (lf 8560181050895361425440) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 909421) (lf 3359079)) (node (node (lf 5972959257) (lf 675616916227932172) (lf 5972959257) (lf 5972959257)) (node (lf 7047159881) (lf 101161378644024) (lf 7047159881) (lf 7047159881)) (lf 141303419314353) (lf 117661569302606)) (node (node (lf 125905692565667) (lf 828740403070435342) (lf 125905692565667) (lf 125905692565667)) (lf 14430134467) (lf 2089211) (lf 136354072559706)) (node (node (lf 8707655931444491223180) (lf 8117288050842128351254) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 191321265094732) (lf 3227927) (lf 124804502519828))) (node (node (node (lf 2214731791) (lf 140754334236734) (lf 2214731791) (lf 2214731791)) (node (lf 4228341807) (lf 8560081975002093977638) (lf 4228341807) (lf 4228341807)) (lf 1859755) (lf 3424633)) (node (node (lf 1270064576834289674) (lf 7231952416195958210572) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 13893197963) (lf 1153030369009254462) (lf 13893197963) (lf 13893197963)) (lf 2023635) (lf 131956697071716)) (node (node (lf 3288670245) (lf 6789077440436839301140) (lf 3288670245) (lf 3288670245)) (lf 990910679371776148) (lf 1720444884832075870) (lf 9150611993433217990732)) (node (node (lf 8781505959783715651750) (lf 8117396137233185439766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12913148743045081579550) (lf 3211569) (lf 140752723296278))))) (node (node (node (node (node (lf 548875) (lf 1022418281220735008) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 1153024868766679062) (lf 1450033) (lf 1450033)) (lf 17248788641) (lf 3424567)) (node (node (lf 5435957261) (lf 124807723860036) (lf 5435957261) (lf 5435957261)) (node (lf 8523341871) (lf 855775194034716710) (lf 8523341871) (lf 8523341871)) (lf 7584194661) (lf 3391869)) (node (node (lf 6375612447) (lf 855760901323079692) (lf 6375612447) (lf 6375612447)) (node (lf 51132727140421) (lf 990896377935134782) (lf 51132727140421) (lf 51132727140421)) (lf 1859795) (lf 94568603549726)) (node (node (lf 7046897705) (lf 6493974571253223391252) (lf 7046897705) (lf 7046897705)) (lf 1761367) (lf 141304358953151) (lf 9150566958536455831630))) (node (node (node (lf 1646737) (lf 1022418281489170468) (lf 1646737) (lf 1646737)) (node (lf 4094107685) (lf 6493992592248802672672) (lf 4094107685) (lf 4094107685)) (lf 134705812644005) (lf 3440975)) (node (node (lf 14161191059) (lf 17181925456) (lf 14161191059) (lf 14161191059)) (node (lf 1459208065542299714) (lf 882802289357127728) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 16980484301) (lf 136350046027806)) (node (node (lf 88521357582479) (lf 8559955861018387841038) (lf 88521357582479) (lf 88521357582479)) (node (lf 1695823) (lf 118753564754000) (lf 1695823) (lf 1695823)) (lf 17114800375) (lf 7895990184446622285868)) (node (node (lf 11611234467) (lf 8117396136133673811988) (lf 11611234467) (lf 11611234467)) (lf 1777753) (lf 1157564759124410608) (lf 1044959917515800588))) (node (node (node (lf 1207006482650996746) (lf 1022424879364341808) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 16644513960) (lf 1153022670414479392) (lf 16644513960) (lf 16644513960)) (lf 132506789388489) (lf 3490139)) (node (node (lf 117658348617879) (lf 5534689831825006821388) (lf 117658348617879) (lf 117658348617879)) (node (lf 117661570228418) (lf 846777891324133432) (lf 117661570228418) (lf 117661570228418)) (lf 17114718383) (lf 2031736)) (node (node (lf 158331889188880) (lf 8560027918612425900046) (lf 158331889188880) (lf 158331889188880)) (lf 12396716465226540220488) (lf 136904835801273) (lf 9372062984415078187066)) (node (node (lf 103915728511141) (lf 972858889681436692) (lf 103915728511141) (lf 103915728511141)) (lf 52233044189267) (lf 3211535) (lf 1044959917650018318))) (node (node (node (lf 113811198713999) (lf 140754334187576) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124077) (lf 1044923081460269088) (lf 4094124077) (lf 4094124077)) (lf 13355992209000642461738) (lf 3457387)) (node (node (lf 14563877015) (lf 720652911562194956) (lf 14563877015) (lf 14563877015)) (node (lf 15638012101) (lf 990893079400251448) (lf 15638012101) (lf 15638012101)) (lf 1153054011731804336) (lf 138552290541646)) (node (node (lf 125355869642914) (lf 1153025967741452302) (lf 125355869642914) (lf 125355869642914)) (lf 14564352149) (lf 14020088513050675347548) (lf 138554572243056)) (node (node (lf 34637904994343) (lf 747680006884605974) (lf 34637904994343) (lf 34637904994343)) (lf 2072797) (lf 3277083) (lf 1022405086409916438)))) (node (node (node (node (lf 1335443) (lf 1022424878290599968) (lf 1335443) (lf 1335443)) (node (lf 97318524526761) (lf 8560145016600784257046) (lf 97318524526761) (lf 97318524526761)) (lf 140752254075040) (lf 3440955)) (node (node (lf 9731956877) (lf 124807857963078) (lf 9731956877) (lf 9731956877)) (node (lf 140200551866527) (lf 140748629196838) (lf 140200551866527) (lf 140200551866527)) (lf 8389501029) (lf 3506557)) (node (node (lf 34636831121423) (lf 76972122832908) (lf 34636831121423) (lf 34636831121423)) (node (lf 100344827939109294114947140) (lf 891820483728162884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389599349) (lf 112160789856286)) (node (node (lf 15637749927) (lf 8560009907512451268628) (lf 15637749927) (lf 15637749927)) (lf 52232775720983) (lf 9445881521099734106302) (lf 9150566962934502342742))) (node (node (node (lf 109962438312080) (lf 124805576261668) (lf 109962438312080) (lf 109962438312080)) (node (lf 1387172460931514404) (lf 6789194540624220913696) (lf 1387172460931514404) (lf 1387172460931514404)) (lf 9003056068993060733092) (lf 3244369)) (node (node (lf 1220629) (lf 140754334449752) (lf 1220629) (lf 1220629)) (node (lf 13758963909) (lf 891809488611885104) (lf 13758963909) (lf 13758963909)) (lf 8523751535) (lf 1425454)) (node (node (lf 855771900802154638) (lf 7010438366023221690382) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 52232104501263) (lf 140753058463824) (lf 52232104501263) (lf 52232104501263)) (lf 66527500640313) (lf 9150422825756193669166)) (node (node (lf 12550758563) (lf 846758099175309332) (lf 12550758563) (lf 12550758563)) (lf 1777879) (lf 3178761) (lf 1022399588314824718))) (node (node (node (lf 112711552868493) (lf 1044959919931719728) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 855771895499833376) (lf 1531963) (lf 1531963)) (lf 136905372803241) (lf 3162463)) (node (node (lf 2214797335) (lf 5903633720499123699724) (lf 2214797335) (lf 2214797335)) (node (lf 5973286983) (lf 882806687403638840) (lf 5973286983) (lf 5973286983)) (lf 62129454063665) (lf 117661435084876)) (node (node (lf 2617548835) (lf 792711606051405838) (lf 2617548835) (lf 2617548835)) (lf 12396716465226405969936) (lf 9445854497302006923448) (lf 136353267253326)) (node (node (lf 130304812916909) (lf 140747421237268) (lf 130304812916909) (lf 130304812916909)) (lf 1126020867820241098) (lf 3178773) (lf 1022407285298987028))) (node (node (node (lf 783713206245908618) (lf 1022438074309378108) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 139100906021037) (lf 846766895268331556) (lf 139100906021037) (lf 139100906021037)) (lf 1941707) (lf 3482023)) (node (node (lf 12416458905) (lf 6789194529629104635916) (lf 12416458905) (lf 12416458905)) (node (lf 6107553867) (lf 1153029269363392572) (lf 6107553867) (lf 6107553867)) (lf 2023669) (lf 136353804124246)) (node (node (lf 11678318759) (lf 140747018469390) (lf 11678318759) (lf 11678318759)) (lf 14832836757) (lf 114852565098911132447113276) (lf 8855365009061525962828)) (node (node (lf 97318524510351) (lf 792716004097916950) (lf 97318524510351) (lf 97318524510351)) (lf 52232909938719) (lf 3277089) (lf 1022425977131155478)))) (node (node (node (node (lf 204817) (lf 1022438072430329888) (lf 204817) (lf 204817)) (node (lf 132503030833297) (lf 140747555340310) (lf 132503030833297) (lf 132503030833297)) (lf 1876195) (lf 3195205)) (node (node (lf 11879456909) (lf 1044959921408114758) (lf 11879456909) (lf 11879456909)) (node (lf 1144019321196232862) (lf 828759093828583472) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 7315497005) (lf 3441023)) (node (node (lf 4228112407) (lf 1153042460281896972) (lf 4228112407) (lf 4228112407)) (node (lf 130305886822541) (lf 972885277960503364) (lf 130305886822541) (lf 130305886822541)) (lf 1024117) (lf 125354929586206)) (node (node (lf 12416589993) (lf 1153012774004375572) (lf 12416589993) (lf 12416589993)) (lf 119311441649815) (lf 17249067261) (lf 1022405085738827788))) (node (node (node (lf 122891) (lf 1022413883576811558) (lf 122891) (lf 122891)) (node (lf 4228325399) (lf 8117360113933724549152) (lf 4228325399) (lf 4228325399)) (lf 196819964198950) (lf 3424599)) (node (node (lf 1237015) (lf 127558583386206) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 1044931877553176624) (lf 1630279) (lf 1630279)) (lf 909391) (lf 119859250413626)) (node (node (lf 855771900802154638) (lf 6493974567954688507918) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 130855776895174) (lf 1153049062720471132) (lf 130855776895174) (lf 130855776895174)) (lf 1693419987324829752) (lf 138550143057966)) (node (node (lf 33538393350157) (lf 855765299369590804) (lf 33538393350157) (lf 33538393350157)) (lf 14564384921) (lf 3293449) (lf 1022418280012775438))) (node (node (node (lf 112161729912970) (lf 1022424879901212728) (lf 112161729912970) (lf 112161729912970)) (node (lf 105016045559987) (lf 882793493264105504) (lf 105016045559987) (lf 105016045559987)) (lf 1117020815994978472) (lf 3391845)) (node (node (lf 3825410069) (lf 675616915288408076) (lf 3825410069) (lf 3825410069)) (node (lf 7047028805) (lf 1153030368606601272) (lf 7047028805) (lf 7047028805)) (lf 141303419363505) (lf 136353133035596)) (node (node (lf 1351717) (lf 7010591488410552565774) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 1007707) (lf 136353804124246)) (node (node (lf 130304812884109) (lf 6936696430122569564182) (lf 130304812884109) (lf 130304812884109)) (lf 137453652033738) (lf 3326229) (lf 1022420479438716948))) (node (node (node (lf 927837191354310794) (lf 124807321092158) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 138551150198956) (lf 1044925280483409956) (lf 138551150198956) (lf 138551150198956)) (lf 1958091) (lf 3252619)) (node (node (lf 1270046982769098762) (lf 8117360102938608271372) (lf 1270046982769098762) (lf 1270046982769098762)) (node (lf 13758980235) (lf 1153040264479834172) (lf 13758980235) (lf 13758980235)) (lf 2007219) (lf 136354072559706)) (node (node (lf 3288670247) (lf 140747018584078) (lf 3288670247) (lf 3288670247)) (lf 16443482309) (lf 9445872513900345000124) (lf 8412697194487219961932)) (node (node (lf 105015105904783) (lf 7305739397988488773654) (lf 105015105904783) (lf 105015105904783)) (lf 69825364418639) (lf 3309861) (lf 124804636852246)))) (node (node (node (node (lf 598041) (lf 140752723378208) (lf 598041) (lf 598041)) (node (lf 1080961229026295952) (lf 1153042460952985622) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 13134604257418583777348) (lf 3211591)) (node (node (lf 172051) (lf 124809334456400) (lf 172051) (lf 172051)) (node (lf 13624713411) (lf 846773493277622320) (lf 13624713411) (lf 13624713411)) (lf 16175177901) (lf 112160789856286)) (node (node (lf 6375858207) (lf 6493920524759159963662) (lf 6375858207) (lf 6375858207)) (node (lf 1062962225558880396) (lf 972886377472131142) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2040053) (lf 139648580960286)) (node (node (lf 3154485291) (lf 792714904586289172) (lf 3154485291) (lf 3154485291)) (lf 972895731106496662) (lf 141304224751857) (lf 124803965648908))) (node (node (node (lf 11476787339) (lf 124805710479398) (lf 11476787339) (lf 11476787339)) (node (lf 170428463513622) (lf 828750297735561248) (lf 170428463513622) (lf 170428463513622)) (lf 8121098345) (lf 3277145)) (node (node (lf 118208171532435) (lf 5534662810227242549260) (lf 118208171532435) (lf 118208171532435)) (node (lf 963883583378350274) (lf 1153042462697816112) (lf 963883583378350274) (lf 963883583378350274)) (lf 17114734831) (lf 1753174)) (node (node (lf 1297054836638023696) (lf 720654012013346830) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 130855776862350) (lf 136905641238745) (lf 9372062977818008420398)) (node (node (lf 97318390292621) (lf 8560181044298291658772) (lf 97318390292621) (lf 97318390292621)) (lf 2040025) (lf 3244301) (lf 124804099866638))) (node (node (node (lf 9961448981879765196810) (lf 1022438074040942648) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1126004373065261226) (lf 87967239110688) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 893003) (lf 3408231)) (node (node (lf 5973155865) (lf 8559964867118130970636) (lf 5973155865) (lf 5973155865)) (node (lf 13490512069) (lf 1044936275599687736) (lf 13490512069) (lf 13490512069)) (lf 1153054011731837160) (lf 119860592590926)) (node (node (lf 125905692598437) (lf 1153022669206519822) (lf 125905692598437) (lf 125905692598437)) (lf 14430134419) (lf 2056411) (lf 138553095848026)) (node (node (lf 8707709976289488486540) (lf 720658410059857942) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1810651) (lf 3277079) (lf 1022435872601735188))) (node (node (node (lf 3288473615) (lf 1022425980218163268) (lf 3288473615) (lf 3288473615)) (node (lf 4228341791) (lf 7010591501604692099110) (lf 4228341791) (lf 4228341791)) (lf 2056395) (lf 3449251)) (node (node (lf 1302559) (lf 828739302619283468) (lf 1302559) (lf 1302559)) (node (lf 14698504387) (lf 104459913527358) (lf 14698504387) (lf 14698504387)) (lf 2023603) (lf 136354743648356)) (node (node (lf 3825541157) (lf 675621313334919188) (lf 3825541157) (lf 3825541157)) (lf 1098999269854691476) (lf 1720444884832075838) (lf 8043744299713359953998)) (node (node (lf 8781442908838841073806) (lf 828744801116946454) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12913288357382577569822) (lf 3244337) (lf 140754333909014))))) (node (node (node (node (node (lf 1204363) (lf 1022420480244023328) (lf 1204363) (lf 1204363)) (node (lf 62125695688749) (lf 855766397941694486) (lf 62125695688749) (lf 62125695688749)) (lf 17248755873) (lf 3473719)) (node (node (lf 3288604689) (lf 1044959921273897028) (lf 3288604689) (lf 3288604689)) (node (lf 8523341855) (lf 891803991053746214) (lf 8523341855) (lf 8523341855)) (lf 8389533805) (lf 3416479)) (node (node (lf 18144022421519) (lf 882782498147827724) (lf 18144022421519) (lf 18144022421519)) (node (lf 44535388872717) (lf 1044939574134685758) (lf 44535388872717) (lf 44535388872717)) (lf 1859763) (lf 7895981169550786134046)) (node (node (lf 11342766245) (lf 6789122476433113088020) (lf 11342766245) (lf 11342766245)) (lf 48934106587207) (lf 141304358887615) (lf 8855464089352839921742))) (node (node (node (lf 1384601) (lf 1022420480512458788) (lf 1384601) (lf 1384601)) (node (lf 4094107669) (lf 738678305187987488) (lf 4094107669) (lf 4094107669)) (lf 128108474179749) (lf 3457359)) (node (node (lf 12013723795) (lf 124809066037336) (lf 12013723795) (lf 12013723795)) (node (lf 11953940561512800755778) (lf 8117450194722365145136) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 16980484269) (lf 1409068)) (node (node (lf 105014166282391) (lf 5903633721598635327502) (lf 105014166282391) (lf 105014166282391)) (node (lf 52232238784583) (lf 140752253059152) (lf 52232238784583) (lf 52232238784583)) (lf 16712130775) (lf 117659287601196)) (node (node (lf 12550774955) (lf 828743701605318676) (lf 12550774955) (lf 12550774955)) (lf 1549287205854838808) (lf 3416479) (lf 140752723214348))) (node (node (node (lf 1207006484530069517) (lf 1022425978875985968) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16644513944) (lf 846764696245076000) (lf 16644513944) (lf 16644513944)) (lf 132506789388457) (lf 3178845)) (node (node (lf 117658348609682) (lf 5903624713299868942348) (lf 117658348609682) (lf 117658348609682)) (node (lf 1646665) (lf 855785089639366712) (lf 1646665) (lf 1646665)) (lf 16040714415) (lf 2064508)) (node (node (lf 10805829785) (lf 1153012773601722382) (lf 10805829785) (lf 10805829785)) (lf 12396576851988690042896) (lf 9445854497302812360920) (lf 113263388508236)) (node (node (lf 97318390243469) (lf 990873288190951444) (lf 97318390243469) (lf 97318390243469)) (lf 6376104027) (lf 3244303) (lf 140752723230734))) (node (node (node (lf 96217938911371) (lf 1022424880169648188) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107771) (lf 140748226543648) (lf 8389107771) (lf 8389107771)) (lf 1958125) (lf 3285391)) (node (node (lf 10805780629) (lf 720652912501719052) (lf 10805780629) (lf 10805780629)) (node (lf 15638143177) (lf 1044936275599802424) (lf 15638143177) (lf 15638143177)) (lf 1153054011597586608) (lf 139651802185806)) (node (node (lf 385063) (lf 1153030365788028942) (lf 385063) (lf 385063)) (lf 14832787653) (lf 14020088513050675347516) (lf 138555109113976)) (node (node (lf 26941189316623) (lf 6789194535126662774806) (lf 26941189316623) (lf 26941189316623)) (lf 16980353229) (lf 3178785) (lf 1022418280549646358)))) (node (node (node (node (lf 1597587) (lf 1022425977802244128) (lf 1597587) (lf 1597587)) (node (lf 132503030849709) (lf 1153025968278323222) (lf 132503030849709) (lf 132503030849709)) (lf 17181671584) (lf 3522875)) (node (node (lf 10805715087) (lf 1022435875957178438) (lf 10805715087) (lf 10805715087)) (node (lf 140200551768223) (lf 1153049059096592422) (lf 140200551768223) (lf 140200551768223)) (lf 7315693613) (lf 3359103)) (node (node (lf 52229017165839) (lf 1044912086343876620) (lf 52229017165839) (lf 52229017165839)) (node (lf 112713566560397) (lf 8560181070686570725444) (lf 112713566560397) (lf 112713566560397)) (lf 8121131109) (lf 113260301500446)) (node (node (lf 11879653541) (lf 6789140490831622602772) (lf 11879653541) (lf 11879653541)) (lf 48934106488855) (lf 1153061709118619838) (lf 9372062999808240975958))) (node (node (node (lf 1138699) (lf 1022438072698765348) (lf 1138699) (lf 1138699)) (node (lf 1387172460931514388) (lf 7010555469509138186272) (lf 1387172460931514388) (lf 1387172460931514388)) (lf 9003074083391570215076) (lf 3260753)) (node (node (lf 151734215417874) (lf 124809334472796) (lf 151734215417874) (lf 151734215417874)) (node (lf 15369576645) (lf 1153030368069730352) (lf 15369576645) (lf 15369576645)) (lf 7584211023) (lf 113261375242286)) (node (node (lf 87971601760398) (lf 8117243010447808053262) (lf 87971601760398) (lf 87971601760398)) (node (lf 100949364644900102929465414) (lf 990910671586295896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1693419988130267224) (lf 112161863598126)) (node (node (lf 12550758539) (lf 846758100114833428) (lf 12550758539) (lf 12550758539)) (lf 16711885015) (lf 3211529) (lf 1022405085873045518))) (node (node (node (lf 94567664820362) (lf 140752723509296) (lf 94567664820362) (lf 94567664820362)) (node (lf 4228358203) (lf 855771896439357472) (lf 4228358203) (lf 4228358203)) (lf 1117024664621449416) (lf 3244383)) (node (node (lf 3825410071) (lf 6493929530858903093260) (lf 3825410071) (lf 3825410071)) (node (lf 7047028807) (lf 8117450199120411656248) (lf 7047028807) (lf 7047028807)) (lf 13577312605488510992464) (lf 119860458373196)) (node (node (lf 11208532131) (lf 8560081961807954444302) (lf 11208532131) (lf 11208532131)) (lf 6107619411) (lf 9445854496202495295672) (lf 119861129461846)) (node (node (lf 130304007577741) (lf 1153049057888632852) (lf 130304007577741) (lf 130304007577741)) (lf 137453719216338) (lf 3195157) (lf 1022408384810631188))) (node (node (node (lf 927828394321764490) (lf 1044959920737026108) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685099180) (lf 846766896207855652) (lf 12685099180) (lf 12685099180)) (lf 1941675) (lf 3359091)) (node (node (lf 14563942553) (lf 7010555458514021908492) (lf 14563942553) (lf 14563942553)) (node (lf 13893214411) (lf 1153030368875036732) (lf 13893214411) (lf 13893214411)) (lf 2056437) (lf 138552827412566)) (node (node (lf 11678310562) (lf 972855591146553358) (lf 11678310562) (lf 11678310562)) (lf 16443449541) (lf 141304224653501) (lf 9150512914241415659596)) (node (node (lf 105015240155303) (lf 8560081966206000955414) (lf 105015240155303) (lf 105015240155303)) (lf 69825364451407) (lf 3326241) (lf 124804636737558)))) (node (node (node (node (lf 335889) (lf 124805307940896) (lf 335889) (lf 335889)) (node (lf 797232803100295312) (lf 972859989193064470) (lf 797232803100295312) (lf 797232803100295312)) (lf 1859779) (lf 3227973)) (node (node (lf 11879587985) (lf 140752723689542) (lf 11879587985) (lf 11879587985)) (node (lf 139650795946142) (lf 8117396151526836600880) (lf 139650795946142) (lf 139650795946142)) (lf 16175177957) (lf 3473791)) (node (node (lf 6375596055) (lf 140746884366348) (lf 6375596055) (lf 6375596055)) (node (lf 130306960629901) (lf 1153042464039993412) (lf 130306960629901) (lf 130306960629901)) (lf 958565) (lf 131951999451166)) (node (node (lf 15637815465) (lf 7010555462912068419604) (lf 15637815465) (lf 15637815465)) (lf 118211661586583) (lf 141304358969585) (lf 1022420478901846028))) (node (node (node (lf 9597722763) (lf 1022418281623388198) (lf 9597722763) (lf 9597722763)) (node (lf 3825524759) (lf 792721501656055840) (lf 3825524759) (lf 3825524759)) (lf 1908841) (lf 3178841)) (node (node (lf 5838725143) (lf 17181728862) (lf 5838725143) (lf 5838725143)) (node (lf 5839118407) (lf 140749300170800) (lf 5839118407) (lf 5839118407)) (lf 909359) (lf 139650460008506)) (node (node (lf 104464276177038) (lf 6789122473134578204686) (lf 104464276177038) (lf 104464276177038)) (node (lf 113813011087502) (lf 140753058463838) (lf 113813011087502) (lf 113813011087502)) (lf 141303956300009) (lf 7600977388355065577518)) (node (node (lf 90673421238059478307651620) (lf 8560145015501272629268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 136903762043081) (lf 3326217) (lf 1022421578547707918))) (node (node (node (lf 112161729937549) (lf 1022425979412856888) (lf 112161729937549) (lf 112161729937549)) (node (lf 103916399648939) (lf 8560172043696106668064) (lf 103916399648939) (lf 103916399648939)) (lf 1117024664621220008) (lf 3424613)) (node (node (lf 5972893717) (lf 7969669056758351577100) (lf 5972893717) (lf 5972893717)) (node (lf 5973352521) (lf 972878680488017976) (lf 5973352521) (lf 5973352521)) (lf 141303419347177) (lf 138552156323916)) (node (node (lf 6778363941) (lf 828740402130911246) (lf 6778363941) (lf 6778363941)) (lf 1728659) (lf 1007675) (lf 138552827412566)) (node (node (lf 6936768500368374268044) (lf 7010483406417541988374) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1810525) (lf 3162391) (lf 1022424877485293588))) (node (node (node (lf 1187857) (lf 1022438074443595838) (lf 1187857) (lf 1187857)) (node (lf 16912982188) (lf 6789194543922755797030) (lf 16912982188) (lf 16912982188)) (lf 1958059) (lf 3375481)) (node (node (lf 1270064574955143178) (lf 792710506539778060) (lf 1270064574955143178) (lf 1270064574955143178)) (node (lf 13893198019) (lf 1153042463503122492) (lf 13893198019) (lf 13893198019)) (lf 2056439) (lf 138553095848026)) (node (node (lf 3825541159) (lf 1153049057485979662) (lf 3825541159) (lf 3825541159)) (lf 14832672917) (lf 9335178535360133824700) (lf 8855419052257054507084)) (node (node (lf 105015105872015) (lf 828744800177422358) (lf 105015105872015) (lf 105015105872015)) (lf 69825364418591) (lf 3457325) (lf 137998776385558)))) (node (node (node (node (lf 1188989886728962064) (lf 140754333990944) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1080961228892078224) (lf 1044917583902130198) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 13134604257418583777316) (lf 3227975)) (node (node (lf 188435) (lf 15234482256) (lf 188435) (lf 188435)) (node (lf 13624729795) (lf 855780691592855600) (lf 13624729795) (lf 13624729795)) (lf 16980484325) (lf 113260301500446)) (node (node (lf 52228882882575) (lf 6789068429939049660430) (lf 52228882882575) (lf 52228882882575)) (node (lf 1062970472097464460) (lf 1153042464174211142) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16980549861) (lf 7896134291938117009438)) (node (node (lf 3959791659) (lf 8560081965106489327636) (lf 3959791659) (lf 3959791659)) (lf 1108004270019068054) (lf 17249050873) (lf 1022435872064864268))) (node (node (node (lf 13624270987) (lf 1022438072832983078) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 8117396142730743578656) (lf 1515577) (lf 1515577)) (lf 7584161865) (lf 3342681)) (node (node (lf 86871620378770) (lf 5903597691702104670220) (lf 86871620378770) (lf 86871620378770)) (node (lf 113263121064130) (lf 1044931877553291312) (lf 113263121064130) (lf 113263121064130)) (lf 16175194319) (lf 1785946)) (node (node (lf 158331889238040) (lf 8560009904213916385294) (lf 158331889238040) (lf 158331889238040)) (lf 62127843434573) (lf 141303956185305) (lf 138550948364346)) (node (node (lf 103915460059301) (lf 81370169344020) (lf 103915460059301) (lf 103915460059301)) (lf 1777817) (lf 3260685) (lf 1022435872199081998))) (node (node (node (lf 9961593097067841052682) (lf 124806918553656) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1126003273486450858) (lf 1044923081460154400) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 892971) (lf 3424615)) (node (node (lf 10268893333) (lf 1153003977374351372) (lf 10268893333) (lf 10268893333)) (node (lf 14564270279) (lf 140749837041720) (lf 14564270279) (lf 14564270279)) (lf 9445818464107210014896) (lf 125358150811726)) (node (node (lf 94569275629730) (lf 8560136005003482988558) (lf 94569275629730) (lf 94569275629730)) (lf 14698569923) (lf 2056379) (lf 131956697071716)) (node (node (lf 8707709974640019669132) (lf 8560009908611962896406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16980353243) (lf 3162395) (lf 1044959918052671508))) (node (node (node (lf 5435957263) (lf 124807723745348) (lf 5435957263) (lf 5435957263)) (node (lf 8523341883) (lf 828753596270444582) (lf 8523341883) (lf 8523341883)) (lf 1663147) (lf 3187075)) (node (node (lf 2214846487) (lf 8117396131735627300876) (lf 2214846487) (lf 2214846487)) (node (lf 14698504331) (lf 1044939574134571070) (lf 14698504331) (lf 14698504331)) (lf 2056419) (lf 136355548954736)) (node (node (lf 7046766629) (lf 675621314274443284) (lf 7046766629) (lf 7046766629)) (lf 1098997070428668052) (lf 1720444884831944766) (lf 8412679181188222074958)) (node (node (lf 8781505959783715651726) (lf 8560117995003019984918) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12913288357382309134366) (lf 3309873) (lf 1022407286104293408))))) (node (node (node (node (node (lf 1335435) (lf 1022421579755667488) (lf 1335435) (lf 1335435)) (node (lf 11215841098488869093392) (lf 8117423158830949711894) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 17181671640) (lf 3359035)) (node (node (lf 5436088337) (lf 140752723673156) (lf 5436088337) (lf 5436088337)) (node (lf 105015911243935) (lf 1153030367398641702) (lf 105015911243935) (lf 105015911243935)) (lf 7584194637) (lf 3441021)) (node (node (lf 34636831121431) (lf 8560172032700990390284) (lf 34636831121431) (lf 34636831121431)) (node (lf 51132727140365) (lf 140750239809598) (lf 51132727140365) (lf 51132727140365)) (lf 1728691) (lf 95668115193886)) (node (node (lf 11879653543) (lf 720657309608706068) (lf 11879653543) (lf 11879653543)) (lf 48934106587159) (lf 140204310388927) (lf 9150611994532729618510))) (node (node (node (lf 1646745) (lf 1022424878559035428) (lf 1646745) (lf 1646745)) (node (lf 3825508373) (lf 8560027928508030550048) (lf 3825508373) (lf 3825508373)) (lf 9003074085041039229124) (lf 3178833)) (node (node (lf 14161207443) (lf 1044959922616074328) (lf 14161207443) (lf 14161207443)) (node (lf 1459221259950293061) (lf 8560172052492199690288) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 15906480301) (lf 112161729380396)) (node (node (lf 105014166282383) (lf 6789077437138304417806) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535523106831) (lf 127550328914000) (lf 44535523106831) (lf 44535523106831)) (lf 17114783959) (lf 119858310889516)) (node (node (lf 11611234443) (lf 8560117993903508357140) (lf 11611234443) (lf 11611234443)) (lf 12691900403601495359512) (lf 3514795) (lf 140754333827084))) (node (node (node (lf 95117487743115) (lf 124806381568048) (lf 95117487743115) (lf 95117487743115)) (node (lf 136351858360472) (lf 846764697184600096) (lf 136351858360472) (lf 136351858360472)) (lf 136904835899561) (lf 3244381)) (node (node (lf 1253401) (lf 666609716973174796) (lf 1253401) (lf 1253401)) (node (lf 4899528773) (lf 855785090578890808) (lf 4899528773) (lf 4899528773)) (lf 1144046262788145326) (lf 2080894)) (node (node (lf 10805829777) (lf 6789194530728616263694) (lf 10805829777) (lf 10805829777)) (lf 12396716465226540220432) (lf 9445854497302812229816) (lf 117661435084876)) (node (node (lf 130304007577765) (lf 8560280123490093989908) (lf 130304007577765) (lf 130304007577765)) (lf 6241869899) (lf 3260687) (lf 140754333843470))) (node (node (node (lf 113810124955787) (lf 124807186874428) (lf 113810124955787) (lf 113810124955787)) (node (lf 68723570860077) (lf 1153049058693939232) (lf 68723570860077) (lf 68723570860077)) (lf 1941731) (lf 3375473)) (node (node (lf 12416393365) (lf 8560009903114404757516) (lf 12416393365) (lf 12416393365)) (node (lf 5302231115) (lf 140749837156408) (lf 5302231115) (lf 5302231115)) (lf 958547) (lf 119861129461846)) (node (node (lf 95668787273890) (lf 78071634460686) (lf 95668787273890) (lf 95668787273890)) (lf 14832836805) (lf 14020088513050675216444) (lf 8043708269816829296716)) (node (node (lf 34637770711055) (lf 7010555464011580047382) (lf 34637770711055) (lf 34637770711055)) (lf 52232909938767) (lf 3211553) (lf 1022420479572934678)))) (node (node (node (node (lf 1597603) (lf 124805307826208) (lf 1597603) (lf 1597603)) (node (lf 132503030849705) (lf 82469680971798) (lf 132503030849705) (lf 132503030849705)) (lf 17181638816) (lf 3350935)) (node (node (lf 11879456911) (lf 1022438074980466758) (lf 11879456911) (lf 11879456911)) (node (lf 105015844126878) (lf 7010591507102250238000) (lf 105015844126878) (lf 105015844126878)) (lf 8389501005) (lf 3383707)) (node (node (lf 52231030448159) (lf 140746884251660) (lf 52231030448159) (lf 52231030448159)) (node (lf 121509793849485) (lf 1044942872669454404) (lf 121509793849485) (lf 121509793849485)) (lf 991349) (lf 117658348077086)) (node (node (lf 12416524453) (lf 738671708118220820) (lf 12416524453) (lf 12416524453)) (lf 52232641372183) (lf 1153061709118554302) (lf 9372063002007264231514))) (node (node (node (lf 1006739467) (lf 124805576376356) (lf 1006739467) (lf 1006739467)) (node (lf 1387172460931350548) (lf 7231916398394055458848) (lf 1387172460931350548) (lf 1387172460931350548)) (lf 7047012391) (lf 3293521)) (node (node (lf 10268876947) (lf 1044959922884509788) (lf 10268876947) (lf 10268876947)) (node (lf 15369609413) (lf 990888681219424304) (lf 15369609413) (lf 15369609413)) (lf 7584210991) (lf 1523770)) (node (node (lf 104464343359638) (lf 675618015739559950) (lf 104464343359638) (lf 104464343359638)) (node (lf 113813078204559) (lf 140751984640088) (lf 113813078204559) (lf 113813078204559)) (lf 1693419988130267192) (lf 117659421818926)) (node (node (lf 1417261) (lf 1153024868632461332) (lf 1417261) (lf 1417261)) (lf 14564384969) (lf 3227913) (lf 1022407284896333838))) (node (node (node (lf 112159850864778) (lf 140754334122032) (lf 112159850864778) (lf 112159850864778)) (node (lf 4094124075) (lf 8560145022098342395936) (lf 4094124075) (lf 4094124075)) (lf 1117024664621449384) (lf 3277151)) (node (node (lf 5972893719) (lf 7231799293808627335180) (lf 5972893719) (lf 5972893719)) (node (lf 5436416069) (lf 7969885253729721565240) (lf 5436416069) (lf 5436416069)) (lf 13577312605488510992432) (lf 125358016593996)) (node (node (lf 12013838499) (lf 1153018271159943182) (lf 12013838499) (lf 12013838499)) (lf 1761491) (lf 1024123) (lf 125358687682646)) (node (node (lf 103915460010125) (lf 6493974572352735019030) (lf 103915460010125) (lf 103915460010125)) (lf 137453719216330) (lf 3227925) (lf 1022413882368851988))) (node (node (node (lf 927837190414786698) (lf 140752723607612) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 138551150198956) (lf 882795692287361060) (lf 138551150198956) (lf 138551150198956)) (lf 1958115) (lf 3424627)) (node (node (lf 14564139161) (lf 7231916387398939181068) (lf 14564139161) (lf 14564139161)) (node (lf 13758980291) (lf 103360401899580) (lf 13758980291) (lf 13758980291)) (lf 2007267) (lf 139652339056726)) (node (node (lf 1384489) (lf 990869989656068110) (lf 1384489) (lf 1384489)) (lf 14564237461) (lf 141304224522429) (lf 9298086866831360507980)) (node (node (lf 97318524477583) (lf 1153018271696814102) (lf 97318524477583) (lf 97318524477583)) (lf 52232909873183) (lf 3178789) (lf 1022435872735952918)))) (node (node (node (node (lf 598033) (lf 137999447474208) (lf 598033) (lf 598033)) (node (lf 1080961229026328744) (lf 990874387702579222) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1859747) (lf 3293509)) (node (node (lf 1204243) (lf 140754334302278) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 828759094768107568) (lf 4765294659) (lf 4765294659)) (lf 16980517101) (lf 3506559)) (node (node (lf 4228112399) (lf 1153049057351761932) (lf 4228112399) (lf 4228112399)) (node (lf 1062970472097464516) (lf 1044943972181082182) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16980582645) (lf 136350046027806)) (node (node (lf 15637881001) (lf 792714903646765076) (lf 15637881001) (lf 15637881001)) (lf 135804116066455) (lf 17249067257) (lf 1022421578413490188))) (node (node (node (lf 11476770955) (lf 1022424878693253158) (lf 11476770955) (lf 11476770955)) (node (lf 4228177943) (lf 8560081971703559094304) (lf 4228177943) (lf 4228177943)) (lf 7584161893) (lf 3211609)) (node (node (lf 10256777031044749778962) (lf 17181925470) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12027664488512367419458) (lf 1153040263674527792) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 8523735119) (lf 1671244)) (node (node (lf 1318945) (lf 7010483402019495477262) (lf 1318945) (lf 1318945)) (lf 1071970524325265550) (lf 136905775456473) (lf 8855401021365870575662)) (node (node (lf 97318390292645) (lf 882786896194338836) (lf 97318390292645) (lf 97318390292645)) (lf 136903762043033) (lf 3178765) (lf 1022424877082640398))) (node (node (node (lf 1171471) (lf 124806918438968) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 891800692518862880) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9150666052578913616040) (lf 3457381)) (node (node (lf 3825475609) (lf 8117243009348296425484) (lf 3825475609) (lf 3825475609)) (node (lf 7047094345) (lf 990893079265935416) (lf 7047094345) (lf 7047094345)) (lf 141303419347121) (lf 139651667968076)) (node (node (lf 10773348923201055662114) (lf 7969822180245194080270) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 14698602707) (lf 2072827) (lf 131956025983066)) (node (node (lf 8707709976289488486564) (lf 720658409120333846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 68725718605901) (lf 3211543) (lf 1022425976996937748))) (node (node (node (lf 1140973581) (lf 138001460740158) (lf 1140973581) (lf 1140973581)) (node (lf 1564735) (lf 792724800190939174) (lf 1564735) (lf 1564735)) (lf 1859787) (lf 3408249)) (node (node (lf 1270064576834289682) (lf 1153018271025725452) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 14698537163) (lf 140750105591868) (lf 14698537163) (lf 14698537163)) (lf 2023651) (lf 139652607492186)) (node (node (lf 7046766631) (lf 5903633724897170210836) (lf 7046766631) (lf 7046766631)) (lf 1098999269854691524) (lf 2089087) (lf 8855464088253328293964)) (node (node (lf 7010555477762724118670) (lf 7969822184643240591382) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 69825364353055) (lf 3457327) (lf 1044959918186889238)))) (node (node (node (node (lf 1253521) (lf 1022408385884373028) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 140747555454998) (lf 12550824099) (lf 12550824099)) (lf 13134604257418382180388) (lf 3260743)) (node (node (lf 10134659219) (lf 127558583386192) (lf 10134659219) (lf 10134659219)) (node (lf 14161600707) (lf 855780692532379696) (lf 14161600707) (lf 14161600707)) (lf 15906676941) (lf 117658348077086)) (node (node (lf 52231030431767) (lf 6936642382528994508814) (lf 52231030431767) (lf 52231030431767)) (node (lf 8707854107422429315212) (lf 140750776680518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2072821) (lf 8855401012569777553438)) (node (node (lf 3959808043) (lf 1153018271562596372) (lf 3959808043) (lf 3959808043)) (lf 9076770979996205891734) (lf 17249050865) (lf 1022438071088152588))) (node (node (node (lf 909820592747806859) (lf 1044959919260631078) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 991289) (lf 828750298675085344) (lf 991289) (lf 991289)) (lf 66528037642341) (lf 3359067)) (node (node (lf 963857191877664914) (lf 639588118269378572) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 117661167575234) (lf 140749300285488) (lf 117661167575234) (lf 117661167575234)) (lf 16175194287) (lf 1867876)) (node (node (lf 158331889238032) (lf 1153009475066789902) (lf 158331889238032) (lf 158331889238032)) (lf 62127843434569) (lf 141303956185273) (lf 7600977394952135344186)) (node (node (lf 95119232770189) (lf 1044916484390387732) (lf 95119232770189) (lf 95119232770189)) (lf 16711885001) (lf 3326221) (lf 1022438071222370318))) (node (node (node (lf 9961593105864873607183) (lf 1044959920468590648) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 1126004372998078634) (lf 140748226428960) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 909387) (lf 3457383)) (node (node (lf 10805780631) (lf 6493974566855176880140) (lf 10805780631) (lf 10805780631)) (node (lf 15638012103) (lf 972878680890736696) (lf 15638012103) (lf 15638012103)) (lf 1085498367919587504) (lf 131955220676686)) (node (node (lf 1026915284316102818) (lf 1153024868229808142) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14698569875) (lf 2072701) (lf 136354743648356)) (node (node (lf 8707709976289488437388) (lf 1153009475603660822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14832853197) (lf 3195163) (lf 140752723279892))) (node (node (node (lf 2214731789) (lf 1022435875822960708) (lf 2214731789) (lf 2214731789)) (node (lf 69823216705583) (lf 8560118003799113007142) (lf 69823216705583) (lf 69823216705583)) (lf 9224444023323630321834) (lf 3219847)) (node (node (lf 2214846479) (lf 828739303558807564) (lf 2214846479) (lf 2214846479)) (node (lf 8043708269824413548682) (lf 972881979425620030) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056403) (lf 138554572243056)) (node (node (lf 3825606697) (lf 8559964871516177481748) (lf 3825606697) (lf 3825606697)) (lf 1098999269451923604) (lf 14093884496544365527102) (lf 8855401038958056620110)) (node (node (lf 8781505959783715618958) (lf 1153022669743390742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 17248788697) (lf 3424565) (lf 1022408385615937568))))))
set_option maxRecDepth 524288 in
private def p18838 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf262a983c890c7126c431458b8ab2162a5dfc1a1177d2e6e2ac8b9a974f15645d34ba989862ea2341c5590d052dbe0498b6e86bf155c1af46438826190a5c0c4c517012e3625b8b8c81f3156c07c458d8ab216322c7c5590b1d16262ac85888b2315642c843cf8ab60f3a1e6c55b0799097e2ae825e87a7156c1e943d18ab60f422b9c5570ae510a620984288857104c21542578aba095a12cc55d04b1096e2ae825a84bb157412e4b418a9e2d02216c413085915d62ab85748ae3155c2b842f18ab60bc25f0c06b007600f423f4bdf857e105414f8508979311e40d681ab0a120d641ad8010978b0a7415e44418a3211042a24b75891a05540da48638426218a45bc5250a360eb42a345af869e0df22a6c51b0b5d152e2a584eb0a990efe17c8067007d0ede1df8be2873f0edc1cf43c18782103a455c2ed0671228e25a81650865225e288848b0acb153c2b2458b8a46162a2fac66b0be9222625e833a8acf153c2b34879833e0942431c4bd09c118963358624903b0fa42bc46578aaa067c13c82508c03195c33586008ff705c441f47f597be00723f0c1eb03e2097a3e3c4bd09b5162e25d858a8f4f0ec42a2465d8cba19ec3114655875a0e622e0c66b0cad16be1dd837c852715642ae81f1052513fe33985af003913d6318813b0c1e17b2238c349179200721d3c3a709da13d45ba8bc5089611c42708bcb0992207427f85430b822f8a31cc6550cf61a1a2e0c86301ae228c0438093011e08443d387c7005e18e402e85c10cfa17940a046398ab2157407d810b052621e227fc8a309da13d45e5881d010e14a445582d501b20d2431586730c720ea21d3c4ed09ea2dd45e2844b08e213845e584c90a520c8c451881d010e22dc2a388ab05aa03641d382c117c2225c047832500562d9407087e10ff61fd45f243a7914622ac16a832309fe13d41c183a70c7219cc315834b11122f841cf808f17cf0384015488986020af45b9800911120c145a687a6916f228c5f383b70056023c3e38329116d2f9e45183230582225c19288b697972f345e5854697cb02641c683a7016e18d631a85d58cfa17523fac5590aba03ec14887f5020e21da5f1c3c100552f2e0758bca97c3228c44b83270f8d17ee00e85af0ce617ec1044bd382762f4c2ec46378c6e173633f85cc97bf2f3c2d64bdd8bd2050a5b5c099016d16e65b585b88c0719ec3014bdb8a2a19be33d866f09d12f66339863897af17945eac67d0b812f4e33985e897a318a45e7c67f0b712f360768bcb812a00aa5bac4710892136a3bec3e907da1df231dc01d16ea18ea5e4c5af0ce618aa5e3c213005516c600e85b10cca18ec1d44bc588e2136a5e1c0ef00552f061d8839c977f08341c0c4bf03f90d5e1ab829f05750de61bc84f107012dee110821f05dd18ce2ab8b7a8c2319ec319460d8c2218325dec6050cbf19ac32f4bbb8aaa09f41284bb98c0e1a025dbc4b10af12ed615a84309767064c1244bb185da0c5a1efc2e300550bc6178835107be0f42179c21f04420bca2eec67d0bb92ebe2f58bad96ea00725d5c19108a92e7e1d58b9e97531574144858e8cc712ac2bc44638cc6118a5d3c4bb0b111a0e29385888b4b16943414b878aa60ba42478b86974b15740d482890986164427d825e974701a419c4ba1855e0c5a5cfc34f07392e76279850706f518fe347863e8aff15442bf4b478aba2d1a5cdc4bb0b1d2e6628f837a87430d4c1aa8010843315741458590842f0864010821687370e8427c839a8af712e42a882830af52e5e25e847e972b0be417a8010972715442b18b7716931544258857a8d1b0bb45c44643831606142144641882e059a2d3c5a70c8516a61de802a89cf123c1eb82fd87da154417e85630d0216a43468b4485fb0fb417584b70aa2139c2bc8b4907910bee342864085e70bf417d801085df0bcc177801096932d243204b9196fa1a4a5c7c415082e00425c6c3f30af12e2e59b86669713129c5af4b878d221694320868d0b521a041eb856309ce0f225c2c4ab170715442bd415182a205b25c0c06903520a1c0fe4b7f882612845af4b7796ee1a325bec67b0cb9091612284628af315442bc4b7b87c6147c2b846218d1a1a3c3104b798c7e2dde34786808bef19ac2fb40a3814602c25bac6650b612dce14c82bc96e306140a6816096df07240264b6d8b9a2dae33f85e681f30d5c1e640f781f2000407b4b6980fe04e2051c0a3014214225b3cb671456060c51b4b6782fe06045204b6581ce00aa5b1c29d05da0aea5b0c187030a075a529ca5314aa0b3c52e4a5385ae0b4c5294b5f8aba069423f4b5d81d605225adc2df00552d6653384cb14bd2d5e0e4821c96ab02440a44b538a7e1364123802708a917c633f85f096a306140a6816883db07b45a7c18702d52d36049804e96970d441ed83cb8ab60f2a1dac525076a0e62303c68f0c0d2d262d2869086bb0d741e9441f8a2a123420f44278826109a5a3c25904b613cc2368574968b154425b857887970bdc1e54b4388260abc2164b418a2612441348564967f1a44304c6850c11107e0aa841e967b0b8c22a4b3b8aa218fc32085a90b4a1a04348856308b215e259cc5c10cfa189a330c4630d2209163428660848709140128242966f1a3c346435f8a3e15d21aec35d06be0042227c29d058511362268029089d) (ReplayFast.packedGroup 6 0x2dc31a83a490c312946968d1910c2104c2ce844d0df2217a68ccd311a5e16742cf86f98df23462698cd31117216746994d0981ba342269ac07f006203f402085b98b7204ea699c23f0d8534c62098d2f0b3a167c2264d2f894a18ca696c59f0c6534ae16485ac9a53104c20b8d169a4f140c27783769a4b001402746f988761be2691c0ef0491348600280b09a3f140c277837a9a3b22e4454852b10c11be620984390df1346e209841703220582109c21309c1346620986fb0dfb10dc37e4619803a18641534c0389ee13bc6014d17831e058268ac8030ffa089c3e44d13912222941c687f29a23065c1204d0f8826009c01284509a1b14742ba463b8c760e92685c4a1084d325e0718c969a13027c058439787b603e21cac395072e1422683c5e9028134160c481689a07027c06e80c09a03147c3474cff8126013267ec0e5016133ee2168191084d33e625381dc8933126467bc091063933d6179835d04bd0bce28382f286bb11f40d581ad06b933ce1be831106f533c62e385e289cb304c2bc44e389ca11942714cef81be02fa676c4c104312ff62b18bfd0a592ed6256843b176933ae32c868099d31a2432884cc85e70bcc1e94bdd89fe2f72673c4a103b5339621f852c99c70f941af4ce18542106a5a1c5211685337e329841c99bb14b45ff843084a32e0c230825099b712ec3414cd998e62e0a66bc59f0d1d189615a8b8d07e61a54312832c99ab06741284cd38b2618ca60bc5070c2e305c12e4cd186a20f32643c4fb04b919de64386928ca7194c33b4ccf8a2609942b24ccd85ee0f3a665c2af06fd33260888c90998f0304053c0a7014a1422190c035011601340278c8d00d60bb42628c4e86330c842358318862b0c54187847e89eb021c27a83448c2f087c0d5825c8be717cc30b4cc5894210a2661c0870bd218ac09d834501f60c8c6464cc180fe32fe04c8cbd8b5a17340564cbb88da11f418e4cb98a86329c65bc49508a532d61ff84e086770a5c1514335866a0cea62ec02518b932ce16f82c0996313044554caf89d613e41bd4cad89860a342c74cab88ca11cc18e4c4f894e313a334c0eb0cd132a62658b34994f150c22a4ca5859a13fa651c029043532860bd80cd1759327e1b0836d0a11327604c80ac8baf02b42eb8b6a9937053c0b04423884605820c2c18502cd32662128456800300040204c978726030264ac09b0159324e2e3864e992300bc02e8043191f2f3c2e145e1813a03d405b85d90bc116de07a85dd0b6d323601a808b00d92cfe5c18b3f04a1322e0c681609913063c0af4c878c9214ba60fc3e9183d321603d80791461320e019805c868f021c03e893286870d0c00b834699030b5444f4c7f8fda0e2c44e4c7d804e00a41234c77804231da63dc0e1048d31e627d8507073931de00f824698eb0b6c32d4c738c921a4a638c1c502bd31be0f8808f042931b60d2825a98d7024402a4c6981be030a633c08d00e1175e2e685d698cb022c02a4c63822224da630c50b0acd317e2de85d098bb007c10d4c5b8352097a62cc48f0ad1315e05a823a98ab11d412f4c5382aa145420e466d84ca19b2628c4b90afd313e0d0847e989b05541154c4b8a4631261dd8544988f130c1448590988b2e5423f4bc98ac62ddc2be456b97920972248c513092215aa621c5230b19310601a8010987f037405e4c3d9722228a61dc16511462ef65de82388ad709a42b54c39835a096a5d7c08702732ebc09c4c3788fa076a61ac0e3018530ce0c4816a986310d42144c2f86f60de429082b0985b0d3c1bd4c2b81d6091a614c1d108fd309e06f80bc984b12842164c23898a11fa610c1a504ad307e28583c8983b122c2888562983700ec0394c198356305e0d683a0967700dc026445f81d600aa1e4cb3b0792116c22f856316ee15e260acb370792117c2bc4c1396ee1592608c2990575303e1a78376981b0ac41bb4c0b817a00140394c098316059a17dc2fb0791301e15186190039301624e851d0ae1300e16e82df0a8930061f08316976b2ed42968bff8cb219d25fec5a50ced2fee1f0840697f3038405e435b86b6003415e4bf7832e11425fac19304812fce1f1837a8b6717f42d94bf181ce02c25f7c1a904ad19ee33d8b349743127c5d04bed85da0cca5f5c4c317d3148c2c44be58986163a5f1c48f0ac52de624f8521055e109a5abc49d0c652d4e2858879891e0f5c3428b790ac51f8626086828d1f128c1f285708d0b0d341eb867f85d20f221adc39b07320d6c05e4623832a1152308c4c10b110e463118611072119f60478070866b11cc19a467b95ce14ac597465b85320afa122c2450cb519e607280a286bb156c1ae467383262d4a338c55d0fc119b62aa8878873f14941cf466b81c20902334c18f048119960498b568afb15442be46538d0a194a2dac68f0b69196634786588b7b19942de45c78cca171a316c6650c59187e332861e8c2b19cc30a45d98ce617622e7c6730b9d1876339861c88c719ac23146518cd619a2324c67b0cf117fe33d85fe8c1f183c32446198c1e186231ec60f0c7918c630786308bfb19442fe45f38ca217ca309c67f0c25177e33f85de8c9719f432544e98ce213a22dac66d09d100762da801c8b6716cc00e45ad8b5a00722d5c5ab003909462aa82508ac7153c2b1456b8a9e15aa2b4c54f0ad1)) (q (ReplayFast.packedGroup 6 0x126c0ed4e0d82b2076205fc0dd017d198625886609c17097c306c4fb0b2113a62a884e88c1712e45c142518c160942274c4e90cde1834128c69304a12d3625f8b4c9c130b7c1cd4359873a0e6c1ac82bc9c0f149c2c64ca38046328a314c62904bd086629382189c0b149c1464e038a4e0e62146c4c30519380625f82949bff11dc2844629834a09d2309c6130c5137f613a825a854b10641524dfb85ae13fa6fcc1a9050e096a5d1c287174537de27984fb0a9125be088896e9beb11f40ec4df397a20d126f8cc75066510ce254843b086513d6065810909e916e6018807f0b7137be3158615054937b621d852e86170cf41854deb85ee13126f4c64b07f5379e2568de691f323ec18188f89bcf0cf42664cc389fe330a6f2c46b08fa077256bc2ed063923f656b830511f9378e02c83ef12b1124e51a8115139d118e24984629bc3064c10a429b85360bfa51fca3f022a27425ffc16517fd377e5ae802118550d760d4825a85e70d74179825c9bbb0f341e7850708fa09726edc4f907a50c4e186831308fd316e1448c5a9bb314941ce4dd798ba1e3a6eac039009d374e17684c480ab024c02a446d88da0972567c01d0c620d124fbc023004e0522333c1530851196632c86668f1f02540a4478d95be27dc1c78ace8f131e3c3c483e70f19374610f825e9b9f33ec22a842697ff12a421d843317fe14ba59ec429167a10b26e6c4a1038610a421682e30c452e8e0348130898b13145d1460583520a1c12f42fb903a0d341f482fb0d2117de24d84e083d3059411c81e90bee181205fc09f017d107624585110839372e24d8dc9834a075a33bc67717092dd60cd8b74977b05945de8cd58872228a5a6c1a1093611fa0d1c00703462d32329c48d0a2a10fc6ce865318a5333e6678bb90cd9098e1318cd49b3b08fc2974d9581a22f722b5c55d0ad519862a8866096db03445b64d75810635d25e9c09d17a5324e0198c92999301dc6644cc18196330261fc09f187d189625b86249ad30b646ce4d6580fa35926b3c07d1acd34d60658d3499730b9465c4ca7832e329a134c2690d49312e2cb8c4a838b024c0e24d5b83223652212c1910849108e0c884229933064464c4ce385c635a2428c46710a131c60c68c70990b01f4642434781120d1a5b5c0c916d519960c986649827022c6e445178b3a145a0ffc59f03fd304601a8d5a83d7023c0f54b6181162d82251c4a319c511a616d8c10874f11a41d34b7385b62dca330c66116912cfe6098b828b2b148c2ca445d88b2117459f4bc383262f0a0e2c18d038a08722f9c19508ad0a9e290842a809b0b4c20c804f009a0c040d782a70be6370a6cac2e31b29372601a8c8d098a01aa6e3c00b0181371606784fe9b8705dc20c814b02ad370628c84289b7f12f410d4dbd88d60ce26ddc19318ba091a6dcc09b01aa02b26dbc49b09bd367606d8d9c967301dc01783291ace2ce41a24001815a06bc00046438c8605a20c2c14d030916562ca8ba69b6b023c5f0430b85ce0c2a28bc5170d1d36ce27884f90a8d18ce072814883ff125c31941f783fe11d40fb4d0d893a3432236c46d0ae936ae6d583169b632e3c28d82990a12087c0084daf890a333a6d6c96d16460c9c58d4dab894e013418c4da989f20f4264ec0c9193935d66b983251ae9369e28d80a69b4b0f143734da3860e36860178da09687113424fc49f1685368603b80429b0b0c946c243f9878a0fe26cfc025004205222dcc5b9008535960198d648273021c06581389b3b14ac1d44d9b86020d126ccc0eb0481365e0188d8a83bf0b946cb41d583aa11b40ef4425884a05826cbc0ed1ab1365621284529b270b7c15f4d918622013a6c7c091009d3636048804c992701f419483c500ba324c1fd4d8b81060c140214d898062010a6bfc0d1021235fa6c3c5271aad35d631586290c3a2f3c6ba8d8585920ada5e9c0cb01fa2f4c05b4c9180ee0c141948c909b07125426e458b8b2a162a6c0c5e7028535fe04c8b6c9afb00d4045804e9af7027c0604d798982163a6bbc38f1aa135d600180429ae70b2419283449ae30c24021413981fa04e26b7c29b056135b60cb84529ad7034464a4039806e00e423f4d69884a0ac26b3c329021a01726b2c32700b9358e0888c829ac3035416a8cbc9abf048c19042138936084a6aec3e30ae7147c2b94d5b811601326acc0910055186e1638297056e0a8c309861a9aaf13042c84331865e0cc423f4c9985c632626aac09b0c6f035405686370749354e1a783ad0a360df26a8c0c9013204542eb4d4d810a04e20f5c03b03d601ba5b6c13b16da02b25a6c1d7169a0772428c4791a991f4e3e9882310a208a43e84d4f80f21eea6a6c1dd1916076a6a0c4cb101d34fe28184ef05420df2418cd3f110a0b3c44f47fb9a821fec4184d4b89b211326a4c0d901a21f6a6a3c08b006a01aa6a2c07f1a8700c40204c8b8826105c64543e587ca0ac2146c28d0b211f4e6a187d304461f2a6a1c225044e20926a0c17d02ee207a69fc2d705a621f269ec07f010e1e6a69dc08f03e2086a69ccd2903ad34de0738bb296c300d4037484b96c205a2419c833109605cc41f4833830205dc4194d318bb602da697c6f9117121864308d2f0b3a090a696c0df1a3304940a447f188de11dc199850307a21fcc3f5832507121dec1e287f08c6b) (ReplayFast.packedGroup 6 0x21c421880b048f064c6cc40ef858a104c5aa887c80c7018c2fc884280c720dc2378479082a080c0b9824703f61504077802300c6023415e880b10fa21ec0688d2a81df0384077887108f211bc101824703f604a405e800500da030c2a0883702e61a0c43f80d50b5a0b5443e468388de11dc6f04541811221f2123c0ef10e2091c03a8081010a01ec3cc880b0f6e00d4092806a848f20dc0b980ef10e2038412385410d0616b406880d5101621fc0928e868d0703841628e7b110a065c015454181de21c420985410b5a0b1473d8d6d1109150607080d11a32202a123c0e10042091c41b80ef10e203842378e99110a39ec74f80d101aa202c43f81250a82030c34182949d3314fc4434b5585aa20c443f85431ad917e60c9866a81df038441b80ef03c62fd442140ef906e17e4077884302e621f40448887041219ce20984c90996221429f844c81df221c0c980e1106e19cc74c888501de05dc43f80d50b5a21f4043808300fa202c3cc87b702462d52751c0830b593a760b9817710863a744424ea1870610541c5838f10fe38a443d4e9f82ee16b274ec413110e14fc6a54e9b844e209a74cc413058a39ec26c88849cf70b1473d82cd1d2f0e4c43d4e95846221c411a87e9012a34b2749c2710292049c12f4b6f806a2dba26cc19509b21142748ce571d1f06bc02046fd88721bf2746c0fd01fe1eaa745c417030e05a2744c08d0c653a1e1d880c29d0b04a40544e83882e062c0b44e819a122e7a014c0270052090273fce7f111539f673e880c99030c8c5b948a7914e0b6416b8898914f32044534e7f913e10bc41d4e7d8ffe10bc40c4e7b85a60b6443f40ef81de15041234e79882e341273bc87b083220a273ac541048539b65f88bf787c234925e5c53f032e13dc20984ef17ee2f2c7364e7385ca39c60ca8e3e9caf104c20b8e569cdf1e64183887c87cb11dc2098467082a0f9418e82b09cd3104c0cb8e689cdb11bc23384df0a7e1382735c79510ca0c144334e6985c6114a733c793100206c43fe4e65830e1902410c17b02fe20825e3c413082e06345e3815e872710541c982be9cc7037c0a44c7d8a06104c20a84ef176631f407780e706fa0dec730c3e10561397e0bd8bdc8837019c19c426384c6106a72ec18b0c81396e20980230042114266ec41519b92136265884c9cb3104c20b81c31caf06340af4e55811a05226a0c8191a822002416c82d08322202726c2e106f5329e405879900fe03446534de187260cca6dec4bf1c992fce28f8bf28e6302546f04727890a0bf2314c731040a1c9a12cc62904b133a62328dbc983f0d3460f444b891e142c21d8ce917c51126224844b0055394e4b5832b16312ff62858bfc9ca32ca458f832712e5393e16e83329c9b126c10684e0992f0b7464b8393001a0aea0d1c4a102b2068a713c18d1c4d2ec62538bb09c970e241c68a1e9c9312942ba4e4784862b22722c3d717c530e661c806a9c8703fc4b04dff8ab637fc1e94e418a3e15c271fc41308a5305660a86809c7b09f45c24565890a159271dc2a906fd30c62b68c31099d0f261a683e90791335615a84b319a9337616f82bc912f098444b4cd58872337260acb370af52e465c8857a94b72ca42028a5a8c7f18fc60a4b9197223352639c66318e618da395c27d0e5538e62268b348aff12ac2bf4e3785be064422b4ceb88ea16425fec48508762ff2219c485086633ac2b14e2385d6388a71ac28b0b1938ce1dd8e318a36151a717c027004a38b6228854a9c5713041994e2985ba0afa713c0950439317e62f8c9c9c4b0abc18c4e23896e0bea1a8c35107a521e61f38878888316842204e218a4210a270fc2b906691a3e2c9868e97830d3c5e04e1d86720bd46c94dbf805e016a6dac08f1b6a36fc0384dd185c2023c5e1435f84d60d7a6d4c22104bd228e049821c848b091445144d389a600e2611c1a9184530761f0840c8c73107431c8c1c9a8b08b43634d1787b63342653c7f51a890d4e1bc83530561314e2098c52854b0b4c15241ab83563742649c1191925312e1728ca687bb146c625413f8b2604fa0a7c14f1a2d0d7e252835e827f0f746d48571027e13ac23985889b5311942358da90b11376e232868299b702d45064bb98b321b023b1c5930b321d8a32bcbb90cad0e1e2cc8cda84c718e42b1423b841a36da116c387045a1a4430482630d4908b6116823b1b3b12941f1835e84771b14132823a9a170a641584ce78a42342a266c4ab0999338621a8ce0988b12f46224635819e18d22d4c52106fe0dec15685a899cb0dec1bf83b9056132e62878d9c8c6f143467244e9832e32e21c3c27d169109460d084bf041a07e211dc50b08b908b6287826104fa13a412886490c0617fc11f8d9d045a14c411d809905b20e1c31b460787e61d3226ec3050b71118625b83f30afd117613e845d0aca118430341c788d611cc26e41b7836e071c23f4bbb8746103a131c27d04c52cfe0d28ce68c0f117459f44618d0211843038bba827f04fc2b842f785ee376c30840c5814a031270dc49b09b92e362428562827f13c41e8413d827a004c09f4b7797c62ddc5c6446396a207e20cec555033a0b9c2314e19831605aa70bc43b08612076255881c98a7113445c422f82aa314c300822e9c2b01a40994e1388ea076a213c495084d384624d81d89c1f))) (q (q (ReplayFast.packedGroup 6 0x8c43d843df87ca02bc20283de81770f94057840500020f9405780bb07bf140c277840306f502ee04682e301c2104c20a82b108ee11e4282846701ca0dd41ef831d182206444308e9303ad02be1f2805700021eb405d80af04df14fc73440e188261362057c00107ca015c3d680af0f92200c05d82271a361ff2057c413082a02ec17182b108ee119c20b8375063a022c01a8011013e02bc3f183df032e062c40182350ffd02ee05d836f06ea102205dc819101e0b5c3e480bb0f26020c070826f01a603544018dd1102109be24c87fd103205f40c4c5ad0b9a3252070c0bb093211bc23c84671a82137c73381d90d5102ee3e48413082e105404580350022025c05d80d301aa200c40882e11ba20ac44008d41031102ee20a8417006a004440784990a0a1444044880101761a0c33887c90ffa08a468a88050326199407081c90492166c13746838a06141405440bb882a105c01a80110116140c2828b6100d602a42378477017637c2288cd7d103212643fe817d101e0b5c27f862b06020c4468f8d151ba235041a54499903211dc2338417082a203c16b8d291006060c28884990f92322c33980d310020c7404480350022025c65e44998a22204c69488031032203c27b84770826119c20b84ef06de20442a4852b093231c43c9831d060e1b4a288c8191a52200c27b84ef06ce20442a4852b1916126623784671a82137c3b043e580ae0f9440d41898602203c40c82d701120d2c31585cf015a327406380d30fc600ac4018393031239f21f2c00109320f94237800109ee11dc2818413082a0f8415882db07320ccc44a88a1115222d419285108c83104c20a82e31cc112661f28406883711dc2338cf687cb0d9c1b7867308de11dc2338417082a0c741d58c7506661f1401a8c8d0022140c282812301510e7e16d8e6084c711bc2098467089a39c4270405780ae098c00040578002190402b85fb1019085623784770671015e02b800108de11dc20d805708de11dc20983370dba11dc2378057066e104c000879905c6140c3568453042a037c076839f0d05085600082e30826114420a82b1086a11dc1ef8d5909320f941ea82148d5b015c2378479032a062c422883903f60794356479980ae11bc23b8541066e224c237841308ce1b7421b84390dbe1b842d084da8e63032465f45e1878a0e3c2f04215842a1b8a341c2010db119ce2818413082a13bc72682b08c8311dc159846f00ae0cdc35c4633812218ca2fdc0570a8117e645c884d1141162e27b8503073115062378477083514461c487488557104c20a8027004a007c07682ab0561106e19c8b728557140c27782ab06f60394015426386462dcc0f1c1e3113a0c9c44842158a22122c13142019a2608041c4838b0fd50806446838f0fdd07be29e844c83c70ca4195888a8283323c0204001800222040a087b711060f14281847707a211bc43e833906521b6a0b1ccf101e90506441800111020f142338477062e140c1e88d7d1cde1b32031c2dd072500060b181ef042a21fc0a080010faa027c441810310fa078c0318087074a2f6468341419106040c0f787e9040217542f2887d010e05020f7c00103de1f52162c09d016d091e0ec8274843b027c5c7421580020dac3ea4201813a3a8405b41ef81b20dac43f41e3910600043ea846f08ee10541c18ea107121fa443d80bf0586106c5c741638402202a02dc1cf02c5000602d87e90002214c2098227104e2dc411a883680b721f40f180630002214c0698413082e07bc4218215104e08945b88d1b02c6219441b8885035e073c74f8799179e016a10ac001044e214a0f7c00110a6322c74d41e38002214c03a808900fa020c04388430f6e1e644058e95006a048c41b81ef00d503be0c381ef0c81018e16282d505923a5c43f405b8062020402040018156140c2828417082a21f40778e79106e17e4000884302e6018c40580d103c621c410a81e103ca1edc02d808b006a0044742806a80b7018c73c88370002210c0b980ef0f32016c653421590fa085407785fa83c705cc0f185fb042b19cc44341f9860e0112031c001108639e441b806310e2078c237847903f21aaa100c403110d018e07580011086018c73c85f9179e08043cc8091108620dc43e846f08ee11e40a481270f6e07ec441833903ca0ca4356420180b6350a0d8c08d16b9016e2098417035e06c464488268003018c73c88370bf203bc5e780010f6e016c3cc802f042a202c1008da1008239bc0d788811cae1cc441381e102e21a0c07d8125080236fc3f4887f1b8a1712100c215101600043db805b0f3200bc0318e790bf22f3c237847904023a3c398421580021edc02d8799005e018c73c88370bf203bc5e780d11d22209c0b884ff0bd203fc09d405b80021edc0c98e79106e17e4077846f08f2104c20b84ef18e2024c4138171043a0724332821503c2080401982471016034407f84ff0b8a016a123c0eb029231ac1438cd704e5087620b84130a810006694882700022dbc1148864800339e441b80630bf234a4413817101de091c40580d109fe17a42e68bcf0f320004047819318de087443882370fd203845d9858b0d8e0a145b4468381d61e3a2fcc87d0826105c044807d0106210c3db879916de150663888650452209a031ce79106e018c3f480c91d3a03bc2d6887d0112) (ReplayFast.packedGroup 6 0x126613f866c88a712ac267445189561214272441b82d207da1cfc4850ad109b6252826c8727046408889da85c324ec08a89248557141c1bf426f89d613e41bf420998c62752103c17d05a633020a0c02f00ee05046df41ef85b6342a0b8c2210c09055e0f282068297184416041378aae1574138404d83762cea00bc04d002e00543f18001054211dc23387ed00fa1eac6be831708061fe2057c0010542349a026c0af009a02a60548000809b02bc02680010542140c277840106f902be026801708ce11dc00082a100ea33f40028c01009d02a615084ef026d013600a801700ea000428185050826105c407807d01121eb4400803501de052c63887ff01521ff40268819015e08dc403414b882e105462040178296005c0418015101e101445040178296020c00b87ed113202ec44e414b802a1e4c00b814b080a1e920a5c7a10f221e7405dc38b013a045431a40579a7e000200acd3d0412021c209841718e202ec5b7882b006a219c02b80870fda08240008417082631c441580150832227c05d80ef107600d45c780750a06141405480af046e21ca057c19509ee140c20a81f1015e364c5ad80e90739005604384170412104c638882b017603bc41d803516de219c00a8873046e1fb402bc21d04521f6200ac20902e2064c0438417082631c441580bb01de20ec0a58035171e025c009801500ea140c28281f100ae31bc03580af0fda02a40d780fb16ca055c44e82dd0bde22642ea838b016d05c6043820901762dbc4338417082631c4415822310ad04de281837e80af04a40f8806a803335ac2e685e7027900060f782ab0836015c09b80010592006202bc171082e05bc0b488328033015c6ca8018826f0e7c237846702e207bc26f86f880030064000813705c2015c449839304dd106e1cf846f08ce05c40f784df07bf1be444f439f877604da0f7c137000207bc2a18e6883df0aac000813705c2104c0f7844d08a20eb40b7819118ea0e7c02b80191b2a0b241ef439f883600620f7c2ab00ae00640688171000204dc170846f0826119c270853d1ab6114c0b781ef16e60e7c27f83df0592106e42b822710550f7e00c8829044e21521cfc5e90556015c00c80d102850aae0b880570413021c042884683df11dc2378333000207bc09b4019800204dc00c81ef875631d200cc001026e0d9c1b786730602015c0b887cf010a1f5c3ec82c903de0d2c31885ed0c5e17f42338477063a04f40a180190412078407f80af0f5107be0b88001026e0dbc3e784130992132c3ef81ef0fb905c6000813706ce0dbc339847708ce05c418e426f916635fc3fb4171800204dc1b3836f0ce60c0402b8171010e226c3ec8d6b0ba6183c15583d882e3000409b836706de19cc1808057073e1f640b887a901fe09bc2e48bd50c62179409d801b068a17ec19387d684df015c07f8001026e0dbc1378c8319021f5a0b8c417082631c4000813706de0e7c3e587d906ce19cc18082e100ae140c282803501de37445c787cd0fa202a40b880d707261f5c1648cc2873f024c000813705c20dbc02b846f08ee140c282839f006a2e3c04b80a916da0e4c07d833300d90e7e0498417082631c4000813705c2015c5e1839f07be0f9604d80ff16d90f7e02b80d1000204dc17087b30f761ebc3d5817b07261ee416483e4873f015c05980991d1a2db2126c2c91759057e2e68d80826f000409b8641049a057c6948e790ff50936000813706ea09343ed80571a92226404388a707c90b8e2d68bcf1b1109360af88a7049a015c1718301073e03642d8852908de119c37c8c7d09bd0e7e02b80bb1afa34f2171c001026e015c1ef88a7049a0e7c02b80d9003a18c431d85b105c610ec1a542e385c6222a1efc075017634f401a8d90873f00041cf8136849b015c0008137113e021c06c88a70835057e0008137114e015c126815f07be227c043841b86ea0f943ee43df800204dc0af8057049a229c1ba83df10ae1f4404383e58b5a17346b543df82be0f7c02b824d114e04dc000837500ae0f9404380bb07c235f43cd43e580ae16b400e85cd0c7a35a46b587da82bf11e42098467082e05bc1f28181030605f40bb8841104620d40af8e5910950f960b7841710be05d40b4883e87bf015c03f824d114e2f721cfc413082a0e7a171c389113904de02b8137081108be28a822e85570f1444e426f81fe359212bc0d901961fba126c0d9045b035c42c40bb810e353a057c46f08ee0ccc5b0405780020f9405780bb00ae09bc20282ab011a052411684f708de11dc28184790a0a03ec1e881270246095c1ce8c750402229c19982e31136223c43a88ad10d60c94126874085c7080427b8503073a0b8c6d288a485c712643f887ec845b0aac04684f708de140c23c85050292049c0918405073a097c2c88c750d8e080417186eb045a1ac2171c4790a0a02341558149024e097c2ce827084df02bc20183e480af000402b83e5015e100c137850309de10141bd426f88ee140c1b787bd06ea0b8c63a87b907be0f4413743df87121f02171c36f0a82162a137c3750f7e31d43dc846f08ee1eec19b87c1078a0c943bd40bb815e0f9402b80010826105417182b1017610141ef8375083609bc07287bd029203ec09287bb0a821eac16a82010933027431a426f85c6038413787b308de11e43da81fd1cba)) (q (ReplayFast.packedGroup 6 0x936043813b0bd217ac27f824d0b9121ce264871290530214414486590e6261a3ffc7ff10510aee15d88649107040c4f54881820627ea419c0d1106521fe415887d81362db243dc9d7130e296c6bb8a5690f30a8400081cf03a607042148d6f08fd21d62ac85830fb7094c28442bb8fb6295c4eb8987057629723edc4cb0fb51ffe04487fe90d7241c2658904908f26dc26589b8800713fc2dd83091ae2000c60347f590ea211a171c0d7099e0b8c27f8c070b76000c3fa804311e11fd606b858b10d61fd2171c2e311dd214e46f8a2f139e294c4298a308fb71f6c1648a58906f020c41b4875859e0b5c55348739306132c4c548719456132c5204619930e089c512420793ea268456d8acb14d2081c47d441981ae21c2169c41905a61862438c9e1131e23a45378a73013201fc169818319790416084810511811fd606b8bae830f061c015417d8fea269c0be898c8feb05ec0c189908fab1f544c4891912ee23144c287f513151f5603e808712311cc603b87d5193a17442de88710e6228f44708da3126921c6530893d1b46239a3eac0770faa2492435c8df01fa2332433ca3901fa27ba432c983145228dc0bb883690c7034c06880c913a121661698ca090af17442de8d888fbb265c5598aa315261f744f44853819a162a426c0750055211e55982d315451f760c187dc8bc300c40098083155e27a455585e115610b364238b2b059a2c62423c2d705922c822f0c1150bc11cc616b81830e612116087810713d5210e421807f010e23c2421c8df010628c203bc84300ee020c03e88bc80ef238c03b8938908701fc0438079117d0f661e283d89077168c2c1812e907324fc08889de906f28c451b89cf05ae1cc23eac8cb13ba27644e88da301a61f523facda305ae03340c187f49067035c06589788c370e3c30d482b9332265c48d8c93133520a664283471291209e09687f902611c4e2d8870c87cb28dc4ce83e5129910fe38b843f0e25206e4768a9f132a28b44f38a9d010635fa017c9a111f6255401789f4901727fc088895a900f297c07e8a128fff01ec49c42db85b600aa3fec97f138e18944e480cb01fa0a7c1e2813b064637a42f247f98ab203042c180a683f3236c0fc8a188fe326fc5938d7f14211fae042808914b90aee1668730853f11a415d829f06fd1fa6146806e8c4b27244bf8625137500be01787c88fbf04340828a1c8fbb0b4c3984741860e1d023edc98b0e6227723eac7d50b751f662338477063506063ec87db030205cc53f47db8fb229d40bb8a988fb305d40c1817f14f11f5e06b8e5e8fab060c6fd4239847e059411c47d1887607f2104c209022e040408989248413082407f80fd12550e4e170839301fa040c49747cf8d5e1a6407886bc85c30e4c17047cd91a20c9c45d47cb824e319a3e4cc5f0081048619581208f8b1f143e48913060624223e4c305060e2c523e2cb11121e0c2459247c19ca20ca419289648f770b3c2c547b99352260411a89928f6f012c01547b582ca10ca3d9c2790d550bbe1778b888f63104c250847e8f5f1adc1eb8b4b0d79191e61e857a824301dc090464587b2191c32286150bba0a8c00180f48e371c3c38d87ad87d21c420e5c1b903960cc22f6c07f0b7217b400d8df28f57029c67747a9847e1d821c9c0ff07251e9e50e823315c90ea616a83a88f4b023c015479d95c60c1c56c479b831600aa32ec0d70cb91e660f785fa8d670fa41f686d88c030a0c35544d984fa1aca20fc4d90c02107a3cbc52517811e462928e090a891176289826508b914b6284837705420002218c01f04810e165be86490cde10c41c2852c8ef726b41138a6c832708fc298418f8326063c0ea474181063622395c12307350c3e2358473061e00e46c7470b813a044407a46eb8b3a301236ec4a11b8109fe13f8c508d6302c4005815c8d5b0ba417d44418a4a0ec422044b382b20c7c1bb44498a360eec2cb85230a8d0e461458b9a865b126c2d0886308921f1a175c2b509660f9c175834d07220cb2267c6ad099e2abc1828aa4899f0c2426746ad91e623c418188ee8d530f5c35e467589763802339c2830e5507f665c86730ce904ce25e84c500d211f40fe8889041e084415c802b028a02e409943c1828a0f020b3c4c302cd12362868cd4845f123411746838aba308a219c50b086519ce28785b48ce31684271430b890e0c2a336c2e5032a2f3232ec17f1a99162e18284ff0b76010c001858a849b021c1264121823a032404c838f056e34c2085c10b14a22994090893e82171974583810b12e51976087810d12c516ce60a8be2863f0abc1aa83a105de012418f43ad869e0eb42f7415782e616cc0ab46559a8a1c5a320c0010f2e0c14439462f878a0c1c3664625871e2f4a30fc0fd016d0f9603c83e4856f171c30f805d00060ada2fec10d027517ee1a785250ca9008e011802108a912b625682b5087610c432e832c88bf13e42a28db3032e117a2f7c51b06f517b603f8d888b930b3c16b8b0c8b631c3c38a870b05ce0cf42d886250e3516c638785930b2e1c6438b850b10f2345c388459b8a4a146c3d341b58912066c10281b48b170c141678c0683cf2c240f38a8c8a8708145ba45418a262e3228ac279199d07964a981e514f514461138a2289cb148c2cb861084db09b42b844d98a2a3132267c3071545) (q (ReplayFast.packedGroup 6 0x1dc44a812d04a61f7c0ccc6a10d3e1a7424686a280ef01b40dd84c9077217cc0e6858b05760ef404981c5080a02a42ac857700562f0c0b7820b16c2094c03b803908fe013c186823706c201fe2c5807f02bf03440af407f93221f5c4d340778b0a04c461a406d880a02841dc83bd09920aec226858b00fe07541a081d100ee07ac08f80210182003400282b100de0664036424d94c6239c52e862f14c107ae042831d117621f4312411f9b8e058203fc4050142162c264844d05760ee41de81af00ee1f5404787a503d603ec5e1816f0416063467c806f0012001415880c1025e0c74170811f049a01fc486415f899211341fe828d01820db404b8237197901de2bb8405099211342c58253077a02a403b831906da209c61a88bb0d3101de2bb8405099211342c5825300ee04b445d887280ef15dc20284c9089a162c129807705760ef40af83fd8262030a0afc58b09921134054828d01820db404b823702be23244e489c7124626fc1838b3882bf03440af80ac86c3021c03c8968868311ac61b431d94c6239c52e8a6107fa2962189c4651c250bfe1d08718821f10ec351402f821e1cc45228225005d0b8641983408463132c11842bb85ba0b020dec1bd185102862c980a085570b8421f8252851b038c3fc42538bd629720e0c0e901450666137828c82a3130c23140a1877a0ee4202815106e20d8c1b7819903a6132405882711a12028444a825910ea11dc18b82ba8333054426481988373068460d419986de0c641b18371077a15dc0588271001a00140508d1718b6096417f8585051621d45bf8073089a1be43e188b3115e324c44f41519cea05440dc81cf03a609c4054840507720ef4264844d00461154290849f19f6013c6be8361000a209c43a80c10a1905461dc81b9039e07240548405077a1564138825306c20db443a81c10b02130c64f808b02a208840988199018208243db887283830704189887884a706e4137808b04e2073c15581c9080a0ee41de8577058208dc12c828b0186094c4148833072621fc439804b005605bc6a642538a2221ec26585ec837339d40dc41d1894e0c720dcc4c9037216142c181d10b6202a41dc83bd0ab209c414581a50512094c0618c9f06322eac2028559099218643d88457004201c431b4713889a0d1c250861916be09c22d8c3b90c451066202841883a306e42c285b1037a156405481d108fe10142c183bd04e20a2c14482530186327c18c8873072600f4039470791761c4a2d8c7070c3210140dc85851a2e02a41de84c904e20a2c5bf8b890186162c38988bb14c6239c2d8862f114d1c1e1dc81b90b0602a420283bd0ab209c414582530faa030c64f83190c6f0e4c43941b9877213240dc83470c4618da0dcc1b9037a070c1dc82c1080a0ef4264827104b208845d281511c1603040c08cab025e1c4c38381ec837306e431bc271034a382c23281d88a1b082438941b9837210141dc83bd04e209641108e0b018232ac09787d5041221ca241c4830a1a337c31b47198a4238ec008464b8a42331230cc46b1be917c654b894719262a5229ec0d101ae26821a3c53d07f508a62bb83470452132c2f68b6d138e272464989228bdb15dc2f5ca6314c2324c49e4229868e20ac5b6888c8447088c11489ab044e29aa2d8cadb14e6089c4df456581a632f2288c9830a2228aa111c229044a088c4c7443d8a261592114ca69134208a456040038302000c1718231067f17b4265833f11763532001c0850302214c529800304610ff64ee83070be10fee1728baa800721c445388a909960334473800314a90aee1c985ea846714846e74107810a20cc0a185e50c96206c08384c90e3216c438b854f110a08ca083c107103508ce3d383fd04660fea0f6c2bb010b02140f64237887a08dc58b82c7161d0d064318977019a2612171c0850fea0b8c1a08a928b1710dc21d875e868317b404286190b1507e664e81f8820f041c2658836808b021c264844d0276179c2f48bcf09fe10f41678341008a241a3eac08f0f4a082c0358071001200f43e8c2bf1c551cc639887d48be30e3c6ba45ed8fa21fa22c5ca910b1623aa19fc43d059e0cfc1a088bb0bda17c23e8c0cb01ae279426589fc8c33021417145f190d623ba2f5c4c9025a221c389441985c221ca103c8330fba081c3f88419028617ac113897b10b2211a042c085108507b642180890102238a0bec7d1117a132c30c8a3a823f1fc4419813b0bce2f3c2e681ed03f217c464e817c821f1f544c34107823e0214432810f020e287208fcabd13da047c55048bd944e2904113898a8e0f22e407e88bb0996220a381c707040a1c0a429cb671086214c51548bb81fa040c50e4845866a0b744434837908a1f4240dc81b106e021443284cb15f626c46bf8a0490cb2c144da8d7f141520de52784cb14951f465b38865146220dc46f45c99422041c57e423785921722119c34d0fa108c61188ac5140a08d45414231846627d411889e2846708cc11b8a7c855713cc15547e98196035c4fa408b811600d43f48c8c917303f40818a0e9153273c26589dc914f28cc2658a60912b022c01a8c8d00de20ec146488d926628cc6498a34910f130417ac339066a0bd415f4885810e0b5c5ee47df8fbe248c4a1822912b917c6126813b0fe2179c2f48ca50be22c2c5428dc314e1) (ReplayFast.packedGroup 6 0x4940e5858e8213066409084c90776000c08381a716f2132434c858b14ce28840848e388333041c26483bb0006069c076812108020c645bc81cb18ea2fb41d1811d899205240cc858b011a25d4510811d1c71048608383e103d60eec0018cad0992041c0d38301080232ac18c8cbb0b12163c63a84eb0516049c34781470242086c10b818d04e233e2090c169041236242df82cd024218c40df420b9af221140f88217194631743ea41dd82fa2f9433e406191760182083c10700060774206420981021782103c08101062ad20eec401077603b40ee8003099205243c7808d004605a40a88003108a0aec0ee81f9186a04820fcc7c1060e1b220eec1dd020f0f8c082c3bb0746041c08241dd800607742b9840d000604146bc81ed824e21120eec1dd07c6000c0ed827083bb07740f5c0030819077600181dd080209bc2c6858905161194720827083bb0d9c1b6800303b609b413841db851638d42c784fb18a904861668a13121e270458c8b29024225aa0e5c4011955034606880d7135107163e287c10ede1cd4667873e838725ac08c8b28837f1f041a241bd867a1ae2007c00f092506ee5098a89046a2b720dcc1ef1ade0cda0dbcd1b0fa5069e172845503222d0a069c0c901a627fa0d0ca2113de132c509418190521ffa0bec1f10cf902a605480fd100e219c2658a2082d323dc48b84cb121d059e2c58b2a82bf02a443e899f139a132c4e04151964a2aec2658b328287072402a40ff907203fc07e8930821f37f413940a996b228e2001c593000602a408783ff0982050c5f68c750631050e05483bb0746041a08fc27504b9043e60884c1067232c417c8052820f1b143d78bfd0d8500de35e86c50d861ae435d80370d6d04161dd83a3008902a61d183bb0b26011636286c30d72011435d40a188ce11dc18b40858d7a1ae417586ba80ff18a426786cc80eb1a9410286aa80c3277408a8a62808b142c5da40418982393c3e8400f81fa220a001c3ff00060ee4007836f00822ec40224041801e000c1dc83bd0082221c0308e2b057e00340584041801e0dc400185930772156403a81c109f6160c0204075882a11dc3e8404b8942373a007c0030982003c03a804905da2fb40258c751b5501d60078003077201166be8886801f000c00784a715ad003e1dc83bd00061014082800f00c238ac0228c7504dd011626483bd07720eec0308e2b00fe2d2c6ab8075008901fe03f81d51c6e3264250823280ff06543d2404580c238ac05483a300fe018471581ef098206bc2ac8085036e1e945d9816f05c2162c3ea824d01f60114111408583aa054c2c586bf09061b0a03fcc7519cd018619780a10681003e08280a907760ee41de8003080a132400780c1001a0d5404284eb186a339415f806100fe38ac015815b0c3102166ab8075825230d2007c1050006164c1dd83b9077a10142bb84c9001e13ac2c1826f18ea38ac23e8d6f1b9a18640a8834702b60614015824100c2060436181ed020e1a6421d85c8801f02a42c983bb0772000c26084c9001e188c389400f80060414054859307721014260855900ea38ac0de81cb18ea0afc042800f04e239d4623816d030205f4171833f040d01d6082859307720ef40018405065e01d430c87d519da09c203ac2f90b260ee42ac80751ade070c04283bb16e239d40c081ed05c6162c19f87f0820b211400140c385da35f2050ce2b066a37940c687a480eb02a4673815905fe09c41108c9e8083096413840038776000a017c46708f20772001c4c9005e0dc41b780030942339c67d82e508a900de1f38b528007101401b80a1005e0dc472480e91af60dbc2ac84c9089a010444a81d500da07042c1883b16a206e40a8807118ee000a036c46708f2076a020c405005e03a46bd83a3025a0e4c0cc4037877200bc0748037011e1e941058d2100dd00de26483b90be6101401780e91af615dc1d1812d0556162c45d8198805f00bc1dc806d0a420a7c2508d17080a0ef405480a10992373c15781a3006e35f40ed81d5034e06840d28c1b068e0bfc07d809700821fe40f5843b0d85010604286c3087609345b689b50d5609e4357403780da14841dc84a10992373c157802f0142010403a8023068e013c01b81d680eb01b429083b9094213246e782af008202a41de8405104e30d405081a3005e345c2ac8577085206fc0ad802b049201d4023829b0f6216140b3841904121c1c118887e808302a41de806d0a4210144138c3507721324017829f014207541a381eb0726043a017c3b900da148420283bd01520284264807f0a420a7c2508d17015206bc2bb84c91b9e188c1578429176607140c682e10f4a2134413802f0286179c5e785cd00821fc40fc87fc808313240e281af0ab2030c0db829b005a010408788b9020a1f3435c40c38b0a0824087407f89420a343118429031a030c3d2813080ef36ac027406d80da047c03b840507720ef42bb84c907460aec226858b04a601fc45d812d0331047e05485591afa022c5b0858104de0c34627407f8b16132422680a90aee0f9412987eb00fe05bc0608097023e057c08189c8823f15dc1f287eb04a608a45b689be80ff00ac025811f099211342c5857707ca1fac12980a90182371c0068c7b056208dc0b4818100fd01de0368593080a0ee4050857709920e8c0e285f30b16))))) (q (q (q (ReplayFast.packedGroup 6 0x17ea0abc527173d01ee03d8156862b06942528313068211fa026c093009a0c52215c0210861064e2878192885318a43ab44198be22a4a0fec7550ec61d6c3b2834d0876154c0fe43fd847e1d621fdc51b18910f9628d83bb07c2127c15784b2879f31d419a4205840a1cba1b8c4970b3e15c21b6c3e30b3a0d821b4cd03198e13e41be436787762fea1b0c3bb080d0c7e253831e84a308345df8251169a35f45a8861886bb13ec2a34355970609dc67a435395e6280c1c58af685ff13dc17f434784d631b219fc20917010cf63bd8ac2866f140c27b8336861f141c18743378a0a37fa197c46b08e6136a13cc11513a509b6136827914990c760bf807b0ac90c5e00082a10fb10c3e60c825e861b0d4c5cc43098b161d7421c876085ff13bc28285030a5906560ca854885db0d7461c42cd859a0aac089892e85d713bc27b854885c71114221802a859b045c155422593962bdc1128ae6857b12f417a426d84f209b2155c961022228220c0ca1702260602153caff0226285214fc0cf01aa036c4bc429b840207143f941018202390a146c1150236275213cc10101fa28220afc15f19e2358a137cbd71905072e25081ca84db044c4ed426789f20dda131c5390a6a142212ac4d319fd094e2858bc8849b09a436242498d5e1a9413386c4846f1a8421c86a2846b126c5cb423388d611cc27042318caa1c22114c46f08ce098c26d4223897617da10dc96f142d084617284e2841f10e431c420b844209546224209841e084401541f98516381a09cc001054220c440c889f02721fda0f9cddb0ae104de09b87db04e107b608c893683d707ac0898117126107ae4b181111419071604e81c482d305a440b811b1011079e03c85fc83bb020c3dd41c58196187a0dfc47b061d014622380508377147461841a78952112a0ccc55d1b6106065038115160505a6081810110ed059e16e82bc82bf00cc385415b8106215a0a8cb2919522afa090c52119950476339811d04f21d0a08ec6730e75041e08381098d66181c36d41078dde1bdc1f386e4804710ec01141058f1204141f683e90f0104163c183f30f1503a65c28b8b08a502fe47c830706122b2a04ac15b0c950216363807f8d7a0fa435d405182b61b72022c8cb022a239201bc03713be0454532403781fa040c50f4023886e1de2001c051004600dc0018d7901d207b472a88448047000c01b807f012a00dc3198003006e0dbc04a83bb004613242d882bb074603ec09080bf008a0c04178823701a606fc04280ff80fa0d143138bd5190501160228095812a014205fcce71c4e0a9a04ac0370776008c04a84c90b6203a40a480370006340c1b7836b0776008c15d8cd1195a132410b8ce706321f1405f8b2514362cc458e8b15064a186a05fc58b122e2cd43178b2a8047000c01b836b081a008c05f8633006d02fe01b836b00061034011803706e20dbc1dd84c9017e0b940d3844d009631aa05fc3bb004600dc0018d03195a2d841b5836f057615dc022830116f2054406980bf1632284c594861b162102fe2c58b35192625d2022c3bb074631ac08480448047008c028c03706d607aa011c3bb0006132401b80e900a20524011802107720dc41b783a3017e012c358842a817f05242648023017e047203fc36b0819014601b836b06de0c6401b836b00061034001805108ca163c01b836b08d60f3c6818cad06de0eec15d84c90f9601fc0828c4b020d01fe2648c05094a11340a8807f0b1603fa083c003195a0144232858f0f960eec1458277006e0dac2408d0306de0aec07484c9020a0b94011879b038a06ea082c15102d207e43e280d3142633244b540ff878a38e2028c03706d60dbc18c803706d60dc40018571020900de001803700a235e461a8129108901460b3803701c6041c060800500a2024c1f0804e80a300dc61a84c9020e059c01b80e30182001407f815f034e008c111805082bf000c01b8199020e2d840ee80fb0302057a0eec40102cd06666568c3482cf000c2068199006e041c00181dd1af2059a0eec09301c634620b3c003057603fc01b84c903ba069c1808199020e2f9461a8b4f16c203ec5bc8166833300dc0cc8c350006049420641998992077400180ff034e041c2bb858f17ca35e42398b61174206620eec003081a00dc083809101c6349406040ff806e038c00185590a462fa4060846f1b4d02a64228208806f02a401b80030992082c05481e7006e000c0ee80ff045102a60f38037020e0eec118821b000615642648233191a304c6a386111af207cc27b831518ca02a4111c367044508ce00180fe846300dc08380030ab208a430884f706422112114c107006e3234001820985760822111c3fb089a0da4612421b83ce07aa104c0d30e19079e083809101da00dc0a440d38f82394c72840378006034c60e80368397056421640d38802034a0b3c167037e0b343e0807d068a189c5ea805f0b16079a0c3c07d0112253a069c003006e041c0908301195a15dc26481350776069c0f68b790576024407684c90772066410d8dbb030e05bc16681bf02ce1f0403e80d2837f162c4ba40d38f720d1431580d309fd06660a8858b12ea2cac6498b34806f041c6be812d020e000c01b8121995a049c6bc8b60806f0eec422810718d6345c01b8109894a334a083c109186a04240018107183a) (ReplayFast.packedGroup 6 0x13842cc86c71ada132406c803f000211dc0db8333075601b4181802f0c56185427f82a301ae0a5c42a406d88ee140c00b83d100af042444e403f802e00b420a8813002a00fc206805700bf0eac7144057802e22b423b88af0002226c167846f08ce223c1998297064a015c264859909be0d24363862b0c4e10bc30e8bd5107a361473280ef07ea078402f87be80af005c44d8325115e015c02983ab0006168a02bc05308261d8421c8784807f000400b889b059e0054029846f0826119c739844d05ca138442484c90b3235b471f86c710b605bc45680d70cba0fdc238402f86060d2a016c4fd002e0bfa00ec8b1002f005c00e83ff00a639cc237846709b6014c697401d802e0ffc2378467196a007200bc3e3002d007602984130925005e00b801d005a015c10e847708f200fc0918c3e805b005c201801d00ae00bc23c850504ba00b4428802f81ca140c27b839d08de1624029847708f2141420a84ef048e34dc3c783370126131410a8333024e364c12f8d1d0239007600e80170a0613dc1ce802f08de100c23b850509fa119c20a84ef07a6015c045806d0c66024c26283331b262f7c26d8ca2812711bc27b858902d9022e1f08c6a80db11e42338d3903b900be00b805708060f840ec4017802e00766848056802f022c00e840f002e05cc23c850504ba0924049401782e60b440178d290826014c0368d4b08f2119c20b884b02ee005c0aa408b80ae34242078057003a014c23c841308ce105c00b808b0182352c06e884b02ee0f840f140dd80a634da060c01d01160f5423c846703ae054c02984130d8a1afc10786c28117140c27b839d082a304412b402d849221ba00ec0571a12103c02b802d02e6005c16880530002104c0458d4b1a6e3a2c0bb801d09fe04e431885e90182037426480e101f604ec4078793060a0d2a070c4c9002e014c23c8413046e038419184711172203a070c67d02fa083408740dd8826014c6a58e8b02ee0c2409c40c180a6104c1c9812d046d022e0b982d1000211bc23380e10116137c0608819113e1e8c03084dc8183014c37c408b8a0613dc1ce8173002e105468d8d9302f208042d5863b0baa20440e287ee805b103c02b802d07c2050a016c053030608b402d81790116087401a821d005a027c06e80d905a203041c184a50c762042045c05b00a6060c0bc80d903c613dc0b9817900a611bc23382c3058e022c2d1829b09bd0b1e180817302f2036416883230b562b3c2ea880f0fda226463f81c48587140c27b839d082a095a0f1c50309ee0e740b982d1082a35f410a812d07260b0c100863b0e3a078c3de4257825a0e4c10a82c304021c3a08ec31700a61b4c08e8640848f03840eec05308de104c23384e1089a17e468e876083b3014c237841308ce050c270844d0bf21d8468e818398ee39b2057c3031141014e1dd80af00a613bc27b818309fa0bfc0ec840300a5076602984f709de1514259846f17d211dc0298bcb18060ccc277833702d9060e201854682ef07640c181771069076642f8175107d06de00082c7059e222a02dc413082e016a0bdc0030d81014e1dd805282db041c45a40e188f2119c694824681b3005440780891001014e02982eb09de13dc2a3859d01c2346c06c805305d605b427784f70a8e168472d8d0f015e2fdc058416d81c2014c0db82ea82ab00042d68bdd179e203c6cb8792812720143f380fd00020a844028e6b0b721e52029c0e11a52014c20b840f0b3a14fc68287fb005e000415084790a0a097412488051cd621b44128093002a0b4a06cc02f08f2141406c825d049103660178001054211dc233831b082639ac41286cf02aa1a9a029c0af01c2014c24b4093900a036443440539a520004150846f0a0611e42338e6d012610dc1f081d700a5038612b82eb1a3608b40b6840f03b2038416f800108ee165c237850307a60ed41998107113a1e8442e882f02f607720ecc25705d6103c0b681d882f3130c41081791045076623c84671a3607642ce827484af05b424b840f0b3a13420b9c257093d05b624b840f0b2e168427b850309de05b426a82eb1a3608b47418173053608742698d028537140c23b83d305a213dc2378415002e0e746c98bad0666176c083829a845b133c116881089ab13f417f842b1cd90b4600082cf05a22262268c47908ce039c69484d089a700d41cc821519b905ce0b984c289a309d45fa81d8896713bc27b85470a8a140c2598398899f036c06c880285370a6c40a44c390422102259cc031795129600a84ff0c76171445288991ace1ef224fc811019e1f8a24bc50300020a842a6417382f205cc40f44938612314a065c0cb100603343f140cb8196035c3f2448d897611921d0c3a106f5120e26884d500711206381871488f708fc38b44639a02118a232c4e3196e1382231c51f180a303221bc00517e210da22fc52503460e743c8845e88af33642984453859e37bc1a54381850e06a41c0444b847e1d92223c3ab081d10fe643843e888b024c0268dd4888705ac1d6443f873a068c283856a886f015c1be84ed0071068e27584f10739065603e8329190505b60e48665032a228a0b5cd090f2d0146265834a800f05b40b58007004201ba023c29903de01440d182db008e004218ac861062910c61d58b9c885b08fc3a54157824a055a1a0cd5316e6)) (q (ReplayFast.packedGroup 6 0x7060018714836f1a641b58c3500460e4c1488675051e07c41118cb509c606dc139824909d20644049833c837f30d401b404180e201ac004803d008106de108848c80c71b1c03186bc835b0eec02340a78936029a045c03d0115011e1f18046833f1b1436087b50d8506660cf824480030004241404d800201320c1c001088905e6000836882ef00041284173800209520b3c00104c50556000823482870004105413b8002375209bc001198d04ce00081c0823b0004177410980021eaa080c001037d03be0008db481c300043464039800200e206ec0011abd035e0008320817300045f040af800219e2053c00116bd022e000847e80cf36f435240638d821c9c35c404787c2011a02bc23f1875011e02380ef07aa0d94031840f0d8a165c361838700ae380c159850b0ac61a2432f80c11771018e1ed804707aa018c20786c50d761af436186b70a163914344865f16a604ec5dc40638202011a02bc485091e1b42023c04702d6011c1ed86c70d8a103c2d083d50d6e1abc36086bd05d2123c13e80af0d2219842d2824f18b1011e1ed83d5008e015c36286c701161b0c28581550266059c02f848f1725015e363811d0daa1bd437680d707d20d3471184b90cfe1b8c35585a717461a5c087404780021574077837306ca0dd41ed82a107aa038420785a100ae17ec2928797014e02e436383410d8a00042928199035a019c1df84b1026209dc09b8b83008e1a4413485a500c5015e2d086c702e61b1c04285a100ae2e8c35584b901b9015e02b86cd0de21b6c0a1866280af015c084845b090a0bec374410985fa042436f40e1800203bc1b983650aba0dd41ed83d5081e168407085fb0a4a1e5c0f78395014e2fe410f8df703320d045ca8421035a1a0c198829500da1a62070c6c701c21b020b9c6ff0956035a031cc5900c505b62608e0b18ea11f471541438c420c2a09cc4bf047503be09c80ef0b32103a09cc3db0d8a04e4077840f0b42050c363416b8d863514357414387aa050c099c6c30d6e142c09986bd09ce1ae2099cbe30d022cdc5a485b304ee04cc35541558d6e142c5f18681166e2eda0a1c3d50d8605540a141678d9a0fc434d41558d320fc435e414382aa1ada09cc6c501de103c2d083d502861b1c04286c30272123c12984d9183e1aea0a1c40f0b42047606586c702ce041c08e814282cf0214361850b02722f8c3408b370af212e45d186aa81971b1c361813902aa032c3d6869e82ab123c02f8252823b142c08e8b450d2216945f1813982721b320a1c6d30de6139c370411d8db61b645a986c8821f017c2be40ef81de047408740ef8d8a03bc1ed83d5021e050c1a786c31c060acc2858b8d0d12197c06041438d7a1b0c35b86bb0a162e34344865f16a604ee5fe8389018104e636b8c1f0d9504765dc840e821f03bc04541058a162e34343854f095210ec1c240ef8d8203bc0b583db07aa038408286c682130bf400e86c8820b146c2ac852301461122073c525187e2e7a051c00101ce028a077c0ef0203165c20740ef8a3616bc1ed83d50d8e038625580dd8d7a1adc35686ba81b3032c37783eb0ded035e37a86d50d5a1bb2065c3f107ea1d32060c4a91c2d02be71e86ae814308143924093820609e2045c5a3081d008e011826c80db01b408d806d0202045c49d406d80da040c0f6406d82022932031c39f0da1017e142869880b709ec35a4057895612dc36f405589e60d72029c1cd00a90146323872c802f0b3c00b403f85ae0142017c4a707c900b61f08e248047040c146401d970e198a00ac283047100060008014802f0c140418d8b17a20d2a000c01700020a840504015803a0054000846f08ce00b4202802309b602bc01f401d805a0054202801c8047014c209844d002a10141728228802b005400b84ef06e2014c209802d00460c240298413089a00041508017014211bc23b8819113e015c191833300c600ba02bc41502ce00041818053082611344598893064a1d12011c01700020a840508053082613bc1b8844d08ce15d444d88ad115e008c182879f1afa1efc10a832900ae016c416405780a6104c3c3843b0f0900fe029802318a50056016841500be0052017c001054220c444f88b30fee0c0c27a401580da00fc00b800105420284029846f08ee104c00a8819101e20341818333102a0c943b484390ed9008e029841300461bf43bb401580da00fc00b8001005a11bc23b850308ce005420683d106660eac1de83b9011613242cc84df178e08243638e65005e0c0c02b402f88ee11bc1998001054220c400b80a11cfe0004017862b0c2a0a8c04982971125022e00a80530002022c18183de811711dc23783330a06005c1e88001054220c405080530826022c44f889d00461dc43b583e70ee9022e02980010826022c011889311660a5c6b986130545024e36384770a06005c1e880010542104c04988911cee1df43b9409388ee140c00b83d100a6000414b8453054a20bc21c81048117014c0008413060600bc3bb862b0dfa185419d889280db00fc00b800105420284016805308de11dc281841308ce39cc22682e509c2036426485991ada38fc363816f07a201b44078815059e0c0c017862b0c3a13fc06580630666203414b83251b0a0fa43b3406d805a105402f8053005a0b9471f816f08de104c22684671ce6) (q (ReplayFast.packedGroup 6 0x2bb457a8079078a1af203bc0191406017464e89ae80bb2bc402e807708022bd457b83c50032280c08a809d06de2bac16783030c89017657982d50032280c05d8af6803301f402e8a49015a340c00c89ae815b017404fca4902062bda03ec44700bb017404f8cfc80bb017403e838315e62bc416a8d55135d02ae0558db90ba60584307830107b101f6634805d15ee048c68189af01362bcc06a895f01f62bc403e83290159017657b840115e22bd41d583c5034e03ec091895f006601f41948c9300ba15dc2e185df01ea026c4d786b9010a0d8c1e541a7875630d2043c08715e1065e06a82d51d45056e0ad8c9482c30d3c0ec413f9366044c4be40f98556046408a892a8183225c12e407580ea1b02032c0650409008635c80f90042345c36286c709ce1af2010c02103061ae428d852308920f742cb8407008e065c5f58c430f9619ac0698797030d00860de86b901f20c0436286c3034e03040df8021072e1aea060c4870876030432c8de681f3147c1f1836d0d720b9c0de86c301f204fc2c981f3095a1aea09fc1bd0d720db407c8161027e1af20b0c3e70d76164c0f940f98d8e05841f683f30d7a03e435d41618d861b1c2438b450d2a194421d84cc825709f435740e98b4a10f2070c4c101c1008615a86b8801b185c0b0400b86be019400584a30a3e0984347851701d1002e03289f706be147c1b881930aae04ac05780e5016213ec27c80b702920034005846d0042118c158815d0ada167459e412b86be01944fb819304160c3460b849d0dd6098466980e98d86147c1b886c700be1b043528b850a1e08fc32986930cee1afc2ff849d086a199c115406f826a04bc046806e80cb07fc032812b01d20f8c5a340e981d21b02095c28b0d8d03a607481bb0d8d03a61358075042e004c2c986c680cb03a413586a50d8206d40b88287061e181427d81ab04c2147c2ab81b70ade064c2ce820b06ee34cc68480af0542107c09586bf00ca07ea0dbc17109f6147c0c98b5704161afc0558bf1045e151c2c541b58d8209ac355821700ea1a9424484ab04c2004c2bd86950bea19442a181b5036e1afa074c6c11bf21aac1418df9094635746ce859d07c601d435b8d0d090e162c074420b83262fca104c19717cd081e16a82d9162d081614a83468403100c1ff808a83f70aa400841ed91b2044446041e3965e392c58f41dd942a04444b641d9995e30b41bc83990a4207ba0cfca3f01fa22020cccd23081d05b632b8566820b1b0427286c50d8610ec254816d020a12142aa86ab033e06645a583c70d7904167028dd31bd61aec36181bf020905b60b686ae82f708fc3a9416d851635e42cc8ced09f213ac260828b043205ec0458d79080605b41bb417b898208640bd41bf8d521ada0d6c9f7057d068e0ee86c482cf326c0b34187857632cc2a2416f8736068c5b98c0e82c704544f8415f9486040c57340dd940203f452340b789d6099a03ccccd037d010e03c826f03cd004e021840d01ba2adc1d58abf156a004c4f7804315760f140af899f013602dc07d8123129e061c019832902c601720afc0131a0627ba06ec3a3080e010e0218ab708022ad41b5899f1472021c0ec887c8087004c4f783a3008e2afc021838307122ab4681801313de2ad416a8abf109e267c06a809b02be23dc06e894f030e0ca408c80ad990617142e780ac82bf004c4f78abf156a037c10380b701f6051c091894f0652320c64885c5155213fc0b782da816f004c63489ee8087004c4f783a3008e02dc47b815f187e010c091894e82bf2ad416a8d55133d02de00989ef0746011c55a82d5157e213c06e894f030e0ca4019811900ba17145ec80b7133e03fe06a83a4816f004c68489ee8087004c4f78abf156a0ca416a8c3f01f60dd4554830501fd004e55a8043002601de206836b008d010e4cf8099002628e404381d916d9004e55a809d0026100455f8ab7022a0e2c16a86348027004c203403580120a7403b401383c6267c55d809d156a2afc08a83c5008623dc04881ad155a0b7405b80130706057c01a8d7c82bf2aec1e2894f030e057a01ac2dd16c600d41b78076816f024455a83230652253c01a8d7d16e62f146d54013822a02741fc864d0c9e176431685c7016e006c0098d63068a253c1808d7c835b045404e82c9064a0e3c1fc864d0c9e176431681ad016e253c0098d9b1af9078e55d80c9013a02b42e9860f156a2afc6a883d907060e3c1818aad18ea2aa2021c20700620c1c2db804281b30e2c06c41dd84ca1aba0ecc103157d032e065878c839b0a5433a81fa8147110429281c50b420e9c71987990a3614941d880a30b5d07162d083668383099436241bf86ae0f320c1c3b10005014e023840a809b060c02680528377164c656408b808e1022039cc1b011601ca0c9c1ff075605ec1f1851f032615c42358b5703fe0eec1d583a306a21b1c04286c10d8631cc35f41939a2e064c35e41b782a606ea0c9c59303fe0eec1d583a30d821b0c36386bb103a1a4c3248192835b01f419382b681b3033c04c85d681970e341c58ad080db008c605806c8153036438d4041808e06b41ed83e1008206fc0e080ca808306dc02383b9035a07140e68ba9008202a20e6c3e107b606b4065c3d5019501060208021011e12320e2c1bf008d06de0238c35035a157c0db80370462) (ReplayFast.packedGroup 6 0x58625d8e1a82771c8439c80590f01037606e825e80af149c29181af174a00ec25d872f0022066c1c8869905021d4c0bd805702762ef421a82031b061d3a01dc0af0075055e080812f0031053e1d184568097012c50f40dd8352306a049c09301b904ee25a81e88017002c0da41378016068a097c00b049902be00580ae8257002c380410380161b1207ec00b0ea90116022810301fa236208fc00b0382093463686ae820b055c1d580110fc2149c4fb810506b2007c1ad8c26820b27dc69683588203002c13a40ff98ce104207cc3af05721cac70f40f1801609c40d180188077085c01d4023825e008a077c30915d100d63e38e1d1111002e0058034816f38c42a58ce1016d01f6206823300fa0cba05fc0bf11fa2b32005c0ef0402064c005840881df1674008816a81d70a5412d82ed08ea11f419c40e38402004a057c0110b4502864fb8d9f08a901c61d88dd88077028400940118022164c038803b0e7a1a6468b80f10eb500ee2c9807100761d8c2cb8d17089607f42878e0517fe1cca038c5990d8200ec2858011047e1abc6d786870c9237b2037c6af0d3203c4036cd170d7900ee2cb86c28047008c34c40118022165c699401180de01b4008803b184e31a4052852719d6097a01dc06d0b2e090c0378011080a16641008559007601c423a8581031e097a038ccf5174a15dc2c88e0b0a4e0694057403b974a0234038806b098200ec705406f80da01bc00884050402164c5ce825880df01b40a285990b2604140088ba51a123484037406d974a00442cc820101c6102407583b31b0e01b434c40eb986a000c011871481c7004410085930ab204bc0658d0304b213cc27d8507026e038c1bd40cb8756022a059c0b30f1a27ec1c489f2818f045408c892c815f085c20c8429090202841f580ab92b204444fd403d85161a62008c01101160eac0018bb880230a2c14482010b2e367c61580110f96334469986990d561ae46f186bc80230a2414580ab13ee10142c285990402164c2ac8b9d06f2031c00f8c5d015e351c03580b9007a00ec12e8e2b002209d425081ee815f0de44558ce9067206e409d847d05f214841d080af0c2d031e14580ab080a08041bc8d9f13ee16142c981490f1e356404688ab066a33a419c81b9053211f417c8521185e0e8460b80af9c1a09d2055c9f70b06161474080e50292023417a409f85aa371204ac06103661a9203dc5bb1b110176031805d00cb04ac36340638c021b1a02ec0eb00ba09dc688824302e206a45f8825f09f6141c1fd8201080a17ba012c1450d32018c08a890b01da03940318113022a027408880fb01d60094463891111fe2304481805511ea05fc0448d6080c7018c06f80e501da230c46a88d71b72174c31e860f11b20f6405588d305aa0c0c07f88cf071231d4468406381be018c20188dc80c7045403140558526015463740638806245202acd3b03e2126c077404b822225ca024c11b01f100d61f180ca802332ec0e8811e801b018430b81a504ba13ec110800d18da0a2c143812700960044279855d015e141c048804f0802002401a8dc90942339201ac091009e0024200814f19ca02542d44011812206942538049023a075c00884050802053c01a84e3066a131a025cc6d001a0a1c1458065034a097427980610aba13ec057804b09e6141c679404b834a00346368125087e049c145825d09e601842ae84fb015e141c1798b9d06fa0f546c7800908060f3c083804b1b96018c0b0404b8cd2338c02a84e302cd00360d2825d044213ec279861718da01840488b5d029227dc07681910806151c03d84a7023a0c440eb86750096003203dc061012231b45ae81a504ba13cc27d814901da064420185470202141c1108c27073a031c4fb855d01ae02bc17981af009e00241be82b109422dfc0eb867516a2338c15f8167066a05d4570809f00262a0403d895a8323069412e84fb00c202440a480ed0aba063e27980af173905d623d842d07de0ff20b3c67b02a21d820a7c19103bd01860a783bb00c1053e0b381a5167e07540a7825c82cf06940ba806103aa2cfc0b3400d9b3e00320b3c18f182e059a0c7cdf704b905d603081a500aa09720b3c1910aba059a056c17f02ea29da030cb3f034a383c0c7844d00c202b469983090b462ba20c7c18f185606947078061031e02b42d1819880c306946438313037a069470781d5167e018412e402180421ada030c5890516088464d814f0322018205ec1631585018601280bd1b3e1a640cf80610b2e162c3d441bd8c1a30820ddc0590d71016e142805a836f16841ea8360836b06fc3624041808210320b9c34d0c7e1a042b4845908b60bea0b0c6d500421bfa0a1c711016a1d32065c193080d01d610b8075002502660758098814302843a840b38166032a07ac4d702e502ee2808142810f1484043403f811200fa056c55d0629027e1658206813303b47174087855a0b8c213407d8cda101a03ccac9160214ac5844035853200d203bc08d0246398a02ec42b0291006603b801906a601dc5798019140601744d7809900f218d400c8a03022a2bda03cc07715e60b5457840778032280c02e89af013201dc524808716da027c03bc01914062bdc08a840115ee0064501805d135e01dc2e585d516d60e3c57682dd15ee0064501805d135e172c2ea8b6b071e)))) (q (q (ReplayFast.packedGroup 6 0x10414386ab008604a4093804d015e1b1c25786c30a1e2eec22b404d848634cc0d2855d035e014c02689ff1486055469a8b61120101362398105048634cc2ae81af00a627fc521807d013234d4026890080a7090c170801501f634cc125820100b2014c2f285cb027a274464e898480a717542ee80f707d20f1416289f8808700d414386ab002a09dc1218d330496029c09680b3002a090c699808700a6290c07080d10085021e019801501f6090c699824b040202fc2f185df0b8e179c0438a3b0a7a079a059c2431a6600e44ad40a781f60494053891d12b6249c20280d912ad029e01980a70402101405980870b86177c05fc0f701e60f1404d89a281672b544d080d913e9029e01989a9013601ce07985e30b8e021c56e40358d32005401a86c700a30fc41fa86bb009f0e5c35e40399a66016425c86c30116143c0a740159a66090c5738039006a02bc00a811f01a60a1c006401580b2018c35586c318a21a4c3018014807334cc01c80af00b2017c2be86930c061924361850f0a5e10d409c80150d5500d62ae8009021601045d280350022041403986990d56090c0594039848634cc573401f82a204540d0400d828606ac1218d330d8e00340538201034a157400f8183007205e40b8811d1af900e660486ab00c62a3c0f280c316c1007e21a82431a66073c2128319017e05d4028400d834a096c0d2817702c215740a1843502a6080400f8159029a003404583a30072035c0c2403984ee0a1c3558d330d8e182c34a86930b821924299812b083a1bea00fc1a502ee05842ae8105028600e4053842508460974283822116f6013c00f80b106fd03fe0578d331c8d03be2c58ae8800f001c0048132807b2c1c08b8972805700ac3e781370d5e019c07785591c0a149c01e86aa81df040c357845d0d8d00f608185130a2a05b4245848f07aa1afc07786b680570e5c0334027804e03fc0b5802b1c42063401e4009899200220c7c3910d8104e609c86c080fb01f43604187836e1b020c2c1cd0d81009e01386c080eb132403a41839c221b02053c0a70d8105ee0e286c08147028c360400180021b020bcc3810d8105de70786c082eb05dc3604173867e1b020b5c2e30d8103d607a86c082ab055436040bb81761b020b3c32d0d8105961c386c082c3372c360415f8ce21b020a5c5950d81050e6db86c082772efc3604133974e1b02091c4c908a902be26480ae82431684360411f897e1b02086c4bd0d81042e25d86c0820b126c36040ff892a1b02069c20d0d81026627086c0807b137c3604009974a0024355401393d604444a540098022004c00484e50d7100260098c43051613940f086c1030600f400480070132061c06940b39a6606ec4ad40a184d202ca009c1e10d82041400181db000e03fc0858053021a004c01e89f7048603fc360814b0386028406984cb085a2ba2086c6c10006076c6eb80528217076c34c410583f2037434c82431a66057a01ac06b006902ee10f80ba810f04640ca4027804e021a07fc0110c21010e086804281fb153c337869281e3153c5a085b50d0103be1a782af0a4204840998c0e81cf089c4a040e186460cac64b8ad2819b098408f4079986a022a002c08d02460012035c01100f10016613800500d5032606680c913490376082803a818f0eec12140b981ce0eb205ac08d08bd026628c80530132367c4fb82411c5902ce080801880f3001c308406780ae1aea032c0c70435015e03386c70706015c04283f316961ae202bc0570d561abc08180670d8e09fc34886090931015e03386c702061abc02b86bd00ca1b0440e86910b4a36ba032c0670706015c04286bd0d8e040c09b8173036e05aa02bc057169601e4360405780ce1b1c35780b3038a168435b806509622d2c35c846100ae1a52059c06702d501e6178802080cf004407840098022002202cc0110d8d002601d83b10011015e0ce8066808f148415781cb063e0dda01ac28f00690106145803b80222f9401ac01117361b040088e07000604ec2ac80350b1a014c275803b028a1aec35787b3160e2c041c4838b15f228342348178806b1a640088e070006004409d80fb007a381c01a403d81fe319c0234009820a014a003c03b0516004429380070082040a003c00900760a2c29385870022001c2918d9f13ee00f46158c6908ca015415e82c11a6602ca01ecbcd08c90026004803d0075002668b803b0516149c63482890022001c2918057000601640a183eb03c604444b9808d00d600240d64059943e04641f58931011a2d741fe89fe80af02d450f83eb0ead00ee09d80110a4e13ec0ed80dd0d3200d60858c6903d5001e0088ba90a4e1cbc2938011000e0a2c01a85590b0e015c392803b093601cc053844f00b205944a28a8715160cac3a440599c322d3c0e3403b8a4e148c01d80fd0ea61d44285817b17fd00ee293872e806b149c39785590a4e004400385870516148c02b8725006a03843a380fd0ea61d440b2843305ee0f5c3a640358936084c05c8034800f001c00885230a4e090c0bd8a8102ca1aaa003c13b0022015c291852709d630cc0c28e19000e0e4401d8cc502f603ba003c0070a4e01e402c413b802235e203cc70f05021cba02ccb4f1c3230cc291852712c604ec03c800302ce05d402c870502c21c7a0bac72302c21cda0b3c7290efe) (ReplayFast.packedGroup 6 0x2c1ea83f50cc61a4c30186950b82121400180a1077600bc62b86bf047a02da00bc3f50cc61a442d28540802b1aec003c00700220d3c45b859b005210ac104807080271a442d28b40802301640088103087a1a0459b802b001212ac00382010cc60d5422180848023004c02c80110205004e0038201088500461008d17001f1aec015812f000e12ac2a88009010a1af42bc83bb003a0d3434986b7008e2f6c35f400b80422d2c0054007805600340578156800b0004008818f02ca019a001c0230055000634c800f0002045408d8015000a01dc50686990002003c6cf8013002a000c0028077080227dc02a8007003e345c05480b50245001600a86990002045408c8931002a010400786990002045408c80048007005400786990002045408c80170006101c1d880048007005400980011a2e02a40018406802f00e400ac0370001004e00080151a2e004a00ac02b0d32000408a8119001e377c0068005020204bc03b8d3302c5004e0a580a3015100160158d9f1bbe0034080812f1252185c4a88c3f02ba039c48f4001801e27dc00080df1b3e3564037800504ee30fc00b83a3000e004c08186c70d7a005400e857f0d6e1a441f0802d0b4a32ec5ce80c10d7d00560078005000e00040378c69184e0a5405180a503520034080825c8027003c000839718d100160078001187e005c00289b315f60b546aa838318d10016007803b0002037c3c78c3f002e1a6408b805d000a252c4b3808912b224840bf809b1ac1001600286988003005c01a800f0d32000401d801501ae004c00d802500ba044c4fd89eb02fe0204018813f0136358450740319d12003a012c00100362a7c5048699006a005406b8013002e003c74481b1027e2b1c64e817f0b9a065c57d401b8d32000401a801501ae004c00b800f0f1e039409f801b030236e42e885bd0e82283c0898afa8037000434c800f0806287c0898b068027236408989028003005c01a800f1b3e004c130800101ae023474480550292009400d81b30d4a0184015401b81c600ca000c00f00021a62009c00f0d32006c000c0010806012a000c017001e1a64032804b000207b401e82d501060c1c6c485bb0b7e18c42e7834b1b7202bc018852901ca1e3c009803f0086036c06780ab0a7e2872021c307010636242dd8bd9075100f64b38111141d000600b8035001e1a64048863316ba0a7c01880ab1b72174c31e8d69007a04444b3897105aa0ea46aa852900ae02bc00680011b1900f66dc85d30c7a026c4978a0f05aa0ea46aa831d0a52015c00980af001a03d2018c921022225f200dc00f006a035c0468149004a367c02a81b11d12005c00d803d053e010c019808102fe00c4507897d05aa0622019c99b15722ac41838032806305fc0184043934a2b643ce80328063020401889c5137a0c1c04f807a806302040188101035e1f2201ec00f006a035c0468149004a005c0d88e890806038c4e5809b15ce05fc0408b291ac2272a00dc00f006a035c0468149004a005c0d88e891b3e015434c8a9b017a28040bf809d00aa2a6c04089ad1ac22bba002c00500b5005e00b800f1b3e27dc01a8699003610141db83b1179a023401e85370a760424025403d82a2057a00dc017165e080405c800f006a010c4888b2301062cbc1008b2d060e36242df86310b76003c01a804312222c8c0418d9f13ee1a6400d834506460b046d680771d1206c463382a7142a032456f81f500aa02b427f401b85920b3c58d865b1625005e00b801b007a2c8a00dc007001d005e0078007001e00d401e8b2f040202bc5968043122200c40418307002e362458985bf0c620d2c1a1801b05920c8c58d846902de056c61f89c28087367c4fb86991ab2035c06f81dc807b003c0768149011a10140638699007a012c1488c3f001a04041124041801e367c634866b116d00e6007808d029203b420340378d32014402c40078022001c06e8066800b00140d48042806b15742ad87ce801f1a64007855d0ab20a440b4400f81161a6400781a70725008e0068156801f032c06b8699005601e40118045006a024c01b8095001d00de0be81f1011e01ac075403580561a64080800d006a0eec2044035840200da019c0d502b5005602482cc801b06946998243006600d4020800d002a018c5648201026a04c412f8d09080a2e7200acd330066003409d80af048600d407d81e1035e256c0a08901034a31b412f81ab0392074c279841b03ee062c32180ee801b005401a8041006633d401c8077009a018c034800c809b00cc0d280350072097c6368d09002a010467a82431a6603fc5648105017608042188106807300d40208033048634cc02680530d56018c01c8ac880a7005401a8041006633d470a800d820e111c05780d3023e0032026c015006a01040198cf5034a31b412f84fb009a018c0348b9f020d013600a8035008200cc67a82431a6603fc56481050176101463c8106808736a46134033848634cc0218d0900661a640268e89033d01360198699008634241218d33002a014402c880a8067010c13b82431a6600540d2824b01f60a1c355804d00a6039405880970442097413080331a2e0164305869102061b0c35e85a50a2631841e180fc8067256c019807280a701340218d090259013600a8041024e022c68b83ab0109010e13b8d33006a)) (q (ReplayFast.packedGroup 3 0x43405186c30756022c0a3814501f2009c0b986bf17221aaa004c02b0006028c0068101048604bc6998ac2800f00ac00180a3001a1a94002869907e2004c0874005800600143634003800e019c00486c70006001c033800b04ee0a1c355860b0d2216940818541087a0f541308ddd001d002e081800700ce002436384ab00160d5434880cd01d1002e00380670a2600243638085019a1142001c103000e019c00486c7002a1a641fa86630d22169400180110016098421e40118d32001c00880c500be336a005c00700ce00446108bef00e9000e00a869907ea198c34885a5087a098434c801504ee005c00880190ac2) (q (ReplayFast.packedGroup 2 0x343668b770db5001e00380050dce1d1c27386d8801f04841e08166801b000c004800b0a26061c1e480048017001c033800d0d49002668b8003001205ec0c3800b000e1aec35e86b70d0a169c34584908017001c03f800480131b0c03680070d760d3428580f0800f013c0158007000a00241f686b90006) (ReplayFast.packedGroup 0 0x206000400280031a2e0024005817b030e1a94289800f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18838 : (runProg 6 (evenMask 217) (s18838,get4 s18838 0) p18838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h14 h32 h64 h78 h90 h91 h96 h104 h106 h111 h112 h115
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u26 := (R (R (R (R (R Z4786 u14 14) u32 32) u78 78) u90 90) u96 96)
  have u27 := (R (R (R (R (R Z4800 u14 14) u32 32) u78 78) u91 91) u96 96)
  have u51 := (R (R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96) u115 115)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u49 := (R u57 (R u53 (R u51 Z2518 51) 53) 57)
  have u59 := (R u57 (R u51 (R u27 Z3014 27) 51) 57)
  have good : Claims4 f s18838 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6302,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1181,(R Z7254 u111 111),Z1181,Z1181⟩,(R u112 Z2493 112),Z3568⟩,⟨⟨(R u4 Z346 4),Z6614,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1570 27),(R Z7587 u64 64),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2753,Z3873⟩,⟨⟨(R u13 Z708 13),(R Z6838 u64 64),(R u13 Z708 13),(R u13 Z708 13)⟩,⟨Z1924,(R Z7790 u64 64),Z1924,Z1924⟩,(R u121 Z2941 121),(R (R Z4901 u14 14) u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z7052 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u106 Z2188 106),Z3242,Z5722⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6354,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),(R Z7292 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2598,Z3671⟩,⟨⟨(R u65 Z421 65),(R (R Z6670 u64 64) u104 104),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1712,Z7658,Z1712,Z1712⟩,(R u117 Z2786 117),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨Z725,(R Z6898 u111 111),Z725,Z725⟩,⟨(R Z1976 u104 104),(R Z7832 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 (R u106 Z2980 106) 121),Z5026⟩,⟨⟨(R u117 Z1053 117),(R Z7122 u104 104),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2240 u111 111),(R u112 Z3307 112),(R Z6018 u111 111)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z6450,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z7442,(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,Z2703,Z3735⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z6728 u111 111),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R (R Z1816 u67 67) u115 115),(R Z7691 u104 104),(R (R Z1816 u67 67) u115 115),(R (R Z1816 u67 67) u115 115)⟩,(R u117 Z2846 117),(R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z6949,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,Z2042,Z3097,Z5533⟩,⟨⟨Z1110,(R (R Z7162 u64 64) u104 104),Z1110,Z1110⟩,(R u112 Z2287 112),Z3382,(R Z6090 u111 111)⟩⟩,⟨⟨⟨Z316,(R Z6530 u64 64),Z316,Z316⟩,⟨Z1500,Z7484,Z1500,Z1500⟩,(R u53 Z2729 53),Z3803⟩,⟨⟨(R u68 Z580 68),Z6782,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1859 68),(R Z7726 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z2909 u104 104),(R (R Z4856 u14 14) u78 78)⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z7006 u111 111),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,(R u106 Z2164 106),Z3177,(R (R Z5647 u32 32) u96 96)⟩,⟨⟨Z1129,(R Z7209 u104 104),Z1129,Z1129⟩,(R u112 (R u106 Z2385 106) 112),Z3445,(R Z6168 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6316,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1207 u32 32),(R Z7262 u111 111),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u112 (R (R Z2502 u104 104) u111 111) 112),Z3591⟩,⟨⟨(R u4 Z353 4),(R Z6628 u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1594,(R (R Z7622 u64 64) u104 104),Z1594,Z1594⟩,(R u53 Z2757 53),Z3877⟩,⟨⟨Z712,(R Z6862 u64 64),Z712,Z712⟩,⟨Z1942,(R Z7796 u64 64),Z1942,Z1942⟩,(R u121 Z2945 121),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),Z7078,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2194,(R Z3258 u111 111),Z5751⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6374,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u26 Z1305 26),Z7411,(R u26 Z1305 26),(R u26 Z1305 26)⟩,Z2608,Z3690⟩,⟨⟨(R Z436 u77 77),(R Z6686 u64 64),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u106 Z1746 106),(R Z7666 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u53 (R u51 Z2807 51) 53),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨Z748,Z6907,Z748,Z748⟩,⟨Z1986,(R (R (R Z7841 u64 64) u104 104) u111 111),Z1986,Z1986⟩,Z3052,Z5139⟩,⟨⟨(R u117 Z1064 117),(R Z7127 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R Z2268 u42 42) u48 48),Z3341,Z6030⟩⟩,⟨⟨⟨Z264,Z6478,Z264,Z264⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z7452 u64 64),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,Z2709,Z3749⟩,⟨⟨(R u4 Z548 4),Z6746,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1825 4),(R Z7704 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2859,(R (R Z4838 u14 14) u78 78)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z6976 u104 104),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R Z2055 u48 48),Z3102,(R (R Z5599 u32 32) u96 96)⟩,⟨⟨Z1116,(R Z7170 u111 111),Z1116,Z1116⟩,Z2316,Z3390,Z6110⟩⟩,⟨⟨⟨Z327,Z6550,Z327,Z327⟩,⟨(R u26 Z1518 26),(R Z7516 u104 104),(R u26 Z1518 26),(R u26 Z1518 26)⟩,(R u117 Z2739 117),Z3829⟩,⟨⟨(R u68 Z587 68),(R Z6800 u104 104),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u53 Z1879 53),(R Z7732 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u59 59),(R (R Z4872 u14 14) u78 78)⟩,⟨⟨(R (R (R Z967 u67 67) u91 91) u115 115),(R Z7025 u104 104),(R (R (R Z967 u67 67) u91 91) u115 115),(R (R (R Z967 u67 67) u91 91) u115 115)⟩,(R u106 Z2174 106),(R Z3182 u64 64),Z5657⟩,⟨⟨Z1151,(R Z7232 u104 104),Z1151,Z1151⟩,Z2413,Z3471,Z6202⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6330,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1218,(R Z7281 u104 104),Z1218,Z1218⟩,(R u112 (R Z2506 u104 104) 112),Z3620⟩,⟨⟨(R u68 Z371 68),(R Z6642 u111 111),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1602 u91 91) u96 96),Z7635,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2762 53),Z3882⟩,⟨⟨(R u13 Z716 13),(R Z6875 u111 111),(R u13 Z716 13),(R u13 Z716 13)⟩,⟨Z1968,(R (R Z7807 u64 64) u104 104),Z1968,Z1968⟩,(R u57 Z2951 57),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R u68 Z1012 68),Z7093,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2210 u59 59),(R Z3263 u111 111),Z5962⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),Z6394,(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨(R u27 Z1346 27),(R Z7428 u104 104),(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R (R u51 (R Z2634 u49 49) 51) u59 59),Z3696⟩,⟨⟨(R (R (R Z487 u66 66) u78 78) u90 90),(R Z6698 u64 64),(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z487 u66 66) u78 78) u90 90)⟩,⟨(R Z1761 u66 66),(R (R Z7675 u104 104) u111 111),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 (R u51 Z2817 51) 53),(R (R Z4817 u14 14) u78 78)⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R Z6916 u64 64),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z2022,(R (R Z7850 u64 64) u111 111),Z2022,Z2022⟩,(R (R Z3075 u59 59) u64 64),(R (R Z5239 u32 32) u96 96)⟩,⟨⟨Z1088,(R Z7139 u104 104),Z1088,Z1088⟩,(R u112 Z2274 112),Z3355,Z6050⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6494,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R Z1469 u25 25),(R Z7460 u64 64),(R Z1469 u25 25),(R Z1469 u25 25)⟩,(R Z2715 u115 115),Z3756⟩,⟨⟨(R u4 Z557 4),Z6757,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1833 4),(R Z7715 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2890,(R (R Z4845 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),Z6982,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 (R u106 Z2115 106) 121),(R u57 (R u53 Z3116 53) 57),(R (R Z5621 u32 32) u96 96)⟩,⟨⟨Z1120,Z7191,Z1120,Z1120⟩,(R Z2346 u77 77),Z3417,Z6126⟩⟩,⟨⟨⟨(R Z332 u67 67),Z6570,(R Z332 u67 67),(R Z332 u67 67)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z7546 u104 104),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,(R u117 Z2743 117),Z3841⟩,⟨⟨(R u13 Z615 13),(R Z6823 u104 104),(R u13 Z615 13),(R u13 Z615 13)⟩,⟨(R u117 Z1905 117),(R (R Z7758 u64 64) u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2933 121),(R (R Z4879 u14 14) u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z7034 u111 111),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u106 Z2178 106),Z3205,Z5676⟩,⟨⟨Z1163,Z7238,Z1163,Z1163⟩,Z2417,Z3489,Z6218⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z6342,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1232 u96 96),Z7288,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2576,Z3641⟩,⟨⟨(R u1 Z389 1),(R Z6654 u104 104),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1689 65),Z7641,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2782 117),(R (R (R (R Z4738 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u13 Z720 13),Z6886,(R u13 Z720 13),(R u13 Z720 13)⟩,⟨(R Z1972 u104 104),(R (R Z7822 u64 64) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2974 121),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z1018,Z7114,Z1018,Z1018⟩,(R Z2236 u111 111),(R u112 Z3298 112),Z5998⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6422,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u59 59),(R Z7433 u64 64),(R (R u27 (R Z1363 u25 25) 27) u59 59),(R (R u27 (R Z1363 u25 25) 27) u59 59)⟩,(R u51 Z2668 51),Z3727⟩,⟨⟨Z526,(R Z6710 u64 64),Z526,Z526⟩,⟨Z1796,(R Z7682 u111 111),Z1796,Z1796⟩,(R u53 Z2821 53),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z6940 u104 104),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,(R (R Z2027 u104 104) u111 111),Z3089,Z5282⟩,⟨⟨Z1104,Z7150,Z1104,Z1104⟩,(R u112 (R u106 Z2279 106) 112),Z3373,Z6074⟩⟩,⟨⟨⟨Z301,Z6514,Z301,Z301⟩,⟨(R Z1496 u77 77),Z7472,(R Z1496 u77 77),(R Z1496 u77 77)⟩,(R u53 Z2721 53),Z3784⟩,⟨⟨(R u4 Z564 4),(R Z6761 u111 111),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1838 4),(R (R Z7720 u104 104) u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2903,(R (R Z4850 u14 14) u78 78)⟩,⟨⟨Z897,(R Z6989 u111 111),Z897,Z897⟩,(R u121 Z2123 121),(R u121 (R u117 Z3142 117) 121),(R (R Z5629 u32 32) u96 96)⟩,⟨⟨Z1125,Z7198,Z1125,Z1125⟩,(R (R (R Z2370 u14 14) u42 42) u48 48),Z3425,(R Z6146 u104 104)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z6600 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u27 Z1564 27),Z7576,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u117 Z2748 117),Z3860⟩,⟨⟨(R (R u13 Z623 13) u14 14),Z6831,(R (R u13 Z623 13) u14 14),(R (R u13 Z623 13) u14 14)⟩,⟨(R u117 Z1913 117),(R Z7781 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2937 121),(R (R Z4890 u14 14) u78 78)⟩,⟨⟨(R u4 Z982 4),Z7042,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u106 Z2184 106),(R (R Z3232 u59 59) u64 64),Z5695⟩,⟨⟨Z1177,Z7244,Z1177,Z1177⟩,(R Z2423 u48 48),Z3546,(R Z6230 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6306,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,(R Z7256 u64 64),Z1182,Z1182⟩,(R u112 Z2496 112),Z3575⟩,⟨⟨(R u4 Z347 4),(R Z6618 u111 111),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1571 27),(R Z7599 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u53 Z2754 53),Z3874⟩,⟨⟨(R u13 Z709 13),(R Z6853 u111 111),(R u13 Z709 13),(R u13 Z709 13)⟩,⟨Z1935,(R Z7791 u111 111),Z1935,Z1935⟩,(R u121 Z2942 121),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),Z7070,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2189,Z3244,Z5729⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6358,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u26 Z1299 26),Z7399,(R u26 Z1299 26),(R u26 Z1299 26)⟩,Z2601,Z3683⟩,⟨⟨(R u65 Z422 65),(R (R Z6672 u64 64) u104 104),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1734 u2 2) u42 42),(R Z7661 u104 104),(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,(R u117 Z2787 117),(R (R Z4748 u14 14) u78 78)⟩,⟨⟨Z736,Z6899,Z736,Z736⟩,⟨Z1977,(R (R Z7834 u104 104) u111 111),Z1977,Z1977⟩,(R u121 Z3026 121),Z5064⟩,⟨⟨(R u117 Z1056 117),Z7124,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2242,(R Z3312 u96 96),Z6022⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z6462,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z7443 u64 64),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,Z2704,Z3739⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z6731,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7694 u111 111),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u117 Z2847 117),(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z6957,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,(R Z2051 u48 48),Z3098,Z5585⟩,⟨⟨Z1113,(R Z7164 u111 111),Z1113,Z1113⟩,Z2296,Z3384,Z6094⟩⟩,⟨⟨⟨Z317,(R Z6532 u64 64),Z317,Z317⟩,⟨(R u26 Z1505 26),(R Z7486 u111 111),(R u26 Z1505 26),(R u26 Z1505 26)⟩,(R u53 (R Z2736 u49 49) 53),Z3806⟩,⟨⟨(R u68 Z581 68),(R Z6787 u104 104),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1860 68),(R Z7727 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2910 u104 104),(R (R Z4857 u14 14) u78 78)⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z7008 u64 64),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,(R u106 Z2166 106),(R Z3179 u64 64),(R (R Z5648 u32 32) u96 96)⟩,⟨⟨Z1134,(R Z7221 u104 104),Z1134,Z1134⟩,(R u112 (R u106 Z2386 106) 112),Z3446,Z6174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1209,Z7263,Z1209,Z1209⟩,(R u112 (R Z2503 u111 111) 112),Z3593⟩,⟨⟨(R u68 Z361 68),(R Z6630 u104 104),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1595,(R (R Z7631 u64 64) u111 111),Z1595,Z1595⟩,(R u53 Z2758 53),Z3878⟩,⟨⟨Z713,(R (R Z6871 u104 104) u111 111),Z713,Z713⟩,⟨Z1945,(R Z7797 u104 104),Z1945,Z1945⟩,(R u57 Z2947 57),(R (R Z4979 u32 32) u96 96)⟩,⟨⟨(R u68 Z1006 68),Z7080,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2196,Z3259,Z5793⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z6378 u104 104),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u26 (R Z1310 u25 25) 26),Z7423,(R u26 (R Z1310 u25 25) 26),(R u26 (R Z1310 u25 25) 26)⟩,Z2610,Z3691⟩,⟨⟨Z440,(R Z6688 u64 64),Z440,Z440⟩,⟨(R u106 Z1749 106),(R Z7667 u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2808 53),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R Z752 u77 77),Z6908,(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1995,(R (R Z7842 u64 64) u104 104),Z1995,Z1995⟩,Z3072,Z5232⟩,⟨⟨(R u117 Z1067 117),(R Z7131 u104 104),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u112 (R u106 Z2269 106) 112),Z3351,Z6034⟩⟩,⟨⟨⟨Z270,Z6486,Z270,Z270⟩,⟨Z1447,(R Z7455 u104 104),Z1447,Z1447⟩,Z2710,Z3750⟩,⟨⟨(R u4 Z551 4),Z6749,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1827 4),(R Z7706 u104 104),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2878,(R (R Z4840 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z6979 u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2056 u48 48),Z3103,(R (R Z5605 u32 32) u96 96)⟩,⟨⟨Z1117,(R (R Z7171 u64 64) u111 111),Z1117,Z1117⟩,(R Z2342 u111 111),Z3412,Z6114⟩⟩,⟨⟨⟨(R Z328 u67 67),Z6554,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1535,(R Z7525 u104 104),Z1535,Z1535⟩,(R u117 Z2740 117),Z3830⟩,⟨⟨(R u68 Z589 68),Z6818,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u53 Z1885 53),(R Z7747 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2930 121),(R (R Z4873 u14 14) u78 78)⟩,⟨⟨(R (R (R Z968 u67 67) u91 91) u115 115),(R (R Z7026 u64 64) u104 104),(R (R (R Z968 u67 67) u91 91) u115 115),(R (R (R Z968 u67 67) u91 91) u115 115)⟩,(R u106 Z2175 106),Z3183,Z5659⟩,⟨⟨Z1158,(R Z7235 u111 111),Z1158,Z1158⟩,Z2414,Z3472,Z6206⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z6334,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1224,(R (R Z7282 u64 64) u104 104),Z1224,Z1224⟩,(R u121 (R u117 Z2538 117) 121),Z3633⟩,⟨⟨(R u68 Z372 68),Z6646,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1603 u96 96),(R Z7637 u104 104),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2763 53),Z3883⟩,⟨⟨(R u13 Z717 13),(R Z6880 u64 64),(R u13 Z717 13),(R u13 Z717 13)⟩,⟨Z1969,(R Z7809 u111 111),Z1969,Z1969⟩,(R u57 (R u26 Z2953 26) 57),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R u68 Z1013 68),(R Z7106 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2224,(R u112 Z3293 112),Z5970⟩⟩,⟨⟨⟨(R u13 (R u1 Z186 1) 13),Z6402,(R u13 (R u1 Z186 1) 13),(R u13 (R u1 Z186 1) 13)⟩,⟨(R u27 Z1347 27),Z7430,(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R (R u51 (R Z2635 u49 49) 51) u59 59),Z3719⟩,⟨⟨Z493,(R Z6702 u111 111),Z493,Z493⟩,⟨Z1765,(R Z7676 u104 104),Z1765,Z1765⟩,(R u53 (R u51 Z2818 51) 53),(R (R Z4818 u14 14) u78 78)⟩,⟨⟨(R Z756 u111 111),Z6934,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7851 u64 64),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R (R Z3077 u59 59) u64 64),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨Z1090,(R Z7142 u111 111),Z1090,Z1090⟩,(R u112 Z2275 112),Z3357,Z6058⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z6502,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1474,(R Z7462 u104 104),Z1474,Z1474⟩,(R Z2716 u115 115),Z3776⟩,⟨⟨(R u4 Z560 4),(R Z6758 u104 104),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1834 4),(R Z7717 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2894,(R (R Z4846 u14 14) u78 78)⟩,⟨⟨Z864,Z6983,Z864,Z864⟩,(R u121 (R u106 Z2117 106) 121),(R u57 (R u53 Z3122 53) 57),(R (R Z5622 u32 32) u96 96)⟩,⟨⟨Z1122,Z7192,Z1122,Z1122⟩,(R (R Z2347 u77 77) u111 111),Z3420,Z6130⟩⟩,⟨⟨⟨(R Z333 u67 67),(R Z6578 u104 104),(R Z333 u67 67),(R Z333 u67 67)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7555 u104 104),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u117 Z2744 117),Z3854⟩,⟨⟨(R (R u13 Z620 13) u14 14),Z6825,(R (R u13 Z620 13) u14 14),(R (R u13 Z620 13) u14 14)⟩,⟨(R u117 Z1907 117),(R Z7762 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2934 121),(R (R Z4880 u14 14) u78 78)⟩,⟨⟨(R u4 Z976 4),(R (R Z7035 u64 64) u111 111),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u106 Z2179 106),Z3207,Z5681⟩,⟨⟨Z1169,Z7241,Z1169,Z1169⟩,Z2418,Z3495,(R Z6222 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R Z6346 u64 64),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1233 u96 96),(R Z7289 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2581 u49 49),Z3644⟩,⟨⟨(R u13 (R u1 Z392 1) 13),(R Z6658 u104 104),(R u13 (R u1 Z392 1) 13),(R u13 (R u1 Z392 1) 13)⟩,⟨(R u65 Z1692 65),(R Z7649 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2783 117),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R u13 Z721 13),Z6889,(R u13 Z721 13),(R u13 Z721 13)⟩,⟨(R Z1973 u104 104),(R Z7824 u111 111),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 (R u106 Z2975 106) 121),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),(R Z7115 u111 111),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2237 u111 111),Z3301,(R Z6006 u104 104)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6426 u104 104),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u59 59),(R Z7438 u104 104),(R (R u27 (R Z1364 u25 25) 27) u59 59),(R (R u27 (R Z1364 u25 25) 27) u59 59)⟩,(R u51 Z2671 51),Z3729⟩,⟨⟨Z532,Z6714,Z532,Z532⟩,⟨(R Z1813 u67 67),(R Z7684 u64 64),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u117 Z2834 117),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z6943 u111 111),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,(R (R Z2028 u104 104) u111 111),Z3092,Z5311⟩,⟨⟨Z1105,Z7156,Z1105,Z1105⟩,(R u112 (R u106 Z2280 106) 112),Z3375,(R Z6078 u104 104)⟩⟩,⟨⟨⟨(R Z302 u3 3),Z6518,(R Z302 u3 3),(R Z302 u3 3)⟩,⟨(R Z1497 u77 77),(R (R Z7476 u104 104) u111 111),(R Z1497 u77 77),(R Z1497 u77 77)⟩,(R u53 Z2724 53),Z3786⟩,⟨⟨(R u4 Z566 4),Z6762,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1848 68),(R Z7721 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2906 u104 104),(R (R Z4851 u14 14) u78 78)⟩,⟨⟨Z903,(R Z6991 u64 64),Z903,Z903⟩,(R u121 Z2125 121),(R u121 (R u117 Z3148 117) 121),(R (R Z5630 u32 32) u96 96)⟩,⟨⟨Z1126,(R Z7199 u111 111),Z1126,Z1126⟩,(R u112 (R u106 Z2375 106) 112),Z3427,Z6150⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6602,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u27 Z1565 27),Z7579,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u117 Z2749 117),Z3861⟩,⟨⟨Z705,(R Z6833 u104 104),Z705,Z705⟩,⟨(R u117 Z1914 117),(R (R Z7784 u104 104) u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2938 121),(R (R Z4891 u14 14) u78 78)⟩,⟨⟨(R u4 Z984 4),(R Z7047 u104 104),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u106 Z2185 106),(R (R Z3233 u59 59) u64 64),Z5717⟩,⟨⟨Z1178,(R Z7245 u111 111),Z1178,Z1178⟩,(R Z2425 u48 48),Z3547,(R Z6232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6310,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,(R Z7259 u104 104),Z1186,Z1186⟩,(R u112 Z2499 112),Z3577⟩,⟨⟨(R u4 Z351 4),Z6622,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1572 27),(R Z7612 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u53 Z2755 53),Z3875⟩,⟨⟨Z710,(R Z6857 u104 104),Z710,Z710⟩,⟨Z1937,(R Z7794 u111 111),Z1937,Z1937⟩,(R u121 Z2943 121),Z4912⟩,⟨⟨(R u68 Z999 68),Z7071,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2191,Z3246,Z5739⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6362,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u26 Z1300 26),(R Z7405 u104 104),(R u26 Z1300 26),(R u26 Z1300 26)⟩,Z2602,Z3684⟩,⟨⟨(R u65 Z427 65),(R Z6678 u111 111),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1735 u2 2),Z7663,(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u117 Z2788 117),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z737,Z6902,Z737,Z737⟩,⟨Z1982,(R (R Z7839 u64 64) u104 104),Z1982,Z1982⟩,(R u121 Z3028 121),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R u117 Z1058 117),(R Z7125 u111 111),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2264 u42 42) u48 48),Z3331,(R Z6026 u64 64)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z6466,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z7447 u104 104),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,Z2705,Z3742⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z6733,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨Z1818,(R Z7699 u104 104),Z1818,Z1818⟩,(R u117 Z2848 117),(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u112 Z791 112),(R Z6970 u64 64),(R u112 Z791 112),(R u112 Z791 112)⟩,(R Z2052 u48 48),Z3099,(R (R Z5587 u32 32) u96 96)⟩,⟨⟨Z1114,(R Z7167 u111 111),Z1114,Z1114⟩,(R u13 Z2299 13),Z3385,(R Z6098 u64 64)⟩⟩,⟨⟨⟨Z321,Z6538,Z321,Z321⟩,⟨(R u26 Z1507 26),(R (R Z7487 u64 64) u111 111),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u117 Z2737 117),Z3823⟩,⟨⟨(R u68 Z583 68),(R Z6790 u111 111),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u68 Z1864 68),(R Z7730 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2911 u104 104),(R (R Z4858 u14 14) u78 78)⟩,⟨⟨(R u51 (R u27 Z935 27) 51),(R Z7021 u64 64),(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,(R u106 Z2167 106),(R Z3180 u64 64),(R (R Z5650 u32 32) u96 96)⟩,⟨⟨Z1135,Z7227,Z1135,Z1135⟩,(R u106 Z2391 106),Z3469,Z6190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1212,(R Z7264 u64 64),Z1212,Z1212⟩,(R u112 (R (R Z2504 u104 104) u111 111) 112),Z3596⟩,⟨⟨(R u68 Z365 68),Z6634,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1599,(R Z7632 u64 64),Z1599,Z1599⟩,(R u53 Z2760 53),Z3880⟩,⟨⟨Z714,(R Z6872 u104 104),Z714,Z714⟩,⟨Z1957,Z7801,Z1957,Z1957⟩,(R u57 Z2948 57),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),Z7084,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2198,(R Z3260 u111 111),Z5815⟩⟩,⟨⟨⟨Z175,Z6386,Z175,Z175⟩,⟨(R u26 (R Z1311 u25 25) 26),Z7425,(R u26 (R Z1311 u25 25) 26),(R u26 (R Z1311 u25 25) 26)⟩,Z2611,Z3692⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R Z6690 u111 111),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨(R u106 Z1752 106),(R Z7672 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2809 53),(R (R Z4773 u14 14) u78 78)⟩,⟨⟨(R (R Z753 u77 77) u111 111),Z6913,(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1998,(R Z7843 u111 111),Z1998,Z1998⟩,(R (R Z3073 u59 59) u64 64),(R (R Z5235 u32 32) u96 96)⟩,⟨⟨(R u117 Z1069 117),(R Z7134 u111 111),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u106 Z2271 106),Z3352,Z6042⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R Z6490 u64 64),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R u13 Z1450 13),(R Z7458 u111 111),(R u13 Z1450 13),(R u13 Z1450 13)⟩,(R Z2713 u115 115),Z3753⟩,⟨⟨(R u4 Z554 4),Z6752,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1828 4),Z7708,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2880 u64 64),(R (R Z4841 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),Z6980,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2095 57),Z3104,(R (R Z5617 u32 32) u96 96)⟩,⟨⟨Z1118,(R Z7172 u64 64),Z1118,Z1118⟩,(R (R Z2344 u77 77) u111 111),Z3413,Z6118⟩⟩,⟨⟨⟨(R Z329 u67 67),Z6562,(R Z329 u67 67),(R Z329 u67 67)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z7528 u111 111),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,(R u117 Z2741 117),Z3833⟩,⟨⟨(R u68 Z590 68),Z6820,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u117 Z1900 117),(R Z7753 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2931 121),(R (R Z4874 u14 14) u78 78)⟩,⟨⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R Z7028 u111 111),(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,(R u106 Z2176 106),Z3199,Z5660⟩,⟨⟨Z1160,Z7236,Z1160,Z1160⟩,Z2415,Z3475,(R Z6210 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R Z6338 u111 111),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1229 u96 96),(R Z7284 u111 111),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3635⟩,⟨⟨(R u68 Z377 68),(R Z6650 u64 64),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1604 u91 91) u96 96),Z7639,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u117 Z2780 117),Z3884⟩,⟨⟨(R u13 Z718 13),(R (R Z6882 u64 64) u111 111),(R u13 Z718 13),(R u13 Z718 13)⟩,⟨Z1970,(R Z7814 u64 64),Z1970,Z1970⟩,(R u57 (R u26 Z2955 26) 57),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R u68 Z1015 68),Z7109,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2230,Z3295,Z5990⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6406,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u27 Z1349 27),(R Z7431 u111 111),(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2666,Z3725⟩,⟨⟨(R u27 Z512 27),(R (R Z6706 u64 64) u111 111),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u51 Z1782 51),(R (R Z7677 u64 64) u104 104),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u53 (R u51 Z2819 51) 53),(R (R Z4825 u14 14) u78 78)⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z6935,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7852 u64 64) u111 111),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3083,Z5247⟩,⟨⟨Z1098,Z7143,Z1098,Z1098⟩,Z2276,Z3359,Z6066⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z6506,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1478,Z7466,Z1478,Z1478⟩,(R Z2717 u115 115),Z3778⟩,⟨⟨(R u4 Z561 4),Z6759,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1836 4),(R Z7718 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2896,(R (R Z4847 u14 14) u78 78)⟩,⟨⟨(R u26 Z882 26),(R Z6986 u104 104),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u121 (R u106 Z2119 106) 121),(R u57 (R u53 Z3123 53) 57),(R (R Z5623 u32 32) u96 96)⟩,⟨⟨Z1123,Z7193,Z1123,Z1123⟩,Z2348,Z3422,Z6138⟩⟩,⟨⟨⟨Z334,Z6586,Z334,Z334⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z7567,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,(R u117 Z2745 117),Z3858⟩,⟨⟨(R (R u13 Z621 13) u14 14),(R Z6826 u111 111),(R (R u13 Z621 13) u14 14),(R (R u13 Z621 13) u14 14)⟩,⟨(R u117 Z1909 117),(R Z7765 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2935 121),(R (R Z4881 u14 14) u78 78)⟩,⟨⟨(R u4 Z978 4),(R Z7036 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u106 Z2180 106),Z3209,Z5683⟩,⟨⟨Z1172,(R Z7242 u104 104),Z1172,Z1172⟩,Z2420,Z3531,(R Z6224 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R Z6348 u64 64),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R Z1234 u96 96),(R Z7290 u111 111),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2582 u49 49),Z3645⟩,⟨⟨(R u13 (R u1 Z398 1) 13),(R (R Z6662 u104 104) u111 111),(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,⟨(R u65 Z1698 65),(R Z7654 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2784 117),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z723,Z6890,Z723,Z723⟩,⟨(R Z1974 u104 104),(R Z7829 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2977 121),Z5003⟩,⟨⟨(R u53 Z1032 53),Z7116,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2238 u111 111),(R u112 Z3302 112),Z6010⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6434,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1394,Z7440,Z1394,Z1394⟩,(R u51 Z2672 51),Z3732⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z6716,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7685 u111 111),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u117 Z2835 117),(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z6944,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,Z2033,Z3095,(R (R Z5519 u32 32) u96 96)⟩,⟨⟨Z1107,(R (R Z7160 u104 104) u111 111),Z1107,Z1107⟩,(R u112 (R u106 Z2281 106) 112),Z3376,Z6082⟩⟩,⟨⟨⟨(R Z303 u3 3),(R Z6522 u111 111),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨(R Z1498 u77 77),(R Z7477 u104 104),(R Z1498 u77 77),(R Z1498 u77 77)⟩,(R u53 Z2725 53),Z3787⟩,⟨⟨(R u68 Z574 68),(R Z6763 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1853 68),(R (R Z7722 u64 64) u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2907,(R (R Z4853 u14 14) u78 78)⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z6999,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,(R u121 Z2126 121),(R u121 (R u117 Z3149 117) 121),(R (R Z5639 u32 32) u96 96)⟩,⟨⟨Z1127,Z7200,Z1127,Z1127⟩,(R u112 Z2377 112),Z3441,Z6162⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z6606 u104 104),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u27 Z1566 27),(R Z7582 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u117 Z2751 117),Z3866⟩,⟨⟨(R u13 Z706 13),Z6835,(R u13 Z706 13),(R u13 Z706 13)⟩,⟨(R u117 Z1917 117),(R Z7785 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2939 121),(R (R Z4898 u14 14) u78 78)⟩,⟨⟨(R u4 Z986 4),(R Z7050 u111 111),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u106 Z2186 106),(R (R Z3234 u59 59) u64 64),Z5719⟩,⟨⟨Z1179,Z7246,Z1179,Z1179⟩,(R Z2426 u48 48),Z3550,Z6294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z6314,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1203 u32 32),Z7261,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u112 (R (R Z2501 u104 104) u111 111) 112),Z3589⟩,⟨⟨(R u4 Z352 4),(R Z6626 u64 64),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1593,(R Z7617 u64 64),Z1593,Z1593⟩,(R u53 Z2756 53),Z3876⟩,⟨⟨Z711,Z6861,Z711,Z711⟩,⟨Z1939,(R (R Z7795 u64 64) u111 111),Z1939,Z1939⟩,(R u121 Z2944 121),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),(R Z7076 u104 104),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2193,Z3255,Z5740⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6370,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u26 Z1302 26),Z7409,(R u26 Z1302 26),(R u26 Z1302 26)⟩,Z2607,Z3689⟩,⟨⟨(R u65 Z428 65),Z6682,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1738 u2 2) u42 42),Z7665,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,(R u117 Z2789 117),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z739,Z6906,Z739,Z739⟩,⟨Z1984,(R (R Z7840 u104 104) u111 111),Z1984,Z1984⟩,(R u121 Z3037 121),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R u117 Z1059 117),Z7126,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2267 u48 48),Z3337,(R Z6028 u64 64)⟩⟩,⟨⟨⟨Z257,(R Z6470 u104 104),Z257,Z257⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z7450 u111 111),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2707,Z3745⟩,⟨⟨Z546,(R Z6745 u111 111),Z546,Z546⟩,⟨(R u4 Z1822 4),(R Z7702 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2857 u115 115),(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u112 Z793 112),Z6971,(R u112 Z793 112),(R u112 Z793 112)⟩,(R Z2054 u48 48),Z3101,(R (R Z5589 u32 32) u96 96)⟩,⟨⟨Z1115,Z7168,Z1115,Z1115⟩,(R u13 Z2304 13),Z3386,(R Z6100 u64 64)⟩⟩,⟨⟨⟨Z322,(R Z6546 u104 104),Z322,Z322⟩,⟨Z1509,(R Z7488 u64 64),Z1509,Z1509⟩,(R u117 Z2738 117),Z3826⟩,⟨⟨(R u68 Z586 68),Z6791,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u53 Z1874 53),(R (R Z7731 u64 64) u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2917 57),(R (R Z4868 u14 14) u78 78)⟩,⟨⟨(R (R Z966 u67 67) u115 115),(R (R Z7024 u104 104) u111 111),(R (R Z966 u67 67) u115 115),(R (R Z966 u67 67) u115 115)⟩,(R u106 Z2173 106),(R Z3181 u64 64),Z5655⟩,⟨⟨Z1146,Z7229,Z1146,Z1146⟩,Z2412,Z3470,Z6194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6326 u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1215,(R (R Z7280 u104 104) u111 111),Z1215,Z1215⟩,(R u112 (R (R Z2505 u104 104) u111 111) 112),Z3613⟩,⟨⟨(R u68 Z366 68),Z6638,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1600 u91 91) u96 96),Z7634,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2761 53),Z3881⟩,⟨⟨Z715,(R (R Z6873 u64 64) u104 104),Z715,Z715⟩,⟨Z1959,(R Z7806 u104 104),Z1959,Z1959⟩,(R u57 (R u26 Z2950 26) 57),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),(R Z7089 u104 104),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2207,(R Z3261 u111 111),Z5836⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6390 u111 111),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u26 (R Z1313 u25 25) 26),Z7426,(R u26 (R Z1313 u25 25) 26),(R u26 (R Z1313 u25 25) 26)⟩,(R u51 Z2623 51),Z3694⟩,⟨⟨(R u106 Z470 106),Z6694,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u106 Z1755 106),(R Z7674 u104 104),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2810 53),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R Z6914 u111 111),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z2016,(R (R Z7847 u64 64) u111 111),Z2016,Z2016⟩,(R (R Z3074 u59 59) u64 64),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z7136 u64 64),Z1076,Z1076⟩,(R u112 Z2273 112),Z3353,Z6046⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R Z6492 u64 64),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u13 Z1455 13),Z7459,(R u13 Z1455 13),(R u13 Z1455 13)⟩,(R Z2714 u115 115),Z3754⟩,⟨⟨(R u4 Z555 4),Z6756,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1831 4),Z7713,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2881 u64 64),(R (R Z4843 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z6981 u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 (R u106 Z2112 106) 121),(R u57 (R u53 Z3110 53) 57),(R (R Z5619 u32 32) u96 96)⟩,⟨⟨Z1119,Z7190,Z1119,Z1119⟩,(R (R Z2345 u77 77) u111 111),Z3415,Z6122⟩⟩,⟨⟨⟨(R Z330 u67 67),(R Z6566 u64 64),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7540 u104 104),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u117 Z2742 117),Z3837⟩,⟨⟨(R u68 Z592 68),Z6821,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u117 Z1903 117),(R (R Z7756 u104 104) u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2932 121),(R (R Z4875 u14 14) u78 78)⟩,⟨⟨Z970,(R Z7031 u111 111),Z970,Z970⟩,(R u106 Z2177 106),Z3200,Z5661⟩,⟨⟨Z1161,(R Z7237 u64 64),Z1161,Z1161⟩,Z2416,Z3488,Z6214⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R Z6340 u111 111),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1230 u96 96),(R Z7287 u111 111),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3639⟩,⟨⟨Z387,(R Z6652 u64 64),Z387,Z387⟩,⟨(R u1 Z1663 1),(R Z7640 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2781 117),Z3885⟩,⟨⟨(R u13 Z719 13),(R Z6883 u64 64),(R u13 Z719 13),(R u13 Z719 13)⟩,⟨(R Z1971 u104 104),(R Z7821 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2973 121),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R u68 Z1016 68),(R Z7112 u104 104),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2235,(R u112 Z3296 112),Z5994⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6418,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u27 Z1358 27),Z7432,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u51 Z2667 51),Z3726⟩,⟨⟨(R Z515 u3 3),(R (R Z6708 u64 64) u111 111),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1787 u3 3),(R Z7681 u64 64),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u53 Z2820 53),(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z758,Z6937,Z758,Z758⟩,(R Z2026 u104 104),Z3086,Z5281⟩,⟨⟨Z1103,(R Z7146 u104 104),Z1103,Z1103⟩,Z2278,Z3372,Z6070⟩⟩,⟨⟨⟨Z281,(R Z6510 u104 104),Z281,Z281⟩,⟨Z1495,(R Z7468 u104 104),Z1495,Z1495⟩,Z2718,Z3780⟩,⟨⟨(R u4 Z563 4),Z6760,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1837 4),(R Z7719 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2900,(R (R Z4848 u14 14) u78 78)⟩,⟨⟨(R Z887 u2 2),Z6987,(R Z887 u2 2),(R Z887 u2 2)⟩,(R u121 Z2121 121),(R u121 (R u117 Z3136 117) 121),(R (R Z5628 u32 32) u96 96)⟩,⟨⟨Z1124,(R Z7196 u104 104),Z1124,Z1124⟩,Z2356,Z3424,Z6142⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z6592 u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1553,(R Z7575 u111 111),Z1553,Z1553⟩,(R u117 Z2747 117),Z3859⟩,⟨⟨(R (R u13 Z622 13) u14 14),(R Z6828 u64 64),(R (R u13 Z622 13) u14 14),(R (R u13 Z622 13) u14 14)⟩,⟨(R u117 Z1911 117),(R (R Z7767 u64 64) u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2936 121),(R (R Z4882 u14 14) u78 78)⟩,⟨⟨(R u4 Z980 4),Z7038,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u106 Z2183 106),Z3211,Z5694⟩,⟨⟨Z1176,Z7243,Z1176,Z1176⟩,Z2421,Z3540,Z6226⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z6350,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),(R (R Z7291 u64 64) u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2585 u49 49),Z3647⟩,⟨⟨(R u65 Z415 65),(R Z6666 u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1700 65),(R Z7657 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2785 117),(R (R Z4742 u14 14) u78 78)⟩,⟨⟨Z724,Z6891,Z724,Z724⟩,⟨Z1975,(R (R Z7831 u64 64) u111 111),Z1975,Z1975⟩,(R u121 (R u106 Z2978 106) 121),Z5025⟩,⟨⟨(R u53 Z1038 53),(R Z7117 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2239,(R u112 Z3304 112),Z6014⟩⟩,⟨⟨⟨(R Z225 u77 77),Z6442,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R u27 (R u26 Z1398 26) 27),(R Z7441 u111 111),(R u27 (R u26 Z1398 26) 27),(R u27 (R u26 Z1398 26) 27)⟩,Z2677,Z3733⟩,⟨⟨(R Z541 u67 67),(R Z6725 u104 104),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7686 u64 64) u111 111),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u117 Z2836 117),(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R Z6945 u64 64),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,Z2036,Z3096,Z5521⟩,⟨⟨Z1108,(R Z7161 u104 104),Z1108,Z1108⟩,(R u112 Z2285 112),Z3380,Z6086⟩⟩,⟨⟨⟨(R Z306 u3 3),Z6526,(R Z306 u3 3),(R Z306 u3 3)⟩,⟨(R Z1499 u77 77),(R (R Z7478 u64 64) u104 104),(R Z1499 u77 77),(R Z1499 u77 77)⟩,(R u53 Z2728 53),Z3789⟩,⟨⟨(R u68 Z577 68),Z6781,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u68 Z1854 68),(R Z7724 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2908 u104 104),(R (R Z4855 u14 14) u78 78)⟩,⟨⟨(R Z913 u66 66),(R Z7000 u64 64),(R Z913 u66 66),(R Z913 u66 66)⟩,(R u121 Z2128 121),Z3158,(R (R Z5640 u32 32) u96 96)⟩,⟨⟨Z1128,(R Z7201 u64 64),Z1128,Z1128⟩,(R u106 Z2379 106),Z3443,(R Z6166 u64 64)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6610,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1568,Z7586,Z1568,Z1568⟩,(R u117 Z2752 117),Z3868⟩,⟨⟨(R u13 Z707 13),(R Z6836 u111 111),(R u13 Z707 13),(R u13 Z707 13)⟩,⟨Z1919,(R Z7788 u111 111),Z1919,Z1919⟩,(R u121 Z2940 121),(R (R Z4899 u14 14) u78 78)⟩,⟨⟨(R u4 Z987 4),Z7051,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u106 Z2187 106),(R Z3235 u64 64),Z5721⟩,⟨⟨Z1180,(R Z7247 u64 64),Z1180,Z1180⟩,(R u112 Z2492 112),Z3566,Z6298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18838 ok18838)
