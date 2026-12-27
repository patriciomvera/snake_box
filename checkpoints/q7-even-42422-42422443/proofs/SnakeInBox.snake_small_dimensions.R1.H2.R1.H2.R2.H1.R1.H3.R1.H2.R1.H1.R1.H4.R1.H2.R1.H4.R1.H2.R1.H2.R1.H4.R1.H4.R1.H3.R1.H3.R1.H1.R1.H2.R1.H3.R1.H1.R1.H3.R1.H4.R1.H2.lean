import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s35237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 666610814337318926) (lf 90117)) (node (lf 6641602578041397330052) (lf 1035923578652311580) (lf 120957285416996) (lf 6641602578041397330052)) (node (lf 8117504253868195217548) (lf 8855473078959908634670) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 1022401787203895308) (lf 16175177901) (lf 16175177901))) (node (node (lf 7379454317793767374980) (lf 86866653331461) (lf 8559964871516177481748) (lf 7379454317793767374980)) (node (lf 1433647) (lf 1135039055815114780) (lf 120960238354494) (lf 1433647)) (node (lf 134704738771093) (lf 954865381221711930) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 138003474497562) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 981886982274367546) (lf 693636808134836246) (lf 3422724115)) (node (lf 3825639465) (lf 8486529181489698734110) (lf 3825639465) (lf 3825639465)) (node (lf 138553297895628) (lf 9298185946023162839116) (lf 138553297895628) (lf 138553297895628)) (node (lf 17047716080) (lf 124807723647038) (lf 17047716080) (lf 17047716080))) (node (node (lf 120409073868947) (lf 1080983766262743130) (lf 8560226083593100328986) (lf 120409073868947)) (node (lf 98530627489893313900199942) (lf 8855464070661142249516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 9371981933915436531796) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 8559964867118130970636) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3457393) (lf 693632412101591054) (lf 1204359)) (node (lf 1035923583015338118) (lf 1026922976333217820) (lf 1044926379994841126) (lf 1035923583015338118)) (node (lf 5436448841) (lf 9297996781644673400884) (lf 5436448841) (lf 5436448841)) (node (lf 8523735087) (lf 1022408384407977998) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 1026915281966759980) (lf 936830091722489876) (lf 7453250302387237781643)) (node (lf 130853629149350) (lf 8486285987109820284958) (lf 1044956073117417542) (lf 130853629149350)) (node (lf 7986667543) (lf 9371900854828492554298) (lf 7986667543) (lf 7986667543)) (node (lf 16443416757) (lf 138002668584992) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801187861) (lf 1135019265209892940) (lf 1044917583901622294) (lf 46732801187861)) (node (lf 1532085) (lf 783720898397323308) (lf 1532085) (lf 1532085)) (node (lf 5839118367) (lf 1144030862041055310) (lf 5839118367) (lf 5839118367)) (node (lf 3195149) (lf 1022435875957178438) (lf 3195149) (lf 3195149))) (node (node (lf 18144022454295) (lf 126452763656294) (lf 120957419438112) (lf 18144022454295)) (node (lf 7047028805) (lf 810743598491795502) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 9298185951520720978006) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244351) (lf 936825693675978764) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1351813) (lf 3187075) (lf 7674584203072756809742) (lf 1351813)) (node (lf 1400875) (lf 131948912164892) (lf 127550328651824) (lf 1400875)) (node (lf 5704933443) (lf 8855392017465150701620) (lf 5704933443) (lf 5704933443)) (node (lf 16175194321) (lf 124804502372372) (lf 16175194321) (lf 16175194321))) (node (node (lf 1171471) (lf 1035923578652311557) (lf 990883187419037716) (lf 1171471)) (node (lf 483379) (lf 8855274911780210950174) (lf 483379) (lf 483379)) (node (lf 5973401685) (lf 9371972912422530613306) (lf 5973401685) (lf 5973401685)) (node (lf 139654554501334) (lf 972867686110003236) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 711652314142883974) (lf 138547525812302) (lf 1044917583901818902) (lf 711652314142883974)) (node (lf 4228243487) (lf 8486340038001930223660) (lf 4228243487) (lf 4228243487)) (node (lf 1859779) (lf 125352379449422) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 1044959922616074328) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 1144052852273938437) (lf 107756703432736) (lf 4228112407)) (node (lf 6107537483) (lf 9371864819434403758126) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 1035947769116541018) (lf 811083) (lf 811083)) (node (lf 3440973) (lf 76969572433932) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605869320014184452) (lf 138547391594503) (lf 7674728318260832927758) (lf 79791760605869320014184452)) (node (lf 26941055131661) (lf 1144031961552699420) (lf 127550328651832) (lf 26941055131661)) (node (lf 46734814781461) (lf 1026919679140855860) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 1130517865746268182) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 963869285229969460) (lf 936830091722735636) (lf 2214731791)) (node (lf 12148170917) (lf 1144001175227056158) (lf 12148170917) (lf 12148170917)) (node (lf 12765696388194831515674) (lf 1080976068271784012) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 124808529051696) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268893333) (lf 1026938369496236039) (lf 84666556350490) (lf 10268893333)) (node (lf 55531042086981) (lf 8043735273822407524396) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 963886876543598676) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 666609714423037964) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 1134993975837704220) (lf 1044949469739221024) (lf 11476967587)) (node (lf 114912724082885) (lf 9371900848231422787630) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056363) (lf 9372081021903331885156) (lf 2056363) (lf 2056363)) (node (lf 3473755) (lf 7969876222341210996748) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3539303) (lf 8559955861018387841038) (lf 155659)) (node (lf 8412526040113757855876) (lf 1144009971319816220) (lf 7969930278730879074340) (lf 8412526040113757855876)) (node (lf 8707854109071898083468) (lf 1080959576134516782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 124803965386764) (lf 16980484301) (lf 16980484301))) (node (node (lf 2885787659) (lf 981871589245796382) (lf 693635710233821204) (lf 2885787659)) (node (lf 34637904994343) (lf 1144052852273938460) (lf 127558113624126) (lf 34637904994343)) (node (lf 9003002018649834406084) (lf 1035930175722340410) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131061) (lf 15234105376) (lf 8121131061) (lf 8121131061))) (node (node (lf 10134659219) (lf 102263507845178) (lf 990876590483390486) (lf 10134659219)) (node (lf 8120639513) (lf 8855473070163815612446) (lf 8120639513) (lf 8120639513)) (node (lf 745503) (lf 9371981929517390020684) (lf 745503) (lf 745503)) (node (lf 3449251) (lf 138002668585022) (lf 3449251) (lf 3449251))) (node (node (lf 981886983952621714) (lf 1144034161046044762) (lf 90163174998048) (lf 981886983952621714)) (node (lf 963880284776317062) (lf 9371981911925203976236) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454243881) (lf 1135023662652391508) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473719) (lf 693631312187310092) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3359091) (lf 747675606019473422) (lf 1597579)) (node (lf 3825541159) (lf 1135009369000722460) (lf 7969930279830390702118) (lf 3825541159)) (node (lf 101553901283135817486237712) (lf 9371864822732938641460) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194287) (lf 936826794463068174) (lf 16175194287) (lf 16175194287))) (node (node (lf 42333143965709) (lf 94566926450732) (lf 6125057704176870785044) (lf 42333143965709)) (node (lf 1071952929991475342) (lf 9371729702649489375262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415303) (lf 963872582892437562) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 15235514400) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840616371656237060) (lf 119855693643854) (lf 7305658333195195957270) (lf 83418980840616371656237060)) (node (lf 16980074669) (lf 9297942734051098345516) (lf 16980074669) (lf 16980074669)) (node (lf 729169) (lf 1080981565829988430) (lf 729169) (lf 729169)) (node (lf 3162383) (lf 1022435876628267088) (lf 3162383) (lf 3162383))) (node (node (lf 34636831121431) (lf 1144040757645852677) (lf 107756703318048) (lf 34636831121431)) (node (lf 13490512069) (lf 837765193437495342) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461608) (lf 9298194958719975735382) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3547567) (lf 738667307924226060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3416479) (lf 990883187016384526) (lf 188423)) (node (lf 3959775267) (lf 963886874261880860) (lf 1044942872669356080) (lf 3959775267)) (node (lf 14430150867) (lf 8412679166894570913844) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587536) (lf 124809334915092) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 81605370723237347941498886) (lf 95665565057029) (lf 936830091722620948) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 918821190637289502) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865737) (lf 9371981919621785370682) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164280) (lf 124805710282790) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 963857191810515078) (lf 963886877416013908) (lf 7305793441184017317910) (lf 963857191810515078)) (node (lf 11732696719070832476190) (lf 9371783753541599313964) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 107598678076773038304280644) (lf 126451891093582) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522845) (lf 6124958620587021942796) (lf 3522845) (lf 3522845))) (node (node (lf 87421510402190) (lf 774706000279355420) (lf 14764458016) (lf 87421510402190)) (node (lf 14698520779) (lf 1026916379263615022) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 9372026973210245202010) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 972854491231944716) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384583) (lf 102263507337244) (lf 990900779202691086) (lf 1384583)) (node (lf 11068532859376786292772) (lf 119854821228572) (lf 972886377069330488) (lf 11068532859376786292772)) (node (lf 12544308436063486623764) (lf 9298239976024551850036) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007219) (lf 1044959918186889238) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 1035926879268028468) (lf 7305793440084505690132) (lf 3288473613)) (node (lf 1098977826827436180) (lf 9371900839435329765406) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1126020867820241098) (lf 9371900864724097204300) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1711436586065756268) (lf 15235514416) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 972862187813208090) (lf 1269787)) (node (lf 117111747289283) (lf 9371900847131911159852) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 8855419056655101018196) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408175) (lf 7674512144379207122956) (lf 3408175) (lf 3408175))) (node (node (lf 8338730055520019054755) (lf 94563234840604) (lf 747687701855387684) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 9298122879135705120814) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 1135033558257041510) (lf 7584194661) (lf 7584194661)) (node (lf 3342687) (lf 7969885229540465754124) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 675618013189423118) (lf 548883)) (node (lf 88859811084653856798556166) (lf 98964099989532) (lf 91263223595046) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 9372080992216517935150) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 1022424876948422668) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 1144001175831429150) (lf 8559982885914686996500) (lf 10403029131)) (node (lf 34637770743823) (lf 8486276979910565527582) (lf 7969930296323065118788) (lf 34637770743823)) (node (lf 9003002017000365523092) (lf 1144016568389845050) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564565) (lf 15234220064) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403111059) (lf 1144016568389681159) (lf 82466593570838) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 1080950780041494558) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1040463) (lf 1144026463994839116) (lf 1040463) (lf 1040463)) (node (lf 3383707) (lf 127558583386174) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 125353252028516) (lf 936838887815544864) (lf 18143888236557)) (node (lf 1035945575395639430) (lf 1144008871808794668) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738633) (lf 8486484176279750525014) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309881) (lf 8559982881516640485388) (lf 3309881) (lf 3309881)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 882783596853854222) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1035940071326973980) (lf 8560262118987189125158) (lf 7046766629)) (node (lf 114912656949392) (lf 1035926877187457076) (lf 114912656949392) (lf 114912656949392)) (node (lf 1144046262788341934) (lf 1022399588717477908) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 81000834017446539126980612) (lf 810743599364210734) (lf 7231862348601457147924) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 8412526032412612132894) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804116066455) (lf 8855419042361449857082) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 1022408385884373028) (lf 8523800663) (lf 8523800663))) (node (node (lf 954846693886673028) (lf 126452897726542) (lf 82467130572822) (lf 954846693886673028)) (node (lf 16980025517) (lf 7896017206044386557996) (lf 16980025517) (lf 16980025517)) (node (lf 193519952724000) (lf 1026940568519524430) (lf 193519952724000) (lf 193519952724000)) (node (lf 3178773) (lf 120960238706768) (lf 3178773) (lf 3178773))) (node (node (lf 4228128799) (lf 131950321795184) (lf 127550328537120) (lf 4228128799)) (node (lf 14027399365) (lf 8486340039101441851438) (lf 14027399365) (lf 14027399365)) (node (lf 1080992018976014504) (lf 1135024762164019286) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3293509) (lf 7674584201973245181964) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1237127) (lf 3539325) (lf 1044913185855242254) (lf 1237127)) (node (lf 11611234443) (lf 1135023662652096540) (lf 120960238354480) (lf 11611234443)) (node (lf 14698602707) (lf 9298122882434240004148) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 137998775877654) (lf 958515) (lf 958515))) (node (node (lf 96217938911371) (lf 1144009971319816197) (lf 81368021663764) (lf 96217938911371)) (node (lf 1482805) (lf 9371864810638310735902) (lf 1482805) (lf 1482805)) (node (lf 119311441764553) (lf 1135009369001230394) (lf 119311441764553) (lf 119311441764553)) (node (lf 1040507) (lf 1022431475763118118) (lf 1040507) (lf 1040507))) (node (node (lf 3825410071) (lf 1080980467727859796) (lf 7969930271034297679894) (lf 3825410071)) (node (lf 13356277955) (lf 9371864818334892130348) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1135039055815114830) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277089) (lf 7231763265011608305676) (lf 3277089) (lf 3277089))) (node (node (lf 87421510402190) (lf 86866653331484) (lf 972885277557686304) (lf 87421510402190)) (node (lf 1679437) (lf 1135002771931119662) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 1035953266674679908) (lf 1941675) (lf 1941675)) (node (lf 3424597) (lf 120955674755084) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1384581) (lf 8926461980) (lf 8560226076996030562318) (lf 1384581)) (node (lf 11611234469) (lf 1080989262411497500) (lf 120960775290936) (lf 11611234469)) (node (lf 119311307530437) (lf 9372080995515052818484) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 1022408385213284378) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1144013270325116980) (lf 7969885233938512265236) (lf 5436219409)) (node (lf 4228325399) (lf 963857189729648670) (lf 4228325399) (lf 4228325399)) (node (lf 1126020317460381850) (lf 9298122895628379537484) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980484317) (lf 107758783856696) (lf 16980484317) (lf 16980484317))) (node (node (lf 32437539397643) (lf 117656670634070) (lf 84666153828378) (lf 32437539397643)) (node (lf 125907840344261) (lf 9298122878036193493036) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 8486529211176512684116) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178801) (lf 675616912067182604) (lf 3178801) (lf 3178801))) (node (node (lf 88255274378863047984037892) (lf 1080958476085461020) (lf 120957285302308) (lf 88255274378863047984037892)) (node (lf 114912724033677) (lf 981880384332185646) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 1144046255204139120) (lf 8389501029) (lf 8389501029)) (node (lf 3514795) (lf 990906276626694156) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 7969669057857863204878) (lf 1204357)) (node (lf 783718705347707014) (lf 102259816349724) (lf 1044926379994775590) (lf 783718705347707014)) (node (lf 5436465229) (lf 8412553066105004310580) (lf 5436465229) (lf 5436465229)) (node (lf 8523735143) (lf 138003474382860) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 918828890909671468) (lf 81367618813972) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 9371720695450234617886) (lf 7969930297422576746566) (lf 91277957943849737030778894)) (node (lf 5973401671) (lf 8486457139288823463994) (lf 5973401671) (lf 5973401671)) (node (lf 16980549845) (lf 124807857881120) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161240211) (lf 1026932874152804428) (lf 891795194289324054) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 1144001175227400222) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107619359) (lf 1035944469373550670) (lf 6107619359) (lf 6107619359)) (node (lf 3260681) (lf 1022435875822960708) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635340) (lf 1144039658134208519) (lf 91262686642208) (lf 1279039888305635340)) (node (lf 5973286983) (lf 8043591159733843034158) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 9371927891819419615318) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473723) (lf 76969572302860) (lf 3473723) (lf 3473723)))) (node (node (node (lf 303109) (lf 3408249) (lf 120955808776206) (lf 303109)) (node (lf 11342766245) (lf 117653516173340) (lf 127550328602672) (lf 11342766245)) (node (lf 1080978823225868432) (lf 1144013269854961716) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312605488510992432) (lf 1022408384810631188) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 774698310208405636) (lf 95666437734446) (lf 747678905225494548) (lf 774698310208405636)) (node (lf 434227) (lf 9297969747952281223198) (lf 434227) (lf 434227)) (node (lf 9076770979996205891734) (lf 8486529196882861523002) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974935) (lf 1022424878559035428) (lf 974935) (lf 974935))) (node (node (lf 84023517438318590189256710) (lf 8926462030) (lf 891795194289520662) (lf 84023517438318590189256710)) (node (lf 8523341883) (lf 8855247897879028072492) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 1135026961187029070) (lf 811075) (lf 811075)) (node (lf 3293461) (lf 1044949471014486096) (lf 3293461) (lf 3293461))) (node (node (lf 2080595983) (lf 1144046255808168048) (lf 114354578456608) (lf 2080595983)) (node (lf 15638077641) (lf 9371783754641110941742) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 8855464095949909688410) (lf 892971) (lf 892971)) (node (lf 3260743) (lf 747674508118507532) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335877) (lf 3441023) (lf 972855590743687182) (lf 335877)) (node (lf 12550758563) (lf 1035945568885194780) (lf 127558113624112) (lf 12550758563)) (node (lf 14698569875) (lf 981883682867068980) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 124804636540950) (lf 811091) (lf 811091))) (node (node (lf 783713206245908614) (lf 837768495663366196) (lf 120956211626004) (lf 783713206245908614)) (node (lf 11363716797751741530148) (lf 1035914782559551518) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311374549144) (lf 963882476215320652) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089211) (lf 15234170928) (lf 2089211) (lf 2089211))) (node (node (lf 5972893717) (lf 1144030862041055239) (lf 1044956069896192022) (lf 5972893717)) (node (lf 1613893) (lf 1080958476085739564) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 1144052852273938510) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309861) (lf 666609712812425228) (lf 3309861) (lf 3309861))) (node (node (lf 10625473221738958618640) (lf 1026907583170199580) (lf 120959567183904) (lf 10625473221738958618640)) (node (lf 12248998395249496195084) (lf 8486457132691753697326) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958059) (lf 9298240002412830916708) (lf 1958059) (lf 1958059)) (node (lf 3342681) (lf 120955674804236) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646737) (lf 139647037456412) (lf 675621311724306452) (lf 1646737)) (node (lf 15906218149) (lf 126451891093532) (lf 120959432949822) (lf 15906218149)) (node (lf 134705007239381) (lf 8855355991966666555450) (lf 134705007239381) (lf 134705007239381)) (node (lf 1859795) (lf 1022424877887946778) (lf 1859795) (lf 1859795))) (node (node (lf 114358941237388) (lf 102263507501114) (lf 990906277163565076) (lf 114358941237388)) (node (lf 11437512784544570687526) (lf 8855419026968287068190) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 139103053717709) (lf 9371927886321861476428) (lf 139103053717709) (lf 139103053717709)) (node (lf 140204511772910) (lf 14764761144) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 120407194820755) (lf 1144031962022789206) (lf 120956614328346) (lf 120407194820755)) (node (lf 8412670170696942895236) (lf 981879284820557868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076843046387410583718) (lf 9371972926716181774420) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 675616914080448524) (lf 3309873) (lf 3309873))) (node (node (lf 125905424130211) (lf 837765192095219740) (lf 120957285367844) (lf 125905424130211)) (node (lf 121509793800333) (lf 8855464071760653877294) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 124807724097604) (lf 8389500973) (lf 8389500973)) (node (lf 3424613) (lf 6051198666989325418510) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 7674512145478718750734) (lf 155655)) (node (lf 8412490009117514285188) (lf 1080959575597105180) (lf 1044925280483262500) (lf 8412490009117514285188)) (node (lf 8707800064226900869260) (lf 1035923579860729902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 124803965255692) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 86866653331463) (lf 693635708623208468) (lf 1138699)) (node (lf 26941189349415) (lf 1144046255204073500) (lf 1044949469739221054) (lf 26941189349415)) (node (lf 134705007206597) (lf 963872580610670650) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389599349) (lf 1044959918455324698) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570207763) (lf 1026922978548154426) (lf 693636809208578070) (lf 5570207763)) (node (lf 3825639449) (lf 1026907584512950302) (lf 3825639449) (lf 3825639449)) (node (lf 745559) (lf 9371972922318135263308) (lf 745559) (lf 745559)) (node (lf 3162371) (lf 124807857881150) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868939) (lf 119855693889626) (lf 990910675612794906) (lf 120409073868939)) (node (lf 98531217785703672605851654) (lf 1026915281094344748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1080980466855444564) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 693631310576697356) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3482023) (lf 990876589946519566) (lf 1597575)) (node (lf 1384489) (lf 1035930175722176540) (lf 936839987327385638) (lf 1384489)) (node (lf 7583965261) (lf 9371783757939645825076) (lf 7583965261) (lf 7583965261)) (node (lf 7449731119) (lf 124804099604494) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 1035922479140667397) (lf 972858889278324756) (lf 1155085)) (node (lf 1071952929991475342) (lf 8855220868584682405918) (lf 990910679236673616) (lf 1071952929991475342)) (node (lf 103367511405016791359471638) (lf 8043744288718243676218) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135041811574325428) (lf 118753900298272) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 83417800140907063963435012) (lf 1144026464464650316) (lf 738672806019235862) (lf 83417800140907063963435012)) (node (lf 1532077) (lf 8486285994806401679404) (lf 1532077) (lf 1532077)) (node (lf 8523538463) (lf 981902372551442510) (lf 8523538463) (lf 8523538463)) (node (lf 3244301) (lf 124809335324742) (lf 3244301) (lf 3244301))) (node (node (lf 18144022454287) (lf 1135033558256893957) (lf 1044926379994693664) (lf 18144022454287)) (node (lf 5973352521) (lf 9297969756748374245422) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388489) (lf 9371972927815693402198) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277119) (lf 972854491231813644) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1613957) (lf 3219847) (lf 7305658328797149446158) (lf 1613957)) (node (lf 3154485291) (lf 8053702684) (lf 936856480001851440) (lf 3154485291)) (node (lf 5704933395) (lf 954862085102796852) (lf 5704933395) (lf 5704933395)) (node (lf 16175177961) (lf 1022424877485293588) (lf 16175177961) (lf 16175177961))) (node (node (lf 43433863667727) (lf 1035923580733145134) (lf 8560036929110215540756) (lf 43433863667727)) (node (lf 417827) (lf 837756400163045406) (lf 417827) (lf 417827)) (node (lf 66526426882133) (lf 8855473085556978401338) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440295513) (lf 124809335046180) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7895918115861830975622) (lf 139646903238734) (lf 936831191234363414) (lf 7895918115861830975622)) (node (lf 8523341871) (lf 8855274919476792344620) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 1135032458745249870) (lf 1859747) (lf 1859747)) (node (lf 3375389) (lf 127558584336488) (lf 3375389) (lf 3375389))) (node (node (lf 4228112399) (lf 1144052852743716988) (lf 108856349278240) (lf 4228112399)) (node (lf 6107553867) (lf 954858784151945262) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 9298194960918998990938) (lf 811051) (lf 811051)) (node (lf 3457357) (lf 76969975087116) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1106053) (lf 94566925828124) (lf 990899679691046926) (lf 1106053)) (node (lf 24741897609229) (lf 1026940568519524380) (lf 936856480001851448) (lf 24741897609229)) (node (lf 48933972254741) (lf 9371972909123995729972) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 1022435872735952918) (lf 2056437) (lf 2056437))) (node (node (lf 3288473615) (lf 981883683739484212) (lf 972858889278570516) (lf 3288473615)) (node (lf 12148170901) (lf 8043735266125826129950) (lf 12148170901) (lf 12148170901)) (node (lf 121510733439179) (lf 112158239735884) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711436586065756268) (lf 114357464334384) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877015) (lf 1026938371845161046) (lf 882790193923620890) (lf 14563877015)) (node (lf 97926090784102505085681668) (lf 8412670155297269645356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 9298122900026426048596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506477) (lf 666609714825691148) (lf 3506477) (lf 3506477))) (node (node (lf 12013838499) (lf 1144001175226662940) (lf 120960775290912) (lf 12013838499)) (node (lf 121510062301387) (lf 8486466139891008454702) (lf 121510062301387) (lf 121510062301387)) (node (lf 1663147) (lf 1080990362460094566) (lf 1663147) (lf 1663147)) (node (lf 3539291) (lf 990899679556829196) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3178857) (lf 5682272792713718054926) (lf 286731)) (node (lf 1368103) (lf 98961281417244) (lf 990906278237306916) (lf 1368103)) (node (lf 5436465223) (lf 9298239972726016966702) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 137998104920076) (lf 15906480301) (lf 15906480301))) (node (node (lf 5033271307) (lf 1080950781048127518) (lf 693635710636474388) (lf 5033271307)) (node (lf 26941189316623) (lf 6641602572536254922782) (lf 7674737355146901635140) (lf 26941189316623)) (node (lf 8117540287063797563540) (lf 1080966172667134010) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566565) (lf 16844718112) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094675) (lf 102262634921991) (lf 8559982887014198624278) (lf 10403094675)) (node (lf 66524279119897) (lf 1035914783767707678) (lf 66524279119897) (lf 66524279119897)) (node (lf 712783) (lf 9298239989218691383372) (lf 712783) (lf 712783)) (node (lf 3482023) (lf 124809065988158) (lf 3482023) (lf 3482023))) (node (node (lf 981886983952621706) (lf 1144034160575987719) (lf 90163711868960) (lf 981886983952621706)) (node (lf 1035937878814244998) (lf 9298239971626505338924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642341) (lf 1144030862041350228) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522871) (lf 693631312589963276) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3391859) (lf 78068547059726) (lf 1335443)) (node (lf 7046766631) (lf 1144016568389681180) (lf 990906278371524646) (lf 7046766631)) (node (lf 132505178579145) (lf 954862082686828596) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 1022435872199081998) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217805837) (lf 1135001673023848492) (lf 738671705970737172) (lf 42334217805837)) (node (lf 62125695688749) (lf 6862999530218191224862) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 9298122885732774887482) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 16846127136) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283283) (lf 125353251864654) (lf 7674593214670058078230) (lf 117110136283283)) (node (lf 1482925) (lf 9371729710346070769708) (lf 1482925) (lf 1482925)) (node (lf 729121) (lf 117655797940302) (lf 729121) (lf 729121)) (node (lf 3244303) (lf 1130522267685158992) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 1144040758115811430) (lf 114354578391072) (lf 2214846487)) (node (lf 14027399367) (lf 7822257252446690033710) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 9371981935014948159574) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178821) (lf 738667308461096972) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3441021) (lf 78069486714894) (lf 319495)) (node (lf 11745468587) (lf 981901273039798300) (lf 936857579513495600) (lf 11745468587)) (node (lf 14698586323) (lf 8486466143189543338036) (lf 14698586323) (lf 14698586323)) (node (lf 974965) (lf 138003474448404) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044590043142) (lf 95666438078510) (lf 972858889278455828) (lf 81605370723245044590043142)) (node (lf 12550824099) (lf 7896125284738862252062) (lf 12550824099) (lf 12550824099)) (node (lf 8120901705) (lf 1080966173204283450) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466033208) (lf 124805710331942) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1253401) (lf 1026937272199315540) (lf 7674737329858134196246) (lf 1253401)) (node (lf 1597507) (lf 918828887218683948) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 1135033558256894030) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 639588116121894924) (lf 3178785) (lf 3178785))) (node (node (lf 10671571094) (lf 783713199668314140) (lf 127550328651808) (lf 10671571094)) (node (lf 13758980235) (lf 1035923578652573742) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 1135026961187274842) (lf 1941731) (lf 1941731)) (node (lf 3293521) (lf 120955674689548) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1646727) (lf 125353251864604) (lf 8560181040999756775438) (lf 1646727)) (node (lf 11068532859376786292748) (lf 1135026961187029020) (lf 972891874627551288) (lf 11068532859376786292748)) (node (lf 12544308434414017740820) (lf 9372026952319524274228) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 124804904779802) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 1080962875541815348) (lf 7674728321559367811092) (lf 5435957261)) (node (lf 4228325427) (lf 8043744273325080887326) (lf 4228325427) (lf 4228325427)) (node (lf 1126020867820241050) (lf 8486466156383682871372) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2072821) (lf 16846127152) (lf 2072821) (lf 2072821))) (node (node (lf 32437673631771) (lf 1080981567239487574) (lf 120956614082586) (lf 32437673631771)) (node (lf 125907840311491) (lf 8486466138791496826924) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 981901275053113428) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440943) (lf 7969660049559096819724) (lf 3440943) (lf 3440943))) (node (node (lf 1351717) (lf 981879282806915100) (lf 90163711967268) (lf 1351717)) (node (lf 121509793849485) (lf 9371909855430677545006) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533805) (lf 1144040757646000230) (lf 8389533805) (lf 8389533805)) (node (lf 3408225) (lf 990900779068473356) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 675618013592076302) (lf 548899)) (node (lf 96218610196643) (lf 1135006070465789980) (lf 936839987327270950) (lf 96218610196643)) (node (lf 5302181903) (lf 837768491972378676) (lf 5302181903) (lf 5302181903)) (node (lf 8523751535) (lf 1022425976460066828) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 783720902088310828) (lf 738671705165398036) (lf 11476770955)) (node (lf 34637770711055) (lf 8855211861385427648542) (lf 8560226106682844512324) (lf 34637770711055)) (node (lf 9003002018649834291348) (lf 7896161328929044070458) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852564533) (lf 16844832800) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013723795) (lf 112159112151116) (lf 82467130441750) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 9298239963929923944478) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 647199) (lf 9372081008709192351820) (lf 647199) (lf 647199)) (node (lf 3178761) (lf 1022425980218163268) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 125352379449351) (lf 972867685371379744) (lf 15944730714125)) (node (lf 1646665) (lf 9372080991117006307372) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 8855419057754612645974) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359035) (lf 738667307118886924) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3539315) (lf 891790796242812942) (lf 1089541)) (node (lf 3825606697) (lf 112158239719452) (lf 114354578456624) (lf 3825606697)) (node (lf 1080978823225868432) (lf 1080962874132250676) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1974385) (lf 1022401787740766228) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136398098436) (lf 837765197128482862) (lf 7674584206371291693076) (lf 81000834017453136398098436)) (node (lf 11216124826914795094032) (lf 8486313008707584557086) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108004270019068102) (lf 981886981401952314) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1040503) (lf 124805575999524) (lf 1040503) (lf 1040503))) (node (node (lf 954862087049461892) (lf 131950321729614) (lf 82467533226006) (lf 954862087049461892)) (node (lf 138550948823212) (lf 8043591158634331406380) (lf 138550948823212) (lf 138550948823212)) (node (lf 1859683) (lf 1035947767908483150) (lf 1859683) (lf 1859683)) (node (lf 3195157) (lf 138003474939984) (lf 3195157) (lf 3195157))) (node (node (lf 17044242358287) (lf 131950456012912) (lf 4161208352) (lf 17044242358287)) (node (lf 14564270277) (lf 8855274920576303972398) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 1144031961552978006) (lf 909421) (lf 909421)) (node (lf 3342661) (lf 7969732107153134878732) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3359103) (lf 891790796243009550) (lf 1368199)) (node (lf 11745452195) (lf 1144030862041055260) (lf 1044949469739221040) (lf 11745452195)) (node (lf 14430134467) (lf 9371909858729212428340) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 1022407285433204758) (lf 974947) (lf 974947))) (node (node (lf 6420178585566483398790) (lf 1144009971790233646) (lf 882786895388934164) (lf 6420178585566483398790)) (node (lf 31339638579221) (lf 954849988058923038) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441764505) (lf 1144016568390189114) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007707) (lf 1022435873809694758) (lf 1007707) (lf 1007707))) (node (node (lf 5972893719) (lf 116557159006292) (lf 990906277297782806) (lf 5972893719)) (node (lf 13624713411) (lf 963864884029276204) (lf 13624713411) (lf 13624713411)) (node (lf 134705543946405) (lf 1144046255204073550) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178789) (lf 7305550241306580729868) (lf 3178789) (lf 3178789))) (node (node (lf 2214846493) (lf 954849988058529820) (lf 1044942872669356064) (lf 2214846493)) (node (lf 42336231399437) (lf 1144009971320078382) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 9298194966416557129828) (lf 1958115) (lf 1958115)) (node (lf 3490133) (lf 882782497342472204) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646725) (lf 138547391594524) (lf 1044956069359321102) (lf 1646725)) (node (lf 95119232770189) (lf 125352379449372) (lf 1044953867785797688) (lf 95119232770189)) (node (lf 119311307530389) (lf 918836583800078394) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056419) (lf 124804904910874) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 1144013269854748679) (lf 990900779605344276) (lf 9731956877)) (node (lf 7986470969) (lf 9298122870339612098590) (lf 7986470969) (lf 7986470969)) (node (lf 121510733455565) (lf 9371909871923351961676) (lf 121510733455565) (lf 121510733455565)) (node (lf 2089087) (lf 124807723647032) (lf 2089087) (lf 2089087))) (node (node (lf 50031738724379) (lf 117655797940231) (lf 972862187813339162) (lf 50031738724379)) (node (lf 125908377247941) (lf 9371909854331165917228) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 8855464092651374805076) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 6051207673089068548108) (lf 3211569) (lf 3211569))) (node (node (lf 88255274414891845003001860) (lf 94566053412892) (lf 1044925280483147812) (lf 88255274414891845003001860)) (node (lf 130306960662733) (lf 9298140893534214635566) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 9372081028500401651824) (lf 7315693645) (lf 7315693645)) (node (lf 3539297) (lf 8560226075896518934540) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 990874390923231246) (lf 1335429)) (node (lf 8486285992611741450374) (lf 954865381221548060) (lf 936839987327336486) (lf 8486285992611741450374)) (node (lf 62127843434573) (lf 8486340042399976734772) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 1044959917515800588) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 94566926106668) (lf 81368021467156) (lf 13624270987)) (node (lf 96218744414351) (lf 6641611579735509680158) (lf 990906280519008326) (lf 96218744414351)) (node (lf 5973401623) (lf 8855392020763685584954) (lf 5973401623) (lf 5973401623)) (node (lf 16980549813) (lf 138001997414432) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 1035940071326973957) (lf 936831191234117654) (lf 1220629)) (node (lf 12550824091) (lf 9372080983420424912926) (lf 12550824091) (lf 12550824091)) (node (lf 8523571279) (lf 1080980466318344270) (lf 8523571279) (lf 8523571279)) (node (lf 3293449) (lf 124809335308356) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 1144039658738401380) (lf 91263223513120) (lf 1279038238836817932)) (node (lf 7047028807) (lf 8412526041208705155118) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 8486529212276024311894) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506491) (lf 76969974956044) (lf 3506491) (lf 3506491)))) (node (node (node (lf 565253) (lf 3424633) (lf 1044913185855111182) (lf 565253)) (node (lf 15637749927) (lf 119852807864348) (lf 114354578505776) (lf 15637749927)) (node (lf 1728595) (lf 7896161325630509187124) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 124804502257684) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918813498284261508) (lf 954858787440328750) (lf 747678905762365460) (lf 918813498284261508)) (node (lf 3959857203) (lf 9371756724247253647390) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270018969750) (lf 8855464078357723643962) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17114783975) (lf 1022425978070679588) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 9060679758) (lf 936831191234314262) (lf 118207768879251)) (node (lf 34638576082975) (lf 9371756731943835041836) (lf 34638576082975) (lf 34638576082975)) (node (lf 811043) (lf 1144034160575987790) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 120960775381080) (lf 3326229) (lf 3326229))) (node (node (lf 4228112411) (lf 138547391594616) (lf 118753161838624) (lf 4228112411)) (node (lf 15638143177) (lf 918829986730311726) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 1026940569861783642) (lf 909411) (lf 909411)) (node (lf 3342663) (lf 7674593209172499939340) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598033) (lf 3473791) (lf 120955809021966) (lf 598033)) (node (lf 12550758539) (lf 1080981565829988380) (lf 114354578505784) (lf 12550758539)) (node (lf 1744981) (lf 9371927873127721943092) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 124804636590102) (lf 811059) (lf 811059))) (node (node (lf 783713206178758790) (lf 918833288956182580) (lf 1044916484390191124) (lf 783713206178758790)) (node (lf 11363716797751741530132) (lf 1080950779504345118) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311240331416) (lf 981896874993238092) (lf 119311240331416) (lf 119311240331416)) (node (lf 2056411) (lf 15234220080) (lf 2056411) (lf 2056411))) (node (node (lf 3825475609) (lf 981902372551442437) (lf 747682203089240090) (lf 3825475609)) (node (lf 55530505150531) (lf 94566053691436) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003056068993060733092) (lf 8043744303011894837332) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326245) (lf 6051198665889813790732) (lf 3326245) (lf 3326245))) (node (node (lf 1335331) (lf 1035914782559158300) (lf 1044943972181000224) (lf 1335331)) (node (lf 12249124497688531386380) (lf 8855392014166615818286) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859787) (lf 9372026978707803340900) (lf 1859787) (lf 1859787)) (node (lf 3359067) (lf 1044912086343729164) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384601) (lf 774706000279355399) (lf 675621312126959636) (lf 1384601)) (node (lf 130303739076749) (lf 1135033558256893980) (lf 936857579513495614) (lf 130303739076749)) (node (lf 121510599237781) (lf 918836586618650682) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859763) (lf 1130517866014703642) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 102259816349703) (lf 8560226080294565445652) (lf 1204243)) (node (lf 11437512781245633052694) (lf 981871588239163422) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 121510666338508) (lf 8486529206778466173004) (lf 121510666338508) (lf 121510666338508)) (node (lf 2089213) (lf 15235514424) (lf 2089213) (lf 2089213))) (node (node (lf 102815008776331) (lf 1144031962157006934) (lf 7969876230037792391194) (lf 102815008776331)) (node (lf 8412670172895966150788) (lf 9298140892434703007788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 8855473099850629562452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 7674521151578461880332) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 95662746484764) (lf 1044925280483213348) (lf 125905692565667)) (node (lf 130305886822541) (lf 1026916380605972526) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 1022398488668962828) (lf 7315497005) (lf 7315497005)) (node (lf 3457381) (lf 6124985643284297842702) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286727) (lf 3424615) (lf 7969660050658608447502) (lf 286727)) (node (lf 8412526037914533249156) (lf 95665565057052) (lf 7969876235535350530084) (lf 8412526037914533249156)) (node (lf 8707854109071898132620) (lf 9298194936729743179822) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1022407284762116108) (lf 15906676941) (lf 15906676941))) (node (node (lf 1006739467) (lf 86870478929950) (lf 6125012668180596998164) (lf 1006739467)) (node (lf 34637904994347) (lf 138546787581980) (lf 120960775290942) (lf 34637904994347)) (node (lf 121510330671253) (lf 981886979388588090) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131109) (lf 124805575901216) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812127763) (lf 1080966174076698682) (lf 693636810148102166) (lf 1812127763)) (node (lf 8120639541) (lf 9298185920734395400222) (lf 8120639541) (lf 8120639541)) (node (lf 745551) (lf 8855473095452583051340) (lf 745551) (lf 745551)) (node (lf 3260675) (lf 114355853721662) (lf 3260675) (lf 3260675))) (node (node (lf 837756402512576650) (lf 1135026961791287386) (lf 8560262112390119358490) (lf 837756402512576650)) (node (lf 98531217821732469624815622) (lf 9298185928430976794668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 9298239993616737894484) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408183) (lf 6125012663782550487052) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3506545) (lf 8559982882616152113166) (lf 1204363)) (node (lf 2751782949) (lf 1080966172666970140) (lf 972868784883220518) (lf 2751782949)) (node (lf 5436448785) (lf 918833285265195060) (lf 5436448785) (lf 5436448785)) (node (lf 16175194343) (lf 124804099670030) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217674763) (lf 1080958476085460997) (lf 120956211429396) (lf 42334217674763)) (node (lf 130853629149326) (lf 783713204634501150) (lf 8560262142076933308496) (lf 130853629149326)) (node (lf 119311441748167) (lf 8486466146488078221370) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 124809065988128) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 1144026463994478599) (lf 7969732112650693017622) (lf 83418980732527781374738436)) (node (lf 2072763) (lf 8855220876281263800364) (lf 2072763) (lf 2072763)) (node (lf 8523472927) (lf 1026938369496236110) (lf 8523472927) (lf 8523472927)) (node (lf 3260685) (lf 1044959921408114758) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 1135033558861054054) (lf 3758489632) (lf 2214846491)) (node (lf 7047094345) (lf 9371756733043346669614) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388457) (lf 8855473100950141190230) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309887) (lf 120955674558476) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 3375485) (lf 7674593210272011567118) (lf 1105927)) (node (lf 3959791659) (lf 138546787237916) (lf 972885277557686320) (lf 3959791659)) (node (lf 6107619411) (lf 9298113875234985246772) (lf 6107619411) (lf 6107619411)) (node (lf 16175177937) (lf 1022425976996937748) (lf 16175177937) (lf 16175177937))) (node (node (lf 81604190059559036492267526) (lf 1080959577006932014) (lf 81367618945044) (lf 81604190059559036492267526)) (node (lf 12550840499) (lf 9297996769550045495326) (lf 12550840499) (lf 12550840499)) (node (lf 8120901719) (lf 1035930176930496570) (lf 8120901719) (lf 8120901719)) (node (lf 66527500640313) (lf 1044959919126413348) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963853893275631750) (lf 139646433083399) (lf 120956345892886) (lf 963853893275631750)) (node (lf 8523341855) (lf 837764096744439852) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 1144039658134208590) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 5460875833932270125068) (lf 3391773) (lf 3391773))) (node (node (lf 87421577519247) (lf 1144052852273938439) (lf 114354578505760) (lf 87421577519247)) (node (lf 5302214667) (lf 963865983540903982) (lf 5302214667) (lf 5302214667)) (node (lf 614443) (lf 1080983765390327898) (lf 614443) (lf 614443)) (node (lf 3490125) (lf 882782497342357516) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187975) (lf 95666437472284) (lf 8560172033800502018062) (lf 1187975)) (node (lf 26941055082509) (lf 1035947767908483100) (lf 120959432949816) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 9298194940028278063156) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007267) (lf 124809334931478) (lf 2007267) (lf 2007267))) (node (node (lf 5435957263) (lf 1026919680013271092) (lf 120956211675156) (lf 5435957263)) (node (lf 99517816152213) (lf 8855392005370522796062) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439131) (lf 1135019264605536332) (lf 121510733439131) (lf 121510733439131)) (node (lf 208915598884980) (lf 118753900298288) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14563877013) (lf 1035945568885194757) (lf 891797393312579610) (lf 14563877013)) (node (lf 97926681079912863791333380) (lf 8855392013067104190508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 9371909876321398472788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522861) (lf 7231790286609372577804) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 810742494416699420) (lf 1044953867785797664) (lf 11476983971)) (node (lf 114912724082829) (lf 8855401021365870575662) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 9298240003512342544486) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3277151) (lf 8560172032700990390284) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 675618011578810382) (lf 548875)) (node (lf 6912532515) (lf 1035926877187244060) (lf 8560226089090658467876) (lf 6912532515)) (node (lf 7449747535) (lf 1135002771931463726) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007367613317292) (lf 124803965452300) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812062219) (lf 86870479274014) (lf 7674539170375017906196) (lf 1812062219)) (node (lf 34637904994319) (lf 8043555122140730982430) (lf 990900782826569796) (lf 34637904994319)) (node (lf 9003002018649834406036) (lf 102262635085882) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 15234170912) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013707411) (lf 1135009369605242938) (lf 738672804677025814) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 9298194927933650157598) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1040471) (lf 9372026965513663807564) (lf 1040471) (lf 1040471)) (node (lf 3514795) (lf 16846127166) (lf 3514795) (lf 3514795))) (node (node (lf 981886983751221386) (lf 1035953267547095140) (lf 90164114522144) (lf 981886983751221386)) (node (lf 8486466154191170060422) (lf 9372026947921477763116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 9372081013107238862932) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227961) (lf 7674539165976971395084) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597587) (lf 3424627) (lf 78069083930638) (lf 1597587)) (node (lf 3288670245) (lf 112155421147164) (lf 8560226090190170095654) (lf 3288670245)) (node (lf 132505178579089) (lf 963869282075787316) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 124809334865934) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 1144008872278605868) (lf 738671706507608084) (lf 80999653353768227677749252)) (node (lf 62125695688745) (lf 810734799580200990) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415255) (lf 9371909862027747311674) (lf 135804250415255) (lf 135804250415255)) (node (lf 991351) (lf 127558583386144) (lf 991351) (lf 991351))) (node (node (lf 117110136316053) (lf 126450682937349) (lf 7969741119849947774998) (lf 117110136316053)) (node (lf 2072757) (lf 810742496161595436) (lf 2072757) (lf 2072757)) (node (lf 663585) (lf 1135024762163740750) (lf 663585) (lf 663585)) (node (lf 3260687) (lf 120960238510160) (lf 3260687) (lf 3260687))) (node (node (lf 34636831121423) (lf 1144040757645852679) (lf 118753161773088) (lf 34636831121423)) (node (lf 14564270279) (lf 8043618181331607306286) (lf 14564270279) (lf 14564270279)) (node (lf 1049465172316979368) (lf 1080981566367072342) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195205) (lf 738667308863750156) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3473789) (lf 936826793187737614) (lf 581639)) (node (lf 11611234467) (lf 1035944469373550620) (lf 120959567183920) (lf 11611234467)) (node (lf 14295916739) (lf 8855401024664405458996) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 1044959918052671508) (lf 958563) (lf 958563))) (node (node (lf 96216999387275) (lf 95665565057031) (lf 120956211560468) (lf 96216999387275)) (node (lf 12550824083) (lf 8855355976573503766558) (lf 12550824083) (lf 12550824083)) (node (lf 8120901657) (lf 9298239979323086733370) (lf 8120901657) (lf 8120901657)) (node (lf 13872496542763149099064) (lf 1022425978204897318) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1677910037) (lf 1035944469373550597) (lf 7969885235038023893014) (lf 1677910037)) (node (lf 4765294659) (lf 8855355984270085161004) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1144040757645852750) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 639588116658765836) (lf 3211553) (lf 3211553))) (node (node (lf 10671571086) (lf 810734797835190300) (lf 891820483057057824) (lf 10671571086)) (node (lf 14698504387) (lf 1080959575597367342) (lf 14698504387) (lf 14698504387)) (node (lf 2056429) (lf 1144034160576233562) (lf 2056429) (lf 2056429)) (node (lf 3162451) (lf 936825693676175372) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1187973) (lf 126450682527749) (lf 7969930266636251168782) (lf 1187973)) (node (lf 11068532857727317475340) (lf 1144034160575987740) (lf 120960238354488) (lf 11068532857727317475340)) (node (lf 12544308436063486509076) (lf 1135006070466347060) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023651) (lf 137999044313114) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 98964972961844) (lf 8560172037099036901396) (lf 3288604689)) (node (lf 3825623063) (lf 8486466131094915432478) (lf 3825623063) (lf 3825623063)) (node (lf 1126020867820175514) (lf 8855401037858544992332) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2072813) (lf 127558583386160) (lf 2072813) (lf 2072813))) (node (node (lf 50029859676187) (lf 1080981567373705302) (lf 1044919782924877850) (lf 50029859676187)) (node (lf 125908377182403) (lf 8855401020266358947884) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288199) (lf 9298140914424935563348) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457327) (lf 990873291277369356) (lf 3457327) (lf 3457327))) (node (node (lf 55528894341157) (lf 1026915279751708700) (lf 90164114620452) (lf 55528894341157)) (node (lf 121510062301381) (lf 8486484154289517969454) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 9372081023002843512934) (lf 7584194637) (lf 7584194637)) (node (lf 3440993) (lf 8560181039900245147660) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 7305586271203111387150) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 1144013269854748700) (lf 972868784883105830) (lf 127005338443943)) (node (lf 100949364581849158054887438) (lf 7896044232040197341236) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211023) (lf 1022435872064864268) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 810742499852582956) (lf 747678904554356756) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 774706005379743774) (lf 8560262135479863541828) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 8043735281518988918842) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 124807723647008) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 954875280114745420) (lf 82467533094934) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 9372026940224896368670) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1040415) (lf 963886874261880910) (lf 1040415) (lf 1040415)) (node (lf 3211529) (lf 1022431477776384068) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 1135032459349426276) (lf 120957285204000) (lf 18143888187405)) (node (lf 4899528773) (lf 6862999539014284247086) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 981902374564741206) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 747674506507845644) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106501) (lf 3252619) (lf 936826793187606542) (lf 106501)) (node (lf 7046832169) (lf 1135019264605519900) (lf 118753161838640) (lf 7046832169)) (node (lf 131955422757008) (lf 98964100202548) (lf 131955422757008) (lf 131955422757008)) (node (lf 62129454063665) (lf 124804502126612) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552835723) (lf 837765192095219719) (lf 990882087907393556) (lf 112711552835723)) (node (lf 11216124826914660876304) (lf 8855247890182446678046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 972895731106496662) (lf 9298140900131284402234) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 124805576065060) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087250813060) (lf 131948912164871) (lf 82467533291542) (lf 954862087250813060)) (node (lf 4228341807) (lf 8412526040109193527340) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 1080983764853276750) (lf 827491) (lf 827491)) (node (lf 3227925) (lf 1044949469739376720) (lf 3227925) (lf 3227925))) (node (node (lf 34636696870935) (lf 1135039056419192944) (lf 107756703383584) (lf 34636696870935)) (node (lf 15638012101) (lf 837765196256067630) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 9372081014206750490710) (lf 893027) (lf 893027)) (node (lf 3162439) (lf 990882087370522636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3383707) (lf 936826793187803150) (lf 1630343)) (node (lf 12550791339) (lf 981902372551442460) (lf 120960775290928) (lf 12550791339)) (node (lf 14430134419) (lf 8486484157588052852788) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 1022408384944848918) (lf 974931) (lf 974931))) (node (node (lf 711647915559436422) (lf 1144009971319816199) (lf 936830091722686484) (lf 711647915559436422)) (node (lf 31339638464533) (lf 963857187447881758) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374647496) (lf 9372080998813587701818) (lf 119311374647496) (lf 119311374647496)) (node (lf 1007675) (lf 124809335062566) (lf 1007675) (lf 1007675))) (node (node (lf 2214797333) (lf 1135023663256404052) (lf 8560226081394077073430) (lf 2214797333)) (node (lf 13624729795) (lf 1026915279751987244) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 138546787582030) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195173) (lf 7969633027961332547596) (lf 3195173) (lf 3195173))) (node (node (lf 2214830105) (lf 963857187447488540) (lf 936857579513495584) (lf 2214830105)) (node (lf 44535388872717) (lf 8043735274921919152174) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 9371981942711529554020) (lf 2056431) (lf 2056431)) (node (lf 3424599) (lf 936825693676224524) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253521) (lf 139646903238684) (lf 675621310113693716) (lf 1253521)) (node (lf 11611234445) (lf 1144039658134208540) (lf 127558113624120) (lf 11611234445)) (node (lf 121510330785941) (lf 7896125300132025040954) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 124804905025562) (lf 2056403) (lf 2056403))) (node (node (lf 14026940559) (lf 1144013270459334708) (lf 8560181044298291658772) (lf 14026940559)) (node (lf 3825524759) (lf 9371909846634584522782) (lf 3825524759) (lf 3825524759)) (node (lf 139103053766869) (lf 8855419052257054507084) (lf 139103053766869) (lf 139103053766869)) (node (lf 14093884496544902529086) (lf 138002668585016) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738740763) (lf 117656804851798) (lf 120956614213658) (lf 50031738740763)) (node (lf 7822338331541218279556) (lf 8412697176895033917484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394310) (lf 1026937271326900308) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 6124994649384040972300) (lf 3244337) (lf 3244337))) (node (node (lf 88255274414894044227608580) (lf 1135001672419213340) (lf 882795691481956388) (lf 88255274414894044227608580)) (node (lf 121510062301325) (lf 9371927869829187059758) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 1144052852273938552) (lf 7315693613) (lf 7315693613)) (node (lf 3375461) (lf 990910674673270796) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 693632410088325134) (lf 1597573)) (node (lf 1035920284480454790) (lf 963872580610506780) (lf 972868784883171366) (lf 1035920284480454790)) (node (lf 5436465225) (lf 8855274923874838855732) (lf 5436465225) (lf 5436465225)) (node (lf 7449927727) (lf 124804099473422) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 954857687928700972) (lf 882786895388737556) (lf 11476885643)) (node (lf 131403384938639) (lf 6862972508620426952734) (lf 8560226107782356140102) (lf 131403384938639)) (node (lf 48934106488855) (lf 954865383637680186) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547861) (lf 114355853721632) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190509587) (lf 1080976069681348684) (lf 972859988789952534) (lf 46731190509587)) (node (lf 12550758555) (lf 6862972516317008347180) (lf 12550758555) (lf 12550758555)) (node (lf 6107553823) (lf 116556286296142) (lf 6107553823) (lf 6107553823)) (node (lf 3326217) (lf 1044959921273897028) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305586188) (lf 1080990363332509798) (lf 91263626166304) (lf 1279039888305586188)) (node (lf 5436416069) (lf 8486313017503677579310) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659625) (lf 8855464093750886432854) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522875) (lf 882782497342226444) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155205) (lf 3449251) (lf 738668408375377934) (lf 1155205)) (node (lf 15637749925) (lf 125351037091868) (lf 118753161887792) (lf 15637749925)) (node (lf 5839167571) (lf 8043735278220454035508) (lf 5839167571) (lf 5839167571)) (node (lf 16175194345) (lf 137998641790996) (lf 16175194345) (lf 16175194345))) (node (node (lf 918828891447050372) (lf 981880385204600878) (lf 747678906165018644) (lf 918828891447050372)) (node (lf 3557187619) (lf 837756397344473118) (lf 3557187619) (lf 3557187619)) (node (lf 1108003719927611542) (lf 1026922977675739194) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783959) (lf 936838889090973732) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171548823) (lf 138547391594574) (lf 972859988790149142) (lf 118208171548823)) (node (lf 69823216705583) (lf 7896044227642150830124) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 1035953265466703950) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 124809335472216) (lf 3162391) (lf 3162391))) (node (node (lf 34636696838159) (lf 139646903238776) (lf 14764408864) (lf 34636696838159)) (node (lf 1663051) (lf 8855355985369596788782) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 9371972930014716657754) (lf 909387) (lf 909387)) (node (lf 3375437) (lf 7969741114352389636108) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598041) (lf 3539327) (lf 1044913185855356942) (lf 598041)) (node (lf 6862972516324592599178) (lf 117655797940252) (lf 118753161887800) (lf 6862972516324592599178)) (node (lf 48933972369477) (lf 8486529193584326639668) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 1022424877619511318) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 98964972617780) (lf 882786895388983316) (lf 1187857)) (node (lf 11363716796102272647188) (lf 86869472296990) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 1026932871938031692) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 124807723647024) (lf 2056379) (lf 2056379))) (node (node (lf 5972959257) (lf 981902375437156438) (lf 84665616826394) (lf 5972959257)) (node (lf 55530505183301) (lf 1135001672419491884) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 8486466160781729382484) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162407) (lf 6124985642184786214924) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 1080950779503951900) (lf 972891874627551264) (lf 2617548835)) (node (lf 12249124496039062568972) (lf 954858786567913518) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859755) (lf 1135032458745413732) (lf 1859755) (lf 1859755)) (node (lf 3391835) (lf 7305793435686459179020) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646745) (lf 810734803271188510) (lf 7674521155976508391444) (lf 1646745)) (node (lf 15906218125) (lf 1144040757645852700) (lf 120959567183934) (lf 15906218125)) (node (lf 134704738771141) (lf 9298077849736501100602) (lf 134704738771141) (lf 134704738771141)) (node (lf 1728691) (lf 1022435873004388378) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 102263641718842) (lf 990910675210141716) (lf 1543675923)) (node (lf 11437512784544570589206) (lf 9298140884738121613342) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 138553297944788) (lf 8855464088253328293964) (lf 138553297944788) (lf 138553297944788)) (node (lf 2089201) (lf 16846127160) (lf 2089201) (lf 2089201))) (node (node (lf 120407194820747) (lf 1026940570734198874) (lf 7969930273233320935450) (lf 120407194820747)) (node (lf 1630279) (lf 9371927868729675431980) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1035944470581657684) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 7969669056758351577100) (lf 3391797) (lf 3391797))) (node (node (lf 125906229436579) (lf 963865983540641820) (lf 936838887815757860) (lf 125906229436579)) (node (lf 130306960629901) (lf 9298185929530488422446) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177957) (lf 1022399588180606988) (lf 16175177957) (lf 16175177957)) (node (lf 3506533) (lf 666610813397794830) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548871) (lf 3457383) (lf 990873291411587086) (lf 548871)) (node (lf 8412526040113556504708) (lf 1135002771930857500) (lf 8560172045895129923620) (lf 8412526040113556504708)) (node (lf 8707854107422429315212) (lf 9371981913024715604014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1022408384273760268) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812045835) (lf 963857190736281630) (lf 693635709696950292) (lf 1812045835)) (node (lf 26941189349391) (lf 139646433427484) (lf 1044953867785797694) (lf 26941189349391)) (node (lf 134705007206549) (lf 1026922976333381690) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131093) (lf 124805710135328) (lf 8121131093) (lf 8121131093))) (node (node (lf 3422773267) (lf 1080966174210916410) (lf 7674539171474529533974) (lf 3422773267)) (node (lf 8120639529) (lf 9371972897029367824414) (lf 8120639529) (lf 8120639529)) (node (lf 1040475) (lf 1035940072535146572) (lf 1040475) (lf 1040475)) (node (lf 3416479) (lf 114357464334398) (lf 3416479) (lf 3416479))) (node (node (lf 981871590588432522) (lf 1144034160575987717) (lf 1044956070164627482) (lf 981871590588432522)) (node (lf 127008023044291) (lf 9371972904725949218860) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 9372026969911710318676) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424567) (lf 693631311650439180) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3539313) (lf 738668406630514702) (lf 1335435)) (node (lf 3288670247) (lf 102262634922012) (lf 120957419634726) (lf 3288670247)) (node (lf 7583965201) (lf 8855355988668131672116) (lf 7583965201) (lf 7583965201)) (node (lf 17114734831) (lf 1022425976594284558) (lf 17114734831) (lf 17114734831))) (node (node (lf 24740957921293) (lf 1080958477495304236) (lf 1044916484389994516) (lf 24740957921293)) (node (lf 130853629116558) (lf 9297942726354516951070) (lf 1044956073788506192) (lf 130853629116558)) (node (lf 119311441748119) (lf 8855401027962940342330) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 138003205521440) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980840614172431630340) (lf 117656804573262) (lf 747680005273993238) (lf 83418980840614172431630340)) (node (lf 16980074677) (lf 783720901215895596) (lf 16980074677) (lf 16980074677)) (node (lf 12913288354633530064926) (lf 1035945568885194830) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3293453) (lf 972891875365814352) (lf 3293453) (lf 3293453))) (node (node (lf 18144022421519) (lf 1135033558995271782) (lf 4161142816) (lf 18144022421519)) (node (lf 7047159881) (lf 7527109347266800336942) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461640) (lf 1035945570093285462) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3350935) (lf 1044912086343483404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122887) (lf 3391869) (lf 7969741115451901263886) (lf 122887)) (node (lf 3959808043) (lf 139646433083420) (lf 120959432949808) (lf 3959808043)) (node (lf 102157552558725185994768402) (lf 9371900851529957670964) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175145169) (lf 1130517865612050452) (lf 16175145169) (lf 16175145169))) (node (node (lf 81605370651179753903570950) (lf 1080959577141149742) (lf 81368021598228) (lf 81605370651179753903570950)) (node (lf 12148170915) (lf 9371783745845017919518) (lf 12148170915) (lf 12148170915)) (node (lf 8120901717) (lf 9298194943326812946490) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164312) (lf 124805710217254) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 963857191877664902) (lf 139647037456462) (lf 1044917583901868054) (lf 963857191877664902)) (node (lf 69823216607263) (lf 9297996777246626889772) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731139018789) (lf 1080990361923141710) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490077) (lf 639588115048153100) (lf 3490077) (lf 3490077))) (node (node (lf 87421510402190) (lf 1144052852877934716) (lf 118753161887776) (lf 87421510402190)) (node (lf 13758980291) (lf 981880382318821422) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 9298239996915272777818) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457359) (lf 936825693676109836) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253511) (lf 95666571690012) (lf 7969885230639977381902) (lf 1253511)) (node (lf 11068262641749675245580) (lf 1080983764853276700) (lf 1044942872669356088) (lf 11068262641749675245580)) (node (lf 12544182333624451366932) (lf 9371981916323250487348) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007251) (lf 138003474464790) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 1035926877187244037) (lf 1044916484390240276) (lf 2214731789)) (node (lf 12148056213) (lf 9298113863140357341214) (lf 12148056213) (lf 12148056213)) (node (lf 121510733373595) (lf 1144026463994495052) (lf 121510733373595) (lf 121510733373595)) (node (lf 208915598884972) (lf 124809065988144) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 118757524684948) (lf 1035945568885194759) (lf 936833390257373210) (lf 118757524684948)) (node (lf 97926681115943860034904068) (lf 9298113870836938735660) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563297027211302) (lf 8486484175180238897236) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359023) (lf 7305577262904345001996) (lf 3359023) (lf 3359023))) (node (node (lf 12013854883) (lf 837764092583575580) (lf 127558113624096) (lf 12013854883)) (node (lf 121509793849541) (lf 963865985822670894) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 9372026979807314968678) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 7674737324360576057356) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 675618012652552206) (lf 286739)) (node (lf 6912598055) (lf 1080962874132037660) (lf 1044956070835716132) (lf 6912598055)) (node (lf 5436465167) (lf 1144009971320422446) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 124803965501452) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 1144001175697211422) (lf 990876590349172756) (lf 9597722763)) (node (lf 61027123601455) (lf 8412490003615593103390) (lf 8560181070686570725444) (lf 61027123601455)) (node (lf 9002984002601856041108) (lf 1135009369000886330) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566517) (lf 16844783648) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161191059) (lf 1144016568860000314) (lf 747680004065984534) (lf 14161191059)) (node (lf 1531963) (lf 9371981904228622581790) (lf 1531963) (lf 1531963)) (node (lf 712735) (lf 1135019264605880396) (lf 712735) (lf 712735)) (node (lf 3547567) (lf 127550328954942) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 1080989263820882020) (lf 882795691481792544) (lf 18143888236565)) (node (lf 1035945575462789254) (lf 1135001672419835948) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129454227497) (lf 8412697199984778100822) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277113) (lf 990876589812301836) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597603) (lf 3473779) (lf 78069486583822) (lf 1597603)) (node (lf 3825541157) (lf 963882476215304220) (lf 990910676418101286) (lf 3825541157)) (node (lf 131955422757064) (lf 1026919677798498356) (lf 131955422757064) (lf 131955422757064)) (node (lf 17114718383) (lf 138003474399246) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000833945388945089052676) (lf 1144008872412823596) (lf 738671706910261268) (lf 81000833945388945089052676)) (node (lf 11215841098488869093392) (lf 7896017198347805163550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118211661586583) (lf 8486484160886587736122) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 138004279394336) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 126452763508814) (lf 990883187553255446) (lf 810731505810817156)) (node (lf 2072749) (lf 7822230229749414133804) (lf 2072749) (lf 2072749)) (node (lf 5973352481) (lf 1144031961552699470) (lf 5973352481) (lf 5973352481)) (node (lf 3293455) (lf 124809335406672) (lf 3293455) (lf 3293455))) (node (node (lf 2214846479) (lf 1144040758250029158) (lf 14764343328) (lf 2214846479)) (node (lf 15638012103) (lf 8412553062806469427246) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110232232) (lf 9298239994716249522262) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3227973) (lf 7231862344203410636812) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171591) (lf 3506557) (lf 120955808907278) (lf 1171591)) (node (lf 12550774955) (lf 116556286296092) (lf 972891874627551280) (lf 12550774955)) (node (lf 14295916691) (lf 963869284357554228) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 124804636344342) (lf 958547) (lf 958547))) (node (node (lf 96217938927759) (lf 1135002772535476270) (lf 1044916484390125588) (lf 96217938927759)) (node (lf 837768498751226002) (lf 9298077834343338311710) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103972048106303450790821912) (lf 9372026955618059157562) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1024123) (lf 936839988602601510) (lf 1024123) (lf 1024123))) (node (node (lf 2214797335) (lf 1035944471454072916) (lf 990900779739562006) (lf 2214797335)) (node (lf 5570601027) (lf 918828890037256236) (lf 5570601027) (lf 5570601027)) (node (lf 134705812644005) (lf 131949449314382) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244321) (lf 639588117061419020) (lf 3244321) (lf 3244321))) (node (node (lf 10671538318) (lf 837756396002066460) (lf 936856480001851424) (lf 10671538318)) (node (lf 14698504331) (lf 95665565319214) (lf 14698504331) (lf 14698504331)) (node (lf 1941707) (lf 9372081016405773746266) (lf 1941707) (lf 1941707)) (node (lf 3375445) (lf 972854491232010252) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1253509) (lf 131950321729564) (lf 990906276760911886) (lf 1253509)) (node (lf 11068532859376786243596) (lf 1035953265466703900) (lf 1044949469739221048) (lf 11068532859376786243596)) (node (lf 121510599237843) (lf 1144013269855305780) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023635) (lf 1022407285701640218) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1135006071070359604) (lf 7674737328758622568468) (lf 5436088337)) (node (lf 4228325415) (lf 8855401012569777553438) (lf 4228325415) (lf 4228325415)) (node (lf 9224362949183415074970) (lf 963882478497087564) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072797) (lf 15234220088) (lf 2072797) (lf 2072797))) (node (node (lf 32437539397651) (lf 117655797940229) (lf 7969732114849716273178) (lf 32437539397651)) (node (lf 117111747322053) (lf 963864886311043116) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805324288167) (lf 9371927890719907987540) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522863) (lf 8559955859918876213260) (lf 3522863) (lf 3522863))) (node (node (lf 88253503491431971867082756) (lf 1035922479140667420) (lf 936838887815643172) (lf 88253503491431971867082756)) (node (lf 130306155323589) (lf 8855419035764380090414) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 1135039055815180400) (lf 7584194605) (lf 7584194605)) (node (lf 3490145) (lf 7969930265536739541004) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 7674521152677973508110) (lf 1138821)) (node (lf 127005338427555) (lf 918836583665713180) (lf 120957419520038) (lf 127005338427555)) (node (lf 1712209) (lf 8043618184630142189620) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 124809334849548) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403045515) (lf 837764097616855084) (lf 81367081943060) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 9297933719155262193694) (lf 1044956072983199812) (lf 91277957943850287122169870)) (node (lf 48934106587207) (lf 8412670162993851039802) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 138001863180320) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 981896877879017548) (lf 882787994900365334) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 1134993975838441502) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6107619407) (lf 981901273039798350) (lf 6107619407) (lf 6107619407)) (node (lf 3227913) (lf 1130517868833275972) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635348) (lf 1144039658604183652) (lf 1044925280483049504) (lf 1279039888305635348)) (node (lf 5436416071) (lf 810743595673223214) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 9298140915524447191126) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440955) (lf 76969035431948) (lf 3440955) (lf 3440955)))) (node (node (node (lf 172037) (lf 3375481) (lf 972855590743441422) (lf 172037)) (node (lf 7046897705) (lf 1144026463994478620) (lf 14764408880) (lf 7046897705)) (node (lf 131955422724240) (lf 1135006070466002996) (lf 131955422724240) (lf 131955422724240)) (node (lf 13577312605488510992464) (lf 1022407285298987028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112711552868493) (lf 918829990421299246) (lf 8560027921910960783380) (lf 112711552868493)) (node (lf 1466419) (lf 810734802398773278) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 9371927876426256826426) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 974951) (lf 124805576114212) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 131950455947342) (lf 882787994900561942) (lf 1237015)) (node (lf 4228341791) (lf 8486313016404165951532) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 119854821228622) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 1044959922079203408) (lf 3277077) (lf 3277077))) (node (node (lf 2080595991) (lf 1144046255673950320) (lf 108856349229088) (lf 2080595991)) (node (lf 14564335817) (lf 9297996778346138517550) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 8486529214475047567450) (lf 893003) (lf 893003)) (node (lf 3211591) (lf 747674507178983436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598023) (lf 3408255) (lf 936826793187852302) (lf 598023)) (node (lf 11745452171) (lf 1026938369496236060) (lf 1044953867785797680) (lf 11745452171)) (node (lf 14698569923) (lf 8855419039062914973748) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 124804636475414) (lf 974899) (lf 974899))) (node (node (lf 783705509597364358) (lf 1144009971924451374) (lf 972858889278521364) (lf 783705509597364358)) (node (lf 64324987297813) (lf 981871586225799198) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311374647448) (lf 954875276826361932) (lf 119311374647448) (lf 119311374647448)) (node (lf 2072827) (lf 1044959919260631078) (lf 2072827) (lf 2072827))) (node (node (lf 3825410069) (lf 1144030862511161428) (lf 8560262110191096102934) (lf 3825410069)) (node (lf 8338874188302428700867) (lf 1035922479140945964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 139646433427534) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227941) (lf 990869992742436876) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 981871586225405980) (lf 972886377069330464) (lf 2214830097)) (node (lf 12249124497688531386436) (lf 8412670156396781273134) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958091) (lf 1080989262948466788) (lf 1958091) (lf 1958091)) (node (lf 3277145) (lf 972854491232059404) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384593) (lf 139646432673799) (lf 6124994653782087483412) (lf 1384593)) (node (lf 11611185293) (lf 1080990361923141660) (lf 891820483057057854) (lf 11611185293)) (node (lf 121510599237829) (lf 8486421110491804434490) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056371) (lf 137999044558874) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 918836587491065914) (lf 7969930269934786052116) (lf 14026940557)) (node (lf 4228177943) (lf 8486484145493424947230) (lf 4228177943) (lf 4228177943)) (node (lf 139103053766861) (lf 981896877006602316) (lf 139103053766861) (lf 139103053766861)) (node (lf 17114783983) (lf 124809065988152) (lf 17114783983) (lf 17114783983))) (node (node (lf 102815008776339) (lf 1135024762902249558) (lf 120956614279194) (lf 102815008776339)) (node (lf 8412634141899923931268) (lf 8855419034664868462636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 9298185950421209350228) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260721) (lf 675616913140924428) (lf 3260721) (lf 3260721))) (node (node (lf 99517145063587) (lf 1144008871808172060) (lf 936838887815708708) (lf 99517145063587)) (node (lf 130306155323533) (lf 8486529190285791756334) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 124805710831654) (lf 8389501005) (lf 8389501005)) (node (lf 3391845) (lf 1044956069225103372) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 693632411162066958) (lf 1138823)) (node (lf 1035923583082487942) (lf 981886979388424220) (lf 120957419585574) (lf 1035923583082487942)) (node (lf 7583965263) (lf 837768494790950964) (lf 7583965263) (lf 7583965263)) (node (lf 8523735119) (lf 1022407284896333838) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624369291) (lf 981879285692973100) (lf 891794094777696276) (lf 13624369291)) (node (lf 96218677297294) (lf 783713201815928862) (lf 8560262136579375169606) (lf 96218677297294)) (node (lf 5839052823) (lf 9298113878533520130106) (lf 5839052823) (lf 5839052823)) (node (lf 16443547829) (lf 124808529051680) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 112159112495180) (lf 120956345647126) (lf 29139004497941)) (node (lf 1126002723126591642) (lf 7527055302971760164908) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8523538511) (lf 1135023662652096590) (lf 8523538511) (lf 8523538511)) (node (lf 3178765) (lf 1130517868967493702) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 126451891093509) (lf 936839987327189024) (lf 1302559)) (node (lf 5973286981) (lf 8855247898978539700270) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 1026938370838528086) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162431) (lf 891789696731185164) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1220741) (lf 3473785) (lf 7305649321597894688782) (lf 1220741)) (node (lf 127554691580068) (lf 126450682937372) (lf 14764458032) (lf 127554691580068)) (node (lf 6107603027) (lf 8486457135990288580660) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074449) (lf 124804502323220) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 918828891648401540) (lf 1026916381478387758) (lf 7674593213570546450452) (lf 918828891648401540)) (node (lf 3557187603) (lf 8043618172535514284062) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 9298185936127558189114) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 936838890701586468) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532435) (lf 138546787237895) (lf 120956345843734) (lf 118208171532435)) (node (lf 69823216705567) (lf 8412553061706957799468) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892579) (lf 1080989262411497550) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 138003475005528) (lf 3211543) (lf 3211543))) (node (node (lf 2080563215) (lf 139647037456504) (lf 127550328602656) (lf 2080563215)) (node (lf 5302231115) (lf 918829989548884014) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 8855473103149164445786) (lf 909355) (lf 909355)) (node (lf 3391821) (lf 990883186882166796) (lf 3391821) (lf 3391821)))) (node (node (node (lf 598057) (lf 95666437472263) (lf 7305793436785970806798) (lf 598057)) (node (lf 1417261) (lf 1135024762163740700) (lf 14764458040) (lf 1417261)) (node (lf 48933972369429) (lf 8855464075059188760628) (lf 48933972369429) (lf 48933972369429)) (node (lf 111830139851395718072385586) (lf 1022425977131155478) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 954862085975212084) (lf 891794094777942036) (lf 1140973581)) (node (lf 11363716797751741415444) (lf 1134993975838097438) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6107521051) (lf 1035940071326990412) (lf 6107521051) (lf 6107521051)) (node (lf 2072701) (lf 114355853721648) (lf 2072701) (lf 2072701))) (node (node (lf 5973155865) (lf 981902372551442439) (lf 84666153697306) (lf 5973155865)) (node (lf 55531042054213) (lf 1144008871808450604) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 8855401042256591503444) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 666609713886167052) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 86869471903772) (lf 120960238354464) (lf 11208532131)) (node (lf 12249124497688531337228) (lf 9298113871936450363438) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056395) (lf 1144039658134372452) (lf 2056395) (lf 2056395)) (node (lf 3440987) (lf 7674728317161321299980) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646761) (lf 837756401169678366) (lf 990874391325884436) (lf 1646761)) (node (lf 1062944631225090188) (lf 131949449314332) (lf 972891874627551294) (lf 1062944631225090188)) (node (lf 119311307415701) (lf 9371864826031473524794) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056518695862450) (lf 124809334964250) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 954865384510095418) (lf 1044956069761974292) (lf 1812111379)) (node (lf 11437512784544167936022) (lf 9371927861033094037534) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 138553297944780) (lf 1026932873280389196) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072817) (lf 127558583386168) (lf 2072817) (lf 2072817))) (node (node (lf 120409073901723) (lf 1035947767908483077) (lf 990906277566218266) (lf 120409073901723)) (node (lf 56630687948871) (lf 8486529189186280128556) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 9298194957620464107604) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 990874390789013516) (lf 3424565) (lf 3424565))) (node (node (lf 125906229502117) (lf 981880382318559260) (lf 972867685371592740) (lf 125906229502117)) (node (lf 8707854109071898132676) (lf 9371972905825460846638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 1130485979237498892) (lf 16175177933) (lf 16175177933)) (node (lf 3539301) (lf 666610813934665742) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p35237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c1bd437980860de2960c6cf2581156629e85588abb14f42ae53bd809e4ef29dac6cf27694d4e36d9352a72318049c847038e0600529e2c06102461ccc38a53c39ee241d40c99100a783114c22a8030a77f18642b253bd81ea4ee29ddd2d304fd0d561aa838aa773026c06a53b7809e014c15153b58da61b5465a53b38bea07b413453b18a2a141c57e53af80aa12d29d6c5350a6e374a9d5c5110a1a34b29d4c5110a0e34e29d3cfd921ca06548e453a5875a0ecc1ab53a3831e06547c741b3a2d6447c0d99038a743007c01081868f271b3c3c9539fa5a20a829cec893066a225a9cdc5370c3a1adc9cd53938d16091c9aec33d2725211e298935d108d4e6e1078564a7271884371c6cf0dc51dae3b58294a61b1a2c2f886e0849f093c13f476190461d82735c1931cd54b3e8ae909703263e5a95cc19523311b9636786e4a2b7091c95c5095a2b63e540c990948deb00fc01e804127251b8e371930d0de91f1e41187c6a1bb439c7ed819523953f4e86e91c1032a3f4a3c9d2cf0f254e66252867ea72f390470781951d214e5636a8247066a0c429c9d0af231a06547d647fb85b21e063fd88230f014e4601e8041271f092c13f538d8eda1e623b3c8550ecd4df69be8060816701849be80b2a717176413f53898c4a15da9c3c8230ff54e1630c85628e2f20d438b80608f931f2403053838d1617c429a82e903d6152c37193818ff220f4425537f8956073a39ec8410e7920ae424882b0cbd1cce4218732a6fb1c8438a472f8ef21f9c397537b81fa04e29bbc6d926ee4de628185050a0e34ba9bbc6db0db2348e6918d990a1634ea691c50d0a22348a9bac16302814dce1a18bb68f0f20f43c3482d907a20b432f477d90921df2394c8410e514dc640387988e43210c390536f86b211923e4c717106a1f22154c04f05514db60238035010a037c06281f30e561d5e41a8756a6d7265c4cd8080831703d40404189831600940c453698c520a92249c22d03dd122e245866709254d9e16682cb26591e763ce87a90fc50926122824903dd1f5641e87d48f831b540b987c0a6cb1ea43ce53638f12201e4118806a62f1b5419c931690a71b54160833706211bd642987930da21bd432b8310a6c310d4422535f8daa173c2e685c9255e05a4278866f0df14d7642487eaa63314dc98c535b86fe158a9acc5fb01564b2a9abc3b501014d561078298a6a70f2422584f309dd4d463a887198e3201823c6c8350f194d3e11e85ae8f231f9c3c8534d8ae216b2409c8130b8d4d2e31482a0a65f1b7433e82cb059a4cbc278431f8dba13ac33e831e98871a3462147078e0e211a9a4c41b0c754d1e12a85e4a68b1b7412a862f0df219c418f534386e60ffa3f7c4bf09191f6e42a87da8e1b1c343f753418222052299fc6f30e01135e34c848c89ab135403e84d6889b11342278030a67b1b7418f533b8dba05fc9545339a61a1d9a3b4c6dd0ed112ee40d863a896b12ec33784b4a66f188436886b306861bd299ac6d10d5e186437a45678a6e159a407c23b0472155a388c711101e171a374c6e92667171c4228855101d1f7642487dca6630f3c997c3cd00614cb61e583c700614cae0168186a65315fc2b253278a82150c01847c390461f0a992c5ef08360efc05583daa64718e4990c84710922072974c60b25d14c7e36886f4a63b14f434b86030aad1e560f382208edf0aac31d476982fe4aca385d30d10a5104629b87950f321c1c38587691006204c14c85670822171a387c70f0edd1dae3b58805907a201298dc24305560a52408c8110b8d4c661bf8566a62f0b041885315848e0b0418c53138bd61b8636786e0a623174c2e493108b53112c2d453118d2e155a987c7db261b2154422476d90461db2985c0db01b2009403a8142a6130864316821ca60f014c10c862d25a51c6640c8718a60b0d441c55303808208e40ef8204a6031ccc421874ca5ff114427552fd81ce0762087c10f021a19fa97bc6710cfa12ca8ebd2f723ae0e5c8ee52fba5f6469411b91b0a5f708cc11a91bea5f34be48f283a523b94be61d383a323c14bde1cc83a323a94b762b883af25b915ce29f85730bc94bd60ef8202a5e7470c1cd91caa5db4bb48e9839d23c147368e68397072a473a8e6d1d5073a4732978d2f123b60e548e952f187360e848e652ef83ca0972976c3a50742473a975c3a907560ffa974c6dd049e1792973c227046a468a96ec05325b94b96085812ea5c71b6c05c80bb25c3092c30592df8792179296ec21d005e0e3296dc3ab086d4b6602a83af01014b5e29f86d90d7619fa96ac277017300f405c475590861d52968c05325a14b4e11c805303be0872968c21d003602023dac8410f694b3e38888450dd11f0618b865d09c11c260f683610d2202ac29a854d0ff21c243af87c1257617141ee48158f8a171c3868814a59b05e40be8030886b21543c9442f885e01e421a52cb88320efc1ed52a9a55213c295dc5fb25754ade29a86930bea4ada2aac53d0aa94b2636d83c909dd4b1e1b58030a58b07fc961c53d06e61572960c68f0bf21b8a95fc857257b21243ca52bb815609b295cc2bb06214ade0f6854ca56b0ed42d752b388a213c2408c84910214ac634185f70dc54abe1608316a55b215442952ab81560662954c45708b200c22d4c4f509d1169e2d3807f0b51) (ReplayFast.packedGroup 6 0x1c6c41b54a3a7021522a50c0e301c246aaa4fc0ef01ca40aaa4ec037007600e4858549ba93631bc34a8d8aa9371a1c3448c46a9334fa43725497a78212da421c3a910855256021803d0805524e2fc86e6a923059409a548f84ca0b72a46c4c1024210f4234548b8e661cfaa44c77f05b5521e09082daa90b1064676548385aa3e62a40c6830dc951fe34693d28a9b17cc2a6547d8e4a1cdaa3dc255267951e61e083dc8faf1c643eb84ce9b07360c6af84c71b59360e26284c11b0551de2fb86e6a8eb04440a154739916106463c547183d60d642ae546f8d4219faa36c0ab07b951ae1dd85b0a8d307b4a33c6930a95519634686e4a8c71aa441654618b720c5aa2fc5b90dc1517612582a4a8b7092c2f2545983da0b62a1ec5f72879515e2f885f9170115361b0854c984f309c20c8c32a8ab0c6c33f54538d1e4dea3e5c7790f95514635f867ea89f1814a26c69f0aa9512e0478030a89318bc37c54478d6e1ab46f154458d1e1a3462054438d061b82a20c68f0dc150fe0b0814083ff07fc2ab543d8bf22d32a1dc30518d54d8e107939b26c60be2a1cc3a50f9150de29b86b7105921263118848a86b15f42bb52c58d3a4b12a19c68f0dc950c63fc86caa85f1a0c3468d82a85b1c6c4225351a6a20762a15c07f00f6136aa14c2c10625509e0b18146a84b0d0419b8bb2a84701e41bb542188921232a0fc075087150760b58312a8371af437c541984f21792a0bc7330e2550560ff94138c0e1572a08c07509b5503e162867ea81b1f443fc882d08d20b4c36547c98f9210a206dc09901b5502e42787470331502601382cea8031c1c37045798aea15e42e4862d101e500410c540788961222385c70b0dc150163168574a807078c100540183be155a9ffc35107114ff6370936106254fee31586bb075a0eec2ba53f988921222066c257019a0a929fbc141004a036a9fac23b04314fce346937aa7e30d8c3d98060a7df20c49f6c6c727d71ee441b40d3812e034a9f4c70710714f9e34285810d914f9615282a704a608729f1c7790e294f86167802703094f7e04b80daa7bb15848f253db8a7a0dcc24793d9821e04ba9ebc0ed27ab1c543bc82b2a2b717cc8ad53d38bf21b829e8c44b09e60dcc24453cf8e7a1c129e6c69d0aa94d0e3029342a797025c06a53bf822206129c2c4f32707112c27452ab83a64aaa9bdc5f70dc14d6e302869d06e6155298dc2470dc24c569b08314a61704440a052e38d0e131c36352af8e2a1de415a52a988a213a28adc3610a91215626286c69093090c409484386a20e32420c5810d8d20f626186c68823188c20840b3806a02ca41dc6cf27051f061e087c0906b1b6c9544833807a4b8a418c6b526b520be29b93be90531b548ad482380924dea410c5372709093e300824e849300e412444938072124a40cc6172635205e028930a90030cd498a43158daa0c522a4c5350a91048e01b81228ac714dc2b141f1807207c20f9c03903e507be01c81ee86cb00ec1b2436380760d8a058c035016102b601a80ac815f00d40574139809204e2093c037024d031602380c48193011c06440c7808e031a065c047019508460258210825300dc094436780760d9a0fac03903e9049601b81248fef1b549574383809a0e0a1c2c04d07090e0602683808acb14dc2b2474590921d123dfc8490f7d1fc642487f68e37215438d47b990aa200200ac81900291c9640c87248eef20643bb472d90321cb23d7c8190f711ea641a87ae8e8320d43a04735906a1cd23c5c7a90f151e0e3d487828ecb1ea43b247498f521d223e9c7f10fa51f163f887c48e8f1fc43a348139046204a406c82310411fe641e883a8eff20f43bf47d1907a1f423f4c83d0ff11e9e3d387e88f671e9c3d947d98f4e1f623ddc7a70f751f9e3f3880c8f4b1f9c3d247798fce1de23acc7e70eb11eb642187ac888f2104223470390821c0a3cfc8410f3d1d76420875c8cbf20cc32f47cd9062197a38ec82f0cbd1c6e414865e8b8f205c2e344478f9a111a030c71d00c11c5638d80608e271c5403047058e26018200ac70500294ca6308853726510c4636a831086331b5418c43138daa0c4a18bc6d5062d1b9e36786e6a5631b3c95844e18da613822a5c5350a95153629a854c8e1317ec384435580aa0d529dcc04f27714e962a093a4a6eb01449ba53898a7e4e229e4c24b26d11e560298794a60f08e4983530980a64c22407c53d101d4c1602a9304a68301449a052b38db64aca97fc6db25fd4bd611c92f4a5bb08ec96e52e5807e4b929e3c09125a9086602982188437014c10d421d80a60872110c05304410e3602a838c872301541c8438b80aa0e2a1c4c05507110e3e02a838e8df31b6437c421f80a6087a101c041040513b636d84ec89d71b6c27544f18db613c2274c6db09d113be36d84ee8b531b6c2d440bd807a02f205dc03d017507a62a181e886af15041ab4133807e04ca098c03f026104be01f812e81af013c06b40db809e036a2bdc53f0af5050e0288142828b01440a2414980a205220a3c051028d036602780d881a7013c06940d5809e035205fc03d017d05060288140826b00fc09a45578a7a155a2adc53d0ab515e629f85788aef14fc2bb45758a7e15d2100c041040108260208208840b010410242078082081a1bbc04306ed0dd6021837486f7)) (q (ReplayFast.packedGroup 6 0x29dc2c08a70ab2314fc2a1821cab1f3cbc2978f3cab1b14f42a1823d0409562e29e854108ee0de2158c28b0561219e4328867010156261f6958787620ddaab6c03f2ad956160a682b09c9b3b1472682d51dfd29fe29e853f14e729cc53f857f14f152de1db94b6ab0701843d98366ab030ec407b83f1087155fe42b92bd062555f670b81951c9155ee7548e17032a064472495551cfd55e610e82a0a9bb03dca6e5577a7c60abaabac0f7086155ce0be8179264d55c6349854705b155be7468e8505aa38d2ab6c10b2ad7024499345ab8a7a14fc03e807b0b5555a623d9490aacf2134422880d086a518431b55658c261a9c98f41ff8d3e07fa651c50d19454d361d7934caac74c0caad95618c0e1552a62c1632989557e084812ea69b08ec9a649938d8a151c4c944b186a20de2257c4af096219faaaec10902c20512aadc1df040155662bd93f50ae9555e2ae823d0aa92eee211841f177555560b292e4aa171a14a85555380a2013c0e8555182fe4cbc0bf954f26794cbe33e932eaa9f178c12c825b1069550e359931e8ef31de4a8ad515141154e60158204a8df14fc35f89fea7df123c1fc848c93ff1124a3748318a6e20c23bcc7790dfa280a3bcd5392a8627fc22889fd0cde545450495090ef2280450289fb0d6a4fbaa9cd53913fe550eaa1850313f95536370954ba7d21b1aaa4c5630d8e0df425f84b2aa872814aa48a010b0a18444fd95151412542437d8a070bd6107caa15549aa2a282435e8778aa8f548431b53ef898a4fbaaa0c6bb0ef14fbe30a85370b0a4fbaa9fc7b9108954e6aa0953f2a7213c2aa2c84d101a18daa9fd53f13f5550e31b93210dc15506432886713f64cbca9fc17f0a26272a997c4f1079e4cbaa9ec451096554ee3b4817f2a73178c99e55378b161b1aa9ad36510ba4c7aa99c3c925654b0e34e92c2aa63541c2a5552f81d20abc056952d8e421dcaa95d5070d8d54a636393eb0ac5549e3be8838aa4b4c7c2df8310aa471dfc3fc882d05b6117c36555218ff2207aa8fc6bf0ae91c76409871c85a70b4c38d551b85721c6aa84d51b2a1154761ac83d6aa37545437d8a08aa33108c31b5517848a0c42a84d509140d545628889faa58b182c962551387920f341bb5505aa0a216aa88c5eb0dcd1fc63f8881caa1f162c2a595070d91543622484d8aa17162c2a455098d062812a83c7f11071209e3b28826aa0b203431c55038bd65102a80c373092107fe30381fea9ff1a34370478ba736083c404878b05fd53f601580250276525aa7dc2d503dd53e60a28115822a044c33f54f784a6085ca7ac62d054153ce07e8126881317242eb8402880310242e78400a9e30ff41f585e48e731e4439c473b872a0d34092873b06c50a7614e945a8423158410854ef8c0e155aa76c0e7006a012407e87130e6653a2a75c5d10bc61012a74c1950249539e07f818f0249539634f855ca9c7118c1a683628ef318ac37c42b18e2a1de415848b591aa0ce445a54e18b5e537e03d84d8a9bb0fd421c54db81ee10da9c2c3c927095366330866f0919535e2e485d70809516e305945a8e771ecc39d54d580fe01dc21b54d382224dd2991c5eb264553461cd871687ef0f941fb85e4a99f11c423e867ea99b045c048831b0319532e403871ca99306fc88a54c78aa20de2a5cc1170cfd4bce07e8124a387078c102472785ca04ba31fc54f04090fbe11c821880bb472402e91c10c7e471c23b83ee80bb4bcc31f91c707260e541ce91c3238a191ca5c405b80ba016c02f81ef0eb21ce43938123001202b23a9c05d00b6002c0078752a5e7472c1f7863f25e6471aa62c4ab028952ce085813087df18fc8e383ef0726136a3a9c0ad28fa049231fc39f23820e648e18351074647141d391cb072647241f683770c7e40bc07a94b28c7f0e7c8e083a3238a47241f683a723960e7c8e0839923860d441c983770aa246342a283a3238a017c1c594b30abe15c407b919d1f36469c0ee828b04ca08443a981f087df0fbc8e3839f23820e8c8e2839300ea0e9c8e5839923860d4431f83ef238e0e7c8e0839307324c148e1463f8c7e10e42cd8376a983024405d54b38716166c21947538eba1d4a979c3a1296647021f7c3ef00ea0e4ca6091c525e647041d094bf2395530e03a8430a5e70fbca6091c500ea0e4c21883ef25e653061c98397073a470c9ff91c087df01d41c984d307de10c48e28397073a470c8e0835106e94bce8e2863f87da47221f7d4c12382058c88a91b307260fbc8e28397074a470c8e593050ae2154e17a919c87df53048e084d302ca426c0b1807500f60e4c1f083ef07e210dc7cd864725e612942548351260a0de431f86250aee530c2a991a6a987079403d86690aae0864033806f00f6092c12b8201059200c22a9c1e5236644547488e930cfe08642a9869f04960a6c8c6902f039e0b5413281bf1515530603a839307420e748e591c5297f191c21b54bd810a0322a5dc47b026152e621b807700ea03d42d791a7205e15b42b88569233a0a9c37c828b09b212ac88a81cf037e2a7c2888aa8a96f10dca5ac07509b118fe1c98e911d2610dc21885ff0bca18fc312838b25e552ce23b91c8a963023c07980d4a95f194c32d94ada63e4afe95f8310a6474c8c370535780864d5aa55c451096d52a6350844d091d529e2d9931ea94b) (ReplayFast.packedGroup 6 0x83cb4356bf8afa4b1e34f92c6ad7b37bcb5dcdd90b023792b5cc58b1bd10fee99e85d90bc61be433784f087d30fa41fd85e4ad6f203431d56b3887e5acab5ad177237a06447e8550f8bd2543ab59c3c109c15ac604980ba86a70d4c2f256af8b92175c1ff56ad8c2e18e2963c6050aaa4b1c2ab56ab83fa00c2a8ed51d0aa95aa63f0968906e94cae014932aad4f0d4c1ba56a58aae156c1d483510c0a0dd2b51c6ab09861b2ab50c57d03d6155ab4fd1af219a063c8ba569d80aa0e1c018569b8bae13c2b4cc0f72c355a5e3dc881aad2b085c0185269a27a127c93456938b0a3752938c09f01221012932d27121b2118c9325691887e1382b47c051009e073a18fc31f0bc613b2b46d2f726ea12f2b45c2cb2cc64cf2aabc5af0aad4c46aab85af0aa915aeaad856b26215a263f0807f076a08042ab56878d5218442c2856527d61b22b42c401080a010c99656838da610fc4155681901e4ad62ab92b50ab959fe03d813105d1553eaa7932f26794b1e0fe92c68fc31574aab82008b8f0f042e3881326ca1f843e0567d812202f23c4c20f05f20a543b68788acf715f431c56798212050ab3bc5f10d16152ab3ac3c909d94cc633e82c9266213c2b39c4eb09da1164b38c3cf006159be22b83cd09d159b61e492e8acd71b849b088528ed7083c3b59658aa0b184c2f495650b165412b34c5812735599e12586010bc95996349858b2c85598e013802b030d59862fa86930b16590ca839468acbf090c15592c127661d94428565d8e164c7ab2dd44126c220a2b2cc57f2735594615d9516ab7b162cade5643860a1ab436453db8d3a4f6aaebc3952bad4c5e3599316ac830e9cb204ca38a0e328aa7ec06f29f953b60a794eca87f0424a1f54e1877653823c5c6b70f1552be2dd94aeac7f0b04b2c55438c26550ab0ec1572c7d09be074826e8ad708ec2b55601879a5872ab5c03d2ad553a60aa94e8a9c70e64a71421184560842a7dc22f29f54f9e35493e6ab9f058cb2855a3847a5802a85c23d2c8518fe11e863ea95304aca544571847615c2a5ec5e92a1520c630d8830a943037ca5e549f81ca5282a2bc0f1293d50f62f5943ca7a317aca2b482f8d3a4f42357c6af105d208e0a6882290431abc41048018daa20024fcc0e30566568c3b847798ef227e2ad6c08f2b9d12c61d484b0ab1703ccad655358766562aa0ac69f28294c1e0ef9306a60b0ea498252f580824bd298bc3392a6a4c5ab2cc24506720c42b19c2c92c65595e9b288510dc91e763ce83168b6716cc2dc94acacab0c1417c5653999a0cd46055651895a0512b27c3a301e21c12b26c0f7017d592e34e855aac030ed4b005649838a4f2ab23c02b02895916100944d04050776115854703ba07c2064c00d0191590e2a88204ac8308dc0af87168ea71804324400780761ea438b800706c5016e3a9805aac7f0b54094563d81ee0fd4a60563b81ea035ab1cc09f013a1792b1bc69d2c2958d6407821cac670b1c01843ef83be0fbab18c0f5086158be2ff85e4830320d40c08030ac5b17dc1e083d6a81f1b74a07562b877e0f5a990d3210c7558a62a0853f0cf219b4259962787560e2ab12caf515c2145c57f45198a3234bc28e8d988a33148428c8d3aa96b122c24486a125c90a9e03c94b4853f0a9c2ec829e852f185c14b56238c5e18ac5e556218a6e1844388561f8a8214f41bc561d805200b422b818509dd586e04880b8ac3318942ba56178c4a1922979c14d25e558562fe8556ac0700b4b0154b9823252e2b08c0852c21584e2d392c38c0a4b0ab08c0df015d583e302855684e709cc2f2560d802607c2b05c3ad01015826319842eab6303dcad8560781ea0352b02c2d5061915b62b6838aac0712ac1c454a9804a008400c802b295115ae2b5821b0c5216bab00c5510b5957fe1dd84daabfb52c4a2e55fb804a02e2afcc6ff0b6115c62b8821cabef0eec26c55f58402558410255f387f202eaaf8c35107520dd2af7c087015d57b61d68388abd704440a255e9811e03cc05d52d9847a4b62af3c1090289579622584eaabc722444478080abc30edc26c54bb821652eaa68c04d29a1577e00c8021010157760f182ceabb7005c00f8080abb3043c09847398e7204a2aebc04d069a4fc2aeac1ab2b39539e0aa94e6aba70464225818c8127024c04a85e4a98f0ed4a63555b8472556aaddc0372b7551d60b19474aba327444eb851b13c5573e07980b8ab9b112425e55cb876e10e23dbc395069a0e041b187ad0f6d09be13280b084cf099c2dc826e8a9f153c98155c98052035aa5dc1652975571e21b84312b8b17fc20353ff87524ffaae1c52b1e81570604b9326aad756bcab54f0b8a563c2aadfc47b2b6956f62c28d709a0f15fc68355bb8e32049639b8124ab731c64362878f061956de0b2847b09b556d60b08109026156ce02692aeab630fd405d55af803e019405d55ad811e035aad5d5ab1dda089c76b55ab846a08ac76355a99e523a942948e9e9e5314b42958f289cf33a540c78e78ab4f3cbc31a8ee894ff14f429f8a7e9afb35d42bf8d7cab27042c0994a7f94fe564cad2c5850b1629baaafc1612abd568e39480c48ef710d43bd55a187fe009405d559f8a8e3a52acec14f0271566e02680491cbd566607692aeab2f19b433c853f0a820e2c25c5595877616b2ac9c53d0a7e))) (q (q (ReplayFast.packedGroup 6 0xd84b824023803a008cb6b973a858714ec161871aaf1b4f04996978d0061601e35f84b6afa3114436d86bf2ff65f44259580580ea5f32c01c24305565b32c00c5fd2d571a7cb55572d8ff21a1c29a972cafff10fca5357afaf5e5c5abecc6872fb15ff612397eeae5b5cb441657fb8a7e5142a8fc62d2a3d5fe635f95f0afef175c95957f58c4a1afc2cd8574afe70c14a4357f182260522bf7c7930621529ea5385b50b765972bf6c68706c254aabf5c16910010a8e2eb82a2afd3082c17c57e78bd61b3c34386e12fb6213442593870ff25cb2b74c58b2dd15b6631586bb2db15f963bf82d8afc717fca4a57e1ad3a15eabeec5c92fb95f7e31782a4afbb535c20383b1086d5a462e087db2d211f763ee843f09c21704b4157db8a6a50b498657d9860a0ae4a4357d782425f56a449440863f05fc18f5489a912212ab8fc6cf060a5c7aba2c4c30d0e5d12be9c7f7077a5e8aaf8c5552be215e2bd8d7b10fed5e56bca9564afa30b1c9988387259951462289450a95f0c1419c82c10d4e1b54bb694af2e3d5f3e1229316af9b04f4bb557cb80560612be4c5850d5a20143fc971b05de1b22be3c077019e4f92be0c5372f815caeb9587f6af8b07ac136579f909a212c40387f92f3d5f0e2f585850dc254fc9cd579fae1e0bbcb8d56958c52114429f97c3070e5e7c28084e925fe178c1e781792d2a0a82bcfc6290db60f2496f92b3013a094cbcf57c38d7e114425e84b30aea04f4aff545fa57a1c1ca2f8310af831614ba757bf8b0a20049b8939aaf7b05a4bddd2b325fe0f242805789af121b92bdcc29f04764f92a00d401107159561059654af6f091cbc957b5a5a60a82b96c6870b165cb2a3fc24528fe4d84188552b8b1654aca5e57b3879213dc95456c7877e5b1ab70d6e127355ec60b492feaf5f534c25e57ad8476087abd5c20f2e3554ee0bf932f2a75529e367882b105a215c42594a6af5316142b157a7ac720632ba7c687087a5d3abd2c33b10515d1638d87cf106e5d123c0c1ed28d21e0416e57a382d213c23bdc2bb048a07b418b877b05b95e8615d86a7295b0cf4310824729595e7e0bc8030af3b58e40c2579b862e5e6621a87f4af2f506c2eb92a8af2b215c95e9650af27188c1df8710af2317f42aa578f8c0209faa53d4a70dc15e36b4e978b86d60d5ab38d66f2ce213a2bc4c845255a10d4a9256ff8a6e5bfa9aec2450bf24d7298ad3150dc95e1e15d9785848e0c5ab44c3c92551555e10096892aad5e0e19d965aaf034f4437047d38d2e155a3b1c7d30ec55dfe05e967d012a13babbec17f25fd5dee35e867eacd70914b355265808600fc93256abada65aaabbcc2e10cfd5d06ba092b2acf30584b3c57778c425972b72c3612dc95dd63fc970eaee705fca3d5771841e159a32fc6d10cbd5ce636a92bd2e715dbe310931ea5c31b6c31492e0aedb1e5cbb6465fa95e197c41693652edb2164a9254af8b8652ba060c0c105315dae0e781cb012e035ab2bd65710514d1e3149346aed3021406f80b0accf18a4b3357678766136abb2c6670979114e25b84b508a60e2abb1c53707865bfabb0c6d90c5e4b82bafd52310950fee0bf83faaebb0c742f25739ae7220aabadc59b0c9152560398043007a01b4ae39494aeb3082cb8d56b7883e1854b5b5757ac725bc2baad69d2ab15d4e20f92a2addf57fc1dd96eeaa371ab4a8d57518c5615d2ba7c6ab294a20f2ba6c6ef2545205640a962aae971a5c301855cada7010c020855cad575aacb69574786b25d1aa8ec6bd09654dbe2be951c8d9b1a1c3e887f90d9a1b2c2be865526de1552ba4c3c908095d1e3e88464a8c714dca315745907a5cc6b9884648d871f4434686cf0a6a456c1b0882d0d8611923c1c78310a15d0e04980bcadcb21143ed96b3087e212c3e8884d0f865b94a3c5741a6625cfe2ed867ea6630b1c998573dac6619fab9dc029005e0f3441a57398b86196c188417582ea05ac53657378a8e0d92b9ac1931f495cce09088f0ae6315f41ac8554ae5f0efc40956d582e65b52b96c6c708ba52f2b95c18f08d15ca602980550af55c9e2f1827eae4b5c7cb91c84b0dc95c8635e9448ae3f1ab415c9522ae3b1a7ca074819841e2062b8dc6110b0a1aa42b256f7a70e5bdab8cc16903315c5e35e953cae2b181c2ac5713997207fc60d5711806e00ec235570f8b0a1aa4364570d8c0a1562b85c69f0ab55c260878132ae0f033c07c570588ca1f363e987ccae0714dc30d8812ae03114433f56ff8c361c42b7ec02f06d61f8241ec68710795bee30a8d44ad471a1cb5156f98c2a5baab7bc36129795bd6048818cade70de4200483d8d5620f2b78d4b903195bbe03d85b0addb17a42c58636add7106c31b56e9a97a1fc63f886368f3b1e74b5956e782e62bfab72c19308d55b8e09b84bca86b1db440682950c72082ca1a56e18afa07fab6fc62b0d7615daa91c6872a455b761d98374adab10fc1e184e086a714f4303941506a65b52b6dd5410b4d5b661058576ada75394b698556adaf00a40168184a09706bc82556d5a82a07fcb69c3b506e934062f685e91a014b7e2ff92deada31afc9c456cfab5a0732b66c0ab0bf609aab65c3bf07b95b268ae81b722215b1e2fd8812ad8b44740df9036ad8740e40df911ea023404488981bf205940460d581af20214d2630a9348ad83) (ReplayFast.packedGroup 6 0x291a5f9c6db2fa2514425f933105920b1c363817d2d3a15f4a8f49878c221614aa344fb89f61bf46a1898709f61a1cb9095412d22340c19a8bf317da5e7c3724d038d0e1ab4160945f048e60846818dc2a8bf1a1c5f98bed0b0a517c41c92e2ad23371c5f795278dca51369b093949a871bec27d4d038bd65fba4c3c4fb0dfa13eca2684fb0df6350a27dc5bd09f629b434386ad1a0618cc26387dd18b61bfc6e786e5109a212c422884f0f861d843e887f9086a1c3497186cb272a15f4184830717ea18a44c38531082e19243a985ff16fa33e49ac8d3a930f4e544c3898b03ae0cac5be82450bf21fdc0c7819108da09ac1d093d49a07340c3804ef985820cdca0e4d038b7a13ec53684c70fba0cb462d47dd8d0e1ab418297f32a4e1b2a3cec615083e18da2e0c6110c6d13ee34385bd0d5a0b0427d9691305513ee27d85bd0dfe5cc22ddc335174913ee22d85bd0d5a0b0436a85c109f616ec38085bd0d5a0b0436a86970c060cbc196981f1df20c143ce45c18e021ab42de82c10c121a1c36a982b02e61f7441c92e30b8260b4c0e45c1887e340c3ef84e10d2e1704c0f582d8b1614146a9582b8a0a291a3ceca1518522cec0b982450f395a460b9843f0daa1b9442588452d2220b2c14c1ff1096609e2be87f925c560969f492e2b0474c34a9f9668b0431ab42c297ab27d64b8ac06c6d90d7a19fc25e92f702c61fb608a81408b7f207c3f687970c6e14c42df81a50631340e3018697098e1a1c3e887f91a05513634386ad087e1b5416097db0d7a550437c85c9098e5264c0685370b6a1b8442587d10ff2141423292e31a7a30c41ac857d2899603621f97db105a1c6c42587cf0a0a1b849e984650bd60d6469f8c33282a2d62b41cb0d0b0a2c4a6a1c6bd0d5a0b04aa086f90b92350cb4185370a0a352ab41c4c70d0e1ab416086d52d06607c41c869f0d961414c064d43898e1a1c9d6968310724b8c28296bb19ba350ac0fc4c7087e1a1cb419518aa8f551c97154998d5a0c14a4c86cab0371b2c1828c70ae6314146ac539585824e52a8cc71b10721f3c681d73125c516ee343981b25c620fc41c880d2d0614d42da85bb1bb65464681581b887e131cc0d981d8a0a3512c0dc6870b165c14686581998d6318ca52c535294a3372c0bc24706214d262f69348addb185420f96ecaa0f541c2f95815898a356ac09c24d04315fde1a88376afd31a74ab0576d898a358abadc4170c911dbe20f876eae77107c31d57398c2618dab97c61f2d8d54b6a9682aeae3314446a14d0b883e342ab2ac6252eb5590e312859b0aaa0fb4324563f8a0e33f2af2c42b010155fe319870096cb1a84244848d06de2d92a9bc173062552be2fb972ea8e30ddc248546d8bae101a9b7c42326de18daa0bc6892c854ea6a3892ba99fb144451d4cdd8d0a54da620c43b09e1309620f842319b92dde2118c2496eb14445204b67876612425b2c12d0101197e1ac84908be71a142f9854a8b7b1f4c32f93a90b7a0ce416086ad2eda1e1c3e9865f16ea2d9c309861f2e7635445b2965516712d9e5b3844b0b7a0ce416086ad2eda1e1c3e994ad0cbe4c5c98f824110ae4af4a1481690d5a14442788b6517a2175c18297e905412dd62de87d30cbe14445ae4b678b7a0ce416086ad2eda1fe43c387d3295a197ca578bdf1a3e2d9c30f832b04964c7c6228857060a1a2495e82f90d9650a410584c502d20a84bfb8d628b7b1f4c35682c1067216cc32f94af061e0914b1f93170f321e6c2de86190c3e1f0c3a3850704be347c6a5893d128234e49d586db270a33945228333015651bc1ed93310a5a5c625b2cc3716c70cac5ae4b3984964d2a597c6bf260927b625a84b70cc21afc4f2d305091d1f4e35687d28fdf505c09347d38d066042378c4f52bc9197ea57832f065a197c3448b2f13ca112c5b2465f865a0cbc19c82c10d5a5db43fc877f0cbe10ec3f78b630d322794182964305b60b64365857d023607ac25f848d091e1bc427c83590fa61bfc59c8c4110ae4af4a148b772cca27b40b98b7496ef2ddc0b989f098830ce4ab2850716ed2ce635682c1067216cc12297952c7e07b498b879914e233f42de87c328d9279619c82c10dfe279412293170c26141c62b49e59666279459c81732afe5592597cb2f048a4c5c30986ff18811fbe35683390582197c21d976d0ff21dfc5b184f50d322d9418282db0d96046c3f74b6589ea0cb419783390d5a1bfc5b285bf048a4c7c59c8857257a50a40b48b2d2592107c217928096cb4c5c309981496c70cb419794af2e720cbc19c82c10d5a5db43fc877f295e0c14b2182d90afa07ac37f931d0672604c5b1966516c9604ebca81ed1ae55ce66159819165d52be37998170e02605ca57832b0d5a1a1c19c82c10cbe10fcc09973916f634e4c0cc2450c3e4c5ab9cc6873026116c19c86ad3032215c95e97392f7a50a2c0cc3390d5a4c7c99a861f2e764eac28a8d4b128224f4b4a8adea95f605c34394af3026144461b5817865e0cb437f94af06721ab4c0b8857257a58fc2888b2cb02f559498f98158c3e30cac09c6ad30215ce619c82c1257a5ce4b1f843d16e15fce34382c12fe55cee310973ab0230b04c07c3392f1160361828c36b0171afc3168576b0135b5c1c5573b8c3e2f42b27c6390c6e593c36354cb8a6e532c9cd57058a6a)) (q (ReplayFast.packedGroup 6 0x166c0ff85570aaa2e4c0f5835925761d8c2324a7786a616f437f8db493e322bc2de86870d5a1b5426182c1134e344cb828de10bfa20acba288390d3e606a4d3c8af06a61a1c22d85bd0d5a0b0436a85ff098e269c4f8949909aa29dc372884b108a1f4441684350b863a8eb958ea294ef1a1cbed8a1514ea1a7cba285370b6a29f4a7f859b10965d1c2aa49f1938a269c2de89c78a1635624e2c6ff115d269e26388af0bfe0d4c343845b0b7a1ab416086d514c21f7462984d50dfe36d4bed86e51b46212c34f882d286e3cecb218daa915f1c04457843d06a616f42638a610fba0cb462948af8d0e1ab416086d5134e20b4b9188ae934f131c1a9845b09aa3cec3778700915f269c26386870b7a1ab416086d5105a20ac38d974f0ebe20e43e7857d0d9611941828359138a37cc63894a51bc222bc302869f118d271626386870d5a1b54160882b10721b2c18285bd138a1a5c30188c6938b0cb4c0c49a7898e0d4c2de8a610fba314c1968700918f131c343882b2a3122be6f98a891a26378463885ed06561a7c5c9855b048a02acbe24833809a012425144fb887e10f46cc435386a61bf427d46cdae624c3227dc3532a8220cc36686870dca211421a8ef9272a212c3bf97f30ff20d4c27d86bd28921b7c22d86ad115e5eec97181690b0a1fdc5ce824506562c8a457c6bd2892116c3568c011546231c4628b9f2f2e1404bdd92e302f205f42be8581258e2fe2419c3532a821b341a984fb0d7a512436f845b0d5a20cc2f594ff109621143fc843525c61614bdd97eb140120ce34386cd098e52641a984fb0d7a512436f845b05825eec53b8a03141e05a4c118335100229c4a3f879913e2201cb70479b866a2a8a366c3530dfa0d4caa0883306a613ec35e944908a2116c35688af2f7605a44d386cd0c221614971883f100e158c1be97ae8d9b131c1a986bd28921b346028b0d1002074c3cd870d0a62107c6a549a785820c3c60596531bca2c4c123820f100218743cc87970eda1e1c14c81bf05fd22be419835309f61af4a2486cd08b61ab4a0d97970c1e5eec28084c702d205e40be87dd115e269c5d189c1b04231924d3c6ad134e1614c1092e317a220e420f92bd130e16e43fb49a78d5a0b0436a8c05134e269440087990f2e4e1c3fc972d25c65afc6e948af861e302cb298de51aa2091c10788010f321db440382990826159a419c6fb06a51ef630196d28823104440046cd86a61bf437d86bd289255045408a07304229ea2dfc0ab16bd0d4ebf697b30b7e13ec343845b0b7a1ab416084c70fba0d4cc168c7111e21b9442588450ff210d49718ef9272a2aec5d286292f765a54be381692ae605f4af88833062e1604120824518c60a8459d85fd27750d4ebf697b309f61a1c22d85bd05821b3428087bd0dca213442287c3086a3be4195835310a72a64570935915a10d4e36d845b25524bfc0be81792cde173c2f185d702d20c5c2dc824516a22d7c1a9982f170d1ef627d97b308b65fb436685010b7a344c6ac832b172609149ac87bd086a5ec2366c5bf2fda5ecc27d868708b616f435682c1079217fc36686e5109621143fc843525c63be49ca857d06562704959885302d205f40bc869f062e5b4c12288af258d270654c82452f7a1fda429d2b302d20c5c1228b87115e22b459585812d2a2e22366c5bf0bfe0f4426397ed2f6618cc27d85bd0d5a0b044e189c51382271c1958b93048a5b446f0869f304e2c6c0b581d310a61e5c3cd87f90d9a1c343a392e306120c1c29881990a2603aca1c582787924acc0b4817d02f20c5c96398270f2d5b46bd985bd138227141e884c72fda16fc31984fb0d0e1ab416096d1163605ac0e988530f2e1e6c3fc870d0e8e4b8c36585310332164c2c883090a2603ac3e456d1938e270c1e486db256605a40be81792ae60c5c3cb87f925c615f42c08ded0c4a1afc2ba96d125be0794b4e582f86c22fcac16c5bd11ea52644e357edafda16f44f198258a26291abf6d7b30b7e13ec34385bd0d5a0b0426397ed304a2a24a4c8a14b053166c2ac582588b621e4bdd816902fa05e4c1285012cde6002c12c5fd10f21a7cb69853d0db60f24963857d0c7a4b8cc0fc5e51072090495e8316b03b0d84bfcc84d0f862fcabf6c4fb2f6616fc22d85bd0d5a21e443a8a8914ea5eec9868169109621143fc843525c620042c08a092d2a29f2bd9c6ff0b7f16fc38057318b026092af8c6870b7a37b463386e52a8f1e0cbec54118d0e0b04372979f27f9340e03c94108b7f13ec2df95470d5a16f426387dd2f66116c1968c290bda108cbf6898718c6319c34b86030d7e57c42be8c391a064b8ab48d67d017a0f3c95955478b7e16f426387dd065a31aa40ac3bf10292fce20c962a8b7f1a1c2de86ad05822fcc2638a8313c60cdc2df8a890bd65264a3f97e729fe28544fb982914e916fe19b84fb0b7a1ab416084c708b65ecc51b85ed08465fb44c38a7514fa1a5c30197f90afa4b8c3fc85bea8bf20343ce54518bd2350e2c58cdd1a0754843ce435386a622bcb554bf389f61a1c22d85bd0d5a0b0468184c710f221d45418a892f7617aca4c97e702d255cca7f8a1514ea212c422869f0ff210d497188010b0a28245f98a7c9a07116c35697b3098e2a0c51b85ed08465fb453a86970c06261c53e97f90afa4b8c41f880d0f3a) (q (ReplayFast.packedGroup 6 0xc8464b47d38fa6321a79dc5eb29fd331e1e484f0990f321caa08cc69dcb5acc98793f2990f1a7c6434ec1a69a07a2751c37d0faa128a6eec69b0e0136862848b069b1f1c1ca324d7d8dfa32ea6bbc5ff1065331e663869f0fa6321a65cc6290c91321e1908cb88fa7330c34f851106421f4c6434cc7998e0474680c32116e1331e3408cc3098e332434f8cc699931aa42f585852a99331e19086fd023a32ea662c5eb2e3654fc3704cc38d3e1a6c6618de11bba1a846bb86612a821be46e986fd0c5e3764c108bfc99871a6c34f9718997304746604cafab7a35f2652cd851b12162c6bb4c99823a287a644c5850afe377263bc26307b931c604b93be98bf025c0c24c1ba8fa4bca5b8c7bf194a142c64447bf8f7e33242888c888f7f1bf43df4b418d3a155a53bc2b90d2a20aa511c4fd07fd1efe6448cc30df61efc2828cae8f7f2d0463b8cc70d7a32241df85ed083e1be42e48a772f2e288c28087bf103a18dc66292b10b16213465c87c30d3a4dba3dfc7bf0e0e58ac9ac9433261a0d645b84b41968217ac37d8cc696831bec5a08cc6976311dc2044b41ae422ec4644841f198a29dc34186e1109a212c406877f0c7618dc155857d0b162d0465c971326b63264bec8a2296e32d0465c9415183529de53b8cc30c26185c6649721176129de53b8bb10c421bf46644a77ae42332430f8c8894e3009c015818c94af021406249f18cfe52e4272818c938b4b4c2ab49a787925f8a4ccc6bf2e1125e60128075025d25ae2ff947b0cf64d9c4194961a58207b4bf2884a92bf16143ce495bacee4e0498648f3a89a1b82463c0fd2b7522be369976290671b749a3480b87425cda3fdc6052df91f9e12c968a8fc71b6c96f47df80ce53f23eec5fd2ca91f3e36d97fa8f2714f4b8e454d8d2215323b1c69122b5170e2f58d008b6b17d4a3445998d1250322bcc5812a0e4f9a2aac5f528d207b43fd453b82aa56ea221c5811bb511063c9942886cb4e549b897aa86a70cdc55443078d765d42161c337066a2aa2106c7df0fc620b49b285c3062d05c62fc966a823b08341b2811d087a0b0c1a986870d5a05c437e8c4d0bd61b8442587f925c61614aa08c4a841b0d9408e86590d0e1b54182972482e30d9436f811d08760b0c1a9845b0dfa13542638171041a14041e48365023a10f421d82c306a61a1c35682c109e205a418386e5109621143fc843525c63be440087f70afa0914aa084412fce16146cd81ff16d511065b6896d12d62bbc5f295732ec10c1e3438a5b0bd61b8442587f92a824b8c2c28a58841b1bf427483c9085e4a8c29691e282e30d4c22d8365023a10f421f843b05861a1c35682c114aa257c4ad8d930dca5f9c0b8884b1b1e36443fc869f0d764b5c97182e10afa5a942bc417186ca1a1c372884b0ff221344068807023a110422186ad0bd65c3c2c286112e36504418483072c9e08340b8453983ca08821b2c11d087a0d4c21f82c30df6365c22d843b09aa131c37e83650a020f246d786d90d5a0b0427881690a72368429e86052a8236a4c10858517d24b8c317981e8a73047421e83531b5e131c22d84d505861ab42a2858b0bd2337441f88072a8236a42d38611130e4ca42b1852d27b90d962748daf079234b42179752823b0b0c1a9868708b61ab416086d50aaa1b7cbed811d09aa131ca4c87cf0b8614dc2da85390a763cec3708501109621141e887d10ff210d423292e30d960e842be830706ca1ec43ac81f31d823a8c3b18a0c823b1a1c35686d505821554bed86df05860d4c22d82d109aa131c3e785c30a6e16d429c853b1e761b84280884b108a213c1e887d10faa1fe421a870d2e2211a423292e30d960d641d0857d06120c1c1b287b10f561eb43ac87e703e61664760944f023a20cc3b1871314de075c2138530823b295c4b0811c8f9f1a1c36a882d2e451c0e37e8a708aab0b0c38185370aaa131c37d954118ca1f7453d45558e0616d429b82c306a6116c35684d5098e3cec37d86fd0a02202c2aa92e3107e2034aa08de50f3a352a2aac6050d3e1bf437d85370afa15543e783ed1bca3c9c31a8ee48f9f1aecba893ff0aa91c0e16186870d5a0b0436a882b1072131c97186cb060a1c0c37d954118ca161437e8c688e070b0c37e86ad05861b54160868710560d4c22d84d5098e20e436592e30afa1c6c3e788af0df611941ac87030d3e231c2ad86050ec64b4c280922f05de4a12381d5410e0522be37d8a5f115e1bf46d748af8d0e1b5438d87cf098e11941ac882b10724b8c2be882d0ebe52946d0832b0d3e2dc4463855b048a18140f592bb19e1202e161954127591d8e31586bb0aee51241f747038d0e5aecbe094a51ba513ee2c2858118bd0b0e1a986870b7a22bc161843b0cb210f427d897912f6298438186e5109a212c42287c32e3e10d462993951df22fac57a86290ec633cc697832b26b22dca3b1c6db079213c40b495730fee090496f4703858610f453b88ae858722bc31986870b7a1ab416086d5098e1d8cbed94990dca212c42287d10ff220b4a1b843505865c4423484650d961b1c2e1853906b20e84183857d0b32202c38185fd0aaa1a7c50a88f302391c0e53a8999023b047418b817182e21c0a3b1c4c7134e22bc34385bd0d5a0b0436a8a77138a2a2468989f10fba5c142e1853718e237846f6869f0bfa) (ReplayFast.packedGroup 6 0x15d4312870087130474667438783a62c520f2c1e508220f0c2c588210d42361c08e8321199d07962be8cd70cc215f49c483c90cc617fc2b981e500aa53f441086a1082e0e241c384a312ae34846dd851315d1128e1e483c30be220842088667098e53fc427870d0a6213c404e84a32676223c3b49529823a243a99dc3c908220e1c02a88211b76060408e8ac68947074cc1243898792199c27886a1082e53f4410838909462ba441ecd210a423592251c3c30be2208420884c729fe213c38685312a32074c41e8af4871315f4350866127120f2433185ff0ae60f0ca7e8821082210ac1c480290792015400e81e5267605a4120837d0656097414d930d039e212c42281370faa10d425187f71941128e26395290d5610f42515529823a32b2a8cca612a0f142c52354fd8d42208434d8d8d294f10441909499823a3352751c5131a7520f620886ab09860f0ca4c930d10961fe441e96a319ba15f419086cf087a104435584c310420f0c3408661199e189498697db0aea212c1768ea2a93304742085469904255043508ce908220c84a27c11d18fd50462c5861705564c8a9ddcad10a3a339a9b7c4a30afa0df41834bc186822f02410c5151041320649e89412aa2323a410d411082220842de83210a2214346414821a6de208402893bb0642320420886a707861a6c350851111f2323c2f894ff289e1b3442287bf19164ab499b969517512086190841107861a043338661096e12f425f837d104251a42de8b70a8d310442de83c328d24c3442292ad266e104435386610cce12dc25f83c3064212f402a9469261a212c3fc8cdd070e0eb4a4c94a58a22322aa4cc4110d021a9c25f86c70afa4eec19086a10cc218942bb947f042e136c03792cd039551fe2888ba8a8d30c8434d936f0a22323aa27d30d10961fe4353858b25c5504620885bd0642144455e540d8b7a32129ddc4110b7a4eea410c6a710414ffe2c09528a7bb1a6c64753bb86424eb6288850719093206288936f06421a84640536f8b7a1042410c58127da20829a6c58b2dd54d1e19e9504a63709b40748268a61f075c0cb515b8b2608bcb3b4dbb87924b349594cb58b7a32d266bc5ff2c2d1ac69588cd688830c8455e44118822141c22085111a6d1106220841122b636ec3588681302111062208411258f144469544418d02456c6dd83c30be2104434d86a12f7605a4220515b8822144464684110a1a141c288869b0d42456c69b817f2f7634aa8adc4111b83144428a8adc990f14445214411a61e37041e18dbb0be21a846c592c7109a1f0c6ab982f1a22321c5c888450a0a3734208866525c2303c31183c9086a201c3128deb0d6e083c2b3837f1b66456c2898b18a61f37041e18dbb0be21a846c592c7109a1f0c6ab982f1a22321c5c888450a0a3734208866525c2303c21a966d272a334a963cdc11b761a846c583c31bdf17c4a7f4c879b761a846e08d8b078617c4a7f8dc125be37bc6e092c71b9a321c0b48845086a37040bf865719a54b7e6e692c78a0a355a6f7cdc11bde34441e4866709e10c5619d8314a2b74acc0bf81691002334a6f7c6a11b82362c1e18dbb0be24fcc42687c3305e355a6eec339176931de3e183bf18ee5cba6ebd33714091d8e1de85cf0be20d843b183d70afa5d6a6e0c6fd082136ee208869b1b761bf46fa446b887e0d842354dbb8d3636ea17fc56705fe0df4b71444186721102208c4110de63772585c57f161536ee2888d549ae713046d8429785560a5a6b8c57f106133de98683c2990f2c64511c5131aad1d8e3b193810dc11f4e2bf85c08e3b107c69b441187861a6c33084111bea37bc2f48d55289255046068de90afe1e7440f88052cb11046208871d0d420f0c64387d31446330e2828d4e94470f0c2f8930d109a4e1c406850507861a6c35086810cc21be4aa085c90bae183c6a4857f0a9218dc1ac84171445321e2f88d6b1b8a34dca7f841f0c2a213440686370afe55046e047d3878617c435087d31ad633dc69b981d29fd1f4e35087d30a0a34723e9c43f07861a043e98361261a213442587c30fa258b429484648fa71414671471d882237343508d8b07864c341908cd3108a1f6c6ab96d5150d195e12287f6882337741e186670cc25504a2486f90bae183c19084f102d24c3442284350822332c4008c0888230f0c9868845086a213440681690be21a04208871d261a211421a884d101a201c2f88bcf1a924c6c123857f062e18e432b828926511c760b4879d0afe2004601441196e232342bf879c87871a8434f87d31aea330c3408321197a0b042088dbb087e0f0c5fd871d190e377c19c94a6990f1f4c34f83c3192e2fea38ec7d30d3e1acc35c8ddf2e42367a1e1c69f0fa60f0c35986b7190e377a1e1c7d30d3e0c8465e8247066a330c3508d75082236ec21f82c10d9e1a04bff8ddf0dfa35046eb8623078617ac38e8537190f55046e844118fa61a7c1908cbd0582330c34084111bbe1accc0744118d3e1f4c330841128922fea208c7d30d3e0c8465e8cc30d9e199c3308335048e1bf46a086f92a82375c2eb8dd10bd613c435b820f02d210425ebc6b330211f4e3e986a10d3e321c34f87d30d421bf46b987d30d421a7c8ad8bd719861a04aa097c31ae148be31487e2a2b71a8434f87d3192e321e6438d78992f1984a244c878b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c544dc89b72aa1024e05d80bf0c02024a4d9c0552c1526c62f185d129290bfe17f8ccb198637144d989b12a9e0bfc6658cc31b8a05fc58842ff85fe37c42888d4e85ff0bfc0b48cc31b8a30243958dac9813142c6a7472ba566175ca0d42ff9a9e1cac6a68c091a9e188c35e82c1066a20043cc8797100e1e1caa082fe96232c446a742ff998637142288de3288e083c17f4b118a262c426a6cd4f2e421cae2858dac87074c1425a40c980c21c5c3dd872b01920e0a14ac61d0529350e310864a8fab5184a2046b5824243f2328c6b50fa90c560b586510629342608386db0bb60f3cb9e4cf78db65cfc2784cd7820e1b6c22886bd2e8116de29a85f126664c321efc8450dcd0c56123831487b30f7c2db83d88dc714fc29e85ac8a9b4fcc9c0854c8ca34d9442886e68c971b8c3258651257d192e98f864b0dc53296359952499031b843288316967b21343734295866a4e54107938d05291c961258724961f08f410142598596096499e49ada8164b02447c1ed1d6d1f5630d93188f7f0f341ab47ab8d2a048416e47258c5e0a82350c09100611a6e36d970087870f0c37045f3898e13046d944478396025c0e74411820e010401f82e887874d8418b434f847259fa176c42319bd0796296927e820f1a8420881e50be6130c21e86ab020e0f0c340834f088e1b3c6f797db10961f543fc82ec888f111c2f9869b0e490d3e2f9841103ca111c1e1869b069d1c962878ade869f143c1a742ed8d561b2c36382ed26dd1a8628585f28d3f140c2858d38888f1a7c08386fd082217cc0f284c3020e0f0c34d83212a821eac28184468d3f10442f986ab03ca130c24a810707861a7c34d86a10cd21984a2483fb0dfa1354aa085a70e4a1eae23285728e4b20842f4858b0f56350c9438335190117ce0f2810708220f0c2f9872508ca047419095410f7d20c6560851319151c9620881e5023a10440f281070d361c9419088308e4b104435681e5098e0f0c2f48d4306424f722f9c5f303ca1044190888f135a1c940f2841107861a041959411023a2cf24d6c1e508221a6c19087b0911f047465347258e4a041c3309449020e0794208811d06421bf45d9485597de14145e648318dfa208608e8ccc8e4b079420883c30d361c9419085e90d5a04742638d43191d1eae2f487ab17a11ec608e8caa8f571ab46a14725878610440f2858b0bd21c942588dee8e4b10441e181e5020e198423296230df1001611682af0eea1d5c38b800503dd111e69c8dc31b8e1aa4a28435f86be16442a4434f95be119456c41e5869e0c8408386a1088e07941e185f10d020b043928247066a5fba3b1d69b0df11c961a781070d42198437e944917b51ac637e8d688be71bf408344478dfa326a1a7c34f192e041a1a7c1e508220f0c2c585f1069e111c258d45f1099111e67b81e4869f079420883c30b1617c4350834f07a22f0c35884230c2e55121a7c1e508220f0c2c581070d421a04986884d10964e1c40387f9297a1b343db9541178612c468c4249a6c24c320f2c6a10d36347c34d86a10642327c083841107861a7c330944917be091c31186fd2a8236146528d7f0bd21e7435481e5103651444188563115e12fc6b1837d2e2e35b20f2c805103e1e7468f416f8d560dfc30d93fe820f0f0c35088210d3607946c685f1020e1a0420885f314a64c3442693870a9259dc422843510961fe4367853505a21ab436486c722b60e7c1908ca105821b34416834f06c61ec43d5875904921fdc0b78173088d17ce350882103ca17cc20c8d208d9b1aac42a45f387861a0435088210d3607946c6937b109a1f0c2f885f3259634822f9c6a10d36041c36683d10be61404928864724b117ce208810707861a0435088210d3607946c6937b109a4e1c2f9826506562da2366c3c308221a84410869b03ca36346c3930d109a17c44068d210d8718549a6451d8c4a5562258c6a90c3a158a235c6d52f6d119635486cc881b078412e42638d5255220f2c3c3020e07942f8841129fe1a04263884b0ff21ab436341e590421a6ca53410788220f0c2c58821020e53f40f28d0d0d42361c2f893f3109a1f0cc178d52820f12c428283c303ca1a043508411104253f4258876328d20b4469085f10d9e164c2c88535087e0d849f98ee5109a212cb7293870f861f442a686c32c5a51e423584652e22041c075808702b2147409187370e4a2514056840d04c65b1a3b1c5930b0216441688d09135a26a46c0851d86c210fc2f893f31dca213442596e5270e1f0c3e886c32c5a51e42358465020e03ac0ac93c4896307941e194fd0be210442c088210d4212c46848d8129fe21343e1982f1a9912c6330857d03ca51a49c483c329fa17c441084110d3e1a6c350851d256221343e18d2108322fcc2a384b10c02191497a8501241512c634d81e528d21a84410869f0cc218942be857509624e241e1850114a60cac5b492f501561d8c7f185471f691d8e33286632e851476a7e81e528d20f0c2f894ff0d0221343e1982f0d421894410869b0cce1d8c28084e91a75079620881e510421a8428e8d6f023a0c8465b451d90421a8428e85051a4114762088821023a14141908c908947354c28e8b1483cb0f2433384f108220f0c410858103ca1a846c084a302fe15ce08e8b7089472c3c2898d4c83cb15f434d866103ca) (ReplayFast.packedGroup 6 0x3a0c7048e051c2e3854a3086c52676377a739c3011ce6110c70d4e838322383470b82f12b7e37f270dcec51d06386c756808704ca0644a974e4d9dfe39341788e9897132d2429e8cc10a86081c5c48c229d97174c2ee8ecb05493b5e77f82ef1dad3b1675a8ec505de511c75849af8a7a14fc37f85a708861bbc7a142a9935e014c2e985dd055226ba765d5ad27b926be33d89ae911f1044478430186023b2c44785d30bba14fc2a185411bda3bbc1528edb18d60874969807f1d6e0e2c01c8f031d220e6c0ad80ed000a097ca7454fd8ba6177429f97b4a9d356b473ac53f1bda3b6c70792d304ca3ada180ce7502d20c042ee867b1dde4cf4a53c30519a539d62ee85d31d964edc29f82a1054a39d49698e419c82437e01f85430a82025c08580309e23174c2ee82a486033b2c1808c6a82eb05d4b7389e298d7174c2ee82a1288e3c42180c30f18d60b44199825f1d96223c2e985dd0a7e150c2a08eef05423b6c74883010606087496980ed00fe01ec7208eb7055e4b94aaf812f00721dd473a8e5b01f61d04a6881a102723c0c24a838c9d97223c765832b174a0ae45048323177231ac608853d17fe17c4345866d0cf219ec33286e1108a10d4a9b831317ea05a467b4ecba1be223c29e8ecb174a31bc75b4ecb911e2cac6358c110a7a2ffc2f8868b1d95437e4478b2b18d6304429e8bff0be21a2c2a182071d970c845dc82c11bb70914bf74c6b865a31aa637cbff03da2caa635ceef111e376c5d2832f16760c9461182c1048a0c443cc88070a7e319c2e985dd0dfe0a84635975918dd376e2a1832f0a7a081c75b8e412abe396c17a8ecb288e1bfc78890df1bb5511e29f8543257f08ec10e4ded8ba617741504b8983da3ad226fc4df0b6d223e29f854305020884a538ded0a7e2dc429f853d1baa150c190832318ce2e24103888e9bdb4afca748ded065e0cb4a2354e98a7e150c1408221294f083c7654ded858214fc29e8dd51bda0924c0b54478a7a14fc6ea8b89288e319a95fc53f0a860a0411084430dfe3b2c12382c1050214f429f820f257e37546f686850be25fbaa52cc0717fe52662c08c0ea92b1604669548f866a51e65b8820f1771517ea4c8d8ca57f37ac1078c0e9d33557c7344e739dda3a247398e0903224afa6f3d45f1d31110e86f853d0a7e0bfc2218de6a8d30e6c1cc8f40a8c314f42a09588a8bf3a1c2b08eaca89f0e841d38f18a5b314fc2a0838a935f05eca3d48d7935e083c46b52bfa57e2a0a6f8d2d91d5905ee0bb817b264d376e6ed8df118d516ee2dd8c2299d333a4a278d10a88f16d4bcc96509c6b38d4719c195032238ca999c53d0a7e4ccc5c3533b8a8e4ceaa22d3911159502e7018e8904ca3a12735ce6f1ce609947004e359cd638d29ffc3bb0dc54fce03c80770dc54fb67748ec304ca385a9eeced91d6a099470653c5845e08cc759538d86b2123a720ceb71dde0b54720538187e20dda9b7c53f0a8212ac1c6534d88fe438a99dc2651c214cce5c8858117114b66acf8e84a57f14f429f8a7d0afe29d292cc32b0405456e15d82d8a1bf14fc86f50e38766587a86fd0df0b1615fc6f550df8a7a14fcb498dde9fc7569c7a14df183da2e326f7cec30a8e3c6a6f1c00929d1371608895c08acb1aa4342858127da15926e1cd031b5b0edc21b4d81ae6621d26bec4f326a60f242ff83ff080e10b4b0d4d4f98de318c2c08c669a9b2a1c53a858114f933366c38d8b0b1635e2665c3b709b5062e1db818a998746548d782651f4930262be960e9623131c3654b098bee1a0c2c2954526f52a8e0c481850896009cb384a938d0633224dcc6bd08a21e4a483c06b00ce1362420c6a91081212631586bb2e5120c6b3792cd2ce51e0ea19878305b9197602092d886e30eb4b0194c485fb0bf41b8865c8f27014402a84bc8ec70ae418295228cbb19743b1851115b51d8e28a865d962a144c6a945678ce25a321b8c2fd033e26e41b8817f2aa65544232c51112650dc617e94a5199d0bf61b884650ace144c17e86fb1aa10bf63b185670a261af422882fd261a50cc69f879318650bf62b387630e56144c52081d32e422f349ef82fd068240ba17ec7632e42159c2898bcd037e070c42587870a2655046a386b705fe0c84619820f060a0bf22ccc5292389159e3b1941b0c1e5e5c395972115b62a8c2b384f5270a2c4c56685f7077e1b3caa08b090a6e0bfc958884d10920c8c549456795464f7c418856715ca5504584853713ba05a437d832105fe2c4c55a94452b261aa426386cf28660484425884f0efe16643a383230cba066c549948f1ff9159e56d954116120a4c20986fb06420bfc5898ab50d5250cca9f856690632b6c9ef88310826103c57289dd06420bfc55a9593098e048486f90e321c20eac681843690632b944ee8321156a564c09090008ec71d8c289850b15dd1d8e56d850f1a511196418837187f6322c1fd8b112a822dc417f86a9120e24143b1850b0c36329cb90979728361bec5d984e70b9233346048c9b0a0211946be820f06e25c5c1be85671b1e200a1b8cd032f9a136caff8371076e4e942ac8403259a07ecb0d4c0985fe5c845d98b71270a31e42fb92b1109a1f0c4038bf306b2608c9cd8d7d0afa4f323b1c3fb08a21d8a588c3fb0e561d8e653850b19150fee0bf83fb0ce219f43b149b9999e)) (q (ReplayFast.packedGroup 6 0x48c78c852b1d2904a602790de82470edcadb41039e2a14b474a40038006040c7088e951cf23c6cb1e852d1e29040e00181951d2904062a18541007a1a82001ce95000603b476e40039de6055c00181d903623c02001cef31bf214cc3a7800f1d720404168800282033bcc76e823302ae00dc29e853f0a861504ac682051e3a01fca68844280073bcc2998df91dba08cc3a7878d0e9a1ccc0ab8037024604a4186800301fa040c08086ad0d0e1c5c72e882b09920dfc41c86c6801f1d3c3c6874d0eaa1ccc0ab8037045e0b54b0e8123061a000c007810302021ab4343871703de07cc38d85f50fea0d7a009c2110ac2004c1c2444387163c4a1f8c04b04561c4a1bfc393289e0e6c9b78f12860309dcad642c381c203b471142a98b0215fc17f42858a7a4bd402985d30bba19ec29f85430d660874038828505520b0c99e8eef054a3adc6358edb2b5a371401c8e0f1cb609940748151166a2cdc2c18004858714f429f8b711832186498f885b10ae201c3839329261a307437f8c20855314f497a80530552174c2ee82a518d614fc5b8853d066656b437f8e75168615fc59f42a98ba6177433d933d1c820a92142c53f0a8608741118071288e14f497a80530ba6177433d8345054a0a1475a8ed91dfe00e4161933d055256b47658dc521be3834547887b1522396471f80e90b0615fcac242c38a7e2dc4a238eff0a7a0b0c59f858116890b0e29e92f51d950a162e985dd054a0d1429f8543043a01c429e92f500a619ec1788285267a0aa4ad68dc521be394c72b8dfd1c62099416a8a8a850b0d141428aab060a2b0a142c53f16e21864a23853d050a306460f85810aca3ab425f95c2850b14fc2a1821d00fe15042e985dd054a0e2c029807101a200c41788345044614f497a8303050a0b541f8853d25ea14fc2a1821d04460d142e985dd054a014c2a0807101a200c403f838b050a0c041bf82c287e3395c0848e3a86ff0cccad686ff0dde55eca6a958e860355bc0848e4e858714fc2a1821d044614f407681d90ea21ddc15781ed14410a167628eb31d76394c026839b038a04247378e851c6e03b401b818f26a1089629f854305860c04112837f043a511c03882a91075089611289af050a0c3c199437f9bda0c062a182250a7a0a1410383010a7e08841f88eb106fe0c3c19a8c6f0b750fc62a182250a7a0a14103830105de3ad44df853f11ae0b0c18085dd0cf6523c107933d135605ea1bfc53f0a860884112853d050a081c16183010bba19ec7648eb105e23954028837f267a557c0bd8e3905aa23c21bfc5bb07e207b45a44285860214fc2a1832306fe08842218bb928f23b2417882851ca9110e180837f066a110c11283230b7626bc608853d07e24c3442587f9282e303a221c37f0a7e301c29e8301064652641f8ccc1066a2ffa1bfc2c3135e174c2ee853d0b9614fc2a1854129fa137ca2e82a104fe0344105821d288e00f4af4803100fe0e2c1bf83f11baa37846a286b70c3650cc4268807263214146d18dbb1b790dfe1618225060214fc6338c3908863bfc79282f106fe39a409f8c528887089429e853f1a9d0fc62e983010bba0a84a23822529fa39342218301044a39342e985cb0c920fc41fa8dee90770c0411294fd0a7a14fc6118b711982525472642c38a7a0c0446888d5044a23d455d8ac7058653f441d830111a223d456382c329fa174c2ee85cb133523d618088d10ba617742e5833706822ee4a7e88f5133757f413f48f58602089446883371846529c5c448d599820cdc58348d1844a0c042e985dd0cf614f42a18323267a081c468834111aa23d44cd8bff18c629d415281d321be55ba46ac543044a14f410383010afa235476289bf98de2e9247ac30111a20d042ee867b267a0c8c11285d30a7a14fc6fb82f1137e223c47a8ba51a9e39a46e282a4937f0c0417888d10682177433d933d0a86089429e8323040e0c144de89bf181e2e440f68e531b8a3c426fbc543044a14f4103853f1d6a3bfc6a781ed266523562e985dd288e0a82468c543044a14f4191820715762c1c41dca9903da3ad41828b1889bf174c2ee93b6844b14fc2a18e1b044226bc180853d0642089470382f105de39547638285180e23445ff88d5182208cc33d866505ce38e441d8e8702ae160c2bf93d6850b3b1c6fb89af060219b433c867b0a7a199419a8341050a0a3c1468cd519822b1c71081c51ce233dc26f8cb69c0f386c29e853f06020c842a182211d92523c5ff8c071c0e526476b4e078a86089429e832b161d089629f8e1b0a8608847398ec911ae19ec208866505d20c0417b8e5902124c9c041832128f20cdc195948f1656381c2be8ec5044a14f42d386331db24f744fc95ad1c4939ce1808e070cca19ec174853f0a86386c11082f105de39547398ed32b7e3b52739c53f0a7a169c18082ef0c8e3a1c2978ed09c0f0c04190853f0a86386c1108ed71ce6381c2214e73860214fc2a182211dae14f4764948f2949381e332867b06560ba429f85431c36088420883010ba6172c17882ef1caa3ac40288161047e19247398e072c9a03dcaf24e7386023b5c76382652665386e18085d30bba19ec2e5853f0a86199414093b705420a9410e92d3288e088c174832b21be56b473986491d06386c7764e83860214f429f8d4d2666502c73593dd0322) (q (ReplayFast.packedGroup 6 0x331e852973522d51dee0b9877a92e3331c4b88c6e9b03056c86b4d45937a255c03780730dde136c2638d81007e43f24b8cd4512725c8428589709a8b1bf46638d451bc604744824de3998e35146f1884b1e761bec6f6c11d1219378e6a284c70d0e1fe46f1857d0b161ab46f686ca9bf304746fbc9030d2e24326f6c0410086047418289032e1623626f1d2e30d4a51226f0c6a90b0a4b8a6a2c9530df61bf44aa89512a22212c422843511fe25543fc803d0082351444e824b065609fc46f86072cca252a6a2c2c10d06091418897c92a82253a663cd45198d376e2f885f91141371647183051305353e49c830511b93516317825500de01b403880732a824e7a664c8ef060a26ea663c9bd12ae0c84478830505721a1c19283231386360445685f92fa931be4ab9529137931ae2fc8dda98cf02ac7d54c638a0e14444944c19871612f24c2c93d0a36261248bc507122d301e4788b898a0e238a5a1c041008618142d785588f7b131c66446978d2e1ef259fc053009e0a8e2f182a28a47148c3adc8870a3e2212291c5230a4a249a0eec0e904ca07743ad87570f661c8c405800d01612cde2a3960d10152cd61918184951f0ea4bfb4a8b81ea0eacae4838a94ff0a2c1574a218c6a0e949ea49bfa922041caec49af88e6120433f49aba61a28824cdc50514311f662808cc709f91e36209840f25151c7e1fa963d0cf61994336867919ee13fa2c1c6f90e0115961bd80850aca110c70e80e31d1115962b2808506f60094ad88ea88acb021474f80f11d11110e01e85430a82110a267c66d0cf2133c25c437b86f603a40428e88899f0eacacb437b810a380a161c53f0a82589a042c0ed01de0b0c5458ee1011e56c477440038006160c042871f151502162c1856502aa000c0429535269a1e343ec957d03b2000c04295350b06438c22d934d06f60f442b287d91c2e133c73f8043133639940288dc5035e38b24cdc1ab0b05235e11a82371db11e362c18003010a54d49a6874d11ae55f43c6852d1e5d235e001808521c6116c2b285830e66539ca9a934d06f60f4405792f311ae266c0808e649337000c04295351cfd235e00180852a6a385a057c7210e66378c05748d194fe3cda267c0e729ce51f426747d98b0614b43ec4843872e1c623ecc003010a1e34a9a8f2e8e3f1e340429535166e160a2b2c003010a4d34a9a8e48899f0644af743f1831e040e07f95ba810f1214ada40858b06000c04294611e5102165478e17010a021c2c181d503ae19e43328003166a0ec4b0f848d08b614fc01a81911e7a3d0c77d8e7f074e1b1411b81291c5a011c03087190fb21e3c267830d05a24c14aaf849c810b160c04386790cca000c59a83b12c3e12340c88e7f025238b40428efb01ce14f42a0837707a2511c4688ee91daa4f14761828b04ca54b41374087966a021c059c53d0a7e040a043c5830aca057429e854100062cd41d8837707a219e4332961f091a2a3c29f85431516021c10e82231c2e3ba40599597108626fcacd8b3f0252266a059c583151e2cd429e854100060ec41bb85650cca021c70b853f25a6235c2a1821d044601ec1108a8b02ba0f4433c961f091a010c08481f30282020c06880af135e1c7a043ca8f1c2e56ac2c18a8f151615940ae853d0a82000c59a83b106ee0f4433c86652c3e1234021853f0a8600d41f89597108626fc4d5871301661c8412f80af2c22020c0438b43264e04ac08582071cd52d0e0278e2c87e3160c073803502ba000c02181f3010602bc3908f431daa0e9c1f8471f8e3e4df259fc0350a7a02cc38b825f04ca1c8c97a95ef1cdd26be29f804d008e4c14713499b806a14f438b80b30e46097c132961125ea387a38fc0030a7e4c144df45658a7a15040018b3507620ddc1e886790cca587c2468a8f0b0638540738b3f0e3e1ca42b28ee7133638ac07394471da60a2c52b819f034e26ba4cdcb3500060ec433c86652c3e123429e854106ee0f445478e150b06039c59f87210e9a04a473e8b4313364bf42c14b43833e06844d7d43f1cc5159633c866500062cd41d8961f091a14f42a0837707a22a3c70a858301ce2cfc3908565006a3d044d789bf1da6266c1f84b3f815e58440438e2b025239f24d7cb35151e38542b289bf1e823c84026858301ce00d429e854100060ec41bb83d10cf21994b0f848d0086014c5a18e2b01ea04a473e8ee7010e08d405789af0e46557c59f8b649687039c01a853f0a865844391821d167f088c4cd94d08acb15940014b3781de3cba0f9c05103e52cd6ac7858295571a4c3c04a8f8006160c3c6958e951703b40738e08935f26bc3898721015e385a4dfd4691e420e9c79249af82ba053c73149ab809a012c766449d893a3c8a4cdc15d11eb056c77b48d7807200d470248d58b7a2872468c2e72b19231e2f496e890f717d49c9483b810a27e2415c14d118d127679e849d1cc90dee33c853d0a8219941bd8377076612323c6c53d0a820ec49c046a18d42126424d8e5e8d433c8424f8e628b07000c2c18ea92a6a56a230cc53d0a8202441fc94232be5040602881110201160ea308ea88acb0ea496c4533843a3b5226fc3ad26dd1326336867900a2015425c4443809e512a1bfc6ef0a010d7e14689f884230594af041f382124c9a0f7c47b09f9040e32385a680073c6c08180031c86) (ReplayFast.packedGroup 6 0x187c46e445d98c6130c194888f261a212c3fc86d10d4e1a4429a855f0a8a1a0c36f891727ce1b2cb51845d105a0adc20886a311d223843e78b8888bb00fc021845f08ba434a2afd2c1060a0ae4baf44c3911e0ca463186830d4e245c36880430d5e212c3fc87630986252c472830508c61b2a261c88f18c616f43b186af108a4ab442587f90f0e157c447832918c61a0c48b80410086130c2ad85590cc2199c33485c90ba217f430285710aee236447588db267a55940b483451dca21f4bb988e28aef1abc42587f9111e0ca463186830d4e15dc18286ca8aef0ca4357884b111e318c34186a70da2010c231c77f060a0ae4a9182db08c63bc22b8c6a7129e237c2bb83050572082c36582fb097e04dc24d84b71291130e3b186af10961fe4447832918c61a0c35389170afa1b1c2b884c3282e237a2b8c6af10961fe41948c630d06223c353857d0d920c14357884b0ff20ca46318683111e1a9c2be86c7097e1d8c42292ad0abe006c47488d911c218b42cd825511d65594a7a83450ae20a9443e92f7096a0714a3d47638d5e213440683290d2217e44478c63122e0104021810706421c24a72855b0bfa18142be85bd120a23dc3098637083623e2384c94b023a240a357c3290d2217e4a218c628abf0ca434885f918c61a0c38583290d2217e463186830dc2223c631806d00e201bc039855f25a21a9c48b86d110961abc2c28709131e252c314811d0542095448147098a6e0104021857d0b0a15642ad85fd020e25443b188ea8d5f212c3fc884d100e223c1948c63266a1a0c35386c905de1aba348cc63122e223c348889d064616f447f46918652318c348832106462254431954728651a461948c630d0600f40208691112e092c9c8890504fe4c4c3058607109a23dcb7b89028d23223c2de8c6286531dec3488329065e226419787091c4e227a3bdc691065200f402089211156092c305827e8d231a444dd892911de0ca4490891712aa223c01e80410ef6243436e8255199221ac31493dd0fc62612435c07100e6223c4da9661132a14f45a186050c5a17941e489848ef70c3c6f647098c1200f402183c909ee101a348c3290d221a5c48b89910d2e252c1928df88d231a4444783250ef61c242de88688ef70c941968691111e07b43bd4709864a0cb4348888f0e121dee2de88d88e130c943488697122e01c4039870911fe0484afc803f00821bfc85b858b12091c262de888e8d23245c01f804112a6247c348832d11da07b41928871121204843bd898309ee42d2194c92f13620ca4197886b11520cb4476870910e121ae19789b110d60474192889690d70cb44d8811d06c221ac19288d890d701040218305192d0ca649789b10d2e26446fc832106522394450830510d600fc01e80ab02423d8264bc1ed23e926c648b888f12a616f447f832111be223c2de88ff0d2e252c191889d2cc21bfc4a8492f922e25544dd83d11bda0c84664891700de01cc26d850124c924a6718888e922f24bc4948c631362223c2de88f70642236c48b89210be20ae4182868512c21b8444c884b27221fe4b32891c922f24a4497888f1c1e245a494cc63136215147138929192e383c37f8e249c47123c22584fe9a9f0c1415c82d8992f26c463189290b1624bc447806d00e610c471c895d1a9e325c9c88e229c73318c4478511064216f447c4d4f911e01044ae8c97115624f40f68419199247da64bc58b111e4ac4426884b270e1dfc2888c97256e353c15c957092bb144446e49299c4e223c63189b11c721444494889b1c1e24f44ae895b020e07b446e4e39911e1bcc9c88e37865e1c02718c5bd06422432713c507111d388e19789b4992f24cc9c8889a98c7223c28889389363223c37989b10d2e386c380495d8d4e00fc02186832562212c3fc86c70d9a12fc247844b0892141c4ae49b1911e25f6288892a925f223c379806d007a010402180732586387c3808629272217fc70a8c970afa19244978e2312fa13cc1e495c6925f223c2c089b10a2224ba4d8c6290a7e26c4631888e9c47388c447498d8b0a2632712c9810b1625f270ac06d007a010c03989390a36260c27983c92b8e100264bc0412586387c6038ddb0d061a9c70a86c7097e325a711c51b125538563419400992f00fc021848b09e6318a603c511127925c69c28c06911f25c464b8e15111e248c3808e1f80de00fc02180730d3213e470f488f92e2325c70a89b700e201cc44786970b6226f47128e23137a0c1437792749c47223c4b88c97065a23c2447ce2312e2325c70a89b7137a270c3418e2526f6212c3fc86ad11e2041c01f80430d8e12fc247867d111d388e4b88c971c2a26dc4de89c30d0638949bd884b0ff2388a712c06f00da0104021807100e615f42c5964b26d5388e4b88c97282e26f270ac971192e18a41128e15124626c44c4c9430a0a2622710c06f007e010c0398e1f891654342484e1592e2325c70a86ff1385387615c830512c1386e02080430d3a385e2fe855c936313cc4d887e29c1f112c01f80430d32383a70ac971192e51144de92b1109a1f0c4a1935910e9325e64b866f2891384626286ab0d95325e64b806f007e010c039848f2e421362707c4f50921383637e89b49c13428c7d1819322d1381e0db900c9c0b198433784909bfb08c41d094ec9bc746448f08547239d)))) (q (q (ReplayFast.packedGroup 6 0x17f4348855916e210fc2be94ca8b8f006414285c70dfa234a2e3c577084a006437e89c3121e17c42c9c3352cb515de00c86fd11e115c60ca818f1f0d130e10c96de852b091c14a446586162632231c69328b1109637d842488c30a1412382451125117e09084c721f9109600c86ef0dd60cb47108d44867b083c32843318f1a4184205905e8617162c2c0899c85a71b4c2e34033a18e3f0c0ca91a680330cc4197801911520b4c019830b00320aac17f430b884a0064476801911520cc400c833d03da0cc4020803d1f5200fc8558325061606548c4433d8d2e264200cc331064a0cc4353842505a60cf400c82ab065e225c2308894867b1a9c01982d3120a118447540198662109419782d300320cf422f9347112d0cf6038803300e60cc434b85b105a600642318df711ca0cf4bca44638082162ca8291f3067a07b446c4425865a0cc600c8c06849f010402196d30ab6179cb3d403385a60064142803f007a006c038824f00661bfc19888ef10e6109413281ed132a386c3488955043604847ae82891ec5109637f801905a621cc1a186f486170b4c43497a110e100ce169824f0486006421286ff00662654348830b1349118615d94ac861700644dd86a711de1884664834305721e22019c0190dfe109447782d3049e090c0f693b30ebe1fa495b85b507420064430803f007a00cc02089bb23d647b48c490ab1f52164c185834701ce06549a844258dfe0cc6169824f0486188400c8321262e2432127c0190dfe22ac4dd8019007a0104198824f12190cc635382d3003252b415d832b11dd0c9e273818c85a7006414288cf0dfe0b4c1428019119e2314309833111260c9cbe788b285a70a1400c88cf05a61bfc46242d3850a0b4c45d82850032233c30986d1084a0a1470788bd0d2e22fc2f4853500de01b40388073064a22cc43382450b8e387c45b42d3850a22c41428019119e0b4c212c32f11250b4e1428019119e1a5c45f81ed050a00644678697117e17a431986930a6a1b4401f8041008601c403988cb0b621a9c2c5950f0a9642dc90387f508c20b4a1aec04100865c32133d7270805006600c86330dbe4cfa00cc465098617dc231828500321d8c1338e1b12a622ec353862106865972133c0190ae2130c14285771162224c45f92c103da21349c392b70b6a0d74142889311624b0442687610f86217c2fb803f007a00cc020886501564aec7ad82670b8a047c11a83db084a4f522bbc5710c9615dc450464b8032118c2bb86af00c7018c960401989860f4414280190642218c2b884c307a2006419085f70c4215dc45089030486192a2bbd30d00c7211495693368033018c00c8017003a386cc00457184be15c402194150ef515c623187630aee18842b884c30bee1accb2e47638d161a3c35745778ae2130c14288b10d1e18042fb803d0082093c459827f05760904bf745718c02130c2fb8463050a00f402085770ae20cf445882bb2882211413f87db086a09042f188650f820c5c45e81690c3f112c2784571850a00f40208343049e22ca261c463050a00f40208763098621ec2b888b711b62264415833d0c3d20ae48a8e1b123217c414288b7007a0104b2d861f849e23da2b8c571113a226c385886e8ae315c42bb870b10560cf430f886a90570a14416461f807a01041274577850a00f402088bb067a093c47f45718ae20a1402080430c3e17c441588bb129615642bb857d129e4cd442d8807273520ae70d897c8c3f187c46f88dd0a36238c385c4f3134d187e347882b0e16187a415c6a7105521ee26184630082254448e88eb2586263c2f8887d10f61a9c17f487d850a0d0c462487b8d1e0a14bbb88c490df146c44f477b850a0c84195854d1bb6224c9ce82471a85130e261876388c60a1402087630ef62544462891d2586263c345935d06422412416c8b90a3622f23bdc77b1c360a14190882d10c722fc459868b17ad20b670d85f904be1884121882d10c621ac325c3350c9521ae47c851b1201218e0218d7c905b246443d88f68ef7041c14288bb122a11744a5868b06424d7447f476388c60a1402080430ec620ac3bd92c105720c1442588450efe1fe495682d9282e4cdc0f6857d1176592c45f482b92a6385448f477b8de6237c4b888da8ec71a0c34788ec8d5f237c70d88e48d2317f42bb461f850a5dbc98f861f1171118e1428463118a0bfc2de9337120a2164190877f11d65f64437455f8082010c2fe85590aee15f49cd89a088c70a1435986d10abe232c2de88b3050a232c346803d0082010c1278893064222c496083051096118ca1845778082010cc14455f8abe4cdc42b870712ba1a349e984c28abf4cdc42b92bd06861acc414855e8ae317fc30088988abf215c38392c1007a01042af8909049e22a22afc8590ff21a341828b108987130c2de854d86560c8444b44c3865622a222fc8ab0d2e228222ec041008618142ae432985e23dca175c04910550a1644789170652318c341869109860a142de88ff0642387446f4285911e318c2de82850642144447c42858652318c341888f0d4e130c29a86d1261a212c22e82eb105a10fc42693872e5a1a442af85bd0bf2097c14088d911d6371412a86290542082c14287e311b60d842a68c7711b90bae63184c30652223c36886a70d2214d42af85f90d060adc17584112cba) (ReplayFast.packedGroup 6 0x8cc0c98157020501c637f8ccc80db0ae41828462805b00a4016818c8087182c12880b504fd010604b93850319006e236864f08cd006612a82a0802f005c00c82b70821006600b826700821a2c16b8019050a006c48788b312121534a0886fd1209006e00b832b04ce0104230804300e20a1400d821904ce01043458545003201cc19a88d311961bf446285b12dbe4c34bcf88c280870924188404185ae01b448482d7050a01b44598043002e240ca0a8897008253942fe89050556185c083855b0afa099c037c683264501b600b832b06ba099c00b810700da228422e889911524e549b092b080db0cc4133835d050a006c038821907a62074036939526ca2144370868306162642036c017020e0064037806d00e201cc3198617055618e4127857d26d62644b6f846487a74af49ca435d802e041c1428041008622fca72845d0ab6179c2fe88b7050a23142be835d109a20343ce88b886bb099c14292b111950cc613380170082010c2f394e51bb50c2e0208043002e53942fe82670d060bfa16bc321002d0a467a581951ff90a1e81582932331099e00b8321084a099c4908285119e243412393950f321d8414888ab050e5b344394287884a0a4414388aa85230cac00b4287884a0a14467801913860aac7064267884a00644e18017020e11741338e0c850740ec14591a284cf109414288cf002e099c155832b1155099e21289950c6601c403985b1084a0a1446786170032270c00b801b00e20c844868219048e0cd4b6f876b134900f682892410526486200ec0c30676417200bc0170abe0a14036803d008601cc21b801d04ce231448e862305060a1c4c7860508060f242828980850f010c01e80170abe247421289b50d9e0a1446285c712b607b445383230c1624142018247077a16da141c55f0d5e005c133891d05fe0a1400d80710afa0d744c784c30615099e00e806d00e6157c21b80170b8e1094142803d0082010c14189bb1196247c34785eb007e15f41ae89912cbe099c4544283803a01b4039855f086e005c142806f0082010c14382830afa162c14888b71232107cb25855909b6245430384c711320aac92742918d5e007414382830afa157c142801b00e20d742618464850f01b4039855f086e005c212828500de01042f485eb132a233c49092c3083e0a1c4aa84db098e4822141c5c7003a1e7440f87f9282d00fe25886e0803b157c00b85c7084a24f4499891312721a3c2f586e110961fe4a0b857d0b160d7449540178b8e157c21282850082010c00b893d117224cc34785f70c2e24e4211937b003a213444d880d0c6e15f42c597151255007614280171172157c4998617084a24f42fb85c70d1e1b3c036807307a210cc01e804304860aac7e392431dbe0f4c37440178d5e0074142855f002e231420d8615084a233c2fb85c7003601c4a29884d101a18dc2be84c2803b0a142af8017118a106c30a88c3084a0a144678b091195005e00b841900da157c03983d10866171c01f82ab0da6099400e403f8bf6090c036855f0c460efc03983d10866171c212803f00823b8c86491ef1dbe0b5c40896c7103a213431d86e11369005e00b855f084a229c14188aa803b00fc01e80411ed23ec416a8fcc802f0a44207806d00e6157c1e884330d5e005c14280d7007a0074021954107160cc41ea840b1ea50a462af84150b8e01b403983d10866005c14280d7007e1b4c148900305aa4152148c4150abe10944da85f70b8e1a3c367806d00e60f4421986f5051a0a4476f9793108a1b8237ac55f084a26d42fb85c72cb60c8c48246d38abe10944da85c70d1e1b3c311806d00e60f442198017050a035c0208ebd20824dec42694af052247f220ac06d00e6157c1e88433002e0a1406b804108360a0c1438ebd1d7e41048fe85ed051a0a449a4979310350a1e00b806d050a035c01f82872006438414690c8850f171c16a803d1f9a1094439819523710a0e2f685c70d9e1a3c370841b0bda188c1df806d00e6157c1e884330d5e005c14280d7003601c442688450f8e203431d86370afa0a1c20a8e2906fa5e4c183828304364112143c41b0bda0a1400d8071050e0a2cbc982191d9d1abe2e3855f084a00640368073138626dc4a1868f0bd610dc20f86d312464dec426880d0d5e1e72369c4250032270c2f5828511a6185c01e804100864c4c426880d0c760aac45682678c16099a368c5e308051abe4de8019050a234c02080430afa162c4cb835d0ab2248c3039349055622b234bc5eb2f051a460d681bd2221192e16a91888b8f006447888ed0abe23ac14288b100da006c0388073086e237420f9541043623a42d78585041e48b22bbd3e9282d157e2bb84250032157c19185c70dfa270c4de88ad10ea526c4ab85f905720c14beb45c78dfa386c00c806f00da00f4020807100e626f4456887526d6171c18281ed18ce248a2e3c019008635f44c4455f8b8e15dc3258425050a157c34889950e1222fc481870b272a24649b2885128a51a4600c8e1b0dfa31ba325c4250572157c344864b0d22255470d89948abf0a14465890913224e549b8855e8d231a3c15c801900de01b40388073060a1ab432586911c361bf49b54691850a0104021894b11fe22ec2fe86910ab20cd44a7857d26c5192e3568425276a0a14020804308b6047438488b31202)) (q (ReplayFast.packedGroup 6 0x212c0b493870ff2073406880310a9215f436386cd097e2984247835125ed152643c82c7059200c454386ad12b619f4338866912d6152424784bf0d8e3534a0294c50395152653a835906a225742a4496b86da156a4b2c35917e6291a4aed4051a99256e4ad895d066e0ce44f1495d92b625744af49618dfa27724afc337066a272a4aec6712891256e1628671139e0d041a2877912b3512451547bf831a1efc01849578b0a098a4aac24b12a714f430385e492a310d495682c1067232924a7c1072ef1253622484d1091d062e027818a929707841004949846e00dc0ab94d082b305640ae815f21311d767ce8265231d004e3ae87b50025250e1fc94c0927b0ee4a5f493981fa5752499c30505fd24be80f915d034e440a496c23b03d124ae900925f05aa439247bd08b22c206547c548dd91ba23da494c1e70439068609b81b30342069c8114923a06a467c14591aa924305d4563432986523eaa48fc07d025e22c247bc8f716910a561558294923b32b42818cb69237064c0c8909a921b52e44864919888e063248bc0530476020248ac80d0b81244e0f18206921f52e433f890da8120632484c6170c2a18445e5490588461064520490386861de2480c54711b123fea3988fd8846107c6394071988e2da40388ca08a3323f428a851891fb5894286850715d523e61a18345153523de1a18b1c91bb0ce446e48f1807600e401a8fae91df2ee41a28a9c86a70ce41a948ed8a26143c69748eba6f2348a474d1cb0a8e4702473d1b3231a0b5484d48e58a22141c28a8ad691c70e5422e48e1abb6577c0c642d3848a17ec16948df8572305a46ec3351655236e273818691b323645c3851116a9236637e86fb170a2e0c3419781109a20349e88b812a822d544af8b7e91a711443c048cf879a225a465d3052a39231633f8489100b0d6400145638afe16d224bc6ab100a1fe4a318563092e1b1a30ec61d2ee1230e3438b109183108c20f8ce6917f2e342118b50917b0c1435686ca901f203c10c48bb861e0bf245cc07d283d22ce97a88b325a522de11e82e88b8317b421185c09167166cbc848b196ce1232456c5031b99124e07187750ee21d5c3948493001603122ddc5bb06720d0c5ca48ab8496604a454c03702aa03b438248a7846a2882452c3ab2c61227605587c30ec24ea41ec47fb85565ab23e6c12f005608023c1c6050dba1794974825b0ff600c234ac035007200ec01b90b51eb60fe485845c58d1e1e0a1eec4670d2a1f32136c035007200ec2fb86e7109a1f0c3b083dd0b8a09b444e88a491473fac7df85611fed1f3621e87cc913b00d401d889c914307f4a89489f81220612436c89f10da1bec4d1489d88460f62436c035007224b445088a30bf2229c370884d0ec209b412188c110da25fc28b851b12ca5c844d4486d9142228c2fc886d006a229c370884d109e1d1c42587d10f8624b401b889d0336246c0b483c926a625346209710914f1a0c4cf48a186462dc401c80370656239c34782bb0f05227e4d485111259227601a803b2d95226e3e18b3c83e7087c110807f005e0e2a00bc01703e5062e00b818a82f7005c0bd4899802e335a44bc0171a11225600b89b29127005caa74891802e2a8a418c0171061223e00b8dba90fb005c4b5487b802e2d9243ac0172f1921ce00b975490e3005cbf0486f802e5f42435c017259921a600b967090cf005ca9d4865802e5a72431c0172aa1218600b933090bf005cb194181802e060242dc0172ae5210e00b932e906f005ca4b4835802e4f02416c01726cd20ae00b932c889b005c22647ff802e4c9a3edc017106900c600b80308103005c04047c78dba1b6c0c447c1844e08cc90d47af84ca00123c6c1510a9d1e261a18ddc8cbf19e432f80028abf505c2af88368f031b64bbd477b827a073a3b5c2a72b9512c602684b0882317e420841f1845a07c2057c0e7015d1d961188b368ec705944df45b78d9e16da2b3c67d0acd1d7e34194108d8717a4361416f8d0a05ba349c68f12c1155634985548beb17d4555434f820e0d3a385c68f22b51c263418cc48c731a5431c46f581be295a374c107281d1a8e08386a28c7f041c31f46d38d52261a357c5d72fb9193e26398148c730aeca4345c78d2a521a2dcc6852a5516c634796568abf1a24a8d454f8076575a2a6c24b2fbd130e083854e896303bc421446d8e0e4af415d94410b720c42233c6952919068e0d1901a886710cc232c8910a26251a230c1ad037a446a22ec22727c629fa219c5110a2a2212212c5bd11f910561da83730b5910461228c8085d3041c17443d587aa3fbc1cc8fe687ab0e5c1d18fe887a74ef406c80d5086e10c404c86292c5d0d76288850515fd07c6132826f001607c209cc165135e26fa063c1a10271003e0ab80e7032a003c97e400d8e5a1ebc063800d07010cc601a80df0e090c2e36e82c528dd0b7603c80770b5d0b5e341868f18850a161ce83a5251d09a601b80351eb1099e35584c519b9093e3fc87870d5a0c14a0b82f90afa5b62124c28d0516489a081d04f20920a2482d40738bde090c155826880e335e40f686930bea0aec12280710b6a1e043fa87ff086a1d9418b826d0326294a038c0711af217d46c689592882091415d81ed0d2617d4426884b108a4e1c3b0877f086a4adc134931b04da456c16e83170742) (q (ReplayFast.packedGroup 6 0x433a580cb0b1606161458048e9a34623a417b9120837b06f48e54285872e0a124e5c9cb20e516362c685950b0e3742621cc43188d30be88d82f12371197e332865e8abf494c94e90fb230247840768d7d009a165c1f844459c4e107c6178d251a62350469e84450abd389e712925b22860bd49114e259c4a44ec177912a9c4b0bc417b921a9c430bc417b921e9c3f0bc417b919a960b2c145818a93160103be07789849617162c5854e1d8c66169c47e8bbb172a262419d91cb035e417270dcb871c2b06bc8374e0f876e536a620c6330b4e31042c791be9c1b053c0ad913a9c0f08cc113919a9bfb06bc8124a2181e6023c5104ded834a37b26fcd1110c6a44826fbd1af0c6a479a652d55b2fd24c0a633cca518cd118680b8461228537b60d5910698c7012463144b18c6a12c49504b6781da2d9a6eed5411bb718bc9f24cc5998a42826e2c2ef221d2c7658e8b6695632ac455b9451155936ee0d2910294af1af4aa08a56970b05545c24a57a60a12f2398c73123aa446c8508a5723c13636116823323151cc631a8730963b03c458e4d81812e581a6bec235045a08cc68491fa9af33f9431a8fde9a8b43ac31a90ec99af428423d91de835b335c0d64b899a123332398c731072e476a075c41701d62e226a1c913040e348e2a1867e9a13088cab1899e99af0e741d29248999b08bc11b91f2999308b48fd4cc5a12e18d48534ca5882e1cc431a8b88992f431431a90da9903469431a91be8e734bec850919105aa1ce263bd13b21aa49bc93191f71bfa3f32637c0390a8e0e84ac1433186621ca4a504c67a5da0bac88d4c63809a012c8944c47a3f208c493a4c43845e08dc9074c41845e08dc8cb48e991d2463260dd4831f25305e60b90db046242b260bc22f046e42da348c6910356403a603c5d104a6092cb224bc393122eec87390090526430a4dec23713792d960ac8d80931318cc5b2459782ae05540a691128b1f165c2c785891ba106b692983a1248503be4c38989035a06a480540e181c2039c0778fc681c33e5c07591aa81bf038481580df1f2d2e56211841f15912e1e5c3903483ef07dc17440138736004a5c4d1ab236244441d282ea970f11848e24b8582b6053c83c4b838a5a49425c0c04f01e60202497c987125d2dfe17891a496cf527ca2b904c96cb26442c58c2496ab1e045a1c6d70e012cf681581bf22211a4634881a7226510462f5863b103a4af4383930d2626236434184111979038607380e11e952cde16382c910be21941ab4b29a61a1a2ca514b23820e22dc96b85ae963f2ca45938b2317762c2458f473982ae1ce41864b1d81c640d2588c397253d0ea602a83a901012bfe012814495d71e042e986f895af12c487a4aab82aa0762551c0ed210242dc87690f5029e08b42a74a9d808e405202dcfa701d2016a53fc0e301d23d1a02dd19722423e9c116826500b60baa52bc39b05d52886a2480d6943b0e9c1cd90f09397069c0d691469387150c2e5867b2c8a0ba24dfc0ed01d23e624dec3a72b7126de144828d1ff526d60b18144935f1bd481d49a5a9ba56041db848e8e770d440184731a14e0bac89040ff81fe1cc47288e8f05e23a4a398c731092a4dda398c0ff1d423aac4d286db0dae13f423b8e9709fe0f4422d873b0a0a1cc239dc0ff1d42269436d86d90e7636642558e9b081634ea39dc0ff1d423aac4d286db0dae13f423b8e9709fe0f4422d85110e631edc74d84ab26ed03fe36d86d90dae26d40aa852b0a5a26bc79584fd09fe116c23b83d11e2e26dc73d818f01fe539c39d87311e3e1cf44dd89391cc212ac52a850714c126ee286850314d926de29689af0a563cac36d86d709fa11dc27f85df0b9a100c36e8091031a04447308ef505e23c224dac6db0dae14ac29689af1e5607bc72349b39046522c97949b182c613624d7c52d1e6526ae2838511281a34da4d4c5091d45269e2e585db080526962948ea69347012c02390289343268491b822d23f12686117823323e1267e4cf89a1046a089c91049a1933e48441159238933f08a411b8233243126761179604932f0b342b349959a323474bd58bc293230bfc4c7c423083e338a2afc5370b0a157a4c6c6fb19fa29b24c4d10522c2069c8104987834a26164c281b91c0d261680e81bf220107768159027207640a40ee903092ff089c1199126815b306c05648e3a1de43ac47190be92fb141452149598a0e295242cd82b14d9024e07b8092905f0b14417832d145120be162854912b228ac4be88570e0e21643fc86b313560cac4f385f929fe286c417935b142e4ac4513482fa9fe286c2be8a270d064ac43638507142e12fc4178a1e92fb1accbb787790a1a25f450e49598ce251243bc82c50ce2550437c8b710c4e083c5128709144d1526162854912fe28944ac8779068628ac37d8a292a82289c5b88983841e1c224acc549058a260c50e86710a1a25624c1c2c50a9225f6b90897c930304f40b3497f8a920b1437e897d945621e62888a188a9319c42a494490a921bf437d88792a820cd4a848a0313f6281450085eb0b0a5f2440f879c92e3169c1d7930526212576aa085ae807f17ac01f495b8a06142c51d4879866a281a2a4c95b058e0b2433e82b70cd20cd419c887914120b8c170832b065a27dc54482450bf22a1c356811d0d06294c37083c3109a) (ReplayFast.packedGroup 6 0x380275bc1d316010076142854d1c6200742af48e991d204e2759c60726213ac636c853f0d764b5c474c2e311d13ab67bf819520fd3a9e8f391af0c6a477a124c24902053a8e38b8775055e391e144828d205132fe0ca8fea980b2414b4f86351c8d1fbe225966f270a51c23f4c0fd0fdd1ee68599191032a3ec2393c69d0a7a11fc393855c8e2329cc580898903a6477a13dc5e90a6a24243fa87e90f721c4440f884b0c6e09eca818c05048e32fa13dc27b0d5a3372222d3b508891c9e0b2810f0e4e04e2750c01f03093a7e4828e26925f29cc74f44a1894224bc5808d3c9d3f24149534e9b93b616144ef416f93b627644ea89d102de277a67dc58b0b0a33ea539c63314e52e16b4f8b850c6a3a5e8ef8ea722fd2e168f39187031e43fa2cbcb850b2d3a568e58e1f224128b60b194f8920b18cc482841f1459391e74a90a71f4e064c8b64a73ab4a29ca6fbc6351c4d0e3e1d6838e9ba709c4a0c4dd196021cce79c8732930b064c7d0408d865e0232474c16527b112864c28b0123cd050eaa0862f2f69023631984bf054e0cac191954129c2023413e827504ee37446d68143090211fc0b2812f2abe155c26c802b039601fca58854d01de38c410d8b051a7a23a20a1c633054e36b40a181cb29625504319854d121203bc0e594e1097e37dc1ac847d0aae38c45828dd30b7217a45948d3d1bf212845794df78a9a072caa08e052fd21be471885d707fe3a6a0a1c2a702c6136470783b31c0a288437c81cd0bae56840a14dd18db20244a6093850312063408581110cbe5dac317944907d23812046c6332a82538419582a7011a11fc0b28211025e4b94aaf97e9004a072c06a84719c6209e669e91e6811b18ccaa094e106460cac1538e47011a19bc23894490df25fa42e485d90d5e36b413f8ca51cd237440e58e9e811b18cc19583231c8e3a8432f954129c20a9c22d825f0db212fc458849109b210dc1c7807b02c6072c74b827104f23a8c9ad81fb011a1bdc2f2821d2772389c0778b94811b072ca24880f01b203bc6fb8b9501c245fc0468ea7831e43e2751c1cb06b218cc21b95410db2470c751867f080a1a949dc8e3101de16e274bc633086e550462e8e971d46181c95a4ea3839618cc21b954106ee00a406a854d1c623a6a750c6332a82538415386610d3a11f4a2486f90b9217643578dad04fe3294734976b1ba23a7e06c8e9b803a4a9a723c32306560a9c74d8e9f1162391c26c8671022e019c0b194492ed6224274fc2a70cde112cae994490df2062404e85c92ed639a413f4e478c660cac1918e9b0cbe5504a7082a70db222c4248867f09b210dc1c786f700f6058c74f935b0c0e4ad4b1c92d30e4a035c6fb8e471c4d37de4cf8df701913a7e74f85cf18ba544ca9c97a69d3f13a474b802d06ed3a6e15386610cce512437c85c90bb2175c13f84e91cd25dac0c44e99a99e0ffa74bc60b08093a569d190fe9d1f06547ab4e878b924e2a742d5eb039d375629a85371ba933762f486852a6233722b7d6810ade079c33f4e83853e0a9402985e304a6095c73840ad815a4a0a73ec69d29dd39ee01380992af10bb620f82ec815b49bc1789154811b41bc87c8ff122fe454c04680ac84f7107c61a41a99cde06a2139c27b04e531762e7972691c7238c80144fb8c6613ec2c58c5c803b170c3198b9513122ddc47f8bbb003a5e0c73cc42319c92c7e4848b1e9ceb484c728923b209a3f1c8f7829326d939ce20790089ce300c422683569cdf0e841cd928a992f055464b4db78b1616146cd85031b6d325e0ad8c969cd705540ad90d49cd3058cafb84d900fe0eccb238e63abea1a7410240c99c9233148f089232372475481a8d71163a467c01b8157073615840644c05981a2f445fe8be902de3012730caab2602539a72fc1632bd53976937920d05aa43ea72dc2d524d939668cf91b905de471272bce4d2141192e84b864b234935c681a841323a932fe5b88cab197e35c46474e53836206bc82b4e51a19248cc16a91ee9bdb17acaa295029ba72c142f488c71bd9322664496b91ba52e6e5cd858b174139368dc82d523210fc60aa83f09c93013402580472085391e3198d3d083e108c4c8858519bd390e1dd934e9a4700dc01d80351ec90776afa91c31a4503ae0ee8f4681c3038407542858b1a0a140d4d29d072a4a4a0d3c1a9034e415a54ec04d153939061cb839d2291165e2cb907502a2426271cc04d0092452a718c1c901de2c025bbc41f16ed33261198cc898cf03ac9768c67198935e631985a71af138a60d881ab228d3836111821f133d35e66be858f171248e239cc7391c192e266be8b888e73053c0ad91310c6a4502175cd791f89038607680e081d7038407880e91f41016e07592fb198a016c31a8fa12372446c07487390b2a0baa6fec58f0b1a1c5a399cc7721f63cd47f9800f241902be39980af25e63e026f8c037007200d47ad45b9960a17a42dc8ded96522c5a02dd197237e46c485382d500b51cc68d381c12221109e31985a725f603ac39880e9084e3e826e8c9891c4d34f629692a6930f06940d5910a925f261c4978dfd1a4b18d46f64c479be2502c46c4b0b961648fa59ed5410d3a592c2ae94e10b92506a585d2890c6a4a02581d1cb0c6a4712075d2fb198a46ac0758f968d231a4459e41bda07606f48904aa39546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x434057942708ee18cca70876b09610436969892905d102be08680af08fe11ec2c7c211080102be2c786bb0a7e016c15380ae888b15c466b86350889163e02d8633054e36b4086858f134e100423784f329c24d6c00e8ab10b720ba433880ae8b730c8436c8203129e009c01595cf031a072a2c7c63300b604341538dad06b211dc1d9800329d613640b180af2ed619c40a182e8884f43fc0ca8ff6821b04340b284d907260a9c55888952bee0c1c02d847b08fe18cc3b5810705a212fc17388f10ab60384af38e532ed61be414086a5084e1ce429692a70b1e1d2c5c18ff10eea0abc250c2652415109e07091df190237e44c48e0102a23e9c3d791b085d73af48d7410d80b62ac4153801d0c661becaa0968f071e5384086846f08ee13fc4e180af0ce20ba4175820300560784ae781432ed50bae9e681fd0b9e13c41ab886a821b18ccaa094e100b60a9c3b581070cbe02bc338866f05d222c496984d902c603f65858e9f1d4e388475640af820e1b6437c8a2d1ca5016e02d955f08e612040b2812f021a4b5cafb847f08f608440578025054e035400e8ab10f9a592c97284a0815f016caaf816525ca072a02dc05b270a02bc55886fb003a18cc19995410fce5384100942726b655041c78633054e36b422d84bf01fa05bc53984271afa4f2c4c340fda6b655041c793850c660a9c6d68ab108b60bac200840908f235e42dc80fd1afa036473d80d481fb37c407080fd0a5a37422dccb011d6e36dc284871d18910bae9ad95410c6636b425f835908ee1abc58586f90d4a3a9c75b81b10b7102be15386fb003a0ccc05781632bd62bfa057c2eb033e016c00e95410b2e18cc1538dad01c22ac41e8845b29c20e3c9ad820914e6109c6f880ad03b21d343a880af182e2b5a175c01d0df60ccc1538aff1cbe0074558805b0c665504a70935b041237c41c793850df60ccc18782a71b5a03840cf83d108b61bcc729976b0b2e1be414086611a7a11dc6bc87b905d603f40ca8aa281fb03f48f042eb85d6153c7f647b9850a165c6f880e11b6e387471c87b918922e2438a8c6f18ee35143c8899c9c3b14b407e4d3d8b2e03849d383490f421d2c69e91e119020bc4890474b8b1e37f4a688049229d1116222874b212103f666292ed01f915c670e857103223d7a3a5c1951f21016e55882a70c661dac00e805b0dde13fc19983fb2a8253841c7874b00a251d4449474baa820fec3a593cb1bba087c6fbce9f180b267c60286911afa18d40e980c89afb38a40de4c05972a389a3a5c3fb268a0364761405b854e2ac4319876b003a1bec199954129c2016ca139541180a4f2c6ee821f09632c2c75381b1172a4a9c6fb925080b755041c7830f054e116c57f831d1cbe067c07086f32ed6165c585828102860d243d1879f0e9612c40ec805a896337c42cb8ea71d7a310c2588d7c980b4d1412c8c051d7d2bfe9a281cd0396035c0b18afe99af335c7628f6903224232762c18f032a3e3266bd1671f42064c66b4ec384b203bc5ca8ebf8432389a6bec7b91afa3cc479690f9001e3fc2747ce8f200d3af67e5819521990ffe2e585db07fd3aee2e585db080d3ae614992169d0f0594a594a9d80922a72734c3b32d4d394e317976a9c8b0b1c1744e35809a012488c4e33807600d41754dbb83424422692c9871a4a269200ec01d09a935f686a81951f992e267e38195219126960d58dba8e272e246be91eb046248e22afc94f03b902369d1908f03223db200ec08d054e11e400e827504fa0c8c2af809129820fac279818d0e261b64a5c86f70bc9157e0468633065611dc23c801d04ee504c13e827508f611bc4d2845b1c660fac3898633156251ac36c85e50dee18ac33f838f14420734a1382851c6224a474a852d0abd38ce04686ef003a0a9c23784ff01760f3c278401daa82007270ec571210d380e7c481952111319e84b909f21324274119854e8fd34bec3f48c669c0318cc4c4899119ba3092558c07f29bd0076195801c84f7000c7228e3f02b6153a00ec01d011a11dc23784790c665384bf4827b0dee1024a6a8e0084f718cc1538dad04f5211e64485eb108e1b9a222c18f03223dba13dc633011a007437c86a508ee5384bf486ef270a0c8c9da82a70c1612fc20183bd0bc60f2c62e81eb194a050c73480d7088a5dac2f4818901de38c4558827b28cd1d56a6a8408803b0cac00e47338b9217642e9894f04fd007600e87138ba619b437c414b998a4bb471380fd8b2e32046fc804901fa1c6439b812705e2239a00ec08d08f218cc23786ef09fe11dca7097e91af21dac153832308f6116c36c838f02961364035807f1c021bdc00e95eb09ce165c9d28712803b0e3c04684770c6611e423786ef09fe5384bf4876b054e0c8c23d845b09e200747348c5c82970234319847908de1bbc27f94e10ed611dcbf4838f1af20a9c191847b08b61b6403d80670296058c00e84e706ae380437b87139ba6380c38993cb27ca38747298dd08e27097c0cf886b2ed6076c14087130a5a1cca389c28501c2348c53989891c721ee463b87170e261dd43aa82af29f64322701ccc5189226245bb8c8105aa465a624cde323aa395c88d849f1891380636c86f903ba3a1a00ec1cb09e24ee400e4dfb9c6a37ec70147e98b2e038469192fb198a4bb49e180490fd137ee7198dfb031e) (ReplayFast.packedGroup 6 0x79c109955b042e1a6c95a8a7f095235e41768ea7050a241471c935082df025c319818d1b8605bc1dd95ff00f616ac2d781d98d7e52e20b7d5ad019311cc683400f8c66003c0b292e51d0e041c171844902ca23445758b1c801f05bc0bc817d019213443199689085e4aa42ed85d70bc6173cb37977d08a2067cbcb937f11a25a3c1528b230e021a6c01888970fde0cbcaee81db03ce15142ab80bd0af616bc111800f0b1e12c2007c633085e241473a8e59001e128446e400fa1c23c147838fd524b6003c8fe40c982de5a240be81791a065304b44966f2dba348c319842f2552176c0cf979726fe2344b4781cf16461a6c018813d03ce136caff899f072611cc48280c882df076432f88d1066218cc3a6866916461a74aa086f92db6073c0b78111125e11cc4a4c0912cfa0c8c0c6474d83b2197c46884490c6612443a694cd16aa533a3a6c1d90cbe0cc407c844911a235f431981cf0222252438086d92892550437c87810f2a1d34399890d129e040c5dd8b1f24a212862508ff0929335f469e47139a121c4a0ecc1d911a312b40e741d9a6fe0cc4388819f0c66076459186eb2892550437c86a31a061724c0284db2bfe01fc1c983b31c1a156410f93c71c9211cc7198d8d1d4d07669bf83310e22067c31981cf00a204f408884a71882136caff818d076602442008473120a3ccc8ef8c8103b21d3c4a488d10cfe15244864949a4f6438492d8949250503267248711019236366409350866318cc21783b729b62fd40e784ad0662198c33489b50df22c8a198c1cf095a4dfc31994d517ea11242178c9728d636b406e83b729b6105c0cf84490cbe35f464b83309afb1b74a2a43318c6612fc69e93b50e021b64aa08781121a0b846a284270662211a6a2c54914e6480c7ed926123963c3c00790e69a7b1b5c196890e98831b746204aab955607640ad90d898830c6c0bd867e97eb18cc6e14bc79f3609948c648a9915214442838bc691532fd42828bd28e2f161c38b4331a74e0bac2138e8f188208d4023828d0736104c065872911523db486c815b0661341e6838a470a0e28ea683c5050a2229b267fc2f105de44ba67dc28b1f71335e4cf955b1999331e7e182931f6d32fe832839b20bd1fc633b867b11d1152e3f8854a992f1a74a804c81992e39aa63bc2530ade0a82117cd8d231208bc8d24c4985364bba3c4c78918920cd46694c498f12303a620ccbf21e5309613b92d500ee080a56bccfb15ad305e1968c05aabe072a5d8c5c90ba20a825c4c18f1d0126ee64091b892b325644dd8a6092b326ec4ac4b6782aa4362591c6eb0e012c76380832d25ca2c2eaaf81c685db109c2588c250afe0bb2239c2eb084e18d42398ea696073d942a78f668f1b1e34b4c4aff81ea034a56bcd0719fd2a8e085818c81cb086c072907291233a844484a7f87764c442d3498993124a6a516c4ff0c3e14024e1d38508f25bc24dac5d3299e11e438e4427884e479a4d2cadf15ba1d465498ad881bf1d4406f499dad8606ac7564989882641ba4c3ce030322063c7b04985930a42347629166930b261476281911ed126164c290a092572e248d548ab934a5b2244ad1d323b631042a747e986460cac9f047338bb2172413f87332bb91ee63dc8b948fcf0b2c01847b9920a23f45dd833b274d1ebe048831b030911c623891c48f1b182c13a85e48ae315c4967475181da29fa3a6cbb10d5d1d2e3058739849a09fa38ec5c928d91c465b38b1c8da322ac1f7827e8b73461c0c88ff6849306447f841b3890223a20d1d20b1cb643e2046c08d198d06866dd81a1034606ca081c24902063ae491f458f97762ddc12481031d7224aa258d1df08e743e40ca8ff0836b11cc8e2911b036a459a239cdf908e618d458181b522d911ce8d381b522b911162968b8887e30fc458184450c6a11c67ea819521c1111687381951fb50fc61f883fd8a5a389a1f8cc2f1bf20bc4640438f84ca464213cc3ef05d102be8a9926d05ea48aa02dc5d10da1007626a801d00b656b405781652bce09e4b3e809102160c1e9c281cf030d09e6057816504f24fec26c4279815e0594af3801d00b656b423d8633296e09e40e4935b08e109e600e805b054e02fa10dd29722b249d43c692a08393390cb09416f8db217242eb86f71d3102be319805b003a0a9ca5b80b9005257b400e82a7017e02e41e58025004e0f44b0d8ab12b5a116c31980af02de11dc1fe8ddd2a82086ca708e49133e4d6cb2282850d2a509c7188e9516ce2a8c1f88e1d230105be5588633268651ac1838633156251aca138470815f26d40e4405b80b602bc31994b704f20e3c23b942708f64e14168845b097e0c840c4954129c24d6c3f4844502dd0e3e13c94eb0c6611cc1c786710cde016c08388b1164638141b986bb015e509c9c2801d054e2ac417482030286598c06c847088e711fc2c7438f84f218cc15386af0df109e6057838f00b611ec23f84730c661dac08382e71d6253842ad871104f105be692816e871f55042dc846f096218cca708ab1054e0e3c3b580af00b6007436c86ef09fe0c844e19427021a3a7c38e873905d219c4a2480d918091ce625f81eb129e080c3528027005638040c28cd68e3b4f342e784f1279630122dcc0af0962016ca138e050c66538455882a7071e1daca24810d01b237da258c05b1562)) (q (ReplayFast.packedGroup 6 0xc8cb6b41f98c66003c37787010d7a1be4204847714ae076622884fc820b08c411b899f260647aa063c105018d072655f8505157906f645f8e6d03763a4a0d9c47d2ba1039622892c8815f3e841c791aa801f003c33685d3015e134437c865f0a7e18cc33686790a821c04196955f183102be007853f0c6614f42d38dc31fc5003e05784510db6003c31997970e022c8c376832f065a0c94b0081b309a2134c07292ff2aaa072424881bd2e920ddc0fc821b012e4f2c0c281d905b9086e21995550c6603e404089170b3a0a7c31887b92c7206140888e1a83f35d24bcb84332aaa18cc239931d120a556c0fc809727be4f2c0c2980b00ee00acaab41f988a203e404081f91c36044443440e5801e02bc31997970e021bb4197832d25fe55540de80e503935a24b3e41bd8c6612820d9d60108a218cc6818dc3292206cc27593cb2c365d24b6e81bd2bfe5bbc53f807b0aba500c3e741bd8c66370c23989051c2a477a0d9d4910c66370c68197970366586c072d749172a12c407241b3a92218cc6e1979708a24b245ca8e970fe102be0e4800f0c6602bc10d86d90d7a11fc2dc844903661d8c2c7869d2db611cc04894b1030e04440de47638436003c057847f0b721b6435e81b309a607243198b85011a5b6ca58869d16c916e623f821b0d7a1b64057800f0392340c3b187ed27962fd423995ff02c6267223fc47f015d06d669281b4837b06f470d447f8a12144c51d421b815e003c0e486330e022c8c36b86ed065e0cb419281891a0e24bc23f821b1d2e2394284841f1a7511fe0078b8508fe50fc47493cd01de06d435f8eb72b5a16e2497d4910fdb2e1404695ff2962058c077447d8a12145453640af801e072431980af08fa1b6435e87ed089224bcb6d869d11d2163c64b8b951d2d24be00789d70a0a27423f6c47d015e0eec3198727abfe01ec4ae447d801e0d7210dc47f11d21afc53f40e593c614444e840af801e072425f87ed09a2112410d86d90d7a1becaa0840103661b6422d8473170a24bca5880912cc64cac0c4847d0d3a061c612838b06462c0408880bd2c360f4403b821d015e310c07244019712277a10dc7ed039218cc3808b230dae1bb4197832d064a003c0c484d308b61c9c23f943f11d204bc9e6871309521afc0128b010fe2086c05e85b923cd086e1e8840129621c4410d47f193be278c2de89ce8fdb003c0e487ed0db21af43b18d032a821fc42398b8517eb06244dac3232c351fc64e88e9b083e4a9a3f6c6330e020cb4192949103121c9e5c295d0839318cc3f68dc30892072435f872703921afc224870116461b5c47487f08e4f1b64b6d842f0fe2181439341c9876e0b740e484388fe353542178c9728d51fb65fa87f1001e18cc3f686d90d7a383c0ed842f182e19a44da86f8982f1af436c84d30892163c5b247ed97ea1fc400786330e022c8c19281890c661c0436b84d30c66076c07784ad0fd92d963f680ee8fe3003c3198bf5182e2d9438086d90d7a550470787f1085d305e25f89df2ba21becaa08b8993c22a4c4ed47f1a6b62c0421381398fe204e25b2c6fb06bb0d744728ae0837b06f431a86908fe319a43f84b5582aa2d92594c5f1165123b628a88ec963f0cd41a94327813e0c9a3fdc5ef0ff5031e0a780c6963b17ac3ce409981323122584c14d29e52bae1d28e6e955708cc666496b8d3a25aa4f3c3c72f1522664dc88988f7b185ca1a445d80961172002c03900091a1e34387bc914f03c445349cb8d1e5f524d4c611161121ce35f887290e31afc438486f820e21ba497c4730e5e2e1245fc1a5036239da44bce4b17123aaa3d7d18b04ca3e621a3c347067e23ba3a7c1ab035e406a0dec9cb03791d360d281af20451cbe33f94b90f5d163e6be81888af723944d4456fa096469a2a8c1cf2d1e044401844a1ad1210ba198d1a502ae425a157c04d008e41a2007c2af001e18cc198848187661c04317958b03990cc6157800f065e5b3a157c00f055e0cc42408633182e0ecc38085d50ba61bdc4744331801e0abcada81ca85db27cc2de89e6855f0cc400782af05da116c0cf808d01c224148bf90f91cc2477a198c00f05da535c31983310767506c3804331801e023497f86fb1a0d0bb631981db03990abe00792ff011a0abc0e5813d095a12acaff819f0c66076c0708ea7155632043a78d072892550437c8e0d29ae136c48283b325364a9c69194d0855f003c0e641e78cc25d920b7d707122e0a8207ec28d01c6032c064c72f055d003e319800f038a025c0b784d101921b6435e94492a821be4bcb8a212b9a076c06b85d329ae0e2c03b82dd005a087c18d813901f903260b784d109a6112400781c5009e18cc59187010dae1bb4192832f065a56b4972865f092203240bc92a92d121fbc43481db0bae079c2a88c770ade3a7c25893a705d60bb45dd41e78aae11ccaad8e9e8193134c972865f2b5a18cc38086d709a2025c0b484bf031a52e435286bf019215f416e81c90872079a176c2ab11b9079e3198d0709624e9c4c888fd16ee0aec34486c710724af418b8245067222fa064d5ad0c6603240edc0f51b5905be007809702de1af4a248d0301ad05be3198b23001e07147438597009e067c68187010dae1bb4192832f065a56b40b7817908a24aa4b44885b10d2370cbb585e30bae39a407082a11a46) (ReplayFast.packedGroup 6 0xa082c2350209269e0018359134d028612d80a0983330642638d7298335db46c448c58cca19ec33c88c4982f34742628d14972b32742628c92900b182ca2d8805080510465ca841097ff000c1ac8eba8b4b16942d1808097eb0ec4b534bc7a2e608b48b74bc38b9e175c3244b8387322e0a5d7c3f501fe53c25cdc5d10bb219220dbc1b7037644525c4c04d008e40ca5c2cf3d0a563aa2551c09115452246085889091bf0b0446f4b658d1e0aec1e1415382a62d925c1c3a723b52d960af9112967b056c0a7913c966f0a341449046923b328c48e4b35a4aa14ac8d74ad79fea14ac7d2495f80fa2cd23bcc95f0ef10e261c482fe91ab235452e47798ef20d0c56b4b3580ea10da591c3c9085d0ee61dc94da963f03dca60481395320cdc5a4408b87364a62044c08b0112204a582cfcf1efa0bd47de48efa50a14ac8e4435386a623ba581ccad1aca04746d948a3806a228c43649bd82be26f2580c15122392b5e1a089e2957f09549b44a8f8a2228e253fc3b107560d5a248c5f9092129cea2f8df494af31f42de8d0e8f7328a43dc8a8493af4a14940852f2391270e5ff8baf0b7a2fea2f9c5f31aca13142608d8a9377094c91749b7936e14ac29692a2936f478c29491de934b10b42158080933b01f4a61495d849a00c2497c10b2f392436647841918f91cde320873687130e246c348e995c24d6454c48e396322b1c08e8ae88e9f1d3c5434285820e1144142417b8bba19ec0bd933c917f568c174489b98220cd466a489581ea0f8c6bb80d690d30b041e1426f84de1024bab4847885a03e241dceab032238620fbc2c703ed1fb6756911e8fcb3a3c81c47d5a6065fd496947bb9f7e43040ca91a08f7316f4544451d8d7e14722aac3050aa91ed63da8289051a3d223daccfb1e9d1e9e4db90bd051640023a7c74f14a51d8e30287e08e9f047451543d381ea0f4a39cccbf07420e5483547378c8a1792397ca8f0fba4c120dac2cf036a1ce2393cc5d04fe09447384719970646ba2efc5f90bbd18c61dd83b70c9118b631285a10ae9177e12283c28b9b0e5c1ce928c81cf039c8d780e91f49039e07680e71f95171e6e58cb51b9d16e614f8629042e084c9f245b1876e58c22cec00307420e54792458f867616c22c6c5db10b64aca2c1c5830a12144c69a458395f2141456d455f99624e545f74527978e469a252c629019e5172250c28d107512462f888d88903009cbe5447f8572171a239c2bb032e1d0c3a4843510a21f52208cacd08322b6a202c339196110063169756878f0f1c20243cb8796035a1e3c3c72de50fc6207840b20650ece2eb85c9080a102423b84fc875b1d3cb61438f8bd64c84a884385837240ba1c0c3a1073649da007cb1f068623ba006c00d0c66003c37783638cda174c2c1400d801a003c31986ef0e025b6c1b184772a82390c59e436387761c9a142cb370f9d09be2e685df080508de5238a430b7a286210dd2b3079e035a0dac94f2bb9052e3da838480235eec27e400d801e00341db95b70c66537420b84bf092a1bbc38086d90d7a55042178dc3086e53540ed83d107e60fb422d847908924d6c27980dd0abe348c3c0814b033e0eccb90937f039a17643078e0d043e05a411b8d7d121a09fc7248083276a0b446a28011036a075442390a6836b348c58181b521ea153c87641b59bfa3224391841104de42b485782ef21510046008815502ae211c8df4011836a0654008858d1fda0e547f2401180c21c643dd87b30e6e049c00883631fba3d442098380836b211c44a414b8c661c0435e84bf0b1e052c1b8980c829703bc71889a5160a18542f48637103a1c1ca88850515f9003610d814b06e201440cf800f036a11ec23b844908f2003431984950dde1c0427f83b30de65c84aa083fb0f0213742e485d90bae1cac7068795279a0d5c0e2817d1c920a14435885f0e22078c199949d04be09fc051838f198a2f0c8648c8111c50e3e1c7815502ae26ea1c7c7111c9201843d385c30a4e107c1c78ad71912226c965414b8436003c0da847b08ee112423c845b001a18cc377870107661b6435e97212a821e042e481cf2ed64f34af4807701ba157c71989291c1a052c74f83f10889086e10d8371001e06d422484790c661bbcc0687008437003c0da800d0892134423c86330dde1c0427f86bd2a821cac25e838b1afa5b5a0dac00d06fe003a006c00f0c66125437787010de61b6435e9541036a0144253816306e21be4a2485c903f21024510821b0902024411b819f001908de23c8d7d138500360b48711014607e468184db09fa4f1cb0d807f0726137443185590656087c11b838f083e149c29687e523b6003481d438fa4de4a0c177922c846f32246578a730bd61b9c422884f086a1d1c0cd812109f6307c9ca8b9a84370dc4253821b08f2603210dcd030fb20444b0d8091166907e623b976683b35a0c58b41b58c66003c37787012a821af436c81f91442073c0ec83ad094a0e2c10d84790e5e06d4319800f0dde1c04aa086bd03f228840ec84a5039e1b641d6838b043611e4397935b1c6256dc25f89a5046e39cc87d4237897e003c31986ef0e021af40fc8a21039e08dc0ecd5cd03b212f211bd541134a1b641d684a50716086c23c935b0e5e38c42008237081e47840c79180846f40ec0c79024843700a468187d90172))) (q (q (ReplayFast.packedGroup 6 0x4d4c30484f5086e3494ba441fb8dfe02a2064c0c90189064e05486fb032607ec9c288ea83f702a40c986ff11d60cbc27a844b2efe14342178ce71aa62d7c46080ab1fe1064e0c983dd03f623aa1eecc39186a16f460941fb815207ec27b846707b911a687e91e3032a3fd21eec3c109aa1ad41ee4467ab2604cc22c92c887bb143469041fb83f602a21e0c4c1182d07ee37f842f09aa1bbc4db4193864a02a60c980a903f630b462895411896313c6ee803f0dfa313201fc585007d07ee05481fb0a1630da0fdc50b0152064c0fd86fd186507eeaa08c311c1e30d2054c19303f60f0405483dd0a0a365a1eec6fd2a8236bc6d48db10b0a0fec3d89417270a20fc48a8cf08153064c0fd83c10a0a02a21ebc6fd05fd02a605483d70dfa364a1ebc6fd2a823694a19884b0ff21dfc42687c305fe0fec653868f117a0c14a0b8d830e164f9c2be938503d636746768e7d083217dc70e8b6c8153185420f8ded015236542c295411b2102a6aa080a907f6185420f8ded0b0a32a415d86330552367c2c3838f046a15f4a81884f0e8e211421a884b0efe21343e185eb0d1e1b3c9ca943717ce10eca24866107ae4e146778e1d17e634145b743d7857625bc4b98d6109d6048431c87ab02d2066c987830304ca55da054cda70c2a107c6f6859507f62dc44b3886d071e08d4a818845086a212c3fc884d101a1f0c34788bd023a4e542668d5d01524e1467543c19a5a0f0437e8d28878334aca40884b0ff255046c58d2683f7142c0c981fb0782140c69c43c187f61bf4aa08c8f1aa2352c6aa86d5057614dc35486110b0a1a241ee84971a3e207c9c285c119c907ee0c9868f2866212c3fc84a503f61bf472541fba866212c3e884670ff200740fd83c109fe11a20fdd43310961f44233954103f64e1468e8c17152634620fdd5412866212c3e884670ff21a3c71885eb0c6650cc426880d0f8624ec68e8ce3132235246468e1d0b8215fc5ad857d1a825fa473e81fb06b20db41eb886b1c351296a19884b0ff21a3c1fd85031c6234da1e0c5031a2e34dc35584c50ca6099c2be83c088d3140c319842f19b634dc21184c52545064e0c98469185a144462944698326142c2868c388327271c0c98d2d0a2236d20c9c9c71ae6064c28884e119050f6e31493c904962ce430084a50ea657a413f8431076232920c9d433108a10d41128cad1a5e0aec2828d9903261c042ff83db26a605a418b9785048248bc5f543db9b6650cc42587f90efe1f4434785f31aca04843d58469003607ac32a83590ca615f42a385591b45064ea198d2f195a36cc425877f109a1f0c6798419077e17dc9ac83db16e6028c380860103262fac9c781eb060a1c2a0c9c2bb2866213c3868845086a21343678623048e5e142db97030322064c6d18dab0a6217142cd85f303d62d024e3c50d138e14347194e4b9c620bfa719c50b0d1e50cc42587f91aae38c626288bc9c3b09140558b6507b605a470dc3bd0c3d342e155838e983f1064685476f8c2a1dba60ecc1d1c2a2e7a434c6830bd62a4c5ce8b71048e21a260ac2ff1742305460f4e15a72a4d84a40429599a22e3c17f8c0d052a37a26e8c57d1ba1383e2628a92993f608464f4dcb8d1222f260ac91b27291c8e08e8c148e2f16f465842ad9b962eda044c5370bd650cc4278747109a065c987819b03aa14b404480b1071e37b439182ad0e2d38160eb95769c070a341754e01aabe02324bcc0bd12f202fa6fed1af22ea06447e54df9a1b246f40ca8fd09a133f048b8819123492fbe0e5955f1a112fb65f68bef1732362c5f84d8d8b0a3632604c1eb181137de1828db09bbb1a0c3478c4e9ba34d6c6444d318d064c4a5a7d493290251dc5a743c1a6b634c2169c58b11b108361e0820d05a509ae2f782ab048609aa66ec58b19b9358e08e8dcc8c9b16f46b5420d8c9a08321b2cd8917be35fc1b28d848f6336c43d88d6299133224b5e465b8672226a32cc66f091d194e34186c689c316f4695420d8cb2194c32d820d09c1372e2de8c0c9b7709fc1994dad9672085c6d64db79aae04746904bd397a616f45e74d7b991a260c5d44d0586b255824a8cd7b270a34122d9c5bd1ac1106e2de8cee87bf0ce435982c112a20f7a054c5eb077e106c9a4932507b602a4abb43df8b660f7a6d6d3c91672599caf492d318b9093e15c824e9b1b5eacb4b87fa9b171614a0b47e18c0a1f826bcd6970c6d1ef63cc862b0f79216e42d92e090fb095431493b710f91f861b987e09ae7218c4754693860a1a4a3f0c69d0fc116d62c585b4967f0f3c1e68b3f0061218e0bf955310c5083636a820c918b19b44624d45a61a1b842fc88d899ab09041e1406f8b0a01ba21ec6cf0d1a10f4a16946489d71f6427540198c5e00624c3c98719a934f6341954b290134ee1f187369a4b0cbcb0d4d0fa3be09248bf4d098dde023248dd36510a2544247bc8f712363e6c0c78f6299f713dcb3a4cb58cf219b465a4cd5a1323e640c9915e999b3a140e64cc59f8206548624cbf8f4e06543da4095a70a530405d80950c3d32d633d885b19ed11be33f94cf08de101a066d309019932be0be8179106211dc3df4aab97364da2082caab020a47ec116923899474cf41994c818db6173c2eb83c92d6131de0db916103824402624cd15098e34aa621c1e10c7d30963328679271a) (ReplayFast.packedGroup 6 0xe3e2f588690d0612fc989870b109a1a74406849686cb305463641e798d2307417f403d8152112404486fb2a825c8435e80eb001a12dca8e813f2abe07cc2a3870b09fe1ad4340869d06461c8c2d381c503ce09ac27d803d05562ccc2828b2c84d730d42828c5883cf2e8c5cb8ba1007e2e72075c4a51865022605486bd0df2183c37d95412e4203ac2cd845303ce1144bcb88630e5614040b481c504d6109c044800d2a7a0df40f9865528660e3c1b28121098e1e9c865438f993e2dc2044c3d10c1e0034a9e81f30a9650cc1c780350111152e6c48cd11bd2048419a820f21790e3e422884f086a1d1cbc3819b02423272044c6cf2866211421a978716e235ec64e890b083e04841c782ab0111109e213868908e650cc426884b100e1dfc3fc89572fb22f62239cbdf023a2eda213cc0d17ba300c5e788cd176a2324a1985eb02420ae420f956716ca272c239838f0b12161c122815b1c0909ae17f826b084e50cc42588450efe10d4bc397d91935109e4108d8484d72ecc08e8bda83cf02a40758453027e1af42cd86fb2a825c8427e826b038a079c217842710aa2eec4a484b0884f109c14983232cf9109e53882210205079e05480eb08a61bec27e826b038a04fc35e859b0df25504b9086f3033e079c2aa854b09fa109c191800d2d3226da213c30f274e1f9438e94d70d5e00341a48047260a535406e82dd1bf211a43d0821f11465904213455594e2063411080910f764e9c1778df883cf02a407584530df613f413581c5027e1af42cd86f92a825c840cf81e710aa152e14983230206586c03b821e85274e9c70187e483cf13f42e48a71031a0884041809124e21f949d387bb0d5e370c14982dd1c1a27e459a40eb81521af437c860f0b925c84c0286fb2a8203ac431872b270a05a4972842f0666079c510809504ee01dc16e821f1682152c006953d06fa15542bc86552866322472e8c1f1cf115e621789911cae39442958b3724fd15565dd8e5d0afe15e22a5c42f05fe152c3c68555183e322472e454b977a2f346008bf90832160472e41e78e5605e40b49797270a112435e86f90ba6183c2ec85c92e421b64399827f11a607ac983868108f21a7425b953d0b4e07141be81e70a96170c32a9433191200f465f82828cab21344228807086a5e1c5b886a92f51170e2178991124614ac65f924e8a97170c5dd85790afe37b42a58bfc8aff16142c58bf68af330346018bfb0afe37b20f3c5a705fe079c2aa8c892ca643722aad433108a10d4bc38b71304632ea0f3cbbd18022fe4182857881d702a4224968f0d7a5c84c0286fb2a8203ac13592e50a8e00340f3832318821a742aa41e78152151c26884490d7a1be42e997210db2067c0168a71121e0e2c110869d03ce169c09f81c51c1a063404180910fca0bac08189f884d702a435e81cb039a557c510808c81d702a4224968f0df65504b9086bd09fe195409f955f0d6a0c8c3918c41038a11e434e951d03e603ac051963d2c3601dc10485550b4e1a4c13594331912397401e841f05562d72135c84d10961d843fc826b11b259943d8850516f11a4e2d387a30d2650cc6448bd1083e3972349c84b0efe1fe45f68505164201b45e4455585fe1a4c3c6872d191237645c582b90aa91cb62828dbf304636e2075c0a92a825c8422486fb09fe195409f86b52d1e1af4aaf8723188211e4a8e81f309061a740e28323061e1be430786f3033e102420b94d50412169c1e887550e5a03ac65f803d071e37423d8cd551a82597c5ad40eb91ce192c14680ea8e5b1cb43d887a3979e14145f8472d91ce03ac1a487a30e5a1bd460d8f588eab169c17f87550f630c1429585b28f1b351c6a898231a7d1a4e6058bf9164a0ae4349475591ce192c075828d10a91c8e35e86f90bb2073499e8a210cd21c2c0ed83b28e1711244f2951c8d6b13fc22486bd0df2174cb9086d906661ad40e68a71031a243c04880430d3a120c3aa82048d6b11242e986bd0db22884399867f08f2120ca8e8a8b0811195622486bd0df2174cb4786d9096e072c0e78479297231040204639973214145cb4453aa825c8435e976b00f2340c2294609aabe55a425b45c5827a0dc40fc8e708b6f013402390528b6746ec86b81951f9d166e09a813329221f7a2cacba3172e2e7c5d08b9d05ae00fa22ec0e308b9151e22488cb0915125e27d863688bf112c24643e796ee309a1f2c3e50f190ac624683e7091d07ee8d3902f233a4b9c15840a983f602a21eec5051b2909262828d92832736542828d2a815302a40c986fb11d502ee87c9593026604d48ef917f004a01d405d8248832702a437d83dd032636cc1ee8193258d0f760c980a907ba117c61d83250e45117e05486fb07ba13540c980a9092e34546948c490a8e5d342118cd909ee119c22f454792be10bc09a84f708bd125e1ee84d5032602a424b8547083e13dc233845f1abd125e1ee84d5032602a424b84f708ce0c9422f8c930b66359224bc3dd085e125c28885f2892f1354ba680a887bb064c05483dd092e151c66c84231a51151e20f9484892f02a41ee842f09ea0cbc225977f092e275c258955f24da0bc48a944eb8ae630fa270c2450daa5bfa260c0ab1fdd12962828c56892f13d425895551a1d064e285819287bb13d4225869926a605e448f83dd00ea0a9c09784d687bb)) (q (ReplayFast.packedGroup 6 0x20e4d38d7d04dd015e27e84d109a611e427f83d10892116c3198083038a56b40798b810b2e097c13b8275122e088c34a8baf00061594058846f056a062c3ba8057000d11be2968ee08317159400192af073a389a058ce4f1d1a0bc4748408391a2020c191845281070cccb0d80651881004e05480bb0dfe13f413584d308f211dc27f85ff0892175432e83e30026013c04b963b0316020c199938f04722ce2041c17b1aed004e05d80a911a24dfcb0c80df0cba10b4389935b09a2134c1e8844908b61bfc24a819f0026165c041832314e2238405893c9044102c612f8a9d0b2e037c32e86411a4617fc1e8845b0c6608fc138869304f65d5c33b86eb08de0ad495780090eea1dcc39c87410e425da4ace8dfe81071c4c19986dd1afa350c13d8c46802702ec05488d126fe586432e86410e260f4422486ff0c6612540cf8051027e31047418a710666063411082cf04be020c128846f03aa037c19882b50ee21dcc39080b11f2a3e7c3da80131f4d11be72480df0cba348c2ff83d108b618cc349827b08de1bac9578cbf13f21ce2375ce3d032a382a13dc00304f6153c0ca8e128d2718cc97892af1d163a2439b465d8bfe2f0c20145d5a99a58f465c86492b1617542e988d10cfd192e0ca907a892f196c44d9337176d102624b90c887cf0a349ea42b1806e00d40008f631e8a0d7c7af426b81761bfc27e80a9089227b405480bb0dfe13f4612844909fe00f409f81c504d60f9c538818d06660c9c167825100864f24158873707da198c24742b181761bfc27f85ff0562100c2ea950b0c910f9e054803d0176071413586ff09fa309427f86dd063a0c6c55f8d3b056302ec37f84ff108e037c054813f02b22604b4784fd184a17fc1e884490c6600f420484af091e0ac41b785e5010218f411183e70faa1a5430584711152192c2d5852b051a0d92325ce57086e2e248ee89bd2371182e2968b890c150f9e0ac864b08e20f9c454852b1245192e724852d0c17037c13491d707e21f22204c5ff0892198434e848309661024201864910561974760426b8dfe13fc27e8c2507a2112422d84532c7a0fe49f786dd06460c7455f86610d3a53c4b0d84b30c4a18f403c8077043e38341c5820906961a54135860b0a5649fc1f3d24f166e22a2135c7110a5a109c0ac89a327e214a48e840bb817602a4399826b0c9602a405d873325fe5554b44842f08a2003419782ff2efe12c46fc830507cd192eb44842f136d16ae2958587a19606547e4456b874e0e848e844fb8a52471a21bd1e10a524792202c69321290f1ea4e871102b219541c4864b0b7509f613a827d0bc90e264d18ea286f30a34454412f8cc2199c25b40bb8e6602a405d83790712557c09781db038d04beaaf8b0b01ea4b6c4af8437025e04d41d884550972198424443898e660de401e8389011a38dcad64389839a0de605d837912be4b921bcc03d0e020c9405480bb07121ccc1bc800d080a0bfa1bcc03d01760e243808325065e1bb437580a90e6650841758df9046600b4538803d0e0202ec1e380df06f25aa41038469019214ac66143c781ea071427d437997fe4e9c0168a710dae154404f9639080e0ec41bc856b05de1eea064d3a7033e15443f28083051a03221c4ce372d3102ee3aa803d0ec602ecaaa8bef0e0108068e481911fb102ee3b187550e6600f405487010dae1bac376832f064a02ec1008bee86ef3fd40c891e28403112424488c525ca042c0168a7100fa01ec03382012d0a0ddc2c386bf256902ee36b811b015204cc09a802b00fa01ec10089d70b564c741e380bb07120ce447f45ab826a01ec03e85af0b5626623b1c7550e6600f40548763001a1c0417f8325080b4e9c6fc840528751d8e39989b6831f43f40c791828eab00f438080a9065e0c94ad684528e9712a49cc440b8816262239dc7cb0569103e01b80392125102e205840f20d10fc61f88d708e671bbc135472d8a5246b2229c1cf039a04fcb7a442788a6109c95283a12521182e30591b88b6f013402385b720ce40fc82f899320d51c8e24b90968d6b219411046af86ca13acb2090708d271a4c7ae819121091a4e0ca818f1f09195631c91dd073e473a31cc3a3073a4742305cde31cae182c63044538746114a305d1dd0d8a47822e1d1ad0d8a46c2275cf4d1ffe0654816415996aa05642754355a60a0f2c201807906a9165662e860b00861d2c39d84028b13088410f802700ee035a2c3c4490d3a243a2bcc6bf0715054e0ae81528aab00bc015838b00fa04ba2a5c5110a0e50321c4c389083e151e6db8c9089f74b6c25a43cb8796100a202c50708091006048840089d746ec252c15702b6428a1b2cf5506ca40da229c39d074a4a52114c453092e431411490b8892f208c7bb81952221114e119897f044e208c85d4427873e0e9c949440194e220dc09f818c871f14fc2004365832a401216bcdc5222509ae01e870083cf03d496d41e39226078c3b140eb805a0e2c1d5930504de022616189a6807b1bf405497212a821bec044803d01d6218c0f3836509d616541359821188909ae16b8687007e30aa075c0a92a825c8431c80eb04d60e3c4e08c44871f0b5c989884d100e5eac618850518a900f604480a90d7a1be43079721300a1becaa0803d10c61cac9c2816925ca0f9c0f38365071e2e8c61097bf18c9) (q (ReplayFast.packedGroup 6 0x37ec19995531302219c12c84fd09fe1f8410384490bfe21f4030865d173619241b78369194618941c586710965018612c86dd2aa619041f18737134a096c11f88950a72071c09f88728027002c05480132a665a42009c00b01761bfc05484fd09fe11241fa93ef173619a4651400b8152004c36d845110c6139c00592e50c1219b405480bb00c2599cc02406181ba02ea005c01309ce02ec37f806103e614040058105010611dc23c80a90176190c31e817910c61b6cb47858d0bca374c1268727059e1d2a041c10504be02ec00586430c8e18f437f81f30a02018400984e702fa05e4054886308a21b6c319803d033e30942f29667049a4fd44398083018a542c25a8df100a204f40e280f902b24d5c11181a90b561cb40cc41a99c92038495782b523ae0f543b88cbf0a5a065439486f52005020e12693f504be02ec32380e10c6600f40548d23091e198434e812f188612cc0e283af0b5a05640fd822301064abc0d483c70065020e32a852d0a5643dc0ca8fee801702ec37f81f30a02018400984e7015204140d6800b08ee11e4300817d02f21b6c041968f039e16344528e71049a1cda041c17910c6114436d80512b9e16340da869a801702ec0d68641020a1bfc0f9850100c2004c273817d02f202a443184510db6309439b9667049a21cc0058483018a020c25a40c580aa0d444354083815238340ac835902f2218c1678221184a097c36d80bb0dfe18cc01e819f00a20714257886b01be0ac41b680831c920ad495787710e52031465f89c304d628741d3839b032a3fa2135d0dd1652196c5db40c5970601741b28fa3166e1bd2005c24d0442097c05d8633007a02a40cf848f025e071406f82711c1a020c0fd81591a460ad495787750ee21d5c394826b197e14ac1b285b3018a1bd40058f6b29f63eca135c56b1f4e0a0c4d741ad820a02ec03086ff03e61404009826b08ee11e43898601173609fc6528d230ea6174c070825f02fa05e405488630db618cc24a819f2bba1d2c4f884ad18c6165c13781ad0e0a1cf4391852d081109be69192af072e4bb45758ff3032a43ea135c0bb0ea618943008b9b04fe32e412f80a910c61144319803d033e38341f7826b0e5e12d40e280831c920ac40ac80e1056a4abc3ba877123ae0f542968729197e1bd4357426b817618045cd827f19720fbc3a986251c1a0564070825f0c6600f40548d23084e123c09781c503f64abc041c0330b56020a0fdc04b008e268c295904683e7018400984e702fa05e4054886308a21b6c05d8633007a0f442ff81f30c7a191c20189a701c20ed43f1810504be2014126950b0d2a5a3c2ca886b0a3a279c9fa98050b5a07e403b822302b2035c3058e4908e2066413592af0a560f540ca90f683e702ec2ff80a900260f4403084e70c66067c082825f03f60fb40708649173632e4312827f260a60143ea81f91c1a056425a81c50562182c724847104d616ac29581f32b3109ae8eb8389235507ee05d85ff0152100c216842b0c8205f40bc886308a21b6cb47858d10b61cdc6e99805049a02043df86b5047d041605d801310c6037637f833280c3004c27380a910c61b6c05d86ff0c6600f40cf963d00c20fe430c89430a0257a4b48807701ba11dc12f96670e5e54f435f8159043e392413b827d0c7a38340828001035214b429581f3a5320e6c9524001806e00e400090ab215e0d7c7fc41a9ab3214b40cc41059c92056420791d7255e07ec041d1a50b861e22030d63d0026139c0be81790152218c22886db02d202ec37f803d00c255ac28095af2d225304300966700f201dc0418479020a18f42f28273049a385c65788650b59041605d80a92d221804b0b84bf04be57a405188630dfe18cc01e827726fe2344389949d0d36087c15b8e49020a07542968199035256620ccd23b1ca216ea082d2ed033207cc3a18749255a10d442887f328ee14c424b83131219020ea6080770db605e4ab596912cce097caf488630c66067c13b827d293a189431e821f1c1a020a030d63d002602ec2ff80a9270a0f44051886302d21bfc319803d033e0cccb47825f04ee02dc13a885b0b1a1a543f186250c7a5dacac598050ab204143888061097e50ac1b884db043e0e4c72481f303aa4abc296921324760bbc91941f38e2206643a487f30a620fc43e484290e760cc2030c711020a0564213808303e616dc957871500c21d643d982d504d614b4925826f29c6493a16ac43723521d948c44083884e056438880830a5a09bc295927f249e4824836926b166e0ad416a849284df400c86490e10453011c1f34083884e056438889a3078e07ea02bc4b50af212da009c0bb0dfe13f4009848509fe015c972806700f6121c08595692abe17fc05484490452191c201808310561afc2aa84b484d749142979242845317fc32e864107c6133c02f8a7106660634731804280bf1b74bae4057a5ca01d44da8aa2802702a405d86ff09fa09ac26884d308f211dc27f85ff07a2112422d803d092a067c009863d0c8e015c02d816f01061afc46884ad09525eb41e580770b5a1514137805f04521cfc3d68367088a14b43e09242888b381c8d4426f98c60384691826f088a14b423888a9051242fc0ca8fba872f0ad49578775072e0e747208741104643a2137c59718ce473403087050f661cf41b38823222d) (ReplayFast.packedGroup 6 0x1b8c11e83c680871bbc9f9867b04ee010cb0d82e90769010e13b81830cf60ba429f853d0b4e1bf437786330166000c01d825f0202116c61283bb0dc601dc11d8ab1012a13fc02183e30ffe03ec0d9813f0162165c1c783cb03160e7477043e3844a002c4724101830614fc29e85a70c6602cc001803b0cf21f640808597288e0e3c0c5846f1d1109de29e854304ed0f6e1408004878f177433d85cb078d0f562ee853d0b9609fc9f688d885173ba476a828b1c590f2e001803b010a055429d92af1c750f1e1748dba87830b9c103415582aa0f020eec00306b219b433c86730a7a150c332925903b90f060ad8e3e876b177433d8ca28307060c9e2822d1d6905760ae88f51d490e7e797852d1d5109de13b8b0e8737196c9b943978a1a1444493415d82be05747464183a78a3b620c0c5db0a8615040c18180871f012c0248e548713044444f43798042019c098433186622b721b8c56112d10dbe132800486db131c5ca436980d601a4371421987de391410c4367a9162c22148c291205500fe341803e86a301340248e391c6a14bc8a64331957a16f457042b5a84a0ad2175c3a7073e499a16ac5d90bc2174449742cf85fe131457742b58f362b02158c40d1c8a0972157c47b09a90ab624283ed0a0105460ad815085271b1418642898f1e1ddc15942838782312213ac44d091909ce33b81172f4d09c600682a682a305440af911c84df1ab43598b1884d700cc31a90dc84b70fcc1f1805e849b154c8d9423182e62b0a02cc4f708cd000602c8000844f24cc55a420994ae344a0e3c3a507462c420a9c153167a2c048dd403d92f24d4c01e41a383462b0a0dac00d003906a63308658834705cc57d4177851a0a2413541358b0e46b2099c3730d3a123a097c5110a0e34da07ec6690892279497b40f397a62ea205dcfd7247a09948ff40a9836a1822030c23118dd002e05d86ff001500f609a813300ea57ea005c00b01e602a405d806125fe03f495485db2efa5a2436d803d066637e4b4793a7106236b43c483050b7503f6b44955f2b264b94aaa899d096a04bc397940681e702ec00580a900c24aa42ed968925fe114401e977f190257a458f825f00ea4b9413b93c92efa067c4d089b726fe102c079852d2502068c2dd40f3a35e40e407e91c88173388467f913e80c3002c05480bb038e09bc03080b9007a024c0e28abf052622a2049cdf901264e9a05cc0610172071a064c233094102e60168a710152002c1378df905d6039c1998233274e097c06481c501270bc43f640618016071c079806101220c8cb4c80b91a0626da030c0a9038e5bd409f8021017603cc0168a710122002c19982750aa21804049942b02ce562caf48a710c520184ac8821d07ca1afc1c787dd0d45059e77e8e6705e23c32049c1a9012626da079c1c7015202ec005803d01e605dc36e826f0cbe112422d80910c66067c18d831d064656b4b4c967d0172073c55f825b0e220f4464b807706e2573c10494cf134200040b3822702b62d9a113d1bd02ae42920b3c2af049a089c93c837920c503ce05481c72dea04fc05d800b04de059c13884d1005a197c19984530c0257a40798b812ed618a40308215122e0e2c65c95cd0cd60f92138c12f284109beaaf95932aaa112425a812f096e2cbc244416789a6059a135ccbf2051096e224848b29b20fa4259862526090936113854f20d249f494d85cd07cd089e923854f249907ee1568c108127190426783f7012507ce2d2935a838f002c0e3832303960734ad68e00838f02ec00580a90396073409f813d2abe02341998443011a57a430080f304ea225cac5862900c2599c1fb8bc3122e18c44db41b58892166a0d6d07921760bdc86841a98dba19ac20041998a7208842a1873681bb17fc1f696172609020e22484b880c30a7c59c95ac802708b4119822723d1002e0058c050025016e8b981911f91004e00580bb0dfe02a4009864300b6218c95985e3079a0f3c03083332aa623dc0e5898704fe04fc01881df0169018602d800b010602a202dc0bb0026190c323863d01521bfc005801109fe01841dd847709a606a402d816f11ee261c06e8199066506a605d8013001602a437f84ff00c20044b6783bb09a602dc48b81cd1672562a030c0bb0026191c0058061020b04144c2419985de101411d86d0820b14b42948e0881bb23dc12c887d27ea02d6177840480c3002c0548061010754ccaf481cc80c302ec009863d00161bfc05484fd09fe112461283eb27de198c13e96ce8027002c05d80a9016a073400992b32a6616c45e14013816a02a400580612aa615c400980bb0dfe00f427e84ff08ee134c32e83e3134a073447b9553039604fc1b895cf0c5a020c0688b3904260372041c5890105037609f85c4816b004c00580bb0dfe02a405a8451256654cc3ec81cd07b60f3cb1d8bc2816b02a400580611bf6004c05d86ff09fa13fc22480b507da0f8c24786632cce1cdc128963b039902d69ad80bb0ae223dc300803d173632e413f93030107101414488a880c3002c05d86ff0152018422892b30fb2025407b8bc280c3004c05d86ff09fe0fd405a80bb0c0232e405b80d70646114c0544013801602ec37f80a90026020c6fd83332aa6219c12c84fd09fe1f84103847709a621f4030865c8107002cb674013801602ec37f80a90026))))) (q (q (q (ReplayFast.packedGroup 6 0x12ee2fb97f929fd12e630a973a895f1adc30e44a7822e1f9c0c244a59232072a250c52b24ad1276296872c8937041c42f820c892f51343734493848a246c188448d8c0a4c420e8d44127d2372a060c2c1066a091c30b97bf0b0a5eac10781690f16202409b870f01820742243c611083e22bc25d44619422002c55b85131869069e5c381a708c1040608080b080bf017c1da4443888612b4a1344838de655fa1ffc69909ea0ffc378446f80161002233c2d1001508eeaf4823b2b590bb617689f688bf573c22f437987620de222fc4a70419114e24d926886bb15ec1ae444d8a5a14ac93544458c2e16146bc97aa888704549ba436786ce208a21bc051275d10a62f696f88837114446792b28033082c00c440b883633c42058cf308521bf4aa086e519da33bc675884d0bd618445498585101a14a431b442b8642002a214c41b19e21a0c677441b8df633cc205ca2f0a2a2b2c00583210815103e1a186b32eed102e20d8c7488130c1450a4401aa2a0f8620086fd0df62814aa083e088031af4aa086f9140227ec3138a030df6281401f8a0687ff224422f43f785761a3ca44950287eb1acc35c8a6085530fd41548c010b16300a1facbfb0afe2fe2128c25112b90a1e723828687e3014c9fb80a886a71a0caa6415582ea28ac0aa8cb68317062c5048335145502c61a9833506822b1a029c0b100a507760ee8aac87d30ce49de93c887cb0f9460743e78c2e342a118c64d192906960d28a1682db05b411843e597c204745dc43e3812e58ea1f0ca07140627f47078a0087ab1124a8e425b8d1a1a2c6ba40038006096a139c00304e50b5600182d487a7000c69d405f8006017a13ec00304f90f2e00189ba878f000c91743c180061cda09cc00302710ed6001979c873f000cba143958006253a1c7c00311a50e16001878286f7000c6bb437980060f4a1b8c0030f010da6001869a86c7000c4f8434d800620ca1a3c0032c710cf600187e28673000cb3342c380061ba214ec00329710a2e00195d884f7000c2574277800627fa08ac003022909ae001829c8477000ca2d422b800653c2087c003021d089600185e4841b000c33f42078bd65ce20a5c14b149d08164fb92c11429078e15c8aac83bb2abc559833d153506de08381fd1c2d05760ae82fe83670d0440c40b38dc202cca1741a58b7a28ca0c5c3391205060e6958d270d065f2206ad5410e1500960a48147004a01d406a41818382444a0bdcaf715f2383c57d416582e60832014c029005e0f343ed415d8e2e37220adccbd282a2d120aac16d1241053e5c894151bbd052e2de8a1a82531844bd44123ad8a06bc0d5901882031bcc1a34027817e01dc01340fb846a55da07bc26b08e103360e081b12235014e0298c7703564412063d54130121caa059d3130d1a1a0c5274027abd202f405f829f004e0332058c1b118ed02a605481bb0362070c80e40a981520e148b040a9834a06bc810408f866e28aa044c1170fd1021633481e280a706940db40458466335a021c15f094900ee1f08bf4802f15440e6400380863aa400b8673008602141bc88c5120e12541b480550b3a01442b28053008a010c001803b1cca3b547918f43029e08ac1a6856102961c12042c01700ce01ac021865f09b6022200bc0a90086000c01d83591d520214058845b0cbe059407d8f43074202cc1e883ff1d760edc10880f72ada12540408e7f0446005c7328049029e4f3c0634017892a010c00184df002e3c8c04787b7082638b2059c0a901660edcaba80430166000c05480b10cbe059407d8f4307423aa4042803b0a7a150c77488d702023bec0ad812300ee08e4ae58ed50c66012c957825f0781048e021865f0a7a150c17382048203010c00183591bde0f5207dc0431d520214001803b0a7a14fc2d393f307764ffc7748633122e088c11e8efb1daa056c02580fb255e4f549f682812b160a2a07dc04300060e541ce8f2305863cba058c0a91a0650ac0588081076e02ce021839e8163010c29f854302c63bec73282f50a6502a60218b84811313241b4805500a60144021853f1e863b54791849d06e1010e021836900aa014c028866d0cf214f429f8793120e1a844ba896312d21604ae18de680871bbc05980430cda19e433d866506c61bf404482e703ba557c054807b25ca33dc0e585188113010c2e585d301660d8c324812302ba1bf4044837b00060d642ee853d04fe311c05881830c66000c01d85db0cf213c409495c31e1614ac1d08ee7045238aa059c089008602cc4d3850108f656a2058d62911d50226021867b0cca19e4336956d19ee07bc38f95a880871bbc1b1853d0a86199404486fd0162081c190804301f632d468340fb82020892021c543011214f405882070642010c0ee82390bba174c15086ef06c61bf411285cb0c921c7c33293970f1203ec65a854a81f7003c11240b1808602240ee82390bba174c15086ef06c61bf411285cb0c921c7c332832b064602c407d8cb5020314543f840fb8dde172c2e9804306c6192438f80890dfa17740ee823905420cac1918d0701630894005800f272d022637785cb0ba6010c1b186490e3e0dec00183590bba19ec29e827f188e1bf417483c703060554651817b030213fc27e83d108b6022413d81b280871bbc05985db0cf2010c4d384ff0a0213c461281810776) (ReplayFast.packedGroup 6 0x18542f686b70c3a200c38388112a06091c2b2412988921af42f68129097e13442b585370b0a1aa4b7c881f10361fe432986c70d021a241b88a13105e11ac1f0456b8c2a17b43198a7b256221343e1880d289258ac361863b08020d6453782ab0d3a3acc4f741298bda0f541be812914f64ac442286bd0a2614140e89449080229942b583fb0a562dc4793846a82531aa4094456b94f6299495883fb108a2dc474e846a8a9718cc2a9850b0a951596513832108c104a62f6858502525a5cb7c450188120f4428085650aa6142c2828a692f2e29722b2c5550812159452889a92a8229322b2c55507a218cc21784c7036a4a8a204c6ef0df610242b0cc87150d10261e88633085e0cb437d85530aaa49b428884088aa7158411b8553064a29122b0c5530df629121f0d44907c1154e5218555135228fc2a99541148d154e3798d070a2a154c0e8455587a224122a9c863046d15469ad8a748a87235453085430dfa296a2a1c55114ba23545308a5f0bd628e420f850514aa55042a18a5908161b4c9c28a488aa31bec46a8a608a97296c20f8a5d0a871becaa08a5f135229622a0d42b2b2914fe125978e8a7b2aec0f68a988947002c26e835c824b2a0c00584a2802b0054092453b80164eea227c44f059a083228cc00b14cd08c611885188a6714cc37d97211956142c64741c9839214242898c848a671bf4299853d08465c8465489a90a7514f62999721194d14e617e8cb08a6714cc2858c8c8a671bf435585f7098a142c1a98c8b0b0a14ea290d47f177214cc290947f177114865da8539176614845d586870a7755045b845218a7614845d6453b8a764e145d3453b976a14e45d9842313522dc45d485112a822ee229cd47f0dfa2ee2299c6fb176d14862828ba889bf4e9c0e187e4889b49cc91882f522ad0fde22691bb0a5246e21f3c529206d08c6005895880c701bc6b6823106562d842fc8063192a19346b784970a422f52118c06307ee01be37d8d6f0462018e1f38bd500de35bc1928321064635b461e806316c101be1f38bd5064a0c8c6b68b610dfa35a430b82ab1ad601bcaa08d6687cf0f9c29984df15c50f9e1f397211add14ce2158a4a87cf0c941f34523ad6e2132290d7211a2e142c6ad44df8a1e356a1fbcc9507ee08c46b743f79ada30f41fb84df17aa20a49b288512a061ac226fc68f1ad61ab4182846d10721b2cb90864e87ef0cdc571800b14950f9e6b68a4b07be3254215851515c50e8e51a86fb146d0c461d183a72539006e090801a83a327440e8851113c50b66160831083a30b640e889c90df6278435e86bb13be27544ed868327a6212c3fc86cd0b0a258216cc9d10df627840e889c90df2189c31789dd08020ae620f83e683a3074419089cd0df6278434786fd13ba277ca8186ad05720c14425877f0ff20b64a0b9665118607ac2be89d91cfa274a0e8c6fb13c2273c37e89dd13be17ac34186e1109621143c3843503a24e5420041d193be1bf44ee86fb13c21c9410581d1065627320e8c11d0d5a0b042f5830503a20fdc17d84c51365129e26a89b6803f007c253449b803e126a20dc01f0835094600f82508053007c0144275803e09d20f9c01f03e50a1600f828489b3007c4d244cf803e1efa1c2c01f0709132600f88ce8983007c449449d803e20c2249c01f111d119600f887a887b007c43a4437803e21ba219c01f2d55109600f886a872f007c43342d7803e2182126c01f10bd079600f8842830f007c41a4183803e20b2077c01f105500c600f80308103007c040406b8a5a493a033c0671c3e0932033c2d72229015629581e480a34a0429691c8809f041c36c86bd071e09dc27e40278df655040058027009e01445e88d5501820c846474051804e013c21585eb00ce2a4c26280510d7a0152033cbcf092e323202ac5eb12121a0c34386e1109a212c40387f9132a11244ab4051978a260c695404f8016352c5e585eb092e3402013c6330016512419097210cde1a9400e804f1a4e35245b884c5023a140c68c8d33270a0cac2178cdf004e2d5c21184c0809f0c840278d551a5a323c5b1811d1a3e1614028881b0b8233949c2869e80a309142f786d5086a588428187f7077a5e8c69c404f8a6e0c8408386330bd6013c6958c8d05821b9c21e884d108a347440684350a0634dc9c2899119c61f4c6a0832b16b609149af889c809f17ac341870915261b8410584c510961c940c18c8316a60b042494021893a46aa00fc01f0df6014200fc04f0042007c02a89770a16250202ac8490042137c4ba80211092137c285893a80a300841cb897b0a16251a00fc01f0e01013e010801f12da142c49b40218042007c0338055009e0144035843709b60034ae688d111150196aa29442804301540288065096a067c02780ef274213240cf802080cb067c033804f00a201ac07793a109b226e40cf84328043148c4a3852112f5007e00f802100ca1094b478186884b133c23280650a22221449d817f0849133e28a8465ad1e1bf42324069835640ba032d553009e0144077806700d2019403586fd2bc6015444685bd10fe1d6c4cb8533267a178c30f88e48993067c26e84c9099d14ce033805500a201ac26d84b48a5f17a43e944f18d4e5e2226fc4df12d200fc49344df898a142c5498930899f143c49344c98a2622244dc850b110d)) (q (ReplayFast.packedGroup 6 0x2ac196800b070e3e9201ec06f04be01641e880ab084600f4377842f1fe2482c05f967d00ee01d474b82e70f9900f60388059084601bc055825f07a20cb437780e52cfa593401e8e9681cb3fc459188b915ae16a4665407183d60164211806f015617ec12f86fb07a20c942b086d701ca01c4301974b06b20f643e288250c6e183c1cf8121065a002a090c15503121bbc7c74071864a1bec037825f065a1bbc005818900e2039c054853c81cb15f42c5931d1b7a3304b7d816480e336846de406f865a016403884230df60f44192856100160cbc54c806f0a122df427a844b0de20ffc2d4977f2aaa2c8c25840718df60cbc5c6406f80162d245b48b3b1532131c09081d302d6065c29887450fd5016637d832500b233a419680590dbe0e8c192800b15a201bc67c86ff07fe343400688ec80df016436f853b0745016609280710ac2016403784f9065e1bfc19684a314ea27dc541935b25860efc11e81eb2ab6252c1dc83e10bae0a84200406f824a039402cc059065e0cb4042800b270a0d7202cc3250e9e01bc19280591ac501be037832d09ee002c5749689107904961928c7f1456049465b938500b23282092c32502bd01c619280710df631fc1928125065a32dc515800b0a122b1a092c32509ee1bfc66781252d1232b2092c5610d560c941968c23098a33740f6832f169101c637d86ff0ac21b7c03883a31a1a0cb4614800b15a205ac2bd832f16a101c6038832d024a37245418325270a01646c34071864a15842c580710d3213e4197832d02ea08c4224800d09ae1224160811b06b252f43fa87fd086a1d1c130844f0bea27da130c2c109ba05cc0058313062e06248ba819b04c2204a0bad38502ea2df2118c4dd046101c6038858101cb0c94282854680e31514072832f065a0c944fb805900e103961e484f7065a1b542b086850a8a14d4192825f00e2016422782bb0b6a15ec3fa816909de039421d83f50e350166196800b00b20f2427b8561098e33ecb4484e909aa046444f84688b03358c031417594da002c62d81750af70aec2da82452f35158637d857b0ac115fe2f78aa50ede2b722bdc57b065a11822bdc2d100161bec2bd8dc1163115ee28a8a22830f061c25945798af24eb465b45798a0e057a2b5c0290c3e0f3c018412f825e4b7a2b2c52d0a52428a2aac63d0c86089228bd3bd01ea0d3406c44fb8f6a331c7a542378a5648d20a2c031028a09ec11b408f868a023a233c44906e11196005844e88af18cc4af44559efa14a47bd44539612119c979436786ce119c4d944038b7e339a1a3c52b22590abe2ff840283df11ec15797bb03dd017e1a388db00bd101e37e835c80ab105c02a84fa87af01542cc91c68493092469a85031a510926285824887734d6c1b9860526860ee42034085a70a0214133c98d14d5021667e8a6d0db229a42298a6713d61a0c1338a5508921af49e9884d108a4e1c21a83d7089e16d40428a6287af11241618277143e0adc2a4951684cf114c5338a690d0627ac2f78a3b07ae548413344538dfa341a102c4f308a6081453686fd09e608144f584f914d629a434193d3109a20342fc8a6714760f5eb7683d70f39099e366826707af15f49ad8a62840b115c190845307ae113c4fb84f9040a2a1c42587f90efe11540368a7488ab4d6c2be941687af11942278455258221349c383d70a0a290c2da8503147228f422480858d3a0dcc961808506e10f5e1eb92c110961dfc036839903d64b0c381446589f21414522445789f2115c23285430a2e2912232c4f908ae2a1427c845708a62a2451484652e421bf4aa084011502030453d44658a12074222bc4f31a0e266c22b85030a85115e4be97211c2a100222ac50513d1114e279963e889f282c22785111429113e37d86fd142611845078a0b007e5504506435788ae0d5a1cdc39b113504de09b845286ab2a2c1aa43b58f8e0ed2145c66705150e663448d4e870b1a144204101833e0402188c39906210dde36e844e8453071463840e381c608a21aad58b06a90bd60778384846f061c1ab41ad8a2208da058c341066e1482007c00f0161068e86a82f120f905b60d6816d217a0bd483d416d85e20bbc83b40b9817215aa0a3c1a302da05ac65941138282051c22a811306e1039e07394b101ce56b4147c32b001509ae65c8700840309acac541f58e4a562a0afc505192104e603f84d108c9039e073808d02be45ac740852b0396460c08495cf0271057e073808d287e44248bb82f122f1039e04685552abe0b8c173810705a256d422d883b040215e42b296b5007215fc1bb857b02be557424a827b27f247641ac804d073237f40738cc30e2a1f5c00292af0eb214a414788c703e915feaaf95b50a0255722bdc19115ad15e62bc96b48aab1554b5a82f1040115e61198dfc8ad7489c05c914505ea497a2b2d19503223ed22aacf7f0322447a145c66f08920a2a2a9caad02422b4a1bac3b12b0e58dc1ba45518a563aaa2a5c6d9168508161028a888a0312b413b44bd8c66535225bc6331171122e24581ab035e3de4a589012891744547cd81bf296240ba235c449096e12f4268838a87c301cc41387fa877f15f42c58550825304a4204957e86fb388c2454129aa8214042a581b507aa0df435e84090aaa154c1e88633085e04a4a24840114f214dc54286cf077e) (q (ReplayFast.packedGroup 6 0x4a92001c14300e6006435d86bd0cde198400186fd00fe4d0406d84e90642173c59189b7061a5554a7088b10fde271405c40db8a1e140c0bd407f8dfa000c0a1867100321aec35e947b04b20884090843b01720b3ca1f9427031e478a001c143064601cc33786fd0642000c26082590bd20f743f084910dce212c3fc884d100e1304338933d28f6006435d86bd01b602a416781dd1b9608c2001c3210dfa050c03980190d761af418e80030c5e0a946c0807f054e4f2a03fc50f07ee089c0a38e0f060a2aca001c1430d7a4d0419086fd0646006435d86f700fe019c287852d1c4e5a64001876b11720e34972816c871b07441678137832a2c1203fd341043e0884bd6807f156200bc1c6813729aa0f5c287802105e20b3c11391570c6a4542167c4c5028e0b3a0a1c01907f610ac4ad40738dfa01ca090c50f03a101ce00c807307f61822039c32300321aec039862f04aa0c84150820b0a1e15842d981d90af6128cb8d93eb282d01ce35d850f0ac216cc2bd84091b1a170202cc0db27be4cf200cc0190d761af419186fd00b22dbc5b58b6d0d0617ac2c28321166215dc370405980321bf435d86bd0cc21264a49884d0ec220342a280591b4a04845f198030ebe01cc3fd840b1812366a090c6bb0d7a01642a280190932524c425877f0ce20c8ca3d83211896002c182839915da4d0409081eb03a6158a02cc5450032524c426880d0d7a050c02c8585007e1fec5e24059828600642a284990dfa524c427874710961dfc42688070bf21b3c35e86710cc22f941219669273636742be805903d60e641908c4c80b3155c2ad85d10c0a0d6499e8321081601640b4800b25562b520a1c5450032126437e867106461af4317825528f60c840059341054a0a840a195ad04161c245778c4d03a60c142b1c7af0e61151600c84990dfa524c4278747109a201c3b093870d761af433886611b4e0bfc2a28be70c5e0954a3d832102d21184005856315e2367c95582a10286102c30296808a8b600c9cd80732cb2102c2be81eb2c1e367a24cc6bd14ba1aec35e8a5900321bf434186bd06424f4c2278a5b10960c14bba40198d7a16d419084990d1217ec00c86fd0a75006635d86bd0a8a16d4b6096870032172a22fc45f18fe144463943258d3a0c9222fc56d2e42148422f86fd18f223fc2f58c7b2a8211145b8456d8816142c639443b8152014ca589679011900f6a5d803c837f10ec28384f480d306fc03440db84aa036a201c5130a2a100a1d7c3af0ad914ce2998c7883df44540ca8f78807b00f40f7426b807a09aa1bec03d06f9013e01e804e8c1b00f4516460b807a1ee2104c03d0411171e01e85c6855b00f41564473807a11ca304c03d0d3d180e01e8ca283f700f40fd4011807a004214ac03d052917ee01e8df68beb00f460c439b807a0e6a2f6c03d14e50ece01e83b283b300f40ec45e9807a1f622f2c03d2f75177601e96528bb700f49d845d5807a4eaa2e9c03d127d173601e8af28b9700f45f445c5807a2b7a2e0c03d154d16fe01e8a848b7700f45c745b7807a35522dac03d1b6116ce01e8b168b5300f466845a5807a27d22d1c03d14bd167601e8a288b3700f453d4599807a29122cac03d150113f601e84fc8b1b00f457e458b807a2b9a2c3c03d1635160601e8a888aff00f4562457b807a2c322b9c03d181915be01e8df48ac300f4589455d807a2f422a3c03d1821151601e8da88a7b00f46da453b807a36ba29ac03d1aa113fe01e8c0a89f300f46ac44f7807a37ca27ac03d172513be01e8dce89c700f46e344d7807a3792199c03d0665128e01e8ab8893300f46284489807a3392241c03d159d117e01e8c7c887700f45bd4409807a2a5a1ffc03d168d0fd601e860c87c300f46bf43a78a5648a2045c3a5074e022a1eec03d09fd0f6640b83bfa7be014a1dcc03d2afd068607381a0874700f42b98de880d70e8c69b85031a55016629b805880430084295806a821f043caee820c8747142c1ee439f8aae15742d196a6871f5324817438789c61322186d797094d0a26144830c866301ec666432f9a56345408e8c82865b04a45194217b016547c10b8864864b1fe43bf94172d420e6218bcac1023a2b92189ccb1060f047403142618dbe55fa118c50315f5051e1188b19060e2b0c19182311632051c2b08b1708c2540c426880d152a098435e94490afd0c1e2b08b170bd60c1a0a3c2311632158458b81d1020e5444422843506560c8454a8ac3048a1fdc0b4814705ae0e3c1304307892e2a94a2486bd04c32bc42858adc846315842414205823a322a0d2c1ab0c9505d689a81ab236505ae0e087ec80e314b4038416582fa126a032c5eb00c9057e08582e8829b0bfc0138a42826f04dc93484992271052e2b78125838606c48154121a962586c80880752615039601b814d2aed02fe01e8700817b042422f955c810b024405e95ad060d01c6295906c80df00f427f820509f900f6196803d001601ba01ec03d064a1bcc0388511066101c628a803c80df01bc01e8071064a0692038c325007a0cbc038814b0a0e0212038c03d0ac2141c64c84f70a1a5a242a1406f8dfe00f42048b7480b3106430d8814807b00f437d86ff150600f42048058807b1bfc377806f007a097c02c83d100e257a4b3e86fb065a002c0548b1480e301bc37d803d00b2) (ReplayFast.packedGroup 6 0x2de107815d016e142c24b8c8a83b722ec087415d82ba083c2fb81db159a50f40f1c06303c5076e10785f702ba018c287840a82bb020c9c2810f80c6364c2858d34810702840318d5f0a16346a031c0830b06018c041810e80c7020c0318845086a020c0ae97210abd05760ae8083817e22ec0ed80830d7a512415a8204844f11e42214205a70a1af43959541085e008c235811126ea0f5a041c2fd041e0bfc341872b02d21af4a2482c10bbe020c200828f1649020e041820e83b7076c0b485e483b7083ca1788bb0142326c35e944917b6020e19a82472629018e0508063041e4c34a3b8db9010633d20ecc20f0dc235140c1c083287904e60ec8aee816f142c5e640a1816e028417f845b023a0bf4189810f8642146205bc0bf2a820bfc263820f0d9e10fc2828d470a6e1aa405b8c3314ee20e46e540b78a0a0bfc190820481430bfc05b80a10a12047429c40b7861e0d0a050c2ff08b6131c18b8321156a089c6e581d110721df423f408381064e141244083a5864d6c11e83730d3a043c041830b0b5e0b9c4a64083821e1124961935b047a0dcc34e80a1091e020c35f85af00fa0c8c3e6408386e6112434e80a1091e557c36e935b27b60ddc106808300fa0b2c246856905e902869c286dd08924b0c9ad823d0d3a13442698e4301021afc1bb820d0596060ca01843d05ea02dc1d981db06360282087c0bf26b64b0c34e83730272043caa08e42821f112424780bf0db21af4087413985321124961935b047a0dcc34e85af05ba253409c82e5009e02fa14cc54b2586112435f8394841f083c27185050a69083e10785610a2614d2107c59505fa0e341d1972109fe091c29a86230d7a0c3c005841b02d2177440087990eda201caa084d7041e12bc2098298874713dc2888534871b14d4285853a86870bf42c143258aca43dc29590a0862b0ff4033431187460f82186c5e9033e13f422c80110292014a181cfa10a523e8a161c4e706b9061604b810b030a050c9ef427d868a0d045954187a5a6077c35f8865030d085698282150751098e13e95ac840f22d41a183351221078e191828f05b103ee22886db29a623440b184db274a0592045c5870116201c37e856101721704aa0857b2f5616ca045c799011603ec2bf41d98a16006a07dc0b9272a1702045c08b0b1a141400d408b907e1bf42b0808b0b1655042d98de10af5022e001844b0586128c9c284830dfa158405c85c10c2e55042d9808b03b2006c2bd868904c65a5c214401b80360c5431985c501f6078c56e9385159210444d4954115b1078e2e28261062903ee1ae8315064a1714989884d100e02e41868a9f15b25eac56e401b8b8a2b4c18a838d15c2143456a86131e76213c3a38845255a212c3bf87d1109a20342f5888311020c4499b8aad03c60d742f281d102d2154c23f87ab032e066c98783030a5a14ac103863b00360e8413280fa871b0c5456980b9061a2a7c56c982115b90c5618a840715b50c561c68ad315ba2b6c19283150b8a102455686fd15c250cc9c2884b15921dfc3fc85f703c60c1420783991b96272c54f81eb0a5614a455f84c11b023932204c315061e11021c6c315061e110456e84c7071a372c556438d8b8a363c41c4325864a171218acabd0b8a0c541ef8ae0862b02e454f85c5062a0c963418adc862b2af4a9385c4817318bc05c43118b8a0f7c220430d8c5602e216cc2970a8506e63a6916b037240e2167c3250e9d08c611885be852f0b3c14b850d150d0b3e14b82590b7a541a14bc6fd052e142c52085eb14861a0c35584c50dc2212c3fc86c705731614aa08a3e852f142c2cc4295a61a4fa41c24259944e286443c8a2b0dfa21e4515859d144a550401f8b70846308c40e885250b3108c62de859d0462168c1cb82670a361662118c51f0b3107fe30684ec83bb25f403fc07f03670c8c0d9407f83ba07fc12c82950c6608c403f42958bd618cc18a807e84b318cc0ee807f0a2616da118c513191907fe0ee81b3064618cc03f85730a42246c77c41dd851e06ce0a68633036601fc2898b5a836705342dd85eb13e62c9c0058321092e2d120c9cdd7150d05360a683b8831f37349c28d1082f712848d8414d829a0c3c0bd85ef04be18cc0c786bb092e0a520c7c14d02f617bc24b814d061e05ec12182ab0bde097c3198295066a1ef416c414d82f60534035850b0c66290c6468321031e002c03f414d829a16a415c8c8c829b090c15585ef0c660c840c7807f072e002caa0814d14d2121c53c418f832655040c7419384860aac2f784b90186206c3b38341052d063e2f785b71a921b9c99c81b282f705ec29084010c660c845e7800b0a2601fa0bdc5730bde09145e784010dce213442287c3086a4d6428287f7177e2fc40b495330243142c03540db820e110a035ca5d02f60484035817b07f6064a035c17b001632a40358be7289a036a035c17b195216d4005818f28925504695806b0cde369c06d884d108a203421a86fd05fe17ac20f8b1d0a5e15f46cf81ff16de0914be984e0831f16d41ef8db282f72bc42898d2a8287000ca2441218b6a36cc21583df1951036e2da946529264c34a3b8d6116de367c962840a81731bf4039d541283601fc039808b8b9a142c2e2407f828e0bfa039c07315da2bbc01f8ad480e71314285875115b500660e3808b0622)))) (q (q (ReplayFast.packedGroup 6 0xaec00d808f08da05c435683050f0a20e44fb82f90d920ce4105857d079e0a8cb0383fc83a30a2c3054193867e13c20aec01b0a2616620a3c2d9028e11442278259022e006c0ae81930b021af4a2485bf08021a2419d86172f4a1e643cb88070ff2255c127859a8327045c0c5c5150035057622781170036096428a814702ba17ac34782d90576062c0b4808f27f9062e97f85e5025213cc51b415d889e096408b801b0d2e10040aad72105b1051e227825905b2045c00d81470a2a1a5c20085092e4229b20a3c11700361424133411780160b64232833304b2045c1dc81470802096414b83670c16082c0aa884b0efe1e1c34782bb17ae2a1c08e86ad060a0bec08782da82ab50cc305414784b20a040c5882926ca214442e81470572182c12c8281031620a49b2885d10a21e5c0c9930d2f420b3c53a4147aa06550c2c0411785160574aa080b90bd6164a05cc5bf0182166a045d10d0a564492039c419083a24949ea403f8b7a0ffa00dc03f0836006c55d808b00e62a64960884b0efe02e400d807303a2045c045841b15762a64960884b0efe051c583806d1631051e20d92c315d25f6458c411783a2022c00d841b157601cc54c92c1109a1f0c42940738036106c55d808b2866212c3bf8073017307ac1cc8b1880e7022c00d841b15760c8c563868f2a4e2aa40398261059901ce20d808b06462b1c00d8abb0d1e549c554824b054a106c0458323158e006c55d868f2a4e2aa4a5883b9081d006e20d803f00360c84563401b8116106c01f801b16321a0c18788e304de0b04a938aa900e602e40aa85df06562a6205cc08b03a2106c58c9481109a1f0c341830f0db6045c135814702d202e20a3c08b0bbe0fa454c41178db60b3404581d108362c64a40884b0ff221343e186830afa34f436684bf15ea02e41da8117025652a4a3788be8173106c9a98ad1065623a2039c08b16321a0c18788e30582173c15c8a990bbe05a430f8154807f0a2c00dc429003618ac039401b8296051c045801b017200fc04585eb1542125c5b8442984c2022e045841b8a22006a05fc633017d000e3198002836718cc0d940738c6601ca031caab00c504e609c80628827155403142af855e018a208c51700c50dd61ba8062881f14fc031440ba696018a1f4c3e900c50aa631982a8836f06dc03140b38c6602ca1e9c3d300c5037606e806283e707cc03141998332018a204c65d00c5079e31981e6880f32e403143fd9786018a1fdcb9b00c50fd655f806287970f2c03143c7878e018a1f8d5c500c50f9e9b4806287830f0403143e19c2e018a1dfc4d900c50ece2dc8062875318c403143a38a3a018a1cfc63312e10e36459806286f70dec031438bac2a018a1bbd79100c50dce3ee806286cf2ce4031434d869a018a1abc63326210cf619e806286730ce403143438ea6018a19ad38900c50c5e31985ae8627168403142ff8b3e018a17ec64700c50bd6322806285cb190403142dd8c7a018a166c62900c50b2e31280628573180403142b58bfe018a14cc5fd00c50a563198438851f10b4031428b8dfa018a136c6330b4d092631983f483c7192403141db8d061a3c230414b8dfa000a05fc003017d050e0a68b268007000c0ed814302961be4aa0832100c6078c5528513179d078e37981e30116144c2ae41e38d064c4c42587f903c62e5c6c5962283c700fc2898aa083b7050c0a5832108dd06ce2eb85c925d64c1438e94db2d5d060e27e89b68297018c0a582810006060c37c95410bb20c840d9832303b64cf402c81b52abe078a107c3d7051a01c4102c3e72069078e08895410502050403d807512be087cb0d83d7068205dc0e841dbaa821b7433482cd2fe2159c2218113287e03f403e895f071626dc18d802909f9060e0c1806302960aac14081db2a8206cc00d93df09820c8c2828a8c83670a04031814b03660c84155800b064616944f4803f13dd076e14080630366060c031814b05561bcc0e7801b011600fcaa0832315210766aa0822083070a04031814b0366060c15583210646404418285131659060e140819f077d052e0a58183033e0a0445593df0d21052e0c18281033e052c02c80d90cd201d408941838306076403185eb028e1a0c37085230035076619080630bd6185c00584650d1e540c991884d101a12e415c8a4283071bcc045832107f6002c2cc850504cd04e62fe839e80d30704034410f833e0d9a05bc675051502861e68356802b00dc00a4083833e0fc2031c0630106043c05f813901420c8400585051481028610782ff0d06028405b97210306322c4798bcc8307141403141398106043c05f813902bb5c84195846e8273043c107832306560bfc00586832a4e0962050c0a100c6141468d410f80c613742c140b7841e060c248408380c613741244063821e020c9c280b703b6018c16c820f02ba0bfc34186e1108a10d40878ef905f902de05b8063027102de0f180bf041e076c04182ff0d06018caa082d900160764083884d10961f0c40387f9016e0a04299820504da34a49ac8b6c84db083c136808305fe1a0c0ec8845086a212c3fc884d0ec2043c26286cd1c22142c184893516b2351c12296cd052a4d7c453889d1a7d0816160820f021e0bfc34180630142102c6708b4d12a2384463582ef0ca102de05b820f02ba018c653849717c9) (ReplayFast.packedGroup 6 0x21143bf87f9255a01b41cc9417266e298c0f5857d08020a645a08559069a00ec20340c3802a1bcc0d640a583160056059828b10b254640618a870d061b6c00a808904b20b0407282ed0bbe31ac05281690a92140402940a5802a096404482c1150e04a406184f3146e4ac442285f70d0605c42ef801b02d210dc9598a7d077a13845234015950e04a406184f3146e4ac442587f9002a505c0aa401582522a1c0ab84cd01ca27dc06184f3146e4ac4425877f109a1f0c2fb845b0d0621dc2be86c502ba29d46a6830b148e113c9658bf308c607b416f80a506b60afc15e801482bb02cc14c89652799055e5438129018613cc51b92b110961fe46e581558642113a061ca472a3204a41bf83c9150e294c263868301661d3c072837b0ed227dc200801b27a6090c31180c3109a212c3b687f902aa372c22741558802041c16287cf0ef24d5453e4129816604a4523815514a6055c51b84bb0a260d8400d8a752efa4bfc0be81792cde0a64219808882af5a2409441558252291c22886db01662a1c341968925fe4aa451b85e30bae17dc9bd8419109a212c3e187f92c560d640aa84bf0a26006c0bf849d01120b1c0db946f14ea0e1453e4155936e0354a5a412985b2298418f81218a1e006a05cd383094d02ce1dc800305b21af412c80b90bd6055c0839449080202cc09080c10d06119c15b85492ff902ce1dc800304b20b6435e94490802091c09480b90bd6055c083953306d24e140b482b70a920c649b080b282530ee400182d9017217acaa09721080204a4482832d088a28c205cc1a90b020554200819304b20574aa080b882ab064c0aa41a98de60ee20c9c003030308c42c04157817e02220a6c375280d052611e892c828f450c0d591c48183048418381210182141408e85031a2903060608509028d03060a3812100365504b9080c10a0a34c44268807023a2652060d7212a82000c18880c108e5051e1838121828e34dc09081472e4205340728b78828f051cb9081dc828f140c03541418312009209dd113236e127c047411586260bfc040410f847e020206ec4730ae5035619e899c81534ae47db408fa132043c889408384660a22037c68304b500ae06e84088053067c012c029004a00ac27e806f0276020c044810700a650fca24819301aa205a015c02b00a650fc00d808d296206e2015c0830112041c015805300de045409d943f004a006c04789b7037202a423e828b096e0502054d3bd29620de438e83f10df20ee2047c2d90112041c1ee84fd0892123c13b83ed0a920f5a037c66f0ce204ec0418089020e009400d80a905b20dc404780e500de23ba054c01b015252c409d8053287e00940ed808d03520f741f681048277020c044810700a600ac221412385ea1042041c14b005100ae36c802986ba0096012861f00360c34276402580a600a400d8025015100a601483cf0982022412681070292051c2eb85e30db6006c2f2889928de0da41dc83fd075e12d4a1f8123116e00ac09d821d0542020a0a4c0530db6130406d8088828f4ef40c9412380520f3c018943f0bc605240a093750bca01f4091808903ca0394301412387920f3c083824d05d222841be4069837601a480981af2229045e0ba81b10301026e04d963a81ef067c47c8341174903961958323011103662f985110505014e02981cb0035028e22b930a8113048c0de80a30666045c06c81890f8e051c00d81a709ce022401981570452122c07481a5222a012484d805d0066097c8d9823301ca0a0457f81c901ed055e0518147024602240198117003603640de833304be120406f81c304d240bc02e909b008e46cc0ab823308ba55dc8ce828103b20ee20e1c1af200206547a74089822e006c0e880a301b206240a38123034e139c27281bd06665b5c24087c70112006c0dd811104a206c40e183b909d655040da854d06ca01fc362903b04da181c4a9827f0dee18fc10641d1822e006c0d880d90452045c00d87310246028c0c48147034e139c0de83330f8e07040e491210c6a360488d41c9877255049ef826d0c5e25520d3d3a709be070411487ec8247036408b810b2b26317c972807500fa5554aaf81bd0312006c9c28295034e14a409141bd822e03640de93df022e036419982b9014612043e3938f059a0d9c1f4834309864c0c1b99634837b07240a381170036074c0de41c985160ccc15c811701b25b5c00d811104520ed412883e705ca534c08083d6837b06ec1c740a3822e0364a5883890146006c24581bb80d206c40e1900c81b3045c00d81d101b2045c0c9c0a9003503660a3820b0666023408b801b03920c341ee857108b6261c0de88f7046606ec0d88f832106064c07481570bb60364113828b036a0412113c50909dd03661e880f507da458c2a7916503ce0fa406c420b822e557c029801a83b7006ca58830d011907260a381170036074c0e4955f18ed072600d81d318ee006c0e481d1a96202a20e4c01b0152023400d86db061a187c9de82270209064e08b81c9022e051c0c981d10036237ca0e936510a2076c37241d1822e0cdc00d4193822e142400d4147822e006c12c844f057607440a3820b0d1e1424534819314d9082e3058147828e0a2a0e8c147051609642278117028e074400d820b0b1e1002105c147089e045c00d81d10a2a2a1c34786db04b2)) (q (ReplayFast.packedGroup 6 0x1c54abb8791015a0a4c06140cda5a64afc10e8031069e13cc06640b784522ec41508253016e030671283d6816f025c04481e72c1224f425e83ed099e59140af406d8772512435d86710452022400d818503a60ba4969806680831b64ad695e903ea0fac100403b81ca56b2001c0950006036c4db80e52d31000e04a803b0006036c4db83b900da55040e788ef166a582422b84bd2bd6376c35e941b2f2e087c0d984b307aa02dc06081770a4100ee01d9609136d00ee06d8003038a002c4db88ef077212f401d954100820434063400381ce006c06d83b90006069c085943f18be01a2073c0db2962006c1dc800307120eb206dc02501a7039c0e640cd86fe25ac12440c780ce05b429581368083042c02094b308ae26da061cfef04ca4822054c2c701dd029e1f99608814b11d427284fc812b06d41dc407d819a051a011c13d05ca0bf40058107092a014c0e78447300a0394b4c8023021a0a6c10b86bf067a0a7427e816680470a04029819f07a2267c1508253012a008c6fc84fd07da1094603834b00f90256019808f012a0bbc85c409585de02a2047ccc5234901f601189bf05661dd43a087a900e6208c0b64073a28244dc40591228047019c0b681d7032a0acc3ba8741127207bc1778f74801b0054011800d0086011400581ff070e173c2eb83b90752014c25689b080470034021804506fe52ec22d847700460a9c04a83b91cbe0a9cbb58863008a165c039852d00fa469c5bf911080fb08cc09d8e0725ba4bea039cd230a5a01f42968281082e0384039802880fb01741ce911705e246d2014c02927aa4692011c00d10c60224021837f08ee116c0bc817d2976139427380450db6105c24a84d109a60a141dc80e52cfa348c070801f0b2e008c14097070102088c0fb84cf09520e54296807300fa00a4047407d883a0e7421091a90eba2d2a039c52d00920294888851100e500a69ea91a705e24442011c0230f2a09e2011c52d00cd007e25684ab0142015a006c04306fe11e423b847b004a01f4006801b29a6039400a81d3005201a40448023012e007c174838d00cd01f6012801b054e51d49e5806880af1b6c2728164808701140218057082e0f2400d80290046022401284f307720ad41e3826b05aa095c9df801f00d252c415794c705d1015e02b8043004a006c9a083d900d10166014801a80af010c00d84f300ae00a4022802500361b6c20b80890202006c1eb8d0301b6034c03440578086011400d80290046009427284f300b24f2c11480791a06015a02cc02500360ee41fa83c704ae4efc0344043802a13cc1e480450db6105c0058863008617940be81790772016420982dd00fa0f2c24980a72f72073c07d8436814f0ce40e28099047621c4157930506d6150425a407d8db613cc02185e5008a0ee41e4841700b2104c0be80150016218c06185e5002a002c053807c818700f407282b080fb218c03e8020814f05f41e481c501ae562c68182af086e0e0a02cc04507720ad427980430bca105c0f184070596016405381c506aa12d2053c41700420ee415a840710c613cc03ec20f01e614441f24059808a0ee420b82b5080e13cc02185e502fa005400583c91a06035c07d976a808701f4431801500160b442798045082e00841eb83f701e2016415a8043014e0a0413580830afa0bcc06185f30bea0f7c1b640c39a7a02ce2ea85ec814f13cc03e841707ee010c02c83d701ca218c00a800b07920f4402286db040e029caae80b305ae04140e6830105d102ce20b955d064a00dc27983f70086008411980f1002a002c1e486db02fa08a4af582b1041e01d420993d52c3600ac0e340a7882e0f5c3c4839b2902213c3a3820707ee008411980f10016072c2238169014e0c94158803705e214b402f841328724482053c11b0a5a065a021c1512b6a010a052c8fb0ba60f7c4a2407d89e6135202fc50b0a222c0a02cc3b9008b0a2c022841f051606d435e828b00060224083801529565c5c013811300fa031a022c28b00b2000c9c2841f065e011409040598516108c20f8489131e34c44228435000623f400a8ef9004e006a022c027002900a6190819f0052029436e94b100b20c7405f80e50076052c053848b00be048c022405f8586104a022c175008a017c0708035002a0f5cab4859708e206941d291150092019caad8527255e00ca053c19f018600a2052c0bf01ca00a40cf803b02961b7418e801500d24c2ca1f94d300ea586c26f82c307820f5a02cc32100b1017e71491ca80b300ec05293a7002900ee0a583b9029604a4036801b0076039413e85f9064203dc00a9441109e1d1c0e986dd02ba05a418d89ad032e4aac01a80a7023e055415a805902d601a409280b32616534c02f807b05ba0b94165821f25f2383410789a327a905ae00d811100d10576036802482af01a400d4155868a2f02094c0e500da006c09480692b5a0c840598025002a052c1dc81b103820b0c7b8837b080504a60a5812907720fd2094c06d004a030e98580752c9102ce012801501ca006c059943f261601d4b0d964909bd02ce00a801b00d256b40b580a5a5ca01d49e5406d8642002c00a403b868a0d042a34015802a0604059828a802b00ec0368a8f002901b62868014807700ec28380148077029406183970642113c00a80b301ca29a44f592c11096) (q (ReplayFast.packedGroup 6 0x2ac014401b81ca00cc002822907c6004e001840b0026006a019c089001e0a7c01d82c70072073c013800301ca0014b4c84fb01120bf4007829f02fa1b6c08381690206139c1e082b1081a046cada955d010e13cc13d88f100622d3c422884f086a1d1c01481970156075429588dd250e4164912923d07021172013c0e5000a05a429081fb006652044228435004d00ee001800f093a001401c84e702fa1b6c072825d078100e6072800502d200841eb820f053e00d61cd87890a42237434182c10bbd00c6104803f015616ea014c45f000a05a4013c0270cae2372013c00502d250a2012c3e30009002e00580890296003a00dd5ad018d004e002825505aa025c085818d04a6127401880cf0132178c140808905a256b4173801300360094295923d05de4852012d1a705de466200dc2372349004e1a58005014a054c0018013003626fc1fb82b305fa0ab453f84310eea23c41e887a900e601249ea82eb24ba0bdc90e401b804a006c033804b00920d1a012c0ed01d23dc41788f9a8037000c0a9801b00260acc04193d50eea1dcc265806707261d5c3908b050a5a389c17e82ad086211341e88591074207c4902401b807200d41948fac801f0164002800f0216317ca1f8156801f001402c81890036003c03480892dae025c12681070b2e045c17481d30e6208cc0128281004e0cdc1a280670a1e32b43e792d2804f000c00d873100d252c4134848b00ba44540748049005100960078005003601a402c8089012e5b5c12682e903a60fbc033400f800a0164a698229277e027c04e8059000a1f1c00183e70782003c1eb4011800a08acb3e400581ca0014ad681cd00490016002808d004a002c0838027039a03d400883dd06fe112c21885b10762123a008c005000602340128027130e23dc17e800b020e00441e983ed0cee0ddc17782e925ea1012013c003000a0234012800b0516261408280ff001a23ac27e83dd00a611dc280813f01520aba008c02500160c8407280050022261c0e688f7013202d2008c0250bc617642f082630399001601281cd00760044020811b008a52044278747033a01040088027007a0114a40884f0e1a0134072800b05ce000c145832105a2009c8d691bb0a62464c074805504ca072c46e808706120a0431c8004809b009c01e80410016011407282e7020e016c02681cb0afa1b14043855b0f5e462c48091b4809b14a426684cb0006002c173822f01ca0b8c1458321020e0b4402d81cb01d2557402682fd07ae02bc8c883db11b9013607480351d5e465c13d82652b66476a022c00b004e00f402281910006041c01382e701ca14b4295917322fa45bc15682fd04ca0f848bd890123090116072800b06420104013803d00220734001828b020e046c17382e32902072c42795b52aba058408480870e8e116c1f0819b092201141ee83d103aa075c4d585790a5605cc35683531f663f844c58060808b23c400581cb0006041c36d92b30ad6013c13d85e303d20a04067821301020e4c026805a8023002c1908041039a000c1458027007a041c0088281019e072cada955d02c2042417382e301ca021cad688f1008a1b6c9c292b30ad609ec2f181e9042602041c9805b007e01ac026c52b00ca01347f4403f841202ac01f84f480d73e641818fa305fa1b147d34065800603b429581d527aa2f1c11681911f65016e00180211a120bf42e1852b00b50116005800306420a2c00cc5c713560062008c1cd004e002c19080030516004401e804502561214027958b073603940df82e7017614ac293404fa56615ac10d8437013606dc03c80770b5a0ff2022c0030516175429e850b09f1004600880b280830104ada805280830734001828b00160c840138107025a04ac2428041008a00cc06780d10396557417380e507c21244373884d00ca013c08a821680cb334c2888c8c809f1b3c1ef8d571baa37ac5c885050c360914b63818e806700cc290404580060a2c2db85110add0106020804519a64cdc42b870729264c340ad4045892e0f7c2fc85f1029d01062b785a90c42091c98b403387be303a013c0d3287e068400d401d80d6143445640198a0a13e2001c0bf0006022400c80250772072c0139541083e0734020801d130a261c47b84bd021a02d200ed55d05c6013a00cc089020e000c1dc8019008a01b400e963d00fa5504b048457097a0fcc666821f009e1af433e803301d602542594033999a03941f983ed2a8224240e7963d0112041c9c2801f2e2e52cc1d5839f06ae0194051803321ba01fc15582d2814705dc2d5828680cb050c06e82a900c901f600d804507720064036801d014601a2036d4490d7a01b400d934100d101b6a2486bb0d7a333403d8dda808b0ee4022841f004e062200ec01907720224001809507ee55041eb801d05de01b43ca821f009e0cc2036c3a7233d0076058801a80330ee4114801907c6007401395412ed6107c2c4827101810076114801b0282011403e4019877201b4013841f0c2a033c0cf94490d7a007435d866f0ce218bc14080e50006010411480970db21bcc0b4808905a202dc04c92d305d2042c19384a5044a179c066802f04260e44053815300420f5c07083f704660d4406180190afa0c5c31b8393103a1c54abb92bd0f4a195c1a440198186006405640c3807200d47d840ad8466) (ReplayFast.packedGroup 6 0x54005832100060a2c04481070006003c000800700120edc002849d058e003417481e103fa0b943f780d509b5003624e82c70db6041c10880bd2d120042002c00100120edc003800f011200140098001000e0024007800d270a00462d881ce801b001400094bb00120edc007942b09aa136c1bf800300450026002800f000e05e400080e5000600241fe8017297600340088e5f09aa021423881a30032065461740199f9a0bc47bd401180060004003800f00120ff400b800d000a52ec1fd817d02f21b6c25f80e500320a041668063042e102c1e3801104524b4c1bf80e108e224ac01b845b05661dd439a801b00622d3c427870d0a6206540d1401b9ed2114c7bd401980060004003800f00120ff400b800d000a05f40bc8019084a006c25586b51c4d006e050980503f100660018001000e003c044800907fa005c0068005297605e401781f700ae0864ae78e26802f4aa405c4009800e000425f8089001e03942be83bb0012127402880170f120e6c3568d3c802f0b1c00182dd0db6041c129840b076653dc1e5841302924b4cad6810d0b5a04e4096816e801300041dd8003000a003c003817d0db6022407284e72976003420982b10012004e0b189b103f2007a004c1cf2b5a0a6c7128470800f0004009800f033e03940018005001213f47438d030e320144b0d84b11bf214b40038fa50fda03240e287e48013005c044801301fe0014538802d0002003c00184d109a6002416494cd05c20934252809f013a025ca62841307ce03e41d18221021d002600b80010112004c07f800f01ca000c08380050a02073c25295ad0012042c23b82e9071a0c5200bc001000a397c044801301fe29c4016800f01ca000c26a8ab1088e129412695d30936042c17486c106e6080a009c8eb000a000400b94bb0112000c1ee828f002613f426983bf03e60ad4072800f02d20b94bb5827305d200642bc812f0472124434182c119aa102a009c003002e0f7427e800109a60a3c0f980e5000a003c08881c5031a02741f38012802f03940029699001e067c0018017022207140c6809f013a0f0477e8e2f1e1a38640648eea802f003c0e78009800a025c0c6810b0125001e17893a6800302240728107000a00040168a71000e025c11495ad031a042c0048017003611a413a891d003a16f42f9401b87ba13f41f694a8802f02240018001000a00b4003822901ca56b404b818d0012042c08c824d14e2041c4db80ff03060f741b182b502661b0417482cb040608f40f14009800a042c08c8097049a000c25a98072c4e26dc0c183dd295200ac45b8414800f00140008a71005a022400780e50006041c00b809d07ce002417a8007101e004e45480190af2124424b40098042083c4544007800a0004538800f005a005c04e8091013e073c00182f505fa0f043358675066a001c2a88f3e800f0224083800507ba13f41f680eb091e12ccaae40018112004c002800f02f21b6c07281070006002400081cf0132001c17382e505fa0f0419e80d5064e0f341ba94070261001e004800f0002073c00980030112039404c8007000a003c0bc86db05d200941e081df167d001e36d86710cfa13241e040018036001c00082e90111001e002800f0006009c0048089002605f40bc80e5020e0e340c383ed133a57aa000c00300120bf400d800f000a071401483b3059a0a0401384e501ca5a6406f80890026067c08382d10ce20b840008033000e57ac03d810d0aea0314247803501b20d9201ac035006f08d46644035801e067c00182b30ee21ca402f80ca800f0224168800301ca00140049699001e071400d82fd033e0b84000803302b2009c27284e700520ecc2128a7f06960f9c12082cd0502037c009877b086e4bdc49497c7042a03f4111843107a20acc003877521ba3f4c3d483a110164f54023903c8067037c047813502f626f40238290800f000c044810705c20e2c15b815901be0b44159877500660d9427580830996131c362800720c900ce00182b30ee21ca4007819f01ca00140b4835f01960f1401985110bd900ce36784910dce01bc42683c32e062dc2014c005004e139c00d80090112003c0be86db01ca000c15883c0804f006c002800f038a0394004969900064e9c3f2849d166a0a341d980268037001400781c50012022400981790db6000c08382e305ce56d4aae9385086e09ec17282fd0036066419383cd0299006e1d98e83090a1272004c00301120014007817d02f21b6c072810705a205a44db802107ae139c00d81c50e22083c00482e3010e05840a283b3006900261fb823300060acc3b8879f0e521dd439a819f064a056401b8083005200cc038835f01960024093811d0a220d22019c3f7046626dc002800300d659f402183f9206a1954071402980060654064820480370fdc1eb800f01ca073cad6801b064a0bc422a8195223614a488e401b80060394ad680e1000a02244db84e70db6004c04c841302a60fdc01082d105ce006c14083c706fe0bc424284550116109c1b7401b800a003c0be80e507361e2446e9481108a213c21a8747005201d406b401381ca00cc0028229001e004c00d83d7073626dc3c49481109e1d1c422843507ee2374ad6976b00ea00a419282f100ce065422a4029800a003c0bc80e502d2046c098819b09e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35237 : (runProg 6 (evenMask 217) (s35237,get4 s35237 0) p35237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h27 h46 h47 h48 h64 h78 h91 h94 h96 h103 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R Z6892 u95 95),(R u1 Z4 1)⟩,⟨Z911,(R Z4779 u78 78),(R (R Z7535 u46 46) u95 95),Z911⟩,⟨Z1972,Z5303,Z1972,Z1972⟩,⟨(R u117 Z2783 117),Z5966,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4077 u103 103),Z7051,(R u68 Z174 68)⟩,⟨Z1129,(R Z4899 u78 78),(R (R Z7783 u46 46) u95 95),Z1129⟩,⟨Z2178,(R Z5532 u103 103),Z2178,Z2178⟩,⟨Z2946,(R Z6280 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z395 1),Z4390,(R Z7173 u80 80),(R u1 Z395 1)⟩,⟨(R u27 Z1396 27),Z5042,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2400 u78 78) u112 112),Z5696,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R Z6570 u95 95),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨Z644,Z4634,Z7386,Z644⟩,⟨Z1787,Z5179,Z1787,Z1787⟩,⟨Z2668,Z5782,Z2668,Z2668⟩,⟨Z3568,Z6762,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,(R Z6923 u95 95),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R Z4820 u78 78),(R Z7586 u92 92),(R Z969 u91 91)⟩,⟨(R u48 Z2041 48),Z5338,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u53 Z2821 53),Z6050,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z225,Z4166,(R Z7076 u80 80),Z225⟩,⟨(R (R Z1177 u88 88) u95 95),Z4932,(R Z7828 u46 46),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u47 Z2208 47),Z5550,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u121 Z2982 121),(R Z6328 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z459,Z4506,(R Z7200 u80 80),Z459⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5062 u103 103),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u47 Z2419 47),(R Z5716 u103 103),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3373,Z6634,Z3373,Z3373⟩⟩,⟨⟨Z706,(R Z4698 u124 124),(R (R Z7419 u46 46) u80 80),Z706⟩,⟨(R u4 Z1834 4),(R Z5205 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,Z5805,Z2699,Z2699⟩,⟨Z3609,(R Z6787 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,Z6953,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R (R Z4855 u78 78) u103 103),(R (R Z7658 u88 88) u95 95),Z1023⟩,⟨(R u57 Z2091 57),Z5378,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 Z2893 128),(R Z6134 u95 95),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z281,Z4233,(R Z7103 u46 46),Z281⟩,⟨(R u57 (R u27 Z1248 27) 57),Z4975,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u48 Z2243 48),Z5576,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6381,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4548 u103 103),(R Z7246 u92 92),(R Z540 u91 91)⟩,⟨(R u27 Z1570 27),Z5110,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5740 u103 103) u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,Z6682,Z3425,Z3425⟩⟩,⟨⟨(R u47 Z724 47),Z4729,(R (R Z7453 u80 80) u95 95),(R u47 Z724 47)⟩,⟨(R u53 Z1879 53),Z5257,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),(R Z5829 u124 124),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3674,(R (R Z6818 u88 88) u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3967,Z7010,(R u4 Z158 4)⟩,⟨Z1079,(R Z4875 u78 78),(R (R Z7703 u92 92) u95 95),Z1079⟩,⟨Z2145,(R Z5405 u124 124),Z2145,Z2145⟩,⟨(R u121 Z2930 121),Z6212,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4278,(R Z7139 u95 95),(R u4 Z339 4)⟩,⟨(R u94 Z1319 94),(R Z5011 u103 103),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2320 u46 46),(R Z5659 u103 103),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6470 u88 88),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4599,(R (R Z7298 u80 80) u95 95),(R u68 Z574 68)⟩,⟨Z1729,Z5149,Z1729,Z1729⟩,⟨Z2623,(R Z5758 u124 124),Z2623,Z2623⟩,⟨Z3531,(R Z6737 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),(R Z4749 u78 78),(R Z7477 u80 80),(R u65 Z843 65)⟩,⟨Z1951,Z5276,Z1951,Z1951⟩,⟨(R u117 Z2750 117),Z5862,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3738,Z6858,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3792,Z6899,(R u1 Z12 1)⟩,⟨Z916,(R Z4783 u78 78),Z7552,Z916⟩,⟨Z1976,(R Z5307 u124 124),Z1976,Z1976⟩,⟨(R u117 Z2787 117),(R Z5982 u88 88),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4092,(R Z7057 u92 92),(R u1 Z181 1)⟩,⟨Z1134,(R Z4903 u78 78),(R (R Z7792 u46 46) u95 95),Z1134⟩,⟨Z2183,(R Z5537 u103 103),Z2183,Z2183⟩,⟨(R u57 Z2950 57),(R (R Z6302 u80 80) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4410 u124 124),(R Z7184 u46 46),(R u65 Z415 65)⟩,⟨(R u27 Z1404 27),Z5047,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z5701,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3333,(R Z6580 u95 95),Z3333,Z3333⟩⟩,⟨⟨(R Z648 u78 78),Z4646,(R (R Z7399 u80 80) u88 88),(R Z648 u78 78)⟩,⟨(R Z1813 u103 103),Z5186,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2673,(R Z5786 u124 124),Z2673,Z2673⟩,⟨Z3577,(R Z6768 u92 92),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R Z6933 u80 80),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z4824 u78 78),Z7618,(R u4 Z978 4)⟩,⟨Z2053,Z5362,Z2053,Z2053⟩,⟨(R u117 Z2836 117),Z6077,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z243,(R Z4178 u124 124),Z7082,Z243⟩,⟨(R Z1181 u95 95),Z4936,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2223,(R Z5556 u124 124),Z2223,Z2223⟩,⟨(R u57 Z3001 57),(R (R Z6334 u46 46) u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z466,(R Z4522 u103 103),Z7220,Z466⟩,⟨(R u94 Z1535 94),Z5071,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u48 (R u47 Z2459 47) 48),(R Z5721 u103 103),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3382,Z6654,Z3382,Z3382⟩⟩,⟨⟨Z711,Z4705,(R (R Z7426 u80 80) u88 88),Z711⟩,⟨(R u68 Z1848 68),(R Z5224 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2714 u124 124),Z5809,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3620,(R Z6794 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R Z6967 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4859 u78 78),(R Z7665 u88 88),(R u53 Z1041 53)⟩,⟨(R u121 Z2112 121),Z5384,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2908 u88 88),(R Z6154 u46 46),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z304,(R Z4241 u124 124),(R Z7112 u88 88),Z304⟩,⟨(R u121 Z1271 121),(R Z4991 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2256,Z5580,Z2256,Z2256⟩,⟨(R Z3074 u64 64),(R Z6406 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4554,Z7265,(R Z545 u91 91)⟩,⟨(R Z1577 u32 32),Z5114,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2581,(R (R Z5744 u103 103) u124 124),Z2581,Z2581⟩,⟨Z3458,Z6718,Z3458,Z3458⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4733 u78 78),(R (R (R Z7457 u46 46) u80 80) u95 95),(R (R Z753 u80 80) u111 111)⟩,⟨(R u117 Z1905 117),(R Z5262 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),Z5834,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,(R Z6824 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3994 u78 78),(R Z7018 u46 46),(R u68 Z162 68)⟩,⟨(R Z1098 u30 30),(R (R Z4880 u78 78) u124 124),(R Z7713 u92 92),(R Z1098 u30 30)⟩,⟨(R Z2159 u46 46),Z5413,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2934 121),Z6226,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4294,Z7145,(R u4 Z346 4)⟩,⟨(R Z1338 u92 92),Z5020,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2342 u111 111),Z5671,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z6478 u46 46) u88 88),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z599,Z4604,(R Z7302 u80 80),Z599⟩,⟨Z1743,Z5156,Z1743,Z1743⟩,⟨Z2645,Z5764,Z2645,Z2645⟩,⟨Z3538,Z6742,Z3538,Z3538⟩⟩,⟨⟨Z859,(R (R Z4757 u78 78) u103 103),(R Z7490 u92 92),Z859⟩,⟨Z1957,Z5283,Z1957,Z1957⟩,⟨(R u53 Z2754 53),(R Z5866 u124 124),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3757,Z6864,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R Z6906 u92 92),(R u1 Z16 1)⟩,⟨Z940,(R (R Z4796 u78 78) u124 124),(R (R Z7567 u88 88) u92 92),Z940⟩,⟨Z1990,Z5312,Z1990,Z1990⟩,⟨(R u53 Z2807 53),Z5998,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4120,Z7066,(R u65 Z206 65)⟩,⟨Z1143,Z4916,Z7803,Z1143⟩,⟨Z2187,(R Z5541 u103 103),Z2187,Z2187⟩,⟨(R u57 Z2954 57),(R (R Z6314 u80 80) u95 95),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4419,(R (R Z7190 u80 80) u88 88),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R Z5051 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z5706 u124 124),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3341,(R Z6594 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z654,(R Z4682 u124 124),(R Z7405 u80 80),Z654⟩,⟨(R Z1817 u103 103),(R Z5191 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2680,Z5791,Z2680,Z2680⟩,⟨Z3586,Z6777,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R Z6938 u80 80),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z4844 u78 78),Z7625,(R u4 Z986 4)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5368 u103 103),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R Z2857 u103 103),Z6102,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z251,Z4190,Z7087,Z251⟩,⟨Z1205,Z4946,Z1205,Z1205⟩,⟨Z2235,Z5562,Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z6350,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4536 u103 103),(R (R Z7227 u88 88) u92 92),(R Z488 u78 78)⟩,⟨(R u94 Z1544 94),Z5079,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z5726 u103 103),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3412,(R Z6659 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u47 Z715 47),(R Z4710 u124 124),(R (R Z7432 u80 80) u88 88),(R u47 Z715 47)⟩,⟨(R u68 Z1857 68),Z5230,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2718 u124 124),(R Z5814 u124 124),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3639,Z6800,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R Z6980 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4866 u78 78),(R (R Z7674 u46 46) u88 88),(R u117 Z1059 117)⟩,⟨(R u121 Z2121 121),Z5388,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),(R Z6176 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z321,Z4249,(R (R Z7119 u92 92) u95 95),Z321⟩,⟨Z1288,Z5001,Z1288,Z1288⟩,⟨Z2270,(R Z5584 u124 124),Z2270,Z2270⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6426,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4574,Z7278,(R u4 Z554 4)⟩,⟨(R u65 Z1689 65),Z5137,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z5748 u103 103),Z2602,Z2602⟩,⟨Z3472,Z6723,Z3472,Z3472⟩⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R (R Z4740 u78 78) u103 103),(R Z7463 u80 80),(R (R Z757 u95 95) u111 111)⟩,⟨Z1924,(R Z5266 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2741 117),(R Z5854 u124 124),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3710,(R (R Z6835 u46 46) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4038 u78 78) u124 124),Z7025,(R u68 Z166 68)⟩,⟨(R u94 Z1107 94),(R Z4890 u78 78),(R (R Z7723 u46 46) u92 92),(R u94 Z1107 94)⟩,⟨Z2164,Z5417,Z2164,Z2164⟩,⟨(R u121 Z2938 121),Z6242,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4310,Z7153,(R u4 Z353 4)⟩,⟨(R u27 Z1347 27),(R Z5026 u124 124),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R Z2347 u111 111),Z5678,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u94 Z3204 94),(R Z6501 u92 92),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z607,(R Z4610 u124 124),(R (R Z7332 u88 88) u92 92),Z607⟩,⟨Z1750,Z5163,Z1750,Z1750⟩,⟨Z2649,Z5774,Z2649,Z2649⟩,⟨Z3545,(R Z6749 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z887,(R Z4764 u78 78),(R (R Z7508 u46 46) u88 88),Z887⟩,⟨Z1963,(R Z5289 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2758 53),(R Z5870 u124 124),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3763,(R Z6870 u46 46),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z6912,(R u65 Z21 65)⟩,⟨(R Z964 u91 91),(R (R Z4815 u78 78) u103 103),(R Z7576 u88 88),(R Z964 u91 91)⟩,⟨(R u48 Z2032 48),Z5334,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2817 53),(R Z6016 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4142,(R (R Z7071 u80 80) u92 92),(R u65 Z213 65)⟩,⟨Z1155,Z4920,Z7818,Z1155⟩,⟨(R u47 Z2194 47),Z5546,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2978 121),(R Z6322 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4490,(R Z7195 u80 80),(R u65 Z431 65)⟩,⟨Z1473,(R Z5055 u124 124),Z1473,Z1473⟩,⟨(R u47 Z2414 47),(R Z5712 u103 103),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3355,Z6610,Z3355,Z3355⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4691,(R (R Z7411 u80 80) u88 88),(R (R Z676 u30 30) u46 46)⟩,⟨(R u4 Z1827 4),Z5200,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,Z5795,Z2689,Z2689⟩,⟨Z3594,(R (R Z6782 u80 80) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R (R Z6942 u46 46) u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4850 u78 78) u103 103),(R (R Z7641 u88 88) u92 92),(R u68 Z999 68)⟩,⟨(R Z2082 u112 112),(R Z5372 u103 103),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R Z2881 u64 64),Z6118,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4210 u103 103),(R Z7095 u88 88),(R Z275 u78 78)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z4950,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2239,Z5572,Z2239,Z2239⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6370,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z515,(R (R Z4542 u103 103) u124 124),(R Z7241 u92 92),Z515⟩,⟨(R u27 Z1566 27),Z5084,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5730 u103 103),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3418,Z6667,Z3418,Z3418⟩⟩,⟨⟨(R u47 Z720 47),Z4720,(R (R Z7438 u80 80) u92 92),(R u47 Z720 47)⟩,⟨(R u68 Z1863 68),Z5234,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),Z5824,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3647,(R Z6809 u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3883,(R Z7004 u95 95),(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),(R Z4871 u78 78),(R (R Z7683 u46 46) u88 88),(R u117 Z1067 117)⟩,⟨(R u121 Z2128 121),(R Z5394 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R Z6190 u92 92),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z332 u103 103),Z4258,(R (R Z7124 u46 46) u92 92),(R Z332 u103 103)⟩,⟨(R Z1310 u30 30),(R Z5007 u103 103),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5654 u103 103),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6450 u88 88) u92 92),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4587,(R Z7288 u46 46),(R u4 Z561 4)⟩,⟨Z1712,(R Z5144 u103 103),Z1712,Z1712⟩,⟨Z2609,(R Z5752 u103 103),Z2609,Z2609⟩,⟨Z3495,(R Z6733 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z779 u32 32),(R Z4745 u78 78),(R (R Z7470 u46 46) u80 80),(R Z779 u32 32)⟩,⟨(R Z1946 u46 46),Z5272,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2745 117),Z5858,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3732,(R (R Z6852 u46 46) u95 95),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4048 u78 78),(R Z7042 u92 92),(R u68 Z170 68)⟩,⟨(R u94 Z1120 94),(R (R Z4895 u78 78) u124 124),(R (R Z7772 u46 46) u95 95),(R u94 Z1120 94)⟩,⟨Z2174,Z5528,Z2174,Z2174⟩,⟨(R u121 Z2942 121),Z6262,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R Z4378 u103 103),(R Z7159 u46 46),(R (R Z384 u80 80) u88 88)⟩,⟨(R u27 Z1363 27),Z5032,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2391,Z5686,Z2391,Z2391⟩,⟨(R (R Z3263 u95 95) u111 111),(R (R Z6517 u46 46) u92 92),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨Z638,Z4618,(R (R Z7366 u46 46) u95 95),Z638⟩,⟨Z1762,(R Z5169 u124 124),Z1762,Z1762⟩,⟨Z2663,Z5778,Z2663,Z2663⟩,⟨Z3550,(R Z6755 u95 95),Z3550,Z3550⟩⟩,⟨⟨Z894,(R Z4770 u78 78),(R (R Z7518 u46 46) u92 92),Z894⟩,⟨Z1968,Z5299,Z1968,Z1968⟩,⟨(R u53 Z2762 53),Z5923,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3778,Z6887,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,Z6895,(R u1 Z9 1)⟩,⟨Z913,(R Z4780 u78 78),(R Z7537 u95 95),Z913⟩,⟨Z1973,(R Z5304 u124 124),Z1973,Z1973⟩,⟨(R u117 Z2784 117),(R Z5970 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z175,(R Z4079 u103 103),(R Z7053 u80 80),Z175⟩,⟨Z1130,(R Z4900 u78 78),(R Z7785 u95 95),Z1130⟩,⟨Z2179,(R Z5533 u103 103),Z2179,Z2179⟩,⟨(R u57 Z2947 57),Z6286,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4398,(R Z7176 u88 88),(R u1 Z396 1)⟩,⟨(R u27 Z1397 27),(R Z5044 u124 124),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u48 (R u47 Z2402 47) 48),Z5697,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3317,(R Z6574 u95 95),Z3317,Z3317⟩⟩,⟨⟨Z645,(R Z4638 u124 124),(R Z7388 u46 46),Z645⟩,⟨Z1788,(R Z5180 u124 124),Z1788,Z1788⟩,⟨Z2669,(R Z5783 u124 124),Z2669,Z2669⟩,⟨Z3570,(R Z6764 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R Z6928 u46 46),(R u65 Z27 65)⟩,⟨Z970,(R Z4821 u78 78),(R Z7599 u95 95),Z970⟩,⟨(R u48 Z2044 48),Z5339,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2822 53),(R Z6054 u88 88),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,Z4169,(R Z7077 u80 80),Z228⟩,⟨(R Z1178 u88 88),Z4933,(R Z7833 u46 46),(R Z1178 u88 88)⟩,⟨Z2213,Z5551,Z2213,Z2213⟩,⟨(R Z2998 u124 124),(R Z6329 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z461,Z4510,(R Z7204 u92 92),Z461⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5068,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u47 Z2420 47),(R Z5717 u103 103),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3375,(R Z6638 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z707,Z4701,(R Z7421 u80 80),Z707⟩,⟨(R u4 Z1836 4),Z5206,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2704,Z5806,Z2704,Z2704⟩,⟨Z3610,(R Z6788 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,Z6964,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4856 u78 78) u103 103) u124 124),(R Z7661 u88 88),(R u53 Z1027 53)⟩,⟨(R u57 Z2093 57),(R Z5379 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z2896 128),Z6138,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z301,Z4234,Z7105,Z301⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4976 u124 124),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2245,Z5577,Z2245,Z2245⟩,⟨Z3060,(R Z6386 u46 46),Z3060,Z3060⟩⟩,⟨⟨Z541,(R Z4550 u103 103),(R Z7259 u95 95),Z541⟩,⟨(R u27 Z1571 27),Z5111,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5741 u103 103),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3451,(R Z6694 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u47 Z725 47),Z4730,(R (R Z7454 u80 80) u95 95),(R u47 Z725 47)⟩,⟨(R u53 Z1885 53),(R Z5258 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z5830,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3675,(R (R Z6820 u88 88) u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3978 u78 78),(R Z7012 u46 46),(R u68 Z159 68)⟩,⟨Z1082,(R Z4877 u78 78),(R Z7706 u92 92),Z1082⟩,⟨Z2151,Z5407,Z2151,Z2151⟩,⟨(R u121 Z2931 121),Z6214,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4282,(R Z7140 u95 95),(R u4 Z340 4)⟩,⟨(R u94 Z1320 94),Z5013,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2326,(R (R Z5660 u103 103) u124 124),Z2326,Z2326⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6471 u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4600,(R Z7299 u80 80),(R u68 Z581 68)⟩,⟨Z1734,Z5151,Z1734,Z1734⟩,⟨Z2634,Z5759,Z2634,Z2634⟩,⟨Z3533,(R Z6739 u95 95),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z845 65),(R Z4750 u78 78),(R (R Z7479 u46 46) u80 80),(R u65 Z845 65)⟩,⟨Z1952,Z5280,Z1952,Z1952⟩,⟨(R u117 Z2751 117),(R Z5863 u124 124),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3741,(R Z6859 u46 46),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,Z6901,(R u1 Z13 1)⟩,⟨Z917,(R (R Z4788 u78 78) u103 103),(R Z7553 u46 46),Z917⟩,⟨(R u47 Z1982 47),Z5308,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2789 117),(R Z5984 u88 88),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4108,(R Z7059 u95 95),(R u1 Z182 1)⟩,⟨Z1135,Z4905,Z7797,Z1135⟩,⟨Z2184,(R Z5538 u103 103),Z2184,Z2184⟩,⟨(R u57 Z2951 57),(R (R Z6304 u80 80) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4411 u124 124),Z7186,(R u65 Z418 65)⟩,⟨Z1410,(R Z5048 u124 124),Z1410,Z1410⟩,⟨(R u48 (R u47 Z2406 47) 48),Z5703,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3335,(R Z6582 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R Z649 u78 78),Z4647,(R (R Z7400 u80 80) u92 92),(R Z649 u78 78)⟩,⟨(R Z1814 u103 103),Z5188,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2677,(R Z5787 u124 124),Z2677,Z2677⟩,⟨Z3579,(R Z6770 u95 95),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R (R Z6934 u80 80) u88 88),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4825 u78 78),(R Z7619 u46 46),(R u4 Z980 4)⟩,⟨Z2068,(R Z5363 u103 103),Z2068,Z2068⟩,⟨(R u117 Z2843 117),Z6082,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z248,Z4182,(R Z7083 u88 88),Z248⟩,⟨Z1186,Z4938,Z1186,Z1186⟩,⟨Z2224,Z5557,Z2224,Z2224⟩,⟨(R u57 Z3002 57),(R (R Z6336 u46 46) u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z476,(R Z4530 u103 103),Z7221,Z476⟩,⟨(R u96 (R u94 Z1537 94) 96),Z5072,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R u48 (R u47 Z2461 47) 48),(R (R Z5722 u103 103) u124 124),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3385,Z6656,Z3385,Z3385⟩⟩,⟨⟨(R u47 Z712 47),Z4706,(R (R Z7428 u80 80) u88 88),(R u47 Z712 47)⟩,⟨(R u68 Z1851 68),Z5225,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,Z5810,Z2715,Z2715⟩,⟨Z3632,(R Z6795 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R (R Z6973 u88 88) u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4860 u78 78),(R Z7667 u88 88),(R u117 Z1053 117)⟩,⟨(R u121 Z2115 121),Z5385,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2914 57),(R Z6156 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z306,(R Z4242 u124 124),(R Z7113 u88 88),Z306⟩,⟨(R u121 Z1279 121),Z4993,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2259 48),(R Z5581 u124 124),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3075 u64 64),(R Z6414 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z546,Z4566,Z7272,Z546⟩,⟨Z1659,(R Z5127 u103 103),Z1659,Z1659⟩,⟨Z2582,(R Z5745 u103 103),Z2582,Z2582⟩,⟨Z3469,(R Z6719 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z754 u80 80) u95 95) u111 111),(R Z4734 u78 78),(R (R Z7459 u80 80) u95 95),(R (R (R Z754 u80 80) u95 95) u111 111)⟩,⟨(R u117 Z1907 117),(R Z5263 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),(R Z5835 u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3694,(R (R Z6825 u46 46) u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4026 u78 78),Z7020,(R u68 Z163 68)⟩,⟨(R Z1100 u30 30),(R Z4881 u78 78),(R Z7718 u92 92),(R Z1100 u30 30)⟩,⟨(R Z2161 u46 46),Z5414,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2935 121),(R Z6234 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4298,Z7146,(R u4 Z347 4)⟩,⟨(R u27 Z1342 27),Z5021,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R Z2344 u111 111),Z5675,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u128 (R u94 Z3197 94) 128),(R (R Z6480 u46 46) u88 88),(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨Z602,Z4606,(R (R Z7303 u46 46) u80 80),Z602⟩,⟨Z1744,Z5160,Z1744,Z1744⟩,⟨Z2646,(R Z5765 u124 124),Z2646,Z2646⟩,⟨Z3539,Z6743,Z3539,Z3539⟩⟩,⟨⟨Z864,(R Z4760 u78 78),(R (R Z7501 u88 88) u92 92),Z864⟩,⟨Z1959,Z5284,Z1959,Z1959⟩,⟨(R u53 Z2755 53),(R Z5867 u124 124),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3759,(R Z6865 u46 46),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R Z6908 u95 95),(R u1 Z17 1)⟩,⟨Z944,(R Z4797 u78 78),(R Z7572 u88 88),Z944⟩,⟨(R u47 Z1995 47),(R Z5329 u103 103),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2808 53),Z6002,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4122,(R Z7068 u80 80),(R u65 Z207 65)⟩,⟨Z1146,Z4917,Z7806,Z1146⟩,⟨Z2188,Z5542,Z2188,Z2188⟩,⟨(R u57 Z2955 57),(R (R Z6316 u80 80) u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4470 u103 103),(R (R Z7191 u80 80) u92 92),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),Z5052,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 (R u47 Z2410 47) 48),Z5707,(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3351,Z6602,Z3351,Z3351⟩⟩,⟨⟨Z657,(R Z4683 u124 124),(R Z7406 u80 80),Z657⟩,⟨Z1818,Z5192,Z1818,Z1818⟩,⟨Z2681,Z5792,Z2681,Z2681⟩,⟨Z3589,(R Z6779 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3841,(R Z6939 u80 80),Z35⟩,⟨(R u4 Z987 4),(R (R Z4846 u78 78) u124 124),(R (R Z7637 u88 88) u92 92),(R u4 Z987 4)⟩,⟨(R Z2079 u103 103),(R Z5369 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2859,Z6106,Z2859,Z2859⟩⟩,⟨⟨Z254,Z4198,Z7089,Z254⟩,⟨(R Z1207 u32 32),Z4947,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2236 u111 111),(R Z5563 u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6354 u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4538 u103 103),(R (R Z7229 u88 88) u95 95),(R Z491 u78 78)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5080,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2507,(R Z5727 u103 103),Z2507,Z2507⟩,⟨Z3413,(R Z6660 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z716,(R Z4712 u124 124),(R (R (R Z7435 u80 80) u92 92) u95 95),Z716⟩,⟨(R u68 Z1859 68),Z5231,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),(R Z5815 u124 124),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3641,Z6801,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R Z6985 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4867 u78 78),(R Z7676 u88 88),(R u117 Z1062 117)⟩,⟨(R u121 Z2123 121),Z5389,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z6178,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z328,Z4250,(R Z7120 u92 92),Z328⟩,⟨Z1291,(R Z5002 u103 103),Z1291,Z1291⟩,⟨Z2272,(R Z5585 u124 124),Z2272,Z2272⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6430,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4578 u124 124),(R Z7279 u46 46),(R u4 Z555 4)⟩,⟨(R u65 Z1692 65),(R Z5139 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2606,(R Z5749 u103 103),Z2606,Z2606⟩,⟨Z3488,Z6724,Z3488,Z3488⟩⟩,⟨⟨(R u48 Z762 48),(R Z4741 u78 78),(R Z7466 u80 80),(R u48 Z762 48)⟩,⟨Z1931,(R Z5267 u103 103),Z1931,Z1931⟩,⟨(R u117 Z2742 117),Z5855,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3713,(R Z6848 u95 95),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4042 u78 78),(R Z7032 u46 46),(R u68 Z167 68)⟩,⟨Z1108,(R (R Z4891 u78 78) u124 124),(R Z7725 u92 92),Z1108⟩,⟨Z2166,(R Z5521 u103 103),Z2166,Z2166⟩,⟨(R u121 Z2939 121),(R Z6246 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4311,(R Z7154 u46 46),(R u68 Z361 68)⟩,⟨(R u27 Z1348 27),Z5027,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨Z2379,Z5679,Z2379,Z2379⟩,⟨Z3211,(R Z6502 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z609,(R Z4611 u124 124),(R Z7338 u88 88),Z609⟩,⟨Z1755,Z5164,Z1755,Z1755⟩,⟨Z2658,Z5775,Z2658,Z2658⟩,⟨Z3546,Z6750,Z3546,Z3546⟩⟩,⟨⟨Z888,(R (R Z4765 u78 78) u124 124),(R Z7510 u88 88),Z888⟩,⟨Z1964,Z5290,Z1964,Z1964⟩,⟨(R u53 Z2759 53),Z5871,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3764,Z6872,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R Z6913 u46 46),(R u65 Z22 65)⟩,⟨Z966,(R Z4816 u78 78),(R Z7582 u92 92),Z966⟩,⟨Z2033,Z5335,Z2033,Z2033⟩,⟨(R u53 Z2818 53),Z6022,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4146 u103 103),(R (R Z7073 u80 80) u95 95),(R u65 Z214 65)⟩,⟨Z1167,Z4921,(R Z7819 u46 46),Z1167⟩,⟨(R u47 Z2196 47),Z5547,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2979 121),(R Z6324 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z440,Z4493,(R Z7196 u80 80),Z440⟩,⟨(R u94 Z1479 94),Z5056,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u47 Z2415 47),(R Z5713 u103 103),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3357,(R Z6614 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4692,(R (R Z7412 u80 80) u92 92),(R (R Z677 u30 30) u46 46)⟩,⟨(R u4 Z1828 4),Z5202,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2693,Z5802,Z2693,Z2693⟩,⟨Z3595,(R (R Z6784 u80 80) u95 95),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R Z6944 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4851 u78 78) u103 103),(R (R Z7654 u88 88) u95 95),(R u68 Z1006 68)⟩,⟨Z2083,Z5373,Z2083,Z2083⟩,⟨(R Z2883 u64 64),(R Z6122 u88 88),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),Z4214,(R Z7096 u92 92),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),Z4951,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2240 u111 111),Z5573,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3036 121),Z6374,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z523,(R (R Z4544 u103 103) u124 124),(R Z7242 u92 92),Z523⟩,⟨Z1567,Z5087,Z1567,Z1567⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5731 u103 103),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,(R Z6673 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u47 Z721 47),(R Z4722 u124 124),(R (R Z7439 u80 80) u92 92),(R u47 Z721 47)⟩,⟨(R u68 Z1864 68),(R Z5247 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),(R Z5825 u124 124),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3651,Z6812,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3884,(R (R Z7005 u46 46) u95 95),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z4872 u78 78),(R (R Z7699 u92 92) u95 95),(R u117 Z1069 117)⟩,⟨Z2136,Z5396,Z2136,Z2136⟩,⟨(R u57 Z2927 57),(R Z6198 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z333 u103 103),Z4266,(R Z7126 u92 92),(R Z333 u103 103)⟩,⟨(R Z1311 u30 30),(R Z5008 u103 103),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5655 u103 103),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6458 u88 88) u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4589,(R Z7294 u80 80),(R u4 Z563 4)⟩,⟨Z1718,(R (R Z5145 u103 103) u124 124),Z1718,Z1718⟩,⟨Z2610,Z5753,Z2610,Z2610⟩,⟨Z3496,Z6734,Z3496,Z3496⟩⟩,⟨⟨Z811,(R Z4746 u78 78),(R Z7472 u80 80),Z811⟩,⟨(R Z1948 u46 46),Z5273,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2747 117),Z5859,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3733,(R Z6854 u95 95),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4051,(R Z7044 u95 95),(R u68 Z171 68)⟩,⟨Z1121,(R Z4896 u78 78),(R Z7776 u95 95),Z1121⟩,⟨Z2175,(R Z5529 u124 124),Z2175,Z2175⟩,⟨(R u121 Z2943 121),Z6272,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z387,(R Z4379 u103 103),Z7161,Z387⟩,⟨(R u27 Z1365 27),(R Z5033 u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2396 u78 78) u112 112),Z5693,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R (R Z6518 u46 46) u92 92),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z639,Z4620,Z7372,Z639⟩,⟨Z1763,Z5170,Z1763,Z1763⟩,⟨Z2665,Z5779,Z2665,Z2665⟩,⟨Z3563,Z6758,Z3563,Z3563⟩⟩,⟨⟨Z897,(R (R Z4773 u78 78) u103 103),(R Z7520 u92 92),Z897⟩,⟨Z1969,(R Z5300 u124 124),Z1969,Z1969⟩,⟨(R u53 Z2763 53),Z5958,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3780,Z6888,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3787,Z6896,(R u1 Z10 1)⟩,⟨Z914,(R (R Z4781 u78 78) u124 124),Z7541,Z914⟩,⟨Z1974,Z5305,Z1974,Z1974⟩,⟨(R u117 Z2785 117),Z5974,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4080 u103 103),Z7055,(R u1 Z176 1)⟩,⟨Z1131,(R (R Z4901 u78 78) u124 124),(R (R Z7787 u46 46) u95 95),Z1131⟩,⟨Z2180,(R Z5534 u103 103),Z2180,Z2180⟩,⟨(R u57 Z2948 57),(R Z6294 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4406,(R Z7179 u95 95),(R u1 Z398 1)⟩,⟨(R u27 Z1398 27),Z5045,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u48 (R u47 Z2403 47) 48),Z5698,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3323,(R Z6577 u95 95),Z3323,Z3323⟩⟩,⟨⟨(R Z646 u78 78),Z4642,Z7390,(R Z646 u78 78)⟩,⟨Z1789,Z5181,Z1789,Z1789⟩,⟨Z2671,Z5784,Z2671,Z2671⟩,⟨Z3574,Z6766,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,Z6930,(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z4822 u78 78),(R Z7600 u95 95),(R u4 Z973 4)⟩,⟨(R u48 Z2045 48),(R Z5352 u103 103),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u117 Z2833 117),(R Z6058 u92 92),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z238,Z4173,(R (R Z7078 u46 46) u80 80),Z238⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4934 u124 124),Z7835,(R (R Z1179 u88 88) u95 95)⟩,⟨Z2217,Z5554,Z2217,Z2217⟩,⟨Z2999,(R Z6330 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z462,Z4511,Z7210,Z462⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5069,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u47 Z2421 47),(R Z5719 u103 103),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3376,Z6646,Z3376,Z3376⟩⟩,⟨⟨(R u47 Z709 47),Z4702,(R (R (R Z7423 u80 80) u88 88) u92 92),(R u47 Z709 47)⟩,⟨(R u4 Z1837 4),Z5207,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2705,Z5807,Z2705,Z2705⟩,⟨Z3611,(R (R Z6789 u46 46) u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z6965,Z88⟩,⟨(R u53 Z1032 53),(R (R Z4857 u78 78) u103 103),(R Z7662 u88 88),(R u53 Z1032 53)⟩,⟨(R u57 Z2095 57),Z5380,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2899 128),Z6142,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z302,Z4238,(R (R Z7107 u88 88) u92 92),Z302⟩,⟨(R u121 Z1268 121),Z4977,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2248 48),(R Z5578 u124 124),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3072,Z6394,Z3072,Z3072⟩⟩,⟨⟨(R Z543 u91 91),(R Z4551 u103 103),(R (R Z7261 u46 46) u95 95),(R Z543 u91 91)⟩,⟨(R u27 Z1572 27),(R Z5112 u124 124),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2560,(R Z5742 u103 103),Z2560,Z2560⟩,⟨Z3452,Z6713,Z3452,Z3452⟩⟩,⟨⟨Z742,Z4731,(R (R Z7455 u80 80) u95 95),Z742⟩,⟨(R u53 Z1887 53),(R Z5259 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2735 53),(R Z5832 u124 124),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3677,(R Z6821 u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3982 u78 78),Z7014,(R u68 Z160 68)⟩,⟨Z1088,(R Z4878 u78 78),(R (R Z7708 u46 46) u92 92),Z1088⟩,⟨(R Z2157 u46 46),Z5410,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2932 121),(R Z6218 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4290,(R (R Z7141 u46 46) u95 95),(R u4 Z341 4)⟩,⟨Z1322,Z5017,Z1322,Z1322⟩,⟨Z2328,(R Z5661 u103 103),Z2328,Z2328⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6473 u88 88),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4601,(R Z7300 u80 80),(R u68 Z587 68)⟩,⟨Z1735,Z5153,Z1735,Z1735⟩,⟨Z2635,Z5760,Z2635,Z2635⟩,⟨Z3534,Z6740,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R Z4752 u78 78),(R Z7481 u80 80),(R u65 Z849 65)⟩,⟨Z1954,Z5281,Z1954,Z1954⟩,⟨(R u117 Z2752 117),Z5864,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3754,Z6861,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R Z6902 u80 80),(R u1 Z14 1)⟩,⟨(R u27 Z932 27),(R Z4794 u78 78),Z7555,(R u27 Z932 27)⟩,⟨(R u47 Z1985 47),(R Z5310 u124 124),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2805,(R Z5986 u92 92),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z186 1),(R Z4112 u124 124),Z7062,(R u1 Z186 1)⟩,⟨Z1137,Z4913,(R Z7799 u46 46),Z1137⟩,⟨Z2185,(R (R Z5539 u103 103) u124 124),Z2185,Z2185⟩,⟨(R u57 Z2952 57),(R (R Z6306 u80 80) u92 92),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4414,(R Z7188 u80 80),(R u65 Z421 65)⟩,⟨(R Z1420 u32 32),Z5049,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u48 (R u47 Z2407 47) 48),Z5704,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3337,(R (R Z6588 u46 46) u95 95),Z3337,Z3337⟩⟩,⟨⟨(R Z650 u78 78),Z4674,(R (R Z7402 u80 80) u95 95),(R Z650 u78 78)⟩,⟨Z1815,Z5189,Z1815,Z1815⟩,⟨Z2678,Z5788,Z2678,Z2678⟩,⟨Z3583,Z6773,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R (R Z6935 u80 80) u92 92),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R (R Z4838 u78 78) u103 103),Z7621,(R u4 Z982 4)⟩,⟨Z2072,(R Z5364 u103 103),Z2072,Z2072⟩,⟨(R u117 Z2845 117),(R Z6086 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z249,Z4186,(R Z7084 u92 92),Z249⟩,⟨Z1189,(R Z4941 u103 103),Z1189,Z1189⟩,⟨Z2225,Z5558,Z2225,Z2225⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6342 u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z482,(R Z4533 u103 103),Z7222,Z482⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5077 u103 103),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z5723 u103 103),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3386,(R Z6657 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z713,Z4707,(R (R Z7429 u80 80) u88 88),Z713⟩,⟨(R u68 Z1853 68),Z5227,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2716 u124 124),(R Z5811 u124 124),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3633,(R Z6797 u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R Z6976 u88 88),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4863 u78 78),(R (R Z7669 u46 46) u88 88),(R u117 Z1056 117)⟩,⟨(R u121 Z2117 121),Z5386,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2916 57),Z6162,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z310,(R Z4243 u124 124),(R (R Z7114 u46 46) u88 88),Z310⟩,⟨(R u121 Z1280 121),Z4998,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2261 48),Z5582,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3078 u64 64),Z6422,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4569,Z7273,(R u4 Z548 4)⟩,⟨(R u1 Z1663 1),Z5134,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R Z5746 u103 103),Z2585,Z2585⟩,⟨Z3470,(R Z6720 u92 92),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z755 u80 80) u95 95) u111 111),(R Z4735 u78 78),(R Z7461 u80 80),(R (R (R Z755 u80 80) u95 95) u111 111)⟩,⟨(R u117 Z1914 117),(R Z5264 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2739 117),(R Z5836 u124 124),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3697,(R Z6833 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4029 u78 78),Z7022,(R u68 Z164 68)⟩,⟨(R Z1101 u30 30),(R Z4882 u78 78),(R (R Z7719 u46 46) u92 92),(R Z1101 u30 30)⟩,⟨(R Z2162 u46 46),(R Z5415 u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2936 121),(R Z6236 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4302 u124 124),Z7150,(R u4 Z351 4)⟩,⟨(R u27 Z1344 27),Z5024,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R Z2345 u111 111),Z5676,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z6486 u88 88),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨Z603,Z4608,(R Z7305 u80 80),Z603⟩,⟨Z1746,Z5161,Z1746,Z1746⟩,⟨Z2647,Z5766,Z2647,Z2647⟩,⟨Z3540,(R Z6744 u46 46),Z3540,Z3540⟩⟩,⟨⟨Z882,(R Z4762 u78 78),(R (R Z7503 u88 88) u95 95),Z882⟩,⟨Z1961,Z5287,Z1961,Z1961⟩,⟨(R u53 Z2756 53),Z5868,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3760,Z6867,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,Z6910,(R u1 Z18 1)⟩,⟨Z950,(R Z4798 u78 78),(R Z7573 u88 88),Z950⟩,⟨Z2000,Z5331,Z2000,Z2000⟩,⟨(R u53 Z2809 53),Z6010,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4126,(R Z7069 u80 80),(R u65 Z208 65)⟩,⟨Z1151,(R Z4918 u124 124),Z7810,Z1151⟩,⟨Z2189,Z5543,Z2189,Z2189⟩,⟨(R u57 Z2956 57),(R Z6318 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4474,(R (R Z7193 u80 80) u95 95),(R u65 Z428 65)⟩,⟨(R Z1471 u30 30),Z5053,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 (R u47 Z2411 47) 48),(R Z5708 u103 103),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3352,Z6606,Z3352,Z3352⟩⟩,⟨⟨Z663,Z4686,(R (R Z7407 u46 46) u80 80),Z663⟩,⟨(R u4 Z1822 4),Z5194,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2683,(R Z5793 u124 124),Z2683,Z2683⟩,⟨Z3591,(R Z6780 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R Z6940 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z4847 u78 78),(R (R Z7638 u88 88) u92 92),(R u4 Z989 4)⟩,⟨(R (R Z2080 u103 103) u112 112),(R (R Z5370 u103 103) u124 124),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z2878,(R Z6110 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z264,Z4199,(R Z7091 u46 46),Z264⟩,⟨(R Z1208 u32 32),Z4948,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2237 u111 111),Z5564,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3013 57),(R Z6358 u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4539 u103 103),(R (R Z7239 u92 92) u95 95),(R Z492 u78 78)⟩,⟨(R u27 Z1564 27),Z5082,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5728 u103 103),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3415,Z6665,Z3415,Z3415⟩⟩,⟨⟨Z717,Z4714,(R (R Z7436 u80 80) u92 92),Z717⟩,⟨(R u68 Z1860 68),(R Z5232 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),Z5816,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3642,(R Z6802 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R Z6986 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4868 u78 78),(R (R Z7678 u46 46) u88 88),(R u117 Z1064 117)⟩,⟨(R u121 Z2125 121),Z5392,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),Z6182,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z329 u103 103),Z4251,(R Z7122 u92 92),(R Z329 u103 103)⟩,⟨Z1302,(R Z5003 u103 103),Z1302,Z1302⟩,⟨(R (R Z2289 u112 112) u124 124),Z5586,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6434 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4582,Z7281,(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),(R Z5142 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,(R (R Z5750 u103 103) u124 124),Z2607,Z2607⟩,⟨Z3489,Z6726,Z3489,Z3489⟩⟩,⟨⟨(R u48 Z771 48),(R Z4742 u78 78),(R Z7468 u80 80),(R u48 Z771 48)⟩,⟨Z1937,Z5269,Z1937,Z1937⟩,⟨(R u117 Z2743 117),Z5856,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3719,(R Z6850 u95 95),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4046 u78 78),(R Z7038 u80 80),(R u68 Z168 68)⟩,⟨(R u94 Z1110 94),(R Z4893 u78 78),(R (R Z7728 u46 46) u92 92),(R u94 Z1110 94)⟩,⟨Z2169,Z5523,Z2169,Z2169⟩,⟨(R u121 Z2940 121),(R Z6258 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4312,Z7156,(R u68 Z367 68)⟩,⟨(R u27 Z1349 27),Z5028,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2380,Z5683,Z2380,Z2380⟩,⟨(R Z3233 u64 64),(R Z6512 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z615,(R Z4612 u124 124),(R (R Z7339 u46 46) u88 88),Z615⟩,⟨Z1760,Z5166,Z1760,Z1760⟩,⟨Z2660,(R Z5776 u124 124),Z2660,Z2660⟩,⟨Z3547,Z6751,Z3547,Z3547⟩⟩,⟨⟨Z890,(R Z4766 u78 78),(R Z7514 u92 92),Z890⟩,⟨Z1965,Z5291,Z1965,Z1965⟩,⟨(R u53 Z2760 53),(R Z5872 u124 124),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3775,(R Z6874 u46 46),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R Z6917 u80 80),(R u65 Z23 65)⟩,⟨(R Z967 u91 91),(R Z4817 u78 78),(R Z7583 u92 92),(R Z967 u91 91)⟩,⟨(R u48 Z2035 48),Z5336,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u53 Z2819 53),(R Z6042 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4150,(R Z7074 u80 80),(R u65 Z218 65)⟩,⟨Z1174,Z4923,Z7821,Z1174⟩,⟨Z2198,(R Z5548 u124 124),Z2198,Z2198⟩,⟨(R u121 Z2980 121),(R Z6325 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z447,Z4498,(R Z7197 u80 80),Z447⟩,⟨(R u94 Z1481 94),Z5059,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u47 Z2416 47),(R (R Z5714 u103 103) u124 124),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3359,Z6622,Z3359,Z3359⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4694,(R (R Z7414 u80 80) u95 95),(R (R Z678 u30 30) u46 46)⟩,⟨(R u4 Z1831 4),Z5203,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2696,Z5803,Z2696,Z2696⟩,⟨Z3596,(R Z6785 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R Z6950 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4853 u78 78) u103 103),(R (R Z7655 u88 88) u95 95),(R u68 Z1012 68)⟩,⟨(R u57 Z2086 57),Z5374,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2890 128),(R Z6124 u88 88),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z279 u78 78),Z4222,(R Z7098 u95 95),(R Z279 u78 78)⟩,⟨(R u57 Z1244 57),(R Z4968 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2241 u111 111),(R Z5574 u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3037 121),Z6377,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z526,(R Z4546 u103 103),(R Z7243 u92 92),Z526⟩,⟨Z1568,Z5106,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5738 u103 103),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R Z6674 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z722,(R Z4726 u124 124),(R (R (R Z7440 u46 46) u80 80) u92 92),Z722⟩,⟨Z1871,Z5254,Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z5827,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3671,Z6813,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3886,(R Z7007 u95 95),(R u4 Z156 4)⟩,⟨Z1070,(R (R Z4873 u78 78) u124 124),(R (R Z7700 u92 92) u95 95),Z1070⟩,⟨Z2138,Z5403,Z2138,Z2138⟩,⟨(R u57 Z2928 57),Z6202,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,(R Z4270 u103 103),(R Z7137 u95 95),Z334⟩,⟨(R Z1313 u30 30),(R (R Z5009 u103 103) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2295,(R Z5657 u103 103),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6462 u88 88),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4590,(R (R Z7295 u80 80) u88 88),(R u4 Z564 4)⟩,⟨Z1724,(R Z5146 u103 103),Z1724,Z1724⟩,⟨Z2611,Z5756,Z2611,Z2611⟩,⟨Z3498,Z6735,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R Z4747 u78 78),(R Z7474 u80 80),(R u1 Z814 1)⟩,⟨(R Z1949 u46 46),(R Z5274 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2748 117),(R Z5860 u124 124),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3735,Z6856,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4058,Z7047,(R u68 Z172 68)⟩,⟨(R u94 Z1122 94),(R Z4897 u78 78),(R (R Z7778 u46 46) u95 95),(R u94 Z1122 94)⟩,⟨Z2176,Z5530,Z2176,Z2176⟩,⟨(R u121 Z2944 121),Z6274,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4380 u103 103),(R Z7163 u46 46),(R u1 Z389 1)⟩,⟨(R u27 Z1366 27),Z5034,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R (R Z2397 u78 78) u112 112),Z5694,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R (R Z6520 u46 46) u92 92),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z640,Z4626,Z7383,Z640⟩,⟨Z1765,Z5171,Z1765,Z1765⟩,⟨Z2666,(R Z5780 u124 124),Z2666,Z2666⟩,⟨Z3564,Z6759,Z3564,Z3564⟩⟩,⟨⟨Z899,(R Z4775 u78 78),(R Z7533 u95 95),Z899⟩,⟨Z1970,Z5301,Z1970,Z1970⟩,⟨(R u117 Z2780 117),Z5962,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3782,(R Z6889 u88 88),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R Z6897 u46 46),(R u1 Z11 1)⟩,⟨Z915,(R Z4782 u78 78),Z7544,Z915⟩,⟨Z1975,Z5306,Z1975,Z1975⟩,⟨(R u117 Z2786 117),Z5978,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4088,(R Z7056 u88 88),(R u1 Z180 1)⟩,⟨Z1132,(R (R Z4902 u78 78) u124 124),(R Z7789 u95 95),Z1132⟩,⟨Z2181,(R Z5536 u103 103),Z2181,Z2181⟩,⟨(R u57 Z2949 57),(R Z6298 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4408,Z7182,(R u1 Z404 1)⟩,⟨(R u27 Z1403 27),Z5046,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u48 (R u47 Z2404 47) 48),(R Z5699 u124 124),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3331,(R Z6579 u95 95),Z3331,Z3331⟩⟩,⟨⟨(R Z647 u78 78),Z4645,(R Z7393 u46 46),(R Z647 u78 78)⟩,⟨Z1805,Z5182,Z1805,Z1805⟩,⟨Z2672,Z5785,Z2672,Z2672⟩,⟨Z3575,(R Z6767 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,(R Z6932 u80 80),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R (R Z4823 u78 78) u124 124),(R (R Z7601 u46 46) u95 95),(R u4 Z976 4)⟩,⟨(R u48 Z2050 48),Z5359,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u117 Z2834 117),Z6074,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z242,Z4174,(R Z7080 u80 80),Z242⟩,⟨(R (R Z1180 u88 88) u95 95),Z4935,(R Z7838 u46 46),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2219,Z5555,Z2219,Z2219⟩,⟨(R u57 Z3000 57),(R Z6332 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z464,(R Z4520 u103 103),(R Z7216 u92 92),Z464⟩,⟨(R u94 Z1533 94),(R Z5070 u124 124),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u47 Z2427 47),(R Z5720 u103 103),(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3378,Z6653,Z3378,Z3378⟩⟩,⟨⟨Z710,Z4704,(R (R (R Z7425 u80 80) u88 88) u95 95),Z710⟩,⟨(R u4 Z1838 4),Z5223,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2713 u124 124),(R Z5808 u124 124),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3613,(R Z6791 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,Z6966,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4858 u78 78) u103 103),(R (R Z7663 u46 46) u88 88),(R u53 Z1038 53)⟩,⟨Z2105,Z5381,Z2105,Z2105⟩,⟨(R u128 Z2902 128),Z6148,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z303,Z4240,(R (R Z7109 u88 88) u95 95),Z303⟩,⟨(R u121 Z1270 121),Z4978,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2254 48),Z5579,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3073 u64 64),(R Z6402 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4552 u103 103),(R Z7263 u95 95),(R Z544 u91 91)⟩,⟨Z1573,Z5113,Z1573,Z1573⟩,⟨Z2576,(R Z5743 u103 103),Z2576,Z2576⟩,⟨Z3456,(R Z6716 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R Z752 u80 80) u95 95),Z4732,(R (R Z7456 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,⟨(R u117 Z1903 117),(R Z5260 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z5833,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3684,(R Z6823 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3984 u78 78),Z7017,(R u68 Z161 68)⟩,⟨(R Z1097 u30 30),(R Z4879 u78 78),(R Z7710 u92 92),(R Z1097 u30 30)⟩,⟨(R Z2158 u46 46),Z5411,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2933 121),(R Z6220 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4293,(R Z7143 u95 95),(R u4 Z345 4)⟩,⟨(R u94 Z1331 94),Z5019,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2330,(R Z5662 u103 103),Z2330,Z2330⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6474 u88 88),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4603,(R Z7301 u80 80),(R (R Z595 u80 80) u92 92)⟩,⟨Z1738,Z5155,Z1738,Z1738⟩,⟨Z2639,Z5763,Z2639,Z2639⟩,⟨Z3536,Z6741,Z3536,Z3536⟩⟩,⟨⟨(R u65 Z851 65),(R Z4754 u78 78),(R (R Z7484 u46 46) u80 80),(R u65 Z851 65)⟩,⟨Z1955,(R Z5282 u124 124),Z1955,Z1955⟩,⟨Z2753,Z5865,Z2753,Z2753⟩,⟨Z3756,Z6863,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R Z6905 u88 88),(R u1 Z15 1)⟩,⟨(R u27 Z935 27),(R Z4795 u78 78),(R Z7562 u46 46),(R u27 Z935 27)⟩,⟨(R u47 Z1986 47),(R Z5311 u124 124),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2806,(R Z5994 u95 95),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),Z4118,(R Z7064 u46 46),(R u65 Z202 65)⟩,⟨Z1138,Z4915,Z7801,Z1138⟩,⟨Z2186,(R Z5540 u103 103),Z2186,Z2186⟩,⟨(R u57 Z2953 57),(R (R Z6308 u80 80) u92 92),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4418,(R Z7189 u80 80),(R u65 Z422 65)⟩,⟨Z1447,Z5050,Z1447,Z1447⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z5705 u124 124),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3339,(R Z6593 u95 95),Z3339,Z3339⟩⟩,⟨⟨Z653,Z4678,(R Z7403 u80 80),Z653⟩,⟨(R Z1816 u103 103),(R Z5190 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2679,Z5790,Z2679,Z2679⟩,⟨Z3585,(R Z6775 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R (R Z6937 u80 80) u95 95),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z4840 u78 78),(R Z7623 u46 46),(R u4 Z984 4)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5367 u103 103),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u117 Z2847 117),(R Z6088 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z250,Z4188,(R Z7086 u95 95),Z250⟩,⟨(R Z1203 u32 32),Z4943,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2230,Z5561,Z2230,Z2230⟩,⟨(R u57 Z3010 57),(R Z6344 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4534 u103 103),(R Z7223 u46 46),(R Z487 u78 78)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5078,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u48 Z2472 48),(R Z5724 u103 103),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3388,(R Z6658 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u47 Z714 47),Z4708,(R (R (R Z7430 u46 46) u80 80) u88 88),(R u47 Z714 47)⟩,⟨(R u68 Z1854 68),Z5229,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2717 u124 124),Z5812,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3635,Z6798,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R (R Z6978 u46 46) u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4865 u78 78) u124 124),(R Z7673 u88 88),(R u117 Z1058 117)⟩,⟨(R u121 Z2119 121),(R Z5387 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2917 57),(R Z6174 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z315,Z4246,(R Z7116 u88 88),Z315⟩,⟨(R Z1282 u91 91),Z5000,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2266,Z5583,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6425,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4570,(R Z7274 u46 46),(R u4 Z551 4)⟩,⟨(R u1 Z1668 1),(R Z5135 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2601,(R (R Z5747 u103 103) u124 124),Z2601,Z2601⟩,⟨Z3471,(R Z6722 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z756 u80 80) u95 95) u111 111),(R Z4737 u78 78),(R Z7462 u80 80),(R (R (R Z756 u80 80) u95 95) u111 111)⟩,⟨(R u117 Z1917 117),(R (R Z5265 u103 103) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2740 117),Z5837,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3707,(R Z6834 u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4034 u78 78),(R Z7023 u46 46),(R u68 Z165 68)⟩,⟨(R Z1102 u30 30),(R Z4889 u78 78),(R Z7721 u92 92),(R Z1102 u30 30)⟩,⟨Z2163,(R Z5416 u124 124),Z2163,Z2163⟩,⟨(R u121 Z2937 121),Z6238,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4306,Z7152,(R u4 Z352 4)⟩,⟨(R u27 Z1346 27),Z5025,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2346,(R Z5677 u124 124),Z2346,Z2346⟩,⟨(R u128 (R u94 Z3200 94) 128),(R (R Z6498 u92 92) u95 95),(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨Z605,(R Z4609 u124 124),Z7315,Z605⟩,⟨Z1749,(R Z5162 u124 124),Z1749,Z1749⟩,⟨Z2648,Z5767,Z2648,Z2648⟩,⟨Z3543,Z6746,Z3543,Z3543⟩⟩,⟨⟨Z885,(R Z4763 u78 78),(R Z7506 u88 88),Z885⟩,⟨Z1962,Z5288,Z1962,Z1962⟩,⟨(R u53 Z2757 53),(R Z5869 u124 124),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3762,Z6869,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,Z6911,(R u65 Z20 65)⟩,⟨Z956,(R Z4814 u78 78),(R (R Z7574 u46 46) u88 88),Z956⟩,⟨Z2030,Z5332,Z2030,Z2030⟩,⟨(R u53 Z2810 53),(R Z6014 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4134,(R (R Z7070 u80 80) u88 88),(R u65 Z212 65)⟩,⟨Z1153,Z4919,(R Z7813 u46 46),Z1153⟩,⟨Z2191,Z5545,Z2191,Z2191⟩,⟨(R u121 Z2977 121),(R Z6320 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4482,(R Z7194 u80 80),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R Z5054 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u47 Z2412 47),(R Z5709 u103 103),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3353,Z6608,Z3353,Z3353⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4690,(R Z7409 u80 80),(R (R Z675 u30 30) u46 46)⟩,⟨(R u4 Z1825 4),(R Z5197 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2684,Z5794,Z2684,Z2684⟩,⟨Z3593,(R (R Z6781 u80 80) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,(R Z6941 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R Z4848 u78 78),(R (R (R Z7639 u46 46) u88 88) u92 92),(R u4 Z990 4)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5371 u103 103),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R Z2880 u64 64),Z6114,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z270,Z4206,Z7093,Z270⟩,⟨Z1235,(R Z4949 u124 124),Z1235,Z1235⟩,⟨(R Z2238 u111 111),Z5565,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6366 u95 95),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z493,(R Z4540 u103 103),(R Z7240 u92 92),Z493⟩,⟨(R u27 Z1565 27),Z5083,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5729 u103 103) u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,Z6666,Z3417,Z3417⟩⟩,⟨⟨(R u47 Z718 47),Z4718,(R (R Z7437 u80 80) u92 92),(R u47 Z718 47)⟩,⟨(R u68 Z1862 68),Z5233,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z5823,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3644,(R Z6806 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3882,(R Z7003 u95 95),(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),(R Z4870 u78 78),(R Z7680 u88 88),(R u117 Z1065 117)⟩,⟨(R u121 Z2126 121),Z5393,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z6186 u88 88),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4252,(R Z7123 u92 92),(R Z330 u103 103)⟩,⟨Z1308,(R Z5004 u103 103),Z1308,Z1308⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5653 u103 103),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6442,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4586,Z7285,(R u4 Z560 4)⟩,⟨Z1706,(R Z5143 u103 103),Z1706,Z1706⟩,⟨Z2608,(R (R Z5751 u103 103) u124 124),Z2608,Z2608⟩,⟨Z3491,(R Z6727 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u48 Z773 48),(R Z4743 u78 78),(R Z7469 u80 80),(R u48 Z773 48)⟩,⟨(R Z1945 u46 46),Z5271,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2744 117),(R Z5857 u124 124),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3729,(R Z6851 u95 95),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4047 u78 78),Z7040,(R u68 Z169 68)⟩,⟨(R u94 Z1119 94),(R Z4894 u78 78),(R Z7769 u95 95),(R u94 Z1119 94)⟩,⟨Z2173,Z5527,Z2173,Z2173⟩,⟨(R u121 Z2941 121),(R Z6260 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4374,Z7158,(R u68 Z373 68)⟩,⟨(R u27 Z1358 27),Z5031,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2382,(R Z5684 u124 124),Z2382,Z2382⟩,⟨(R u128 Z3242 128),(R Z6514 u92 92),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z637,Z4616,(R (R Z7349 u46 46) u92 92),Z637⟩,⟨Z1761,Z5168,Z1761,Z1761⟩,⟨Z2661,Z5777,Z2661,Z2661⟩,⟨Z3548,(R Z6752 u88 88),Z3548,Z3548⟩⟩,⟨⟨Z892,(R Z4767 u78 78),(R Z7516 u92 92),Z892⟩,⟨Z1966,Z5298,Z1966,Z1966⟩,⟨(R u53 Z2761 53),Z5903,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3776,(R Z6879 u46 46),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R Z6920 u88 88),(R u65 Z24 65)⟩,⟨(R Z968 u91 91),(R Z4818 u78 78),(R (R Z7584 u46 46) u92 92),(R Z968 u91 91)⟩,⟨(R u48 Z2038 48),(R Z5337 u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2820 53),Z6046,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4158,(R Z7075 u80 80),(R u65 Z219 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4926 u103 103),Z7825,(R (R Z1176 u88 88) u95 95)⟩,⟨(R u47 Z2207 47),Z5549,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2981 121),(R Z6326 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z452,(R Z4502 u124 124),(R (R Z7198 u46 46) u80 80),Z452⟩,⟨(R Z1499 u95 95),Z5061,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u47 Z2418 47),(R Z5715 u103 103),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3372,Z6632,Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4697 u124 124),(R Z7417 u80 80),Z705⟩,⟨(R u4 Z1833 4),Z5204,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2698,(R Z5804 u124 124),Z2698,Z2698⟩,⟨Z3606,(R Z6786 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,Z6952,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z4854 u78 78) u103 103),(R (R (R Z7656 u46 46) u88 88) u95 95),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u57 Z2089 57),Z5377,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2891,(R Z6126 u92 92),Z2891,Z2891⟩⟩,⟨⟨(R Z280 u78 78),Z4230,Z7101,(R Z280 u78 78)⟩,⟨(R u57 Z1245 57),Z4971,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,Z5575,Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z6379,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z532,(R Z4547 u103 103),(R (R Z7244 u46 46) u92 92),Z532⟩,⟨Z1569,Z5109,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5739 u103 103),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R Z6676 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u47 Z723 47),(R Z4728 u124 124),(R (R Z7442 u80 80) u92 92),(R u47 Z723 47)⟩,⟨(R u53 Z1874 53),(R Z5255 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),Z5828,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3672,(R Z6814 u46 46),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3907,Z7009,(R u4 Z157 4)⟩,⟨Z1076,(R Z4874 u78 78),(R (R (R Z7701 u46 46) u92 92) u95 95),Z1076⟩,⟨Z2140,Z5404,Z2140,Z2140⟩,⟨(R u57 Z2929 57),Z6206,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4274,(R Z7138 u95 95),(R u4 Z335 4)⟩,⟨(R Z1314 u30 30),(R Z5010 u103 103),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u47 Z2310 47),(R Z5658 u103 103),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3158,(R Z6469 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z566 4),Z4591,(R (R Z7296 u80 80) u92 92),(R u4 Z566 4)⟩,⟨Z1726,(R Z5147 u103 103),Z1726,Z1726⟩,⟨Z2613,Z5757,Z2613,Z2613⟩,⟨Z3530,(R Z6736 u88 88),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4748 u78 78) u124 124),(R (R Z7475 u46 46) u80 80),(R u65 Z840 65)⟩,⟨(R Z1950 u46 46),Z5275,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2749 117),(R Z5861 u124 124),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3737,Z6857,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4068,(R Z7049 u46 46),(R u68 Z173 68)⟩,⟨(R Z1125 u88 88),(R (R Z4898 u78 78) u124 124),(R Z7782 u95 95),(R Z1125 u88 88)⟩,⟨Z2177,Z5531,Z2177,Z2177⟩,⟨(R u121 Z2945 121),(R Z6278 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4382,(R Z7168 u46 46),(R u1 Z392 1)⟩,⟨(R u27 Z1367 27),Z5035,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z5695 u124 124),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6526 u92 92),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z641,Z4629,(R Z7384 u46 46),Z641⟩,⟨Z1782,Z5178,Z1782,Z1782⟩,⟨Z2667,Z5781,Z2667,Z2667⟩,⟨Z3566,(R Z6760 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z908,(R Z4776 u78 78),(R Z7534 u95 95),Z908⟩,⟨Z1971,Z5302,Z1971,Z1971⟩,⟨(R u117 Z2782 117),Z5964,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3783,(R Z6890 u92 92),Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35237 ok35237)
