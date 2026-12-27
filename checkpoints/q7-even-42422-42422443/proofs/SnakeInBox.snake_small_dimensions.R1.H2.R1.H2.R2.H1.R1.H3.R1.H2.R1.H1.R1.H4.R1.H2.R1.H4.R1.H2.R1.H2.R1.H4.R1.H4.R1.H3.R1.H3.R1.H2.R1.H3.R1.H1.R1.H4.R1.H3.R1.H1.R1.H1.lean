import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s31407 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 8043744285419708792884) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 1022431475628900388) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 140747823611930) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3375481) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 963882476215320652) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629901) (lf 1022431477373730878) (lf 130306960629901) (lf 130306960629901)) (node (lf 141303419363537) (lf 8117396144929766834212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220629) (lf 13690830855) (lf 1220629) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 16107110512) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 140746883858444) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 1153049059767681072) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819062935) (lf 9371756731943835041836) (lf 12819062935) (lf 12819062935)) (node (lf 1126004372998013082) (lf 1022408384944848918) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585318752055590944) (lf 1153049057485979662) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3227927) (lf 1153042464174211142) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 12080578612) (lf 15637881001) (lf 15637881001)) (node (lf 1035945575395639430) (lf 1022438072832983078) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958115) (lf 140749299908640) (lf 1958115) (lf 1958115))) (node (node (lf 9887797121270329483268) (lf 126452897726469) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959783715651726) (lf 139651667968076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465229) (lf 1130517868967493702) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464106941382832) (lf 140751985213476) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14429642899) (lf 981902375571374166) (lf 14429642899) (lf 14429642899)) (node (lf 65425170178103) (lf 1022421578413490188) (lf 65425170178103) (lf 65425170178103)) (node (lf 119311374549144) (lf 8191291194421656813580) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056379) (lf 1044953873154637880) (lf 2056379) (lf 2056379))) (node (node (lf 1335331) (lf 9371927868729675431980) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 1022407285701640218) (lf 12819292335) (lf 12819292335)) (node (lf 107598678076771388835266596) (lf 8117396136133673811988) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 140753059381352) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3408225) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 9371909859828724056118) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 1044959919931719728) (lf 15638077641) (lf 15638077641)) (node (lf 16175177957) (lf 140750239547424) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 98965106835508) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 983118) (lf 16174686383) (lf 16174686383)) (node (lf 712787) (lf 140752723771472) (lf 712787) (lf 712787)) (node (lf 2007219) (lf 8191210143922015158310) (lf 2007219) (lf 2007219))) (node (node (lf 972878684850667668) (lf 15301640197) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135801968320663) (lf 1022408384407977998) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 990869989521358862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249059056) (lf 1044949469739221052) (lf 17249059056) (lf 17249059056))) (node (node (lf 125905692565667) (lf 100067235512366) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819308721) (lf 138000520839200) (lf 12819308721) (lf 12819308721)) (node (lf 9076870068535266394310) (lf 118757322391574) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260721))) (node (node (node (lf 1253511) (lf 3359083) (lf 1253511) (lf 1253511)) (node (lf 792728653582860428) (lf 963872580610670650) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51132727140421) (lf 140752723574840) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 122060286967840) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 12214919222) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 131956025983066) (lf 12148170915) (lf 12148170915)) (node (lf 1531287650483863572) (lf 140752723869788) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 958565) (lf 118759067451440) (lf 958565) (lf 958565))) (node (node (lf 14698373275) (lf 1144046255808168048) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289750265880) (lf 1022418280415428628) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523604047) (lf 972881982646632462) (lf 8523604047) (lf 8523604047)) (node (lf 3195149) (lf 8560226103384309628990) (lf 3195149) (lf 3195149))) (node (node (lf 88859811084653856798556166) (lf 126455514972206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 124809334456352) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 8117504223624242528278) (lf 66527500738601) (lf 66527500738601)) (lf 3391803)))) (node (node (node (node (lf 286727) (lf 3440973) (lf 286727) (lf 286727)) (node (lf 3825606697) (lf 9371927873127721943092) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 1044959919126413348) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007727) (lf 828752495148040224) (lf 1007727) (lf 1007727))) (node (node (lf 9597722763) (lf 3473785) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 117661435084876) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 999903577525436478) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856689) (lf 118758262145060) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147925139) (lf 126452897726542) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 16846094435) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 972868788372684812) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 999900278654730296) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966841499) (lf 9371765739143089799212) (lf 14966841499) (lf 14966841499)) (node (lf 1423171021246464044) (lf 1022424877619511318) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 843875) (lf 828743699054985236) (lf 843875) (lf 843875)) (node (lf 3162395) (lf 999917878491463760) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 837769594302578742) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 140754334040102) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 104457765879840) (lf 1859787) (lf 1859787))) (node (node (lf 13758505101) (lf 11543814188) (lf 13758505101) (lf 13758505101)) (node (lf 62125695688749) (lf 117655797940302) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583965257) (lf 1044959921408114758) (lf 7583965257) (lf 7583965257)) (node (lf 958515) (lf 7010555472807673069606) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 117656804851798) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 1130517865075179532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 140751985016844) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902398014) (lf 1153043562746331192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013838499) (lf 9371981911925203976236) (lf 12013838499) (lf 12013838499)) (node (lf 17114325167) (lf 1022431474957811738) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229092) (lf 999880487445430292) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260711))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 125356540198966) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 140754334122032) (lf 6107537483) (lf 6107537483)) (node (lf 15906676909) (lf 1044942872669356064) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 12080685108) (lf 5435957263) (lf 5435957263)) (node (lf 16174686381) (lf 981902374564741206) (lf 16174686381) (lf 16174686381)) (node (lf 14698602707) (lf 138003475005532) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 972891879862042662) (lf 2023603) (lf 2023603))) (node (node (lf 1270046982567772170) (lf 1080990363332509798) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9076626847213796245654) (lf 1022424877082640398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761947) (lf 1153011674090078222) (lf 761947) (lf 761947)) (node (lf 3260675) (lf 17181638716) (lf 3260675) (lf 3260675))) (node (node (lf 125906229469349) (lf 102266258800686) (lf 125906229469349) (lf 125906229469349)) (node (lf 12752191664) (lf 16844816416) (lf 12752191664) (lf 12752191664)) (node (lf 9076870067985174806694) (lf 8117315072439892623382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565))) (node (node (node (lf 1253509) (lf 3285391) (lf 1253509) (lf 1253509)) (node (lf 1062944631225090188) (lf 1144016568389845050) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 124808529051708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718439) (lf 140752253059104) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 963872583764852794) (lf 3422724115) (lf 3422724115)) (node (lf 12282388627) (lf 126459138850916) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907527) (lf 639588115048153100) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443539636) (lf 1153025970023153712) (lf 16443539636) (lf 16443539636))) (node (node (lf 14698111115) (lf 1106040) (lf 14698111115) (lf 14698111115)) (node (lf 12416639129) (lf 1022431474555158548) (lf 12416639129) (lf 12416639129)) (node (lf 69825364418639) (lf 8117459183229922230286) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 1044953873557291070) (lf 3162383) (lf 3162383))) (node (node (lf 127005338427555) (lf 1144009971320422446) (lf 127005338427555) (lf 127005338427555)) (node (lf 6778560579) (lf 127558583386144) (lf 6778560579) (lf 6778560579)) (node (lf 132506789404901) (lf 8191345243114743496726) (lf 132506789404901) (lf 132506789404901)) (lf 3522875)))) (node (node (node (node (lf 548883) (lf 3408207) (lf 548883) (lf 548883)) (node (lf 11879653543) (lf 9371972909123995729972) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768226848774) (lf 1130504672680280102) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 118758396182560) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155279) (lf 1026932873280389196) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 1022431477776384068) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419314385) (lf 1153025969217847332) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 47832446984211) (lf 8926462030) (lf 47832446984211) (lf 47832446984211)) (node (lf 1098979476296319140) (lf 1022401787203895308) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8191327264458147414166) (lf 1153022669072302092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264583272) (lf 972885284000137272) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966841487) (lf 102266124582956) (lf 14966841487) (lf 14966841487)) (node (lf 69823216705583) (lf 118757322940438) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 140747420729364) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 1153042464845299792) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 963870381587415094) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 936845486160740400) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 14496006176) (lf 1663147) (lf 1663147))) (node (node (lf 43433863553039) (lf 837765197262700590) (lf 43433863553039) (lf 43433863553039)) (node (lf 91882494582086001678942224) (lf 119854821228622) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178579089) (lf 138003206504528) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 8117396146029278461990) (lf 811091) (lf 811091))) (node (node (lf 3825410069) (lf 14362402902) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091751) (lf 1022439170599796748) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 1153003977508569102) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358887647) (lf 936856480001851452) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 139649520484396) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 1130525562596212762) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892455) (lf 1153029266679037972) (lf 1892455) (lf 1892455)) (lf 3457325))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 9371981917422762115126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 1022431476971077688) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 990900775847247904) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 837769595309211702) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 127558584303720) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 1044953871946678310) (lf 1859795) (lf 1859795))) (node (node (lf 1269907) (lf 15436128358) (lf 1269907) (lf 1269907)) (node (lf 31339772813337) (lf 124809066430478) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853197) (lf 8117360104038119899150) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 140752387293244) (lf 3383707) (lf 3383707))) (node (node (lf 8412526037914533249156) (lf 1035923578652573742) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17181376688) (lf 138001863180320) (lf 17181376688) (lf 17181376688)) (node (lf 57731273498697) (lf 8117396137233185439766) (lf 57731273498697) (lf 57731273498697)) (lf 3473719))) (node (node (node (lf 1384593) (lf 3457393) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 119859250413626) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114897932) (lf 16846094396) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454063665) (lf 1153012775078117412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 12482723847) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 15301804132) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 1153003977374351372) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147479) (lf 972891880533131312) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832328845) (lf 17046757502) (lf 14832328845) (lf 14832328845)) (node (lf 1531963) (lf 1022439171136667668) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 8560226076996030562318) (lf 17114587351) (lf 17114587351)) (node (lf 3326223) (lf 7674737355146901635140) (lf 3326223) (lf 3326223))) (node (node (lf 8486285992611741450374) (lf 7527109350565335220276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342723) (lf 1022408385884373028) (lf 112713432342723) (lf 112713432342723)) (node (lf 132506789388457) (lf 118757590827034) (lf 132506789388457) (lf 132506789388457)) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 9371981916323250487348) (lf 12416524453) (lf 12416524453)) (node (lf 963880284776317062) (lf 1022425978204897318) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941731) (lf 882802288551657504) (lf 1941731) (lf 1941731))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 126457528238156) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 1022439174357893188) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107210014928) (lf 1153030367264423972) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10256777044238889312262) (lf 638983) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1098979476296204436) (lf 1022408384273760268) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798001593970114710) (lf 1153025967607234572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 8117504242315940200504) (lf 1007707) (lf 1007707))) (node (node (lf 122058542629006) (lf 8043744281021662281772) (lf 122058542629006) (lf 122058542629006)) (node (lf 12819325111) (lf 1044959918186889238) (lf 12819325111) (lf 12819325111)) (node (lf 59930430971941) (lf 1153012774004375572) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178789) (lf 1044956074325377116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 1144014369366589494) (lf 11745452171) (lf 11745452171)) (node (lf 14027399365) (lf 124809066709040) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 936853181466918944) (lf 7584194605) (lf 7584194605))) (node (node (lf 96216999387275) (lf 11678048302) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702701) (lf 126451891093582) (lf 11879702701) (lf 11879702701)) (node (lf 131955422757008) (lf 1130525566220091472) (lf 131955422757008) (lf 131955422757008)) (node (lf 2023669) (lf 1044926379994873894) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 1035953267547095140) (lf 14563877015) (lf 14563877015)) (node (lf 105015642841255) (lf 140754333827084) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350171) (lf 882783596853854222) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445881521099733975230) (lf 140750776483900) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274378863047984037892) (lf 819750794927980590) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 137999715434528) (lf 12819292335) (lf 12819292335)) (node (lf 108203214782563847118798886) (lf 990910675210174484) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522863))) (node (node (node (lf 335889) (lf 3424615) (lf 335889) (lf 335889)) (node (lf 95119232770189) (lf 139650191573046) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1022438074040942648) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 118761215098912) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 1035927978779656246) (lf 11879456911) (lf 11879456911)) (node (lf 3691405347) (lf 139652339056726) (lf 3691405347) (lf 3691405347)) (node (lf 6241689621) (lf 17181925592) (lf 6241689621) (lf 6241689621)) (node (lf 2007157) (lf 8560118009296671146032) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 16107044869) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119897) (lf 137998641659924) (lf 66524279119897) (lf 66524279119897)) (node (lf 6376087631) (lf 936826793187835918) (lf 6376087631) (lf 6376087631)) (node (lf 3260681) (lf 1153030369009254462) (lf 3260681) (lf 3260681))) (node (node (lf 30239724216359) (lf 117659421818926) (lf 30239724216359) (lf 30239724216359)) (node (lf 13356277955) (lf 138002668584992) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 1153025968278323222) (lf 66528037642341) (lf 66528037642341)) (lf 3227961))) (node (node (node (lf 1646761) (lf 3391859) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 131953878499386) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 17181728828) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488242360368) (lf 8560081973902582349860) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403111059) (lf 1035940073541779532) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286613) (lf 9372026979807314968678) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 882782497342226444) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 999917876343980080) (lf 8523800631) (lf 8523800631))) (node (node (lf 14765211796) (lf 95669054717996) (lf 14765211796) (lf 14765211796)) (node (lf 94905178115550791936065562) (lf 1022401787874983958) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376005665) (lf 1044953870336065550) (lf 6376005665) (lf 6376005665)) (node (lf 3277077) (lf 1153035867104346182) (lf 3277077) (lf 3277077))) (node (node (lf 1384489) (lf 112162266251316) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 1022421580024102948) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 1153011674895384602) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 117659824472116) (lf 3288670245) (lf 3288670245)) (node (lf 47834058006599) (lf 936838890701586468) (lf 47834058006599) (lf 47834058006599)) (node (lf 893003) (lf 972891879056736282) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 3408249) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 112158239735884) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132676) (lf 118760007295038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419363505) (lf 8560118002699601379364) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3556974613) (lf 13691314252) (lf 3556974613) (lf 3556974613)) (node (lf 93091568025196665124454420) (lf 139654083887216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 738667308729532428) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 936849882932019256) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966546583) (lf 6863008545114027376684) (lf 14966546583) (lf 14966546583)) (node (lf 1126002723126591642) (lf 1022413882503069718) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193520221159456) (lf 1153003977911222292) (lf 193520221159456) (lf 193520221159456)) (node (lf 3277079) (lf 1153043563685855302) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1022439172344627238) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 101159096746016) (lf 2056431) (lf 2056431))) (node (node (lf 11610988683) (lf 1105925) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 981902372551442510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 124809066889286) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818463007429755056) (lf 1153043561404153892) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14429905047) (lf 1026938371845161046) (lf 14429905047) (lf 14429905047)) (node (lf 31339772698647) (lf 1022424876948422668) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564262040) (lf 1153035863212032012) (lf 14564262040) (lf 14564262040)) (node (lf 2089087) (lf 140751985377336) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 1564855) (lf 1022408385213284378) (lf 1564855) (lf 1564855)) (node (lf 134705812644005) (lf 1153022669609173012) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162407) (lf 1153043565162250332) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 8486484158687564480566) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638143177) (lf 140749300326448) (lf 15638143177) (lf 15638143177)) (node (lf 16175177933) (lf 891820483057057824) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140973581) (lf 1026919680147488820) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 139646433427534) (lf 11879686313) (lf 11879686313)) (node (lf 745555) (lf 140754334384208) (lf 745555) (lf 745555)) (node (lf 2056439) (lf 1153029267886997542) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 15301910628) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1022413881966198798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 999877188910317582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 140751447654460) (lf 3162371) (lf 3162371))) (node (node (lf 125906229436579) (lf 9371765740242601426990) (lf 125906229436579) (lf 125906229436579)) (node (lf 17248542905) (lf 124806918242336) (lf 17248542905) (lf 17248542905)) (node (lf 9076870068535266394278) (lf 990874387567869974) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309873))) (node (node (node (lf 1384583) (lf 3391851) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907620) (lf 981886979388588090) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928820162629) (lf 124807320944700) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 127557845188640) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 1144014369970962486) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 14630715482) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262308438036) (lf 1130531064717836382) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 7852564533) (lf 999895880608219184) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627475) (lf 983045) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 124804502355988) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232909938767) (lf 8117423154432903200782) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 1153035866567475262) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120682653817520134) (lf 9371981913024715604014) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161633475) (lf 138003473989664) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 8560226081394077073430) (lf 66528037642313) (lf 66528037642313)) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 8486529193584326639668) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 140752723410980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 90163980304416) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 119860458373196) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 1044959920871243838) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419347153) (lf 990882084149493796) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12147957909) (lf 131950321729614) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025301) (lf 1022395190134030348) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068439) (lf 1153012773467504652) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 140749836877880) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819030159) (lf 8043618180232095678508) (lf 12819030159) (lf 12819030159)) (node (lf 1564735) (lf 1022425977131155478) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 81367887249428) (lf 811075) (lf 811075)) (node (lf 3195163) (lf 1044953874765250640) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 102266795671606) (lf 3959775243) (lf 3959775243)) (node (lf 5436416069) (lf 1022418282294476848) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 107756703416352) (lf 1859755) (lf 1859755))) (node (node (lf 13758734477) (lf 1144008872278605868) (lf 13758734477) (lf 13758734477)) (node (lf 62125695672361) (lf 14362001486) (lf 62125695672361) (lf 62125695672361)) (node (lf 7583965201) (lf 140750776721478) (lf 7583965201) (lf 7583965201)) (node (lf 974947) (lf 8560081975002093977638) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 14362001413) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 118756651851788) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961290) (lf 1153049057351761932) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544365527102) (lf 936853181466918972) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11476983971) (lf 131952938975276) (lf 11476983971) (lf 11476983971)) (node (lf 2089151) (lf 1130517866014703642) (lf 2089151) (lf 2089151)) (node (lf 8707908163813707907236) (lf 140747420958740) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309863))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 59927477755949) (lf 9371972910223507357750) (lf 59927477755949) (lf 59927477755949)) (node (lf 6107553867) (lf 124806918275128) (lf 6107553867) (lf 6107553867)) (node (lf 15906480301) (lf 140750642249760) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 12080021511) (lf 2214731789) (lf 2214731789)) (node (lf 16174686377) (lf 119861129461846) (lf 16174686377) (lf 16174686377)) (node (lf 14430134467) (lf 124809469689950) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 8117504232420335550502) (lf 2056419) (lf 2056419))) (node (node (lf 1270064574753816586) (lf 1080990363466727526) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9076653869361651826838) (lf 1022425976594284558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 747675607495917582) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 999920069864292412) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 9371783754641110941742) (lf 125906229502117) (lf 125906229502117)) (node (lf 17181425848) (lf 124807320944672) (lf 17181425848) (lf 17181425848)) (node (lf 1908841) (lf 1153012774138593302) (lf 1908841) (lf 1908841)) (lf 3473717))) (node (node (node (lf 1384581) (lf 3375473) (lf 1384581) (lf 1384581)) (node (lf 1062946280693858444) (lf 8855401027962940342330) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827885064449117683724) (lf 138002668585020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 1044957166320730144) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 1035930177802911802) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 9371981942711529554020) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 972855594232954892) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 972885283463266352) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 17046683653) (lf 14698373275) (lf 14698373275)) (node (lf 12416622761) (lf 1130517865612050452) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 1153030365788028942) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211535) (lf 140751985426494) (lf 3211535) (lf 3211535))) (node (node (lf 127005875298467) (lf 139649654702126) (lf 127005875298467) (lf 127005875298467)) (node (lf 6778593349) (lf 138004279394336) (lf 6778593349) (lf 6778593349)) (node (lf 128108608659657) (lf 1153042460952985622) (lf 128108608659657) (lf 128108608659657)) (lf 3244349)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 8855473082258443518004) (lf 12416524455) (lf 12416524455)) (node (lf 118210990497987) (lf 124805710315558) (lf 118210990497987) (lf 118210990497987)) (node (lf 614443) (lf 999890383049900064) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 125358016593996) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232238784527) (lf 1130517868833275972) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419314353) (lf 7674728330355460833316) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10256632912558071889926) (lf 9060679758) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1098979476296319124) (lf 124803965255692) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571222) (lf 118756651532300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164280) (lf 1153029269094957112) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 104463940632718) (lf 9371783753541599313964) (lf 104463940632718) (lf 104463940632718)) (node (lf 69823216672815) (lf 124809066496022) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 7674584206371291693076) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 1153043564356943952) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3391835) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 981884780365332534) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 1022431476434206768) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 122052099407904) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961448974183116652550) (lf 918829990421299246) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11216124826914795126800) (lf 14630469710) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 131955422757064) (lf 990906273875329104) (lf 131955422757064) (lf 131955422757064)) (node (lf 811059) (lf 8560118003799113007142) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 1144031962157006934) (lf 3825475609) (lf 3825475609)) (node (lf 105015777091735) (lf 1130525561656688652) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825607806998102042) (lf 693632410088325134) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358756543) (lf 140750642249788) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528894275619) (lf 8412526041208705155118) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 1044959918455324698) (lf 12819325103) (lf 12819325103)) (node (lf 65427989127239) (lf 1153030366190682132) (lf 65427989127239) (lf 65427989127239)) (lf 3359023))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 131953610063926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1130517868027969592) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 999907975236206624) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 100064484245558) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 131955757547606) (lf 3691421747) (lf 3691421747)) (node (lf 981902380672499858) (lf 17181638755) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859763) (lf 140751985229862) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 15436144742) (lf 1269899) (lf 1269899)) (node (lf 66524279136309) (lf 1044959917650018318) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832845004) (lf 1153018271159943182) (lf 14832845004) (lf 14832845004)) (node (lf 3178761) (lf 140753058463804) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113556504708) (lf 1080959575597367342) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 124807857881120) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 1153022669743390742) (lf 66528037642343) (lf 66528037642343)) (lf 3522871))) (node (node (node (lf 1646737) (lf 3482023) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 125356808634426) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 124809468690492) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992464) (lf 6789194542823244169252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579221) (lf 1144039658134372452) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248573974) (lf 693631310576697356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 8117504237917893689392) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832279693) (lf 6641611587432091074604) (lf 14832279693) (lf 14832279693)) (node (lf 34638710399003) (lf 1130525562193559572) (lf 34638710399003) (lf 34638710399003)) (node (lf 139652943790294) (lf 1153035863346249742) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178773) (lf 1153035866970128452) (lf 3178773) (lf 3178773))) (node (node (lf 8486322021408760414342) (lf 8412553066105004310580) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840311491) (lf 1022413883442593828) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080992019110461640) (lf 990876586591125530) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 1080962874669400116) (lf 15637749925) (lf 15637749925)) (node (lf 1035937878814244998) (lf 1022431475763118118) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 936845484885409824) (lf 2056429) (lf 2056429))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 131955086458956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644899552838074382) (lf 1130525565414785092) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818464107210014896) (lf 972891879727824932) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282175639) (lf 1105998) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 1022413881831981068) (lf 1499191) (lf 1499191)) (node (lf 14564376776) (lf 972885281047347212) (lf 14564376776) (lf 14564376776)) (node (lf 1007675) (lf 1153035866164822072) (lf 1007675) (lf 1007675))) (node (node (lf 122058542596238) (lf 117659287601196) (lf 122058542596238) (lf 122058542596238)) (node (lf 12819325103) (lf 140754333909014) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 1153018271562596372) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 140752254074972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155205) (lf 3539291) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 8486466144289054965814) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 1022438073504071728) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 118760006991904) (lf 7315693645) (lf 7315693645))) (node (node (lf 11745239183) (lf 1144009971790233646) (lf 11745239183) (lf 11745239183)) (node (lf 132503030849709) (lf 15435874382) (lf 132503030849709) (lf 132503030849709)) (node (lf 131955422724240) (lf 1044959922079203408) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056437) (lf 140748628918310) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 1035953265466703879) (lf 12416393365) (lf 12416393365)) (node (lf 105015642742935) (lf 1022399588314824718) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 891790796242812942) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099197104318) (lf 118761215098940) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274414891845003001860) (lf 7896026214343152943150) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551833775) (lf 124805710135328) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214782563297027211302) (lf 999917874464931860) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178801))) (node (node (node (lf 598033) (lf 3457383) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 918836583800078394) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 1130525564609478712) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 999913472794427424) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 100064484589622) (lf 14026940559) (lf 14026940559)) (node (lf 3959840787) (lf 8486529214475047567450) (lf 3959840787) (lf 3959840787)) (node (lf 1531287651155066948) (lf 1022439175968505948) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 8121131109) (lf 1153022671488221232) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111123) (lf 16107217008) (lf 14698111123) (lf 14698111123)) (node (lf 11511025036863824265240) (lf 1022407285298987028) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523604059) (lf 118756785750030) (lf 8523604059) (lf 8523604059)) (node (lf 3293449) (lf 972891881472655422) (lf 3293449) (lf 3293449))) (node (node (lf 30239724199971) (lf 119858445107246) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624713411) (lf 14496325664) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 1153029266813255702) (lf 62129454227529) (lf 62129454227529)) (lf 3277113))) (node (node (node (lf 7379454317793767374980) (lf 3424627) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91276186993368266130636814) (lf 12483231802) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301325) (lf 17181925436) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312604388730732592) (lf 1153018272636338212) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013723795) (lf 112159246712908) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 15436021862) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 891789696731185164) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 140751985311792) (lf 7986798679) (lf 7986798679))) (node (node (lf 14765211788) (lf 9371729710346070769708) (lf 14765211788) (lf 14765211788)) (node (lf 94905178124557991190806554) (lf 124804636344342) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241787937) (lf 140751985033230) (lf 6241787937) (lf 6241787937)) (node (lf 3293461) (lf 990910678565617734) (lf 3293461) (lf 3293461))) (node (node (lf 2751782949) (lf 9371864822732938641460) (lf 2751782949) (lf 2751782949)) (node (lf 1026930679425286276) (lf 1022424878559035428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110232232) (lf 1153012774407028762) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3293509))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 548869) (lf 548869)) (node (lf 3825541157) (lf 9371909858729212428340) (lf 3825541157) (lf 3825541157)) (node (lf 56630151028807) (lf 124809066610724) (lf 56630151028807) (lf 56630151028807)) (node (lf 892971) (lf 1153035864151556122) (lf 892971) (lf 892971))) (node (node (lf 2885804043) (lf 3424633) (lf 2885804043) (lf 2885804043)) (node (lf 97318524510375) (lf 13690847308) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117504253868195217548) (lf 124809066823742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191877809) (lf 1153022670682914852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182836929063844724740) (lf 117656804573262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 17046683768) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631447) (lf 972867688861040652) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783927) (lf 118759604322360) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819062927) (lf 8855256905078282829868) (lf 12819062927) (lf 12819062927)) (node (lf 9224227823600260169882) (lf 1022418280549646358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 1153006176934510612) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 1153049061244076102) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 7527109351664846848054) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 1044959919260631078) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 118759604289568) (lf 1958091) (lf 1958091))) (node (node (lf 13758472331) (lf 918828890909671468) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 1026938369496236110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965263) (lf 1022438074980466758) (lf 7583965263) (lf 7583965263)) (node (lf 958563) (lf 1153049058962374692) (lf 958563) (lf 958563))) (node (node (lf 7896026202252887867526) (lf 1035945571099918422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 1022425976460066828) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 990910674673303564) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 8191345261806441168952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11208532131) (lf 9371972904725949218860) (lf 11208532131) (lf 11208532131)) (node (lf 17114325175) (lf 124804905009178) (lf 17114325175) (lf 17114325175)) (node (lf 128108474179749) (lf 936830091722719252) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211559) (lf 1153049062720471132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 122887) (lf 3473761) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 119858981978166) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 140752723509296) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 990899676335603744) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731791) (lf 1035926879402246196) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833321) (lf 17046683726) (lf 132503030833321) (lf 132503030833321)) (node (lf 680003) (lf 120960775381084) (lf 680003) (lf 680003)) (node (lf 2023651) (lf 972886382303821862) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 15301640199) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925158) (lf 1022418280012775438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 140747018076174) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 120960775323708) (lf 3195139) (lf 3195139))) (node (node (lf 99517413531813) (lf 7896044228741662457902) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248542897) (lf 138001057775648) (lf 17248542897) (lf 17248542897)) (node (lf 8781695141208057757862) (lf 140747554947094) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375413))) (node (node (node (lf 1646727) (lf 3457387) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 1080966172667134010) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 124807723647036) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 17181638688) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675923) (lf 102263507501114) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 1144034160576233562) (lf 12550856883) (lf 12550856883)) (node (lf 1531287651154952212) (lf 140754334498910) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 958517) (lf 140749300006960) (lf 958517) (lf 958517))) (node (node (lf 14698111123) (lf 1089656) (lf 14698111123) (lf 14698111123)) (node (lf 12416639157) (lf 1022424877485293588) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 1153025967741452302) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 990910678028746814) (lf 3260685) (lf 3260685))) (node (node (lf 127005338443943) (lf 131953073193006) (lf 127005338443943) (lf 127005338443943)) (node (lf 8338874188302428700867) (lf 124809468690464) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 1153035863883120662) (lf 66528037642281) (lf 66528037642281)) (lf 3473723)))) (node (node (node (node (lf 286731) (lf 3490125) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 8855464075059188760628) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 1022413883576811558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 140748494503968) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 8486529206778466173004) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 140754334236734) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419347121) (lf 140748494700580) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 810731505810817156) (lf 131948912164871) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 1022398488668962828) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 972874285930905612) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050110474928310) (lf 972881985465204792) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14966513807) (lf 8855274919476792344620) (lf 14966513807) (lf 14966513807)) (node (lf 34638576148527) (lf 1022431474689376278) (lf 34638576148527) (lf 34638576148527)) (node (lf 811043) (lf 118757188173844) (lf 811043) (lf 811043)) (node (lf 3244315) (lf 140751985573968) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 9371783759039157452854) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 124806381404208) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 108856349261856) (lf 2056395) (lf 2056395))) (node (node (lf 7527046280383705464964) (lf 1144008872412823596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 1144031961552699470) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 118761215254608) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 1153018272770555942) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 14362386518) (lf 3825410071) (lf 3825410071)) (node (lf 101717107957927) (lf 124809066414092) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1153002877996924942) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457101795695841518534718) (lf 999903577189630012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013854883) (lf 11543707692) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309487) (lf 118757591375898) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003056068993060733092) (lf 1153025968144105492) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375405))) (node (node (node (lf 1171591) (lf 3391845) (lf 1171591) (lf 1171591)) (node (lf 33538124849165) (lf 1035927977907241014) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107521035) (lf 1022421581366280248) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 936857579513495584) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 1144013269854748677) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 9371927891819419615318) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 138003609223262) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 8560226090190170095654) (lf 2056403) (lf 2056403))) (node (node (lf 1270064576834265106) (lf 126452763656294) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9076653868811560468630) (lf 1022431474152505358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869901) (lf 972868788506902542) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 140752253059132) (lf 3514795) (lf 3514795))) (node (node (lf 6641602578041397330052) (lf 112161863598126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17181425840) (lf 138001460477984) (lf 17181425840) (lf 17181425840)) (node (lf 62129454243941) (lf 1153018271696814102) (lf 62129454243941) (lf 62129454243941)) (lf 3408183))) (node (node (node (lf 1646725) (lf 3408241) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 14496325692) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718383) (lf 140752387293216) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 12482723845) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 131956697071716) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672326) (lf 1152999579327774732) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523817079) (lf 1153029268558086192) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094669) (lf 17046741118) (lf 10403094669) (lf 10403094669)) (node (lf 12416622745) (lf 124809066479636) (lf 12416622745) (lf 12416622745)) (node (lf 14967070935) (lf 972891878251429902) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 8191345265104976052286) (lf 3244303) (lf 3244303))) (node (node (lf 127005875364007) (lf 8486322028001467220020) (lf 127005875364007) (lf 127005875364007)) (node (lf 6778626117) (lf 17181728800) (lf 6778626117) (lf 6778626117)) (node (lf 132506789404873) (lf 1153049058022850582) (lf 132506789404873) (lf 132506789404873)) (lf 3309885)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 1035926878395613236) (lf 15637749927) (lf 15637749927)) (node (lf 127008023060679) (lf 1022421580158320678) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 140748628738080) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 8855473095452583051340) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104501263) (lf 124809066872900) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789224625) (lf 972885282657959972) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256777027746147745798) (lf 638981) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 137998104789004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 140746884087820) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583224) (lf 1153030368606601272) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 122056126677134) (lf 112161729380396) (lf 122056126677134) (lf 122056126677134)) (node (lf 1432179320012849198) (lf 1022438071759241238) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1859747) (lf 8117306064141126238228) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 1153049061915164752) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 1035927976699084854) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 936845487771353136) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 127550328635424) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593089371192508422) (lf 95666571952174) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11216124826914795094032) (lf 1144034160575987790) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912656949392) (lf 1022438075651555408) (lf 114912656949392) (lf 114912656949392)) (node (lf 679987) (lf 936839987327369254) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 14630821978) (lf 10268893333) (lf 10268893333)) (node (lf 101717107859607) (lf 1044959917515800588) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350227) (lf 1153006176531857422) (lf 122610379350227) (lf 122610379350227)) (node (lf 9445881521099734106334) (lf 936857579513495612) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894341157) (lf 98967723868206) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866543) (lf 140754333941786) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 972891878654083092) (lf 57731273252903) (lf 57731273252903)) (lf 3408175))) (node (node (node (lf 139271) (lf 3359079) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 12214796342) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 118759604641848) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 1044943972181000224) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219409) (lf 100064618463286) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 14362280022) (lf 3959857203) (lf 3959857203)) (node (lf 6241804357) (lf 17181728984) (lf 6241804357) (lf 6241804357)) (node (lf 1728691) (lf 1153042462026727462) (lf 1728691) (lf 1728691))) (node (node (lf 1532059) (lf 1144040758115811430) (lf 1532059) (lf 1532059)) (node (lf 66524279136297) (lf 140754333843470) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 972878684111699982) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 972886383914434622) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113757855876) (lf 11677581358) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4765294659) (lf 138001997414432) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 140747555176470) (lf 66527500755017) (lf 66527500755017)) (lf 3178809))) (node (node (node (lf 1384601) (lf 3506545) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 9371972912422530613306) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849485) (lf 138003608223804) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510992432) (lf 792723698397610020) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 1026932874152804428) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 139653278580836) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038389123694614) (lf 1153006176397639692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 1153035865627951152) (lf 8523800679) (lf 8523800679))) (node (node (lf 10335977612) (lf 6715398563727063498796) (lf 10335977612) (lf 10335977612)) (node (lf 33539064487963) (lf 1044959918052671508) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376104017) (lf 990910674807521294) (lf 6376104017) (lf 6376104017)) (node (lf 3195157) (lf 990910678431400004) (lf 3195157) (lf 3195157))) (node (node (lf 8486322024707362447494) (lf 102266661453876) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 125907840344261) (lf 1022418281489170468) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992019110461608) (lf 999883785980084250) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 131953475846196) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 118758396682278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 118759067353120) (lf 1941707) (lf 1941707))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 9372026965513663807564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1044959921273897028) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 1153035864822644772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429659287) (lf 139646903238734) (lf 14429659287) (lf 14429659287)) (node (lf 34638441930791) (lf 1022418279878557708) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311374549144) (lf 1153030365653811212) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089211) (lf 990910677626093624) (lf 2089211) (lf 2089211))) (node (node (lf 999903581216882830) (lf 9371909854331165917228) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1564859) (lf 124804904779802) (lf 1564859) (lf 1564859)) (node (lf 107598678076773038304280644) (lf 7674674278363839266836) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 1044957173837004894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 8855401025763917086774) (lf 12550758539) (lf 12550758539)) (node (lf 15638012101) (lf 1022439173015715888) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 990896377800671264) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745222795) (lf 1144009971924451374) (lf 11745222795) (lf 11745222795)) (node (lf 11879702697) (lf 131949449314382) (lf 11879702697) (lf 11879702697)) (node (lf 1080978823225868432) (lf 1130531063778312272) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007267) (lf 972881984257245222) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 1035953267681312868) (lf 14563877013) (lf 14563877013)) (node (lf 135802505322663) (lf 124804099473422) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675210) (lf 936826793187606542) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9408965512754617893054) (lf 990906273405468732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517145063587) (lf 8043600166933097791534) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325175) (lf 137999849668640) (lf 17114325175) (lf 17114325175)) (node (lf 131407277777063) (lf 140751985082388) (lf 131407277777063) (lf 131407277777063)) (lf 3211569))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 8855355991966666555450) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921869) (lf 1044959920468590648) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 140751447654432) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456909) (lf 12214255621) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 125358956118106) (lf 12282405043) (lf 12282405043)) (node (lf 1531274456344330260) (lf 1130525567025397852) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 991349) (lf 855780690384879664) (lf 991349) (lf 991349))) (node (node (lf 12550627467) (lf 16107044871) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289750364184) (lf 1022408384810631188) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6376054863) (lf 999877188910546958) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 8117504245614475083838) (lf 3326217) (lf 3326217))) (node (node (lf 56628540203047) (lf 125356003328046) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 15235481632) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 972886381230080022) (lf 62129454227497) (lf 62129454227497)) (lf 3309881))) (node (node (node (lf 1138699) (lf 3506547) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 1144016568390189114) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 1022424880303865918) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419363561) (lf 828752495416639524) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 13690830853) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 1144040757646000230) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 118756651302924) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 1153042462697816112) (lf 7986798647) (lf 7986798647))) (node (node (lf 14765162636) (lf 6862999537914772619308) (lf 14765162636) (lf 14765162636)) (node (lf 1126004372998078634) (lf 137998775877654) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520355475536) (lf 1153042460416114702) (lf 193520355475536) (lf 193520355475536)) (node (lf 3162391) (lf 999917877820375110) (lf 3162391) (lf 3162391))) (node (node (lf 3288670247) (lf 12080234548) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878448541828) (lf 1022425978070679588) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080992018976014504) (lf 1153018271965249562) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 119858847760436) (lf 7046766629) (lf 7046766629)) (node (lf 56630687899719) (lf 1022438072698765348) (lf 56630687899719) (lf 56630687899719)) (node (lf 909411) (lf 140751985131546) (lf 909411) (lf 909411))) (node (node (lf 5033385995) (lf 3449251) (lf 5033385995) (lf 5033385995)) (node (lf 105015240155307) (lf 1144026463994495052) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707800064226900869260) (lf 1022438074443595838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419347177) (lf 936838887815741476) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268876947) (lf 126450682937351) (lf 10268876947) (lf 10268876947)) (node (lf 99517816152213) (lf 124807724097604) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1153011673955860492) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 990893079265771576) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966546575) (lf 100067101294636) (lf 14966546575) (lf 14966546575)) (node (lf 33539064504365) (lf 124804636573718) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 738671705165398036) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 990910679236706384) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 8043618185729653817398) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 140752723427366) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 140749836845088) (lf 1958059) (lf 1958059))) (node (node (lf 11611021453) (lf 1035922479140667399) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 1080981565829988430) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 1130525565549002822) (lf 7583965261) (lf 7583965261)) (node (lf 958547) (lf 6789194543922755797030) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 117656670634070) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 1022431474018287628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52233044189211) (lf 999917873928060940) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529086) (lf 1153042463234687032) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476967587) (lf 126455380754476) (lf 11476967587) (lf 11476967587)) (node (lf 1564847) (lf 1022424877887946778) (lf 1564847) (lf 1564847)) (node (lf 9003074085041039229124) (lf 990873288056471572) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 1153049062854688862) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 8486529194683838267446) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 140749300523056) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 999906875724562464) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 12080021509) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 8855419057754612645974) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 124809335472220) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1153030367398641702) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707979) (lf 15301927012) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076653869361651925142) (lf 124804099702798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 7674584203072756809742) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 122060286967868) (lf 3227907) (lf 3227907))) (node (node (lf 125905692598437) (lf 837765196256067630) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248493745) (lf 15234203680) (lf 17248493745) (lf 17248493745)) (node (lf 9076843046387410583718) (lf 1153011674626949142) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391797))) (node (node (node (lf 1187973) (lf 3506539) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907596) (lf 12482887738) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114947140) (lf 124807857881148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194287) (lf 999920069864292384) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 102263641718842) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 139652607492186) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 140753059471464) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 972881984928333872) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627467) (lf 983047) (lf 12550627467) (lf 12550627467)) (node (lf 12416639145) (lf 1022425976996937748) (lf 12416639145) (lf 12416639145)) (node (lf 69825364451407) (lf 972886380693209102) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326221) (lf 999917877283504190) (lf 3326221) (lf 3326221))) (node (node (lf 127005875314855) (lf 11677925422) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 138003608223776) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 140751985098774) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506491)))) (node (node (node (node (lf 286739) (lf 3359055) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 1026919679140855860) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 1022418281623388198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 91263491948576) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 8855464088253328293964) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232238784583) (lf 1022425980218163268) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057660081) (lf 7674701308757696561188) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 131950455947342) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 1022399588180606988) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571270) (lf 1153018271025725452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 8117423177522647384120) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14966841495) (lf 837764096744439852) (lf 14966841495) (lf 14966841495)) (node (lf 69823216705591) (lf 1130517865746268182) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 999880487445200916) (lf 1876195) (lf 1876195)) (node (lf 3277083) (lf 8191345275000580702288) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 112162400469046) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 1022424879364341808) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 114354578489376) (lf 2056363) (lf 2056363))) (node (node (lf 1171471) (lf 819750798753185838) (lf 1171471) (lf 1171471)) (node (lf 11215841098488869093392) (lf 1080983764853276750) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579145) (lf 124809066971216) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 972878685722312742) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 14362001415) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957911) (lf 1022438071088152588) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 7305586271203111387150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304358953183) (lf 140750239547452) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8338730055520019054755) (lf 1144008871808794668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325111) (lf 124809066528794) (lf 12819325111) (lf 12819325111)) (node (lf 9003074083391570215076) (lf 7674728321559367811092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440941))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 126456051843126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 1022424879901212728) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 118760543928352) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 1144013270459334708) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 125358687682646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569923) (lf 127557845188707) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 1153035864956862502) (lf 2056371) (lf 2056371))) (node (node (lf 1270064576834265098) (lf 15435874309) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1515577) (lf 1130517865209397262) (lf 1515577) (lf 1515577)) (node (lf 761933) (lf 1153012773601722382) (lf 761933) (lf 761933)) (node (lf 3547567) (lf 1044957166320730172) (lf 3547567) (lf 3547567))) (node (node (lf 8412490009117514285188) (lf 963865983540903982) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750240546992) (lf 124807723647008) (lf 140750240546992) (lf 140750240546992)) (node (lf 66527500755045) (lf 972878684648570902) (lf 66527500755045) (lf 66527500755045)) (lf 3424567))) (node (node (node (lf 1253521) (lf 3441009) (lf 1253521) (lf 1253521)) (node (lf 26941189349391) (lf 9371909862027747311674) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939107644646129676) (lf 15235481660) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974385) (lf 140753058463776) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 12483338298) (lf 3422740499) (lf 3422740499)) (node (lf 6863008549520194945170) (lf 9372026978707803340900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248672278) (lf 1153002877862707212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147495) (lf 1153030368069730352) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832328853) (lf 17046683655) (lf 14832328853) (lf 14832328853)) (node (lf 833265998702641304) (lf 1022438071625023508) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17114587355) (lf 8117504219226196017166) (lf 17114587355) (lf 17114587355)) (node (lf 3260687) (lf 1153043563148984382) (lf 3260687) (lf 3260687))) (node (node (lf 6715398561535624495238) (lf 100067638165556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 17181925408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 882790193923620890) (lf 132506789388489) (lf 132506789388489)) (lf 3162431)))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 126455917625396) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 1022424878693253158) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 96761050169376) (lf 1958125) (lf 1958125))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 1035940072535146572) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 1022438074846249028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419117745) (lf 1153029267752779812) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 84023517546404981246148614) (lf 1089614) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098977826827436180) (lf 1022407284762116108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061472918) (lf 972881982512414732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 972891881070002232) (lf 1040507) (lf 1040507))) (node (node (lf 122058542629014) (lf 11543363628) (lf 122058542629014) (lf 122058542629014)) (node (lf 1432213954964701230) (lf 1130525562327777302) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1876069) (lf 1153011674492731412) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 999920078051590236) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3473755) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 12214452278) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 118759067770928) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 17180360736) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593105863934074886) (lf 11678031918) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11216124826914660876304) (lf 15301640270) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080978823225868432) (lf 1130524466708447312) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111830139851395718072385586) (lf 999890383050080294) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393367) (lf 14630838362) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669463) (lf 140752723214348) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350219) (lf 78069352366094) (lf 122610379350219) (lf 122610379350219)) (node (lf 9445881521099734106302) (lf 999907975236206652) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88253503491431971867082756) (lf 9371756733043346669614) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 124805575901216) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 1153035863748902932) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327))) (node (node (node (lf 204817) (lf 3408231) (lf 204817) (lf 204817)) (node (lf 97318390292621) (lf 1144014369366933558) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 124809066774584) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 140750776483872) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 963870384741597238) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 1144031961552978006) (lf 3959873587) (lf 3959873587)) (node (lf 5570600981) (lf 17181638779) (lf 5570600981) (lf 5570600981)) (node (lf 9224480056518695862450) (lf 1153049059096592422) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1794203) (lf 1144040758250029158) (lf 1794203) (lf 1794203)) (node (lf 66524279136281) (lf 124804502126612) (lf 66524279136281) (lf 66524279136281)) (node (lf 6376087639) (lf 1153022669206519822) (lf 6376087639) (lf 6376087639)) (node (lf 3227913) (lf 8117459209618201296958) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 8855401021365870575662) (lf 1368103) (lf 1368103)) (node (lf 97322144410151951708749891) (lf 124808529051680) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500754985) (lf 8117423158830949711894) (lf 66527500754985) (lf 66527500754985)) (lf 3211577))) (node (node (node (lf 1646745) (lf 3359091) (lf 1646745) (lf 1646745)) (node (lf 34637770743823) (lf 126456320278586) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510062301381) (lf 127558583386172) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510795824) (lf 972874287541518372) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 1026932874287022156) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 131956831289446) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110882003) (lf 76969840738316) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 990910677089222704) (lf 8523800663) (lf 8523800663))) (node (node (lf 120956615032972) (lf 6862972516317008347180) (lf 120956615032972) (lf 120956615032972)) (node (lf 94905178124558541550665770) (lf 140752723279892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376103969) (lf 999917874062278670) (lf 6376103969) (lf 6376103969)) (node (lf 3227925) (lf 999917877686157380) (lf 3227925) (lf 3227925))) (node (node (lf 8486322024707295297670) (lf 9371783757939645825076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 918844288368394372) (lf 124805576097828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8855486620552901755048) (lf 140747823382554) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359043)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 9372026952319524274228) (lf 15637815465) (lf 15637815465)) (node (lf 1035945575462789254) (lf 124809066627110) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941675) (lf 999895880608120864) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 13691191372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523156041) (lf 140752723673156) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445818464107209818288) (lf 990910676283916324) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282159251) (lf 139647037456462) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930775) (lf 124803965485068) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564376728) (lf 972891878117212172) (lf 14564376728) (lf 14564376728)) (node (lf 2056411) (lf 999917876880851000) (lf 2056411) (lf 2056411))) (node (node (lf 158331889188880) (lf 119858310889516) (lf 158331889188880) (lf 158331889188880)) (node (lf 17114325179) (lf 137999044313114) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 972878684514353172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260709) (lf 140752388292702) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3375457) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 117659958689846) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564335817) (lf 1130525564072607792) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 999903577189629984) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 819754097288069172) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702673) (lf 16107044942) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 140751447810128) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 8117423167627042734118) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 1080989263955099748) (lf 14564139161) (lf 14564139161)) (node (lf 135802505322647) (lf 1022407284896333838) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029675162) (lf 118756785520654) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249067249) (lf 999913472794427452) (lf 17249067249) (lf 17249067249))) (node (node (lf 99517413499043) (lf 819750797746552878) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 124806381305888) (lf 17114325167) (lf 17114325167)) (node (lf 128108608413863) (lf 1153006177068728342) (lf 128108608413863) (lf 128108608413863)) (lf 3244337))) (node (node (node (lf 1187975) (lf 3309929) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 112162668904506) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 140749837197368) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 120960775323680) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 12214902838) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 126458467762266) (lf 12550840499) (lf 12550840499)) (node (lf 1531287651155066900) (lf 1044959922884509788) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 8121131061) (lf 936845484885508144) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698111115) (lf 16107233392) (lf 14698111115) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 1022413882368851988) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8523604055) (lf 140747018305550) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 8191291221909447508030) (lf 3178765) (lf 3178765))) (node (node (lf 88858040197222780681601030) (lf 9371972905825460846638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624729795) (lf 16846094368) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 1153030366324899862) (lf 66527500738633) (lf 66527500738633)) (lf 3359035))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 139650460008506) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 1022425979815510078) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192074417) (lf 7674674287159932289060) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 13691297868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 139653412798566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 999876089398689804) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 1153043562209460272) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111055) (lf 98967589650476) (lf 10403111055) (lf 10403111055)) (node (lf 1126004372998078618) (lf 1022407285433204758) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193520355475488) (lf 1153043559927758862) (lf 193520355475488) (lf 193520355475488)) (node (lf 3211543) (lf 140751985492038) (lf 3211543) (lf 3211543))) (node (node (lf 3825541159) (lf 1144013269854961716) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878649892996) (lf 936838889090973732) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909421) (lf 1153022670011826202) (lf 909421) (lf 909421)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p31407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204a428c87310a143fe32b85b69037206c43487968eaf21fc3ab805c9033206402e50d580ba43540db50fd826e01ea87dc28b03e143b627d850103351df6446877c90f3224443c86b6a1bf2e6c1918c28a00743b43c04775911e1dd23b0c76120060ada566d0e10ea92ad60728114955b1c7455a85570ab2156c5564ab58e3e1c7486f8acd0aba2ad287cc5490a9e2a2a87bc19f203f407c3b050f58726272286dca2b21b62962879c2d505ae27ba878c8990f9f221c3e750ef8dc621ee443887b0d6d1f1e44887c68ed322343b450ed90fe1e52866d0cd21d72b9c562856315b143a642d87e4a1cf0e3452c50e58df613b481e85b6a1c7156456250e1911e1d82866d0df0aca433286fcacb0ad22aca86ec38f21b70e444e050d98ec2223c3bf4aa58aca159c55250d7903a137a86ac79b0ea920663ab887f1031434e02682a48f3b21fc3ce50d181b601ea867c13f00f543362b38aaaa1970b34165807aa193199c15050c7825a13ba862c4c907c21062861d0a50a8618cc26884cf0466430611780309f8305547e050bf85da0bac82f50698e3a19b483450bd8e3a1c043348736908f1c6c1c788468e971d2c418482b910e20aa85dc849102d42e6070807aa16f1fd43f450b585720a72859c2b9079942c615c82a0a15f1f4442dc87310b540e630a90390fc940ce38d838f20651c9e38b87270d5e0dda856c4c70aae14aa855c80711222102854c161210d203e44a880ea07f162481f50a78dea195c39250a58c521b442a150a3881216da850c72105ca0e641c2509f887a01ea84ec5910cc618ca7d8c49d0b961a621c1c7211f5e0e0c7d882eb05da418a3c4c88d0f11426e3cb87598eb201727d7c7210c6208ec11e8fae8fb321fc3ec509982aa421a3eec83d0fb9425e26384eea12b190c34c50938ca21c92848c6670d3d21964328614a11f199439a508d8cce0a72845c7030e69418639086d505d60bb48308544a113128c33b50878e4208dc1cd8380a10b08dc319508382aa147a836d06d105541fe325907ea10308c483fc0ab04cd41f644a88308e571c5c395507b8cba1caa83cc6650e7541de3a5880e908f1be4394474d8e9a211a28fc72105ca0ebc1bf451b8a3601dc28f50758e420edc39e50738e420e0a838c72102d6414228bc86b0ced144628b86c70a2141be32f87170df20e4c393506d910e2262835c7170dea195c39345bb8b1216ea834c3b50e6d419e1dd8736a0cb085410785a890c716442ca81f090c33edc39247518ea2218430a47b58c2a09f443188910f6920e63a68838a0af1c8482b4833912220ca831c45720c31154018505f88a6113c018505d8e4a12e625c8832a0b7129433b4fd78e423f5a81ac64b206941662528672a0af05641c15055a08a2262829c5930b2a00c2828c4c90ada1512827c6f70ad21c92405c8731015410e449886a8f6718e482186750f662254435504d89861534295504b8ca2412638b87268f731c2c09183468e9f1d3c3dc504787160f22822c88710b1410e11282a904f94106313861704c50df6313862306f93ed67da8614a07f10242dd503d90b621cc416503b8e5a4096812827ca07321cc43250378592098a81ac0ab04d140ce16b8376a0631814309867704de1262817c22905ae0dea816c4c90e1615b409185188e4b1c5c392502b9062225440250298876148a3dbc8730f6d409e38b822907220a0c39690258f6e21cc44d502381e204321b0c36100ba1f6c3acc8690eb116f61ec841a851f01442de828f03e10c6601f820f034a0742187c30f0d820c62810c05104220a2c0f7501f911e1e4a0a7c4c90a7d05360a7800b02994076065819ea03703dc07a86d6a0330b7c1be501785ba0d1a7d5c7091f5540560998d3e89fb1b2436a850e89ef13dc27e86d6a02700f409d807aa00316fc21b9000a02306940e781cd0dce0c4a807c1a5039d4036029900c9cab084410782629c93403c72a84251c91403e214842d1c8540361ef8418a01710c42198482a0131c841188632a00301448004001801a000410281b6a00f08b4325900588a218ca801c88f0f7940060f9802f08393ffe21984ba9ffb164438e87010dad3fee22086910bf51e6e447879a8033014400c4ff9841e01440d281f29fef0a2c7fa401983e6006403d4ff580a208440fa47ff911a1ffa7f9c66d07521cda7f8c44100f53fbe43d88870fc53f861ce8fe09fdb01bc28e4feb901a18543a6886682d31304276416582ca05a40184fe989921c7c2a2845508351f7e44a87de9fcf1c5c16b86f906f63f343934fe59fa215f23a5c895107d12e63a58896896712cc03984b89fc71284223846c9f5b3eb42a24fe18e423f027e4c5870dc618f47e44fdf85be0c5a7eec72102aa0e747e04fdb832e0a440ca45a78b1e169a7ecc71f08a2150a7ebc15506fd3f5609181969fa71c5c32e844b0e4a1ab42954fd1912620fa7e7c3f300613f3644b87e191221f827e5c2d506ed3f260da85a09f8f12842be4fc58e420df27e1c43d0bf53f0611883809f7f0d4c38a4fbd8e2e1ca444b874b1066112431f8fb90d6214aa7ddc8810e293ee638b865f044a1c9c7dbc615112e3ed64488862912722544494fb38e9a22727d8c5430daa0e0a7d7c5431f5b133c26880309f57164433581ed0b913ea6382873c8beb15742238409092d17ce2f980790be9) (ReplayFast.packedGroup 6 0x17fc39251a5912614ac3058724a3470fb431d91a18dc2130426d8823103a2144400859d09da467e2e584010b81467641c852ca337058483951958b82171c30b866b20ca46540f751998cd617028cbc1a903990e0e0b08382a32b06942d4519387b210628c8c63b0dc213042a7918f87da136c233880b1045463641786b6a3170ea485e51899cba395c2488d44a30f08540f747f3906614aa02ec7f300b9461625083ed1ee5460e44a91818e2245fe4138880a2fb172c388517b8c8e0fd42d3517990f2225a87dc3ed21f545de09f8522a2eb08842fb51738db6173c3895171846241ca8b7c2210bf545b63138380a2d70a84151823503e545a6276882b1069459e11b8fc4a2cb1d543e182b4a2c7173c833c63b20cd43ee2a690fb1099458610681ff1109457e2a88482857f045c3be8748857b0afc15e807aa2bb152c224885ea29f152c8a7515b87521cee336873aa2b316748abc4db104a214a8aac7031fe517d625085f4a2a7205441b51518a9215f28a7c4490a55448610b81d4a21f087c2fb510d89864416225852aa1ff0b1c161807aa1f7136c872c8031069430e36e8710a15b1d543e182b6a147132429e506787da1672826c22906f540ee10f85faa063204c41584eca05f0894427502787b21072808c8390a552136224884c9fd300cc8864fe78e3e430a7e9c66120613f2e38b903a9f67162487247b385521eca7d6c71f1f592ad601f9010912b1bec85148918cbe409a447c0531fd122362b38fd2910f0e3c7f345f58cb217d2442c5891f6521fe38e906690fb1c8488748778e363f2a439c047156921c62c490fe90d31c7488248678c8a4482432c05121f5217e38c90ac90ab0e34817484d8e3241322cec5870b39041601a81048b6f16242db41b9806e06e20ddc037037506de01b81b687df00e41f7409f8066027a04dc03301350276019809c814300cc0504117808e045a08ac0470229046602381188227011c08940b3808a02ca05ac045016902de02280b683c301240f041e38092078a0efc04903bd1036025840c881f012c207440b8096102a208c04b08211ca638b87288b7316242dc48079122201a40fc891103d2126448884c8eb722543ad43d7912a0f5a413c89510a9200644a8826802721a400947a990d21ea23cfc8690f3d1d9643487648f8321a43e0476f90d21dba3a3c87f0e8d1e9e43f87a68f0321fc3c0477790fe1dda3fac87f10011f4e3fa87d2905f2124417482590922092406c8491019213e4398864907b21cc4384821910e22123e4c8870f91200e44388208ffb221c42747f38fe61ff23fcc7f310051fde41e885e8fe320f43f847ed907a1fb23e1c83d0f851eae41e87aa8f4320f43d04745911e1d123f7c88f0ff11e2e447878a8e8722343a147a3911a1fba3aec88d0f451ade43e86b68eb721dc35b461590ce18521ebc7f707ad01763ae805c8eab1d6c02e47538eaa01723a4c75300b9004e3a480128e8f1d1c00947458e8a004a8a6c3ed0c761b84237809904d206c42d047e98fd21fd48a5c89f0e5941ee38b907a86ef1c6c1bb437b8e360dea1bcc71b06f11cb638b872c8a5f1c6429745338e3214ca295c7190a5514b638c852c8a631c64298459f8b0e167a2d0c5870b4145060299140a253164c894510b8e3a442a883c591220d42063259080a18b014c8624fc18e423f0283cc71d20f1423e38e908ea1171c74845428f84220a3a832c58f20c9408e01e90228b7b014c2de504f8cba413a828c71f20a1053e38f814ea0331c8480c500f841e403a800c21520013fee1108ffa9fe71c747f941ef80a207ba0f8c05103e107ce02881f283ef01440fb441d80a61072210c0530841106e029841a8833014c20c441f80a6107a39cc71d0e711cde38e87368e771c7439d47358e3a1cd239ec71d0e793ea638e8fa883eb01440fa41cf807e073a2a0c71f0a8114fe38f853e870b1c841c245458e3e151229ec71f0a79150e38f8542835f16540d743e58b260f9205fc04d017d17262c885c8824b013c09240ad807602b2086c03d021916a62c785a88b5b163c2d645c78b22171a2e2c5910b89170e2c885c28b8316442e041cd807e07320eac03f03a9074601f81d083a700fc0e943f980820fe21fbc04107ed0ff602083fc87f701041fd43ff80820ffa1bfc72106fd0e0639083808b57163c2d545af8b1e16ba852c71f2149218e0288862a29309241228d068e871d0c0095147812a18ca266c4cb099a00c28a2c62b0c52025c829514382fa05e404580ac9f67195c2dc48178e2e197424c872d1f66205a8a0c3df083544fe0268051053d44f638c871b14e144ee31e81b5049d44e638c871715cd44de0298510a26b161c2c48ae8a267111c2508498a2631bd437b8ad0a25f15842af8aaaa25b197c32b89e0a25715842ad8ab2a25310d421d83e4a24f013c028834ca24b0e841e751238b12196c37e81dd0b714486164826a86c304c41b0511f85fe093c88ec7cb0f6321cc3d8511b9d1a36ac17d8f0a9f9708a47e5481590e6205288cc5650e49445e38d8229071a0dda88ac03d007e3f7a889c7b70fc93fbe7f786b6a22307ec6124acd959a0172887c28905220e12886c05d159a0282885c6650e6d44261d18344a20f198c2e151058ae2423a881c54f0af920c64188895107e15f2880c66705821a6a42cc859110e)) (q (ReplayFast.packedGroup 6 0xac633882b0a69f4d3c62081fd18494d3e105820118194cae21a932aa69b2f749a5ccaf0af2332a9a4c13f086a148a8bac69522e94ca69948792a68f202c236534584e62d4a50dc5cd1435284e2e78a12a6871da40595341a5121e4298ec58f0b2a4c7299fc7df0f894cf62cd8bcea67704ac08a53398096011c5c5533781a242b299acbdd266732bc2bd8cc6a663163c2ca821b03a1456631d83ed22b14cbe2ab84c70a594cb62c7859307f54cae2c8859309f61072158c27305614ca6870809a88ef11dc21c83f8858b0b14110869aa64f0c8c5bd531b807a4c6a992c43901be11e425e532397ea166c627527b81be49ea990d13f20a54c7e06f84b4a63b08640e8531b81e6022c829531988821a5498bc0e109754c5632886ed209147c637391f0a617011c9858d30a6270c6497f93118c92169a987c1390a020492986c3d907f54c2e0258d6b1af64c2609c93078a024c1621a8520a607141c28686d6a603084c0f95023826a408a97fc1a503994bf6108821f0b8d48ee263923a85d70bac11d8fc4a30f17248c385c0a5f716bc10d85a6a5f3191c1f985aea5ef192c13452b58db64ad297ac3cb0d2e0f22953c6ed254e15fa979c68f0d0a18ca978c04f009a06727d6c16b20c205ac7d68384a0c31b548304fad8c6208ec11e8faca5df478c44c52ed8df24122954d2a911014bae228853c8d4700ac0e846a18d46185c35048958b122252974c74b22a14b9e2b5873ca5cb4b4c33951838ca616242e99182a0c3151422b9060a2331bdc88c52e3888e125a838d07102d618c41c252e18bb21c4296fc16b06fd48463909210a5bb42dc44f9048a5b74acc2cf52d9819a0abc04d90e10f794b5e95987108b6f1c448bf85b6a5ab41243068376a5a7208443752d18e0e1702967c2e51f894b362f486630d31422e332908aa59748a482452c9901a214a963c21b03a94b16169875aa587102482785691136205424b52c188123eca95fc2dd0dad4af61138376a57706940f752b98d920c42955d2ab11354ade0e5864904c52126424886ca47f48fc44c52b58bb21672959c84911054ac64499048a55f0b8c0848312a55b09ac13381bf046600c2955c83d0ce94aa64498724a54f3f4439252a58b6a3e92951c4c9237547c632491f08fa7448c0ee885d0fa60caa950c3bd02494a7e2a4899ea53b03140cf529b85f606da94cc125252f03f407d86d6802300440058491016a1dc620587f90ee14a5611a81e9091b19ac14e44858c2e18942434481891a18742424475890211d4319529385d608ec8395291820a0d6c3ee877aa51f16d40f0528d8c9216a2945c13704260cd41b752898efa044a943c033019e1d22942c30902194a0e22185f90b5e17ec32085f8a5031b9c2d747878ff21e1a93fc6690e790ac63aa87c3056149f607084bca4f711ec25e527981be12ea93bc113001e077a92fc08324be48c293ac551238149ce30b8625091149c603c8071097549be2148756a4db1c2433581ed0b8549ae30e863104c549a61b583c8a4cf11cc23e86328697081401b8047025a1d621a1c34b0d920d0a1afc1a300ae01643d587dd0f42078c1af85cf0375490e06b9242a4cb16941fd526383520742186c21b0056406c18685a38b460742930c1050016026a19bc4e70a390cbe19b832f0dad497e92a809ea4bb0484018525b8eba1e6292cc7a10ef5495e19181a303c5493e03f924ea4ab43843b5525380de12d290dc10524360452928c3d907ed493e05a924f0ed51e36076814b022a1e043c6524fa1c20272393c8930fbe1c9a926c6d30d8a0d22925c6ab0d6649268248fcd06ed491e10b81d0a48b08640e7509f8082427a921c089015949062648512a47f2084389523d905e222a91dc6f10aae13b291ccf471e7615e47184fef9fde21da91bc6f30de228fa91ac75b110148ce0768112a463020c05a522f9946307c2da8cd0a45b1bd4835905510e148ae114827ea04f10c4813522990422262913c1a3036d489612d81cea4472dd417e8c08a443010401d84868b031cac7e88580a43f130426f521d820a486e3ba877ea433197c3965217873e0dfc1c086c90c4e1cda90ac63b23f911be224846ea4271bb43944a6583da0d3252eca6509422972908c2e50dad3f2e32f8fcaa41f0b941cc8fc4a41b06d4371859ea4171abc396487f8e0a19b443f52098dde21ea903c2e703e1481611682a0a407032c0505201836a0bfa8ffc4c30a5947f61f685a0a3f71c1c36b51f98c8e47de37385a6a3eb183c29551f3811200c28f2c66d23910e6e1cd91e4a3e3072c2d451efa0aa448a857c6fd03ba448c8578326a3db162437e887aa3d70b7c1bf502f8cc240ba8f4c23d0701479e2e585c2a3cb08dc80c51e390421c528f0c0ab0c96477e11682b904cd47763f587770209476e069909ba136067a8ecc07900ea148a8ebc10b00f5475626084eea3a718c413351d1842607d21bec6b90d820df439b51cf8c0e1c928e6c2df062545b68b6873ca3970f1439e51c987521cf28e3c7750ea547160e586490b5d470e0378522a38311448d551bf8982136a8dec2311f8946ee22885510a8546e616f86d685e7200c410887b09be0bcc38a51b7885e083440cc819095946d61189018a36706fc13151b187ba0fda8d7c7010cd21cd28d6c39b22cd46ae32580ab091146a6372887aa34f) (ReplayFast.packedGroup 6 0x7b4384926d068a172c1a78712a0c702ac0bd42e38daa0b8c83185448a7f51dc0b2853f0a82134422b8030a8ef133c22a853ca8eb1144055864b09150f8601783e128a106be0df81aea8e7115422b8165006204240bc5471861e49ac130816d0a8551be2ec946da47e4c52955c6510c6a4c542ec92aaa8d7173c89154698cce08b415d8645053a0c641315467845a191431952f79f564f4493652478c964bdc9238266a8cb18f437185d928b64acc90654638bb248a61c9945b24524c52a30c5cd2245517e1d383cca57b0b541c392bca8b70d4c37987129f6f1c5c7db430b82760c2a50dc61914354d9e30c9366a52304c494852dd8df24b7292fc0c324bd00460648010a58704cc94e52838cba4b0a3e9c22125051bf637e87d2a4a310e4928524b8c0e492a87dc6e121f51ece32a87b2956b083c55a545985ae516aa28c66928b14bb632892eca88b04e4a22543b843e50eaa1bc03f286d50ae21c942aa82b0d94a0a539b82624e6a9f4c0c927d14ea606493a8a74710b49d1409f8192027a9b6c1fb26d90b1632282c4a49f030c927528f84024a3a94dc205253545ce377917287af162c1eb54478e025142a1cc139288d4f7e10d93dea75f086ca1c45a38436168a9bfc43d275d489e0fd9226a56b18d495a53438c324dfa942c13b2509225632c8894a59b19049665225842e48928b0c6f522c1221637a888490e704a443948718dea21c2432c21110c9215638d88548f77031c15a93430f754aee10792baa71703649c5530b808a4c2a986c43126194d4606b9350a8bb10ec996527f8e0249fa8e2c6e7238916f621885bca01f00fc80752dd871e4b74819545b844e0e3c1bb54598e02461a7dbc5891f6e41aaa12c2e32849415e82f90bf20ad4306055858f08a23f9c245863302b6057c1f990c0a5f31b9c0e5903525f208cc117803105c6042418b545788a215442a05455a79a1702297c5670a5d21a63818868a8a71c242e454518ae249faa27c4430a4551365298a79071a2792867c21d219d512e10b81cca893087c2fe54478a060492a22c33509f20492a21c43f0a414f7e21e93dea88301e4039825b244a009c056543f8e0e171aa1ec1cd23ee073a8a3c0d9017e4e2c8a3543b8d12097416754398b4a0742a1bd00f25fe1b9c8bd54358c8a1a72a19d01f203950c61d3829aa85f09cc9c4542d88f612d2a15c04101be11e403d802307f11f063e08796a853036c05f53f981be4fe27f8c21f1fe1509e070821f0d2a0b3aa12c2e10061508e086817ca84300bc0e7541f81b612d2a0ec703221546e639091b8a83745c4804941982ba05648295417888e119aa0ac2dd0621504e219841aa8231da43be80b50547002c089429b8546189c14d489f913e1caa172c2e5073246f2a07c1c1035d50361729166a81713242b5853ca8130d9480b54078d820d1a8c1c6fb23055016321821f0d2a427c24154038452221a7becd771f1212447be54018cc617027d9c4090b9e3eca851c56d21454ffe39f910aa7fb43849e253fb8c8216a29fcc47901594efe9df8112a7ef01fc061809ca7eb0f549e153f38346077a9f8c03908561d629f7c01f002e04f421f807aa7db10d403d53eb8cd618ca9f4c08327514f9e01980d3276b04ac9da53e58cde12ca135c02d27c90986130861f04d54f962808418a7c71e1c20753e18e1217e29efc5a50bf14f761e18edca7b704fc1b753d9886e106a9ebc43d07f54f560e6931103a14f4e09f84430a414f4621b8418a6834d040cf53cfa77604129e6c3d908620fda9e5c47909694f2621d851ca78f033c232809ca78b020404e53c3884e102a9e0c22100f54efe3ee8784a77b01fc06180b4a7771dd43c9819ea4df012c93753b983520bba9dbc015003a01ea930d0e124c14ed6023909aa76708842fc430b821a0c1418586d6811f02340478632a76310fc09c84ff0a394ebe2d283f8a4cb10f493253ad84f202ca97fc20f25fd4eae3ca819ea753124405a53a7867640829d2c07100f202b401483f6a7470f542da840c813f01fc232809e897b10fc25e53a187ba0ff29cfc289052a18ca1cac37307294e7606f8473011e02b29cdc0e705f604129ccc06f00ee12ec32184b4a6e707fc9b953978eaa4e563ee835aa72700bc01583fb00ee04329c8c029017d3fb60398feca71f07ec0d181baa71b12ec25a864309154e2e0498289017d464e21891929fe303847f85389810602ca9c3c09120a54dfe315937ea70b013c028924ca707013c07c938182a6414a5adcb5b17ea312c17e8b60969b03145a6537f84d24d7c133537d8ce22f5a9bdc69709654de623280cf01414dde17c813102094dd609480e502254dce18e835aa6e320f441b4a978b9a2a5a9b7c58f0b224d6e5058a0f0ba628329acd359193a10ac65d5111a6b64444604536d85fa489a9b5c6930be54da60978b6ca6cf18ac9b286d10da6163c2c885950d7a014472a81f30632414c189833501fd4d9601f803b04d1286e31586d30b1e165435e826704c64c6c50d536381964d86040809aa6bf163c2ca924696c704f42914a1b8626074250aca1b14292d6e9af8b6305ee2d6a9afc2f905f62fda9aecc1305f22d729adc20704022fc29acc42f085a324286ac1a321a92c9e06580d3164d49863ba9260a6af11fc1fe535586124c729a9c049008a2d029a8c089017d))) (q (q (ReplayFast.packedGroup 6 0x225aa99c6dd098254caae3c5910be6339aa88c4c12a2153e641088030dba1394a7c8710ab8b1d6c40e88812a214cfe16a8227036a0de499f8302ab87198c3849586a1230b0484855bf89821b7440188212b7e1382ae0c2d50dda49261c8865f04524922adfd4f929a5435e36e84c10eb6435aadec2a90ce95626ac487b8ab770e8c3dc55b990f620d429550e589be439429555b78bb21bb4adac6dd113220843885491855219542ec94910ce956ce8078342ab631f7c42555af85ba0d941a2540ba5ce1894a0555ad84720a92ad5c365079556a62f4869aab4f19842238750ab4b199c38f86432719568e1b483cea9ef112ca7b55a185920f32801c2c1053504668018118ab3f189c13352eb8aa24baaacec6410b4d566e9a88198ab330fcc1f243598dba0d6438a559782be115c2a255958b9e2212ac9c56d02ae3f52ac8c64504cd535e2c494d6ab1f195c2dd558d82c2147aac5d5871069562628993490a31561e37884c110562084276919f29a556168118174ab071544a3a558182465022abfc211059d55f635e858f201e0c42a9ec3652a7955ee38283a527fd55e60b0917085d31c2c26481230ada144a173c2e705d155c6ab892e6aaef055cab743db87b64e842a2557182ae55c2abac63b2acd55ce318845508ae4d9401855718c4a55b2ab7c56d029d367e020803d1b3d4a06a069280aadb13242b58544aad718c42a15569807e00f418b52e78e064b9aab3c34f07da1b743fe880323fa06c4187810109c9515633185e928aa169aab2c8391099558e0ee85baaac3159c88651f590f620cc8fa555f8cbe412211ad0a5046a150a96ac709220d401e38f8667200d492e25c91048fc71f8c44c92d48c231844925555d815e0a0aaadc19b032e556604880bea10b199c84254678cce519aaabc5130a22132c20d55558b12112ca6b555382c247aaaa8c5710e713dee2048f7aaa9f2084a69554d8e0a0ef488554a58ade0edc0b594a4aa9717a434e50758e0615c483a55498ade551e0ab9456a71b11442a891bb214a08d626784d1046a18ca910c06d008200ec033938d2441459e16f9166aa83043caa04fa9877a3ea2aa2c3bd0ae23ea2aa1c1d729d955061a79016aa7f064c3998194a43b0394094921caa7b0ef43dc553b821e13baa9cc4a525d315649749522aa6f52ec2455167876a459a962c6f32589548e2a49522aa6b19a42e055338de248d4a6943ff88760ffa7f5cfeb282d54b62a7952ca3931c0c33691c8aa63155493f552f8ae21cf227bc4f70a3547262b891c8aa5b12842ac883110995036020803f0b5d4a06a069280aa570edca8655298e06143aa93c10b02e91d2e3a5884caa4b0edc7e055238ab24432a90c26102e60c3a87dc4c321f538ae1de81230ae2066a67bccf71c5e1194715551f898252daa8ec4510911546e09d810caa33162432c844b109d545e0cc90232a2b490c0ba55138bd249b2904c58924115446a69950fa9f2136aa86c15523d5542e9e685a6aa1318a436b42e385c20b8aa83d4250dad531626094c48e871d0c3af55058c8e121aa81c59b07dd540601d803d02ed53fe16f9072a9fb10bc3ab54fb82d60e02850c16b214153e62e583e70b4d53de330884ea9eb1e743b193608f53014402985c883bf077c3d48782a9e71dfc3c58148a97b130ca5e54f18de6478aa77c1a503e153b632785d30dde16e2238c039006611c2a75c6470b4d487690e8112a9d3039c08244e3806a00e427152cf8c8e16aa1d8c3b1259d53162c494c4846b08e411a8030a9cf128ca0b54e5a6e219d2a71c09902e9475e8eb830ea9c30ee453254df8202137aa6ec109061d4b26964846ea90f161ca4354db89b6209435b4ab5956a0c3aa6cc4c90dad535e32c875088df153423754d5805e0fcc97d42e985d200c2a69c6dd2991534638485c6a99f1b74a4d54c18dba5302a63c653298d53361fd8480a99707b41a254c98de21c42a63c4a30ce521264248672a98b1bec43d51e78f6e20f413e867503ae479aa61c1d7069e0d12a60c5890dde52120d7c2e1035d52fe33487010b85528e079810ca3c71b748f14f118a9a528a6cfcf111b3d52f62258530835f08bc0d754bb8c3a18c413454b9807e00ec13054b58cda0eec7d4445d88ba19da940d281296a16a2a5bc6f109dd52d621e83f683d307a4a5950058c864012a59c707220d52c606e80aca95f18fc42754ad837e09a2788cf1d09b23c42a55c44b0a65422632990889f9f1b9c7e754a995da173c57b54a78bb22beaa52c3850c4e18c439e86c70a89528e26184490a61528630b862509050f6e1ed83fca93f195433a549d82fa03748a14fcf8c8e169c7e785a8a81b070c01843ad875a50322d6c5a90b5a10c41ec864707ed526e3788714a93304f4086549780a6105c018549580f21482a49c6250a895246424920c904f209c435448d83da1232532c70914c92bae2e98aeaa91f013c026819a87c70f8c269548d95ca2b0c2b18ad6a91741940f852cfa59e189c7d4548989021224020905ea90f220ca42c719098621e27e1c5a91f8616ba8c1c6dd23053f3e0e18fcea5f716bc97d81cca907216c2dd5119846e0ecc1c247f3a232131c2b287f3112d520616486450d3d51fe0ee947d864e09f43db87d0a8f73a441268d18a5731ae495c51b3845e46caa3cc851107a167c1228674a8ef) (ReplayFast.packedGroup 6 0x2a12a57c6b1097e129c31b884f28eb11142a285550af951c635889ab15362afca34c65d295d184e44d883d1016181430686130456089c4d589950bca129c33b92d90a9e11b295bc56d2ba547061c795eea29b129454d47d18dba57cc38f86f30fa2596c8a692b70aa202ac325845128ea470421c932d07f60f7429e822320fe18cc16482c724e54ade37995f30fa2596c44d8899104222743a682d7071e1f3cb2f914d28d24adc42d871b0636582cb30858728d621ec25f95ef09821c4438a85cb069e55d454c8a9b15120b24a5992bb28e155d62a79574acc32504549854f2cca59662b08ab6ac1727744e6854f0c76559aaecc6132cb151a6379965b1f7f22644108fbea29b0e3c37982d7113222743e788210e9a597c8a69661256f1f44af989b5118e500c0a192b72cca418c977c54f13f14ade2b089fc8fa357cc38f838f0e461bcc16b822d05721f442c7864904c60704b3888992092211cb20864d0aaa44bca33913f2ae60e9c2c647d18fa20bc41c786f3256e4c54824865d074e51a455f52b78fa245361a986f325dd1f461c786f30fa2165caec92b713fa19742b084a1209222743a691028fa34784116838f0e461bcc16b96672cea4124305865d150a582c3e8964110a2202c322914cacd3153cab35667871e1bcc16b96672092197455b56678e4659caaf9c6dd2be54ade11691e105722a4c95b89f8abe71bccb3496772be6226441094792cc2599a971c4a125c559deb359675871e1c8c16b9673913259c63e7960b85721bcc1d3960b2cdb1d041e65669a8f22b74b348a8b2cda59ac31d86f311322084b379567140d59be3798fbeacdb59a487c566ba256211ab34c6f323c257cc44c88212cd21bcc8f095f31132208444d885b01560e3c16b871b063651e456e89db0b0e51acaf7887b15be1c4457084c10b96219c56592bb296559a6a3c8935126e4be4b33cfbf140d57ce42395f30ab6276aaa5c6632a95599637987110e2a598e2bf857d01a610bcb2a5661a2fa47c23e0c7c1033d559e4109566ac170b241d396452c160f22b2fc049008e0caab2ec5870c76595a7dcc38f05ae1c6c7dc95f2acb70e3cb179048acb3111429e4fb99f72500c44c852910f5516636d838f262a225c3f0889b0ca218e4a2c54798de61b74a3c56578e36197c114884e8fc70fb431d86db0de60d4c3f187151112220c428881f23fa0bf42725567aace1c52a2dc6df28b559561ab83552135575e35885290e36089c31c884ea8f30b5c38d85490ab6130caeb514d8a9e4532a2cd47928b1594e2b0857caca3158483d563b894e15f2b04c6dd0de60b5c38d84e70abe130428d9609108d4a9e32e8561254d575632e963b2496575444d524bac76159c925564f809e01340ca564d932e4af44fe564b933e4af450355d58d625752b24c2d706f621541138978ac8f08b41315645845a199c15d829cac870e9c14e4fc78ac23f1ab20d3152092197455f563f8cba27f2b1ec561094a15f2b1dc65d0ace1cb2b1cc65d0ad21cb2b17c65f2c5d58de1d38196ac6b0d4c4fe56338c3a189434d56318e0e19ac2e1425d80e201bc1b7425584aa0974319562f8cba2752b16c3d120420f2ab15c0f3293158a633185c482830474085836d0281589e2f687070cc610542e0545f8582517ab0acacb2c2a281aa6dc58707da536ab12c195032e0e9c9a8560b869e582aa01c65f280516360a88121032d0b662c682d90eb5588e052815302f55886052845309115866323905f2c3200c2ae9c4c90e3e1c1c8fd95d30a1d57ae03795eaac3f0404b0ec15702f1586e09a8124ac330fcc24155118dba5442b0bc64125031b9c94047b38ba607743d955f18ada1c7caf891fb8b2247ea968c66b25a158561a994ceac27198c38385e90b81584616b837aa75f190c1649481275e1a6aad4c6632b51520632282c90d36520422095f707a1583e086807503a1583636e83ed2569582e0eb8326ac132264b03ccd310f554861c387e2a8e35484a384ffd85c61b9c7fe54798bb251e29d7c2c90aa202ac83f947510ce497611793aea443190c91041bfa972055c264856d20a2565c318845524d6099c0df9351032a013c92e50638aa2418ab02c6632b0d41d61c0862720e9580e36e921ea4e7185c93950b18cda42c2939d273091610e425d56018ade1cf2affc73f242f055490b55fd80de0b3aafdc2c9210157e625783f1090557de1b6836b219601ec258869eabeb013c0268192aa1719042f4950aabe70e4caaf55c58dba5712aecc2b92bb157c6af395d385c20b8ca78c41702c947ee26491fa8fc70d4c1c782d70dda53c43f1453d871e0b5c29e85430aaa050cae98728abdf56dc98a55ed844e4b72162c21920820b12a85d50b0b8957ae08e955aabd320ccab0519f888e19cc8cf8496abcb1624af25483a90620b2af3c7070ada132428c850f0b820474a2755e58ba654ca874c5d310aa43a489155e3826e0492ad4c6412b51578622084b4abbf15bc83c55dd8aa255daaedcff90539576611692b6abaf211c8fa88990c0e21ea970c6dd25c1135626a92b58bb24b5c95a55d58e36089ca57c447295d458e36e9162aba73f341bd55d183ba53b2838c16b0ada418483855cf8a8e55daae6c4cd292e1454a2785c0ab13048c38586bf0d825622ae5c65d0e4957263769092a3eb1c64392889923ea)) (q (ReplayFast.packedGroup 6 0x1f44379871b0172161c36d94590c7a21ec2628467098251e436d8597126a24dc57086670582190c56590c30e2a172c2e7834f0d3a2b7c25784b12c62403c0f291d688cf51e423344c5912e1f841bd889b0e36281c294963f109d119e0ad82270e3602e42c3889b029e2a2ca348ab281730b5c1c788970fc2056c113837b0286053c3e886f303d251e444b87e11132208449a89372c962b7437386470dba430c38a85cb069e45ec2d492af0392070c7e7905f014a08e404b80b92a4e01ea0f4c14f03d251e454541e985ae1bcc1c788990f9e597c44e874d1042200c0a781e928f2131456541e9829e0b5c1c788970fc2056c113837b28f22b74113871b225607a4559863f112e20cc44d88150cba51a425084471f6e1ac424b914f0802584c56f41e9a256089c44b883311361c8c38d8741096607a45598abf229e1944aeb415b829e1f44a3c899e829f1bcc0a7965b02b6119c31e8227071e1f440a788970fc259240a1871b05ae226436d86f30b0e21ec25f91bb113658bc427844509ee51a482884c1151113de2c18a8488cf0e3c3e8814f112e1f84b2481430e360b5c44c815b0db61bcc2c3887b097e46ec27b415b871e225c3f087d11132056c0a79649028646ec35f84c90a7a4af42a894570aaa134436384bf104220ac379961d2c46540408084670c8617142768613081256fcb028ae88c2756fc55b45c5959e24c45018fcf0b77172c8614467ac5e226c41e87230e8258245698aab08ce276229ec5511346266c323961f2b7d13162af86dd0a9e13040afc4e32cc9056e1c788970fc2056c95e8227029e0b5c37988990f9e597c44e874d1042226c42d871b063658bc0af84c50ac214f44e68a9311fa27e432086e70dba430c2e585a70b524f3495d9629153207742dd84092cca573c544453d8ac2205418d94690942111c2c486a5092e100429e86632cc219042f485c10b8a4aec35c85a88a7b253c2a79664898b053cb17838f0fa2225c3f096490286226441088031136216c379871b13aa2a1455b964d0c821b9c36e90c30a9e53e4a8887150b96039c55583570b4e132408283e7279a1dcc26d96130ffe47b42628abb2786558a0afd62f107a1c8c3a084b302be07a44e68a9b08cf0aa431c905a83d351a42508cbe82bf275455f8a850552129c31b867682b71f444ca889d0e9a265c2b084a108e215f20a7c7d1071e1bcc0a79049108e41ac32e85550abe5904160871f02ae0e9c0cc83c928ae490c55d8aab02ea164438384c90b1a0c2a0a7c71b05ae22640a785870de61b6c43d84bf11361c7c2338667058207a42a88451237614f4910815f02b6088c990900483d31bcc44c814f0db620843e881e90c0a089c4ca86132cd225fa309c6db2cdd07a644c86f31042430c44d88970fc2053c38d82d71132161c37986db10f613dc31e838f257a0dec0a187cf08ce199c2cb88210fa2172c2e7861311fe240c54c89f909821c54544834f25a207a4b188707150a10540eb900f03ca1974195830f109e55d40878109021605cc22295cd00f608e405c80968c27053c31e838f112e1f8438d88990b0e1bcc44d87d128d2160e36d96692c9913de37986db0fa2265431d84712ace1f8c4bf4467897e1f441c786f308ce1544228853d044e57bc4d544678fa21c6c8e089ab044e51c20a7c89910421bcc0a790c2846b1944339414f912e1f8438f87d1071e0b5c0a7855108a2119c3218667244208d40a1837b0446089c802858f134508d638f8235009e01341d3819288cf053c228871f0fa2119c11182271356268c2e9858f0c8e4fac4d344678e461d04379814f0aa2114444b87e111321c7c1c782d70e360dec29e81430d7e12fc36a86d128ae13dc36e9606829f172c44b87e10e3e1f441c782d7029e199c16084670a8e11c411392bd06f6050c2a78a9311fe240c4fc86410dce1a7411a85a708aa10e41fb44718a9e2652233c14f0582199c2e5889d0e9a225c3f0889910421f441c786f305ae184c1bd814308e2119c4ca8a9311fe240c95e86410dba27e434e87150dce12741a794f90afa04042aa82e3062511c644c838f0de60b5c38d84bf0992146c36e887b074e320a233c5cb05ae0e3c44b87e106f6050c379846725b222743a688991006226c405871b28ea1b7443d84df0c020404a71846c88cf0b5c1c788970fc20dec0a185cb0de622643e7965f113a1d34410889b10161f4438d86a725b251d48f685ff08e211b4233842d0e2a160c1ab83552ba7032c84d52d9893a128434e8641156d47b6358889d0e9a226ca3a884f0c7e15f42b089968c270b0433385cb113a1d343e882271346190434e8997093a594a0a7c5cb112e1f8444c889b04da1f441c787230de60b5c38d87410c260dec0a191ed0a8e4b6432885d30a9e265454c86390dba5824aba887b1512334c96884fb029d55d638d84bf0d6257644275521894a2a12a57c63713294b662a78a9aa3db0b5c1c788970fc21f44136861306f6050c81985cb113a1d3444c86f30e3652bc8f695750bca194444d883d1016226425386370cee4b64236860f0dba21ea96cc08104924b628f6c7230e821c7c3e886f305ae1c6c4d58aed12be256ca9086dd2c1228748f6887b15a61b9c57b8cd323f64b4427d82e2a95f0b5c1c788970fc20dec0a1889d0e9a226c3e8871b28e21944a579575ac7a) (q (ReplayFast.packedGroup 6 0x6fc36e86f305ae1c6c18d88792a66435c41488830b96040438a834f061e00fc59584c507561b9c29491f107920c4c30b8647293a1b2439e8b918ade154a595c6690e0254d42e18401257613b42aa91e4898b1b74a5495e5098a2ba2506c15f0a3606fc36e86f305ae1c6c18d8ad3098a2b3c37381c90b1233145688a0d11161d3415685550afa129455542ad875649fa155c3c3078e1cf461b8bdb0aaa0aac156812f0afa12a484d4a0d8b122b44380866918da24ac379831b0e2a1c441a783550b96178c95785c3108e0c3c95d83a923ca320c18f83731722060c5d6484782e6042c5ed8b2b024a032c9da8b9083931b742628acf0dce21ec43c875b0a52210c441881d0c2e191c38a871109be2a241a785cb0ba60404253830f15a215f40e481c30e02170c2aa91e503dd18062e985cf141913de1a783ab079506fe05c815f227e06fc27b866f02be1b7405c86f305ae1c6c18d91ed0a3625bc4b58aa129b62bd4423858919a62bfc2f48ccf0c02288c1a9871518aa220c1e3881f18da30dc5ed84df09b60e1c105812f085a4cda300c58915fe17a4331860f0c02190455086e723e231b4a8585a90b4e26c495d83e70582136c61b869d1046092424e9346908f13dc05c86dd0de61c6c16b81bf1542536c57a864110f2571444186e7108d47b605c8ad8a3af12742be855d1589470e35f858382ae46ea0dfd1c302be13dc05c917f0a36190c2c18ae70aa233140df458389ee02e42ab85830b12183c57f852b0cc620d4ac3880310421ae4a8851c3a2fe475c2a891c2a3af1b7405c86f305ae1c6c4b7896b15ea2b9c2c3887b10f2210c44191c0a387057c28d86dd0de60b5c38d8cc510f621e486b8843110600d408080b912de4704b0e8ae6a383155cb32517f8172057c56c44f78172057c27b913f89822b6229ec6e70a531b7443c852889ef057c28d84f70e82334a27bc71b05ae1bcc05c815f15b21b7418d88792a66435c44185cb02021c541a783530a7a13dc581874114462bd4af286e7061e0c4c57f95c503861b2430b962d0b8514f60af851b017244fc2a8853d15cd44fe3a08f9a89e3012c02384f0837f1bcc16b871b2c3e435a0afc15f08d206fa7deca9b0bb22a4a234c3ab2ae106fe0df85472aee057a233d07f0c4e4eba0dfc46708d206fa233cfbd02be119c0df47c787da445a234cfbd0c82057c2b684c90dba02e437982d70e36055c9759051088a44fc51183530e2a2b1444488831102202c3e384691362089c1c3863f29ae0bfc88b8aff03620f9c26bc5e90b5511a63e384a10c621114164926b04ce06c404c83011fc611a426b860110f144fe05c8aa088cf19042b681572c9e055c82884550ada132497595970dce503417192810242119a0dfc15f0ada132436e80b90de64bac0df8a2306a61c5457a8aa1158a222431d83ed1016445a0dfc15f1f7a02e4379917f037e26c431f8af50dba0fb4b348809222e2b120dfc15720a2115431286310c3a15b4264959705924d940df913f23660e9c2c68030a2ff15b426492eb1541458e2e791632566430a8a7c07323853fae2238feaa22f1284a0b50e38a9e2a82845c6352113176497092d31f7141660e0926a9f7b057c0ab90510c4a15b426492eb09661d0405c86f31f7a41643798aa1144618dc253835311fa3e3478d8aff2692579a82cc15720a218942b684c925d625b44b88aa10c6e129cb0688fd15ea2bfc37395f09f7b02e458148fd8c9e174c47e4fb98ca64162655c64f0ce532261c689b682bf184c0af870309f70eac9ff44d58dba1354262415f8c26057c57084fb13b6210456f8a9d8756511a420c6f30ba657443e6d17f218513ee8e4861282bf1c0c36e84c3153a15249ff873f0716422c2aa87cd0c1e334c29584fb106a41f46558803104220fc025815e8f9b1bcc36e84c30a920b5c38d94850eb61f344208883103a597c0af4a9d8a921c0c37982d70e360eac2b891c924fe1cf430b8fb9153a162455d89e10ab20e346444a9d89861b7437982d70e36521443d8a9d110620d437387152a4658d27dcc4c30dba44d4a42887b110620d4861952329524b8455b4cbf8e060eacaa84a9d89861b74a42852891fb4b9486148478e2a1f8e1a98a228c2702e457380b90c261f4683e86a5aa462b12309c96b12de152436e883f1102438cb32453d8a9202e437982d70a7a191c2c145c585ae445a2c1c4c30dba02e437982d70e3652143ad8883103a1c4438a84db0b960d4c1f391f7144514f636e8b0315ea521c97045298eb6220c40e950f218513de36e85d929b62a72262c587246a4b82233c10901fd0fe6072921a86af08a41bb41e98c6e42220f2c2bb2869056e1ec83f8829f0aec34e40b9829e59aca3c80b905ae0e3c44b87e102b6089c1bd889910421f3c44d885b029e1bcc38d89db0dba430c38a85cb06ae079456e858728b218f4a35887b2cae2b8456f84c1010e2b2ca5981d70f1a0caa0f2c8991042053c36e86f30e2a0d3c86185cb071e225c3f087d12c9624dc49a81e505ae056c113837b02861b9c9578fcf014a191c0ba96230202151ca7c41e582b6225c3f08899029e1f441c786f303d21b6c31e81e52c9659a454541e583d21b6c379858702b618f405c8fb9139a0e3c0ad855b01721bcc2a595d51f7a275205cc2d7071e225c3f0815b044e4af444c8821029e) (ReplayFast.packedGroup 6 0x12842ae9102a383157c37b9092a2ff055c7ec516f841a04cc84d513f82360da41a350d78dda1c92847c73f211d435616986e510f14306228956ca17f08440d5828503dd427e0fd90d48f4f1e043d39276a10b01fc05945f18be2427a3c7c0130f1e052283cc64322321b4c85f8fb2a0cf131c2b191049f6315742be8fb10e212b365669362a0cb113cafc50058b1e571a7fec6d32af93f5e38c95549f671c848424ccf8dc247f2662c42d2a05320e32394d498db1c7c8024c5f818e50ba008c4270021138e39f84e298ab1904aa54c378dee58e260ec71f23f52eb6370921496571bd4ac74b09873a3f5a577c6e120cd283631e920c81fb03f4a224903888645ba179c6df05e5211e2e585cf0b822bfa3f7c2b92c8d1f8e224854b08d91cd6321869a8c27173c57745ad93b2278420489d48b17556c06c819a8a7b18ec3e344e38756577a233c43f09690d563809534855b0b2423341bf8c861a64a02869e82bf0c6c38d82d70de6057c15683550a7a162c1a984e325de06fa2c5c4c10dba162a29ec4e3037e057c2a78a8889c70d540af851b19a614f427142c585920b122c5d4cf110621e462f8cd309ef04fca4a836e89c70d54156815f0dba02e437982d70e3645fc260851b19a621e444187e3299d0d560df815f05ae1c6c27184f70e7e43e42a78a9b151257941aa8a9889ef138c0df80b921c5138e2719549037e138c2a4815f0a360ab436e86f305ae1c6c5038acb2c2a130444188790756320c1c68c6d13b60e1c8f0899e89c70ab40df854702be1b7405c86f305ae1c6c4b6897115b2288c2608353299e220c43c85870b122bd457f86470a361d042a48b090cc62b9c8608c6d09ab0e1c4d842ad837e057c36e86f305ae1c6c271851b0a9e0ab426a8cd309ee2a2226ac2ad037e153c0af84e30a8e1bcc16b871b0e7e2a6c87c8a89120623fcaf284d515322a4c2b786e70a7e49fc17081c307860c42156c15f0a36138c1568cd30a7b55240df854902be1b7437982d70e362b2c27bc4c110f2220c27b94ce855b138caa482ac8a53172c7dc42ad89c61cfc0df854902be1bcc16b871b159624dc49a8ae12bca135456f8add0cd21c0497c929f0c720ab42aa958710de2acc7dc85cb0b82464c8fc44e3837e057c36e80b90de60b5c38d84e30a3615242a78cd315b254cc26088790eb620a4441881d09e2533c5738aa1069e151c36e896b02ae587473283cb28ae04040c883a7158a13846bd89eb085a02c4b2a44e3837e02e42a78aa10172057c0df8ad90982184c38f854706361d044b6897102ae588cb0e9457237605ec85295a5021604242aa86bf0daa133c562935113d60494018866103260f0c18881c3034e2bd48028fb30cc62bfa0e4d2bb0b5906fe0e484c1098606fc0af86dd0de6146c29484e31f362b2c50183530e2a222c2a8874d151214f42c585550afa128455544e38a52057c28d81c90982130c25f81bf0dba1bcc39f8ad31596280c27183530e2a222c2a8874d1512129c31b857d11fa15541568ad08a53057c28d81c90982130c2948f9b159615440e484c102be130c28d8529037e2b2c544853d0ade162e33286f3063646bc8ad873515a2276435c916303ba2b3c769864120ca07d229eca890a362b4c25384b31f1914a60af851b0392130426184bf037e1bcc39f8ad31596138c2a88a89094e18dcb0688fd159e2b442b7892d1262055c7fe44e38ade2b4c9758a89094e12cc7c344c58e7e41e21aac6690e020eacb0042ab8e7e0eac83c41c9837e057c36e86f305ae1c6c0e4873f06aa146c66982ab10f621e486b8843110600d438a8353119647041d584e320f10d560e481bf0e7e057c36e86f305ae1c6c18d851b19a621e43ad88291106207438a871109be0d3c2e58101061e0d542628b2b1ff23b4c18e83ab1ed5131601f85cb0e7e199436e8931159e536c2e78a8915a25204380900f220d0d56320853c839306fc0af86dd0de6146c0e482ab06aa161c2c4860f0b1613143348701075649fc2aa9587106a210c42f857d0afe034c27188831102207c40084df09b613b4097842b033e1e443c987ff0fde103425083ee89c715bcb0a44c582be146c0e486dd037e0aac1aa8cd30c1e16243798a1706a61c5462a8883078620cc6368c8310be0dcc56f815717590d560df86dd0de60b5c38d887b10f2435c4218883006a1c541a98a1d11965794b3283ab2a62285a155c6f305ae1c6c50183530e2a220c41988790b12183c6698c5515a20f0c93f85550a5615bc56541c982be146c0df86f305ae1c6c18d82ab19a613140e48ad28557057c28d81bf0dba2834262860f18da331429486e706aa19a43808847110622044458833103e20043a6885f09c6137c26d83e7238a0eac93f8c830aaa0dcca5b8bad008e0c7c29c8c5515c20aac4cf4847837e1c0433485290dba1bcc18d87150e22172ca9a85c3108e16b459592bb105220ac8f2881f1086155427195112cc615f432384a71201211e0df87010cd21b744ae8959075649fc2aa9587108659921aac15f0a36283426285290dce3314636860f0b1206fc36e894f15ee0d54441883310be2b7c0ab83ab175a0dcc64143558de60c6c38a8711069e0d542f192af108e0c3c7fc8c1d063a0eac64145298c1e161c0df91350cd21c0429485552b0e20d442f856f15b914a61569134898b))))) (q (q (q (ReplayFast.packedGroup 6 0x1d34a5e8fc715152a0e11186ed0d824b7c54185470a9e297c5429577017219745448a2f0e4a0e8c595889895071b0496f8223202e19bc37683b505e21b6435c8901150a299c31d83ed22c602e45418abb146e46849908aaa92031bb432e87251132227440188210e9a4b9486187151f8e177c2f0890114be02e47d95017876a405c54d863b07da153c55f911721563f1a80bc223242a0ed2803c63d205d3fae1e086a09ee7429c7b988989fa70584ab594fe9ee720848228223076a1b0435c9595298645ca667c2291f952cae11184c125b120662f08818957b27649368a3e95072aec3318abe938f105c0b291ba937f0e9c1e4489582e2120a402c3910e551fce4df838f138d0f6e05782a724550ebe11494f68447088c58283af2a5629ea1d7c3db04462c141da85870db21c6c1d782d7112a2b8c56087f315aa130437f887b1086440caa48a9e8fe722545718ac104462c1440289e704521c6c1da866102ae161c860956f153e151c1f6863b0fe5225616b871b04462c141da85870db2225456a857107b6088c58286b9211d225626186ff10f620d4a918ac0900b088c58283db0d724f021d7d57b14a9088e11189e7075e0e4c1c88a550c0b420c53d43af875e4acc53d43af8446279c36086b90c0a29541b293210746405c56a810f075e15a456043af8dee197c1d7460595820b5c37c8717076a161c36c860515aa13048bc8c368c0b088c4f383b50db241bc16b86f90b0e226c44b87e1290a2154571814320a21114228965d153d088e5608561044641ec56086b9073629ec2b086c107160e3c52a93af2b5e4c84a048afb03ae2b54898810f0812475481e8b2a84471ae41cd8a7b15821974360889b112e216c3f083a704460e3c52a93af2b5e4c8457d81d715aa44c481f4223873620141da83db044629ec44a8ae312ca25a43028a5505ae0dec0a195a4912b2b04225865d0e2e161ca918837109e18f493b4805953e0ed431d83ed0446161c40248758e2e1974223884f0fca226c9058376900b2a7c38b854f158219743f9c4a11fd518161d386c10d720d949d795bb28122bec56a9131021e195c2af83afa3aa41b43964223844626b4113822514f60e6c4f3422387b60ebc4f382bb0c8a1fcc571860504460ed4131826703620264402907f153d20161f692c917590ebe3f98ae30a920ebc52a86f9045229ec8da838b0fe62b8c261924b15810ebe1148a7b075e46d23f9c7f314f61b04111919a8fe7183430283db076a1af435d8229044e279c4d6900728ce0aec54f87f314aa1be41c7926b0362333c958884a8fe70f6c11489e7044e26b415d836507420f2227ad48309e90f6e3f988050aaa1afc9758875157a0ed444a87230e82201443a85550dce2a0c25983ed094e3dcc0ab83da90eb22542b08805912a2c041da8875153e153c4028ac090eb470c3f9c7f315c5201632886350e2e161c1f684a3088e539c7f58805101a224c4078875214e1c9424b8fd315f61be420089e71f5629523f9c8950e2e0ed42c38b010a9218d4328855b1582112c25295230fe620dc41c8ad5102a20f4427889d092e3ee47e990a70802172c4f392d115f5505e1d195aaa16319443954895876a161c36086b9160a2c041d586351582194c25290b115c615bc8f2927f13ce2bec2e68fb910de4114a30889514aa4c8456a50b18e32112ca918559106e20544278499044602bc80c8a7b0452089c4f390b11359503626f80d3280b039c9ffc12f279d4fae252855d0af94f0e2b791e4a7830ea49ff53af86ca0e849a3c6c10d72532a99bc6930e811a263448632a5df0d9436087b8a5cb00d401c84e4a5bf0e7496f52b38d822c22953c35b0fb24eaa7d9c57f0afa04cc069939693bb0e7c80c86270e792516aa987330d821afc0b090730c6215124a0c6431f651f6e33382c10d390eee27f851a876b1b9c36c86b915e21f6c57a894127fe2bb41da89dd073629cc0af8a492b5e075c0f68ae90dde174c8c094ec876b1b9c57887db15ea250435c83b50e7a4b941dd8ae90ade15c456e8ab7159e1cc6ac5952287771b9c57887db15ea1ae44a093ff15da1b6437785d310821c4452488892b5e216caa143b5876a1b9c3ed8af50e624a9a1dac6e715e21f6c57a86b912824ffc57686c1076a42f44ee8ae9128a2ada1dac66d0e6e0eec1da92b2a5cb1554953c6e70fb62bd457886c10d72250493f87390e7a2ba439f866d156e2bb44ee8945a3062104567953d149125061de83b725651f6e37392e513ba197c57886ed1282251417886d90d821afc97792a72cb21c9444c8897113a2084419874d21861c542be820d0266034c21787590fb60d6c0af8a73073a0dfc0a1816b23fe2b72953d2a7156d4c861b295baa5df151c2a4854f15ba45fc54952e58dce2bc49728a4902be0e6c53952e58dce1ae41dc92e52b022b3a972c6e715e21bb436c86c10982157c96c8899214e2ba4a3b8a651102043c40091d4a5b31b6435c882b104213bcaa08714a5a719742b38724a3e3112c8f8437d873e0df2959ca4902be29ca940c9e724ef47844d6523f8dda48fcae452359496057c53a5049a0864122910c5d30b9a2bc290dca7114e643ec52f51918942111c8c85215ab6e5722906c435083947f6164907ea3f70b24ac851f9892237928fbc441278147c632e87f2a3db413c44e874d2207) (ReplayFast.packedGroup 6 0x29da3e6c6f30b9e1f34a3549c59caa07d21cfc6ef0de6293a1bec9bb15de08ec11183b5246e3a541be8ad30c6a176432a839f218646d4444899b107a56f21becfb104462bbc1be8e9493772bbc11d82230d723dcc4eb910b147a29ac4dd815f073e2712535c869047528f611d8f730d723fca4ebcf731a362bbc11d82230d7232fc4eb8a3d20d2057c5354cbf997e08ea7d8c73f04753dce68d823b1ee61cfc4f24e959d2a28fa7b9c23b15de088c35c916727823bb6529815f14f1346e577823b04460ed468d839b1dda472451f4eed8c6a1bcc0af908914cd346e31a89c11a36275274ac15f14d9346e3799088801300240db4ccf8092427a2cecab315be16745704aef9d2a4bbc68d822304760ed43608aef159615bc93f8ccf15a21676377908a87d70fac2ef859c9dd7199484a4d1b9a3615645778e95874a08ea68dc23b074a08ec3608aef2a4641f441f9151094a333eabd932115a52bbe11d8aab0ae256224e3d4930e79214e2e794c8908f192ca9b45b78de2102432c85b686fb0df411d481b81be3ffa406c663230d20262c39006882b069c11f423b844608ec360841514b2057c5848a7e882b08ec4048ae7082a20344414415844608ec20a86c129a64c8456c480d90661a92404c41504760ed435f880d1012151c8bf4809876a08ec20a8223101a202436c95dd15b2534c441888b103e1d348df83e723ae1144321915e901b2a8431d8aef07da153c5628853101a445a40cc3a307912026404823b04461b0456c92b3199d20261da822304762c0c31a86f121122b123e3c1ef06d658b22feceed0b3639ea2f0c6f102d110561da82230b9e08ec35f8aff082a151c2a785490bfa45fc5734415844608ec35c83b5108e10042ec8b030b96173c57f91070cc625ac4b785e10bbe0bc435f86bd082a20645738ac50f8e17f46368451035620244e38ad90de258140b48843100215f4440849d299e206c18d8fb2938f1afc11d83b50446173c57f86b9108e172c2ec8b03082a20645738ac50f8e17f488386bd0cc631b40d5896d12e2271a404c96d12e215542ae854529e22b623e3c223076a1b6431d83ed0f8e202440184db0d5a59a2667d321156b29fc0af8a58903308ec56284c30d72441c33186d90d821564a91952d106a41f42fe8803107e190c26f857d0202127434e83c705922ad220ac22304760ed42ec8b030b9e2bfc33185cb082a2b9c56285592a4643ec83e85fd107e190c34c849d22a1105611d8ac5044608ec37386b9076a211c98685d91606172c2e78aff220e198c6678417082a206434c8643230a2a8240cc23b076a1b9c35e88190d36191432193991362403c550931f0a460fb468d8eeb048e3a5240cc96d12e2038425a8c6d03562062667c4010d72198c11d8223076a1b6456c86f1098215742768ccf105620042fe88431102190c7d84ccf8de2468a423c5cf0bb22c0c57f8663108d265618d92ba8bfb08ec2fe8aa0928b0e9493f45fd84461ae44a28a5f02be28bc373957b074a5024ad78fbd24fe0eec0f385fd0ade2a2a2feca9b0a4a15242a98f990bfa1104a908f86928b25145458ccf04762a8411183b50dce1b047b9873f07360e7c54d8fbd139a0dfc8da927f0c6a19540a189950aaa47fc15494e4928b08ec55089451ee70e7c85e4945847625145504ccf8d7e151c7e990f89657172c519c40106a9223e174902d086a223a11dc23b0ac208ec2af8aab0d824c843608a3325be08ec595856114cd2cae11d82230172158451b4abd8b9e21c2551ca7101722912519c23b04461b0455e80b915462cac990856114652cae2ad823a954708ec2ad8b2b1546158411d4b2b8abe08ea2dbc5cf0b6d2af6959823b0ac225762ad8a629257094c066824e92034e543c2481988a2059482844ad8db21b04667423b895a206411d8ab312025774495492f94ce02e451b492b8d824b7c5338223017224ac51b8abb07463dca495c6b9044602e43768aab2c0a2264392865f13aa4ebc51b423b903212b448082230dda0ed417886d90d821afc35c865d0e4a226444e88210e9a430c38a85cb0bbe173c2f0823b25be257428d90c1017241741d18b2b281224ac5688abd125e0e447d98f670a8e060c7ec50c194da581453b505d949e581451f495d9202114436092df04464c8485185470afa127440d895994ee02e4527481b8c861af435c8663220e31b485f869c84770ed411186ed0cba1c9444c88212186173c2e586c10d7224d456f86632c0a17045659321148a02e4538839d06fe406411e823b02c6525a40cc4ad1032197411186ed076a1b0490a872515c2226496f8a790172294c99083a316562b4a40cc223076a485455f44ad895a1b641da82231202116482e84c30dda152490a90ab12ba256440e883f1102137c26d91510afe430c1f580d3025e2062256d05d1202088c1da86d90a9219bc26184590dda42ac40e883f09be136c8a8857f025e0fac069819f103612b2855d07d234941762a4905ca11f294c05c8a78a0bb197411186ed20ba443281ed523202f12e49694ccf8f720d3c38a4a838722333a51ac0b9146924061da8a8321f2240480b90fb1565405e54190f90aa6088c37386c11612486c05c8a2f26420e8c7b9851b15323d949d783911399240611186ed076a0bc436c86c10cba2404392839d06fe225c44e81431066)) (q (ReplayFast.packedGroup 6 0x166c605515fa2be2fa290dc62b0da6486a644cc8913ed45d62c78591088245d291ac591056e165411081f30c4218ac95883c707860a749594af3a46a2bca959c2b70b1e164457a8aff14b22c143e689eaa56316442c782210bf2110c66a5277941a56c495e524d888626a2925c22121ad26a610f89ba934b163c2c889a913493ff62c7859523010e665df8245178d0ade15b836514464c741cc862b0b1e40dc9078ffca387470c51150378c56186481b48cf8c4218a4369861913ee233ca0d8980a4172c7c632846518d122b645d88bd283122ae45688ab283147fe13381cea33708540f85113888626ea884c21110c53ff68ff8a7e9cab30ac5fa8247163926be102820917e51efe2c8859505960b040f842b7856e0e6436986bd062220648df82c90f7e482c4c047bf87322064164862b241e0adc3df86bd056e1b4c1888a228f7f163c53f91c322110ade9c29215073219bc18d86c50da6163c2ca8593007e26bc9af81d103a60c6499881f904820d2462e8c41268631dc5f482b702661efc3ec835b05f2028c8cd8b74935f0e642c785951caa1b4c35e8313007e4e1490a83990c4218647fe869d188231dc4d780f120a6444c9258cd0a227485436286d30b1e403c4d8834504920e8459a89eb0112444a925c43f0da61af4189813d24950ade10480d1056d492e01f862b0c32099c0e280df00f548de2c885930a021072911cbf10b36305a72ac2170592073a4d7c58f249a395418c49a9935e173c4d4521ba83241ca90ac58f15ea164457f85cf160946fe36286d30b2216541a388652499457e99e8bb69437152c573439996062bac8df915f18ba286c17886c50da6163c1cc83450632302417b8c7687330e6453f896d237e457c62e8a1b05e24e1436286d30b1e16542c98c7705f20bdc1c38b75181226c418c93430692028c8cd520ba0462d6a8ffd1c3136244261c38bf69437163c2c885f314353ff69c286d3076a18ac2c786190b2a1af418892af0fd2414c0518266943746fc36286d30b22165435e8a2306260c447fe81c514360ae40f89108943718ac9078a7f12da31dc8df93850d8a1b4c30c85910b2a31041338a1b17660dcc64583a103e227ac1a4911301e202248294ffd8d7a46fc369831116061b142c7859513623ff40e78345042e0e8462091d7855227aa8dfc365144616442c785f316062bac1b2931d181218ac9078c77244646fc8e1caf5036a26c28dfcc770c561864131826912e229fc1e0931b19160dcc5d94a198b1e164450c51b585f64a428d4c6d30d7a0c4a4ebc6290c32275a8c3c5950b26461a8d2c2fb1809286650885cd143139561b286c50c561b4c30c85910b2a0d1c92683a11ffa39540f84c45981631141238b3698c3302c63082fb16ed468610a8862a33703c401851958b22164c9ec4aeb8b222baa8c3c16521492bae57585d90b9a2bf2575c58f0b222bac57951858ce231128c0c217039d45fe5f4937d177d459e603859b192d2b365e78b23174e032c0978acca2c74abc0519052a2bf163c2c885f2a27f2ff4654859b191d445e07c93868b731bbc36d85cf230216e2889d34518493a2e17c82fb1d1543ee21f84baa1af11044dd50d181964306097819ea16b10fc291509f887e434281ec6f520793e8e7348f910af23e8a84ac57b1f193eee376855b0a921b748558fba9ef335cc24a8f789f073e4c7c184911afd422e32e90d6a0d301840328522a0bb018403285208f5319a438087a884d710d4135930e921f013c02985189217243c4858030a07f055c82849c782d6529436486d5138d40ce249924ea00f014c9f64fd584ba0f2229ec54f0a793f4e370854f29b518362ae84a109663e22140d56d0c4a4b9a127c8970fc222643e4889b0f62214431e822705aa0e1c37181b5141a40cc12782ff12560c0c2d0842d04160d8213dc2810c1a09ea13ec65b04f93ede32b82270c7e3eda7dec21d059d3ece36386d51f630e8c89f4885a0d641544424f7388661072398c6fb0e61346e38191e4997f044438f862908ae541a577c71f2a121512535c3a7216528f6095909a93bb130c8d449d7814a122a4ddc5910b1e17e22e2c38f25d90f7e2e485c307be4f4213ec38d0b8a0774889827c8dcf08b437347e98436073a3c7c3f309151cc632c903e8a5f112c29746e78cda42d22cec08b006113ee38f94d889e31ad435683910fd241321f4c56d1fa90ed6088803f007a0c521bec2dd26410b662bc8f5a839317a48ca81c90b8508ee1d294088447155c2ae8ab28223275c111837d0de2139c11d83b50dce1ae41d584fb0a3616742aa81112812043c8ea880111021cc2088c9d704760eac35c84fb04460df4273851b0b3a155426086f1076a1b9c36c873111062204419880109e213bc4dd863521124ad45598a37122a0fa438c85490a5647fc0af82d90222021c3c749bb957e548c57047318de2534c97094a9157e2b8433487308b3b088c1be823b076a1b9c36c927f0be626ec2ce85d90aae3e724ebc22306fa1bc4273823b076a1b9c36c86b90ade0eac27d851b24fe17cc4dd86350bb242247ce8e63157615e447e49bb95ee16dc55f437d84460df4577823b076a1ae44dd837102be28dc27d8a9d1dda0e7c84549bb86fa2bbc11d86b9137628ac2b889dc93770df411d86b90ae227741be823b076a088c4dd87cd153a) (ReplayFast.packedGroup 6 0x2d2484280b7164612449128c8f17f646541038c9c8567084c431826d0b1e16442ca820304162fec64e81cf0be6090433782b2856b1dfc15a833793c64b6215ac035182e012415a8b89025229445798753066e2bf657c8c90866f2bf419b4b4381962f3a57ec43f19292be60698bce866f325460b82b5171204a4528803500921dfc5798753027e0cdc0728129022e0c9463e83c115fa30ba579c5910b26108c3de924b193a10a453ac41b191d1ef62c785910f790ad615a8c7d14ea0f046174a7595fa305c0fe8c17009200d42c7859114ea1d4c21189a5276632723ded3b326b10ad660b8af3182e1ef457c8c2f03fa2d0c64880d5056a2d1e2c785910cde19c42f98c9c9687327c60b8af9185e07f402480350b223fec64e89a514ea1d4c57ec0d1179d2be61e38c9e95e7327c13883c7185d29d60978bce94a307f41008c2f11563272525c4e70b22164c2758c95241a323a4f1c33506364dd45c449a98092011c60b83351711269621192e50852263e91b8c8e91771b4c35e831326bd22ae2c7859126d6327a3e0c42313524d623dfc12f02091e8e7fe82410135184e12692268b7316442ca826d04f207dc60b42af826603443e082ae872f03140688b42842b188430c87bf042a468434d42158c324404848821521ad0e162e785cd16010cae878832a86a30d4c4c742b7806a426a14bc58f0b22165415b8297115622ec4d281d3256609b44f183970f461e441c28613182607cc32d806b0ba227dc53a89930b720d440da8bf3176e22b6068819e8c274acc13689a5117622b21c2c9e32566269445d88ab052e0e2c30986210c561b4c0eb8325063a0a942dc8b8502fe0e124f1c9a5117622ac14b861306e213544f1831d1895278e45d89a506e2184c14b84d5056e304c32d9046934b22ec45582970716184c15b86d30b2216548de89e303ee322452589a5181e0d4c53e4a4b852e22ac4f1838d13d5278e14b838b11760adc4f1862b0c320ae41314a198c4218ac02680510549278e310862b0b223fe49af829c917718ac14b838b2032278c45d82970716184c1e448bb91560a5c7fe88bb071a29fa4f1c6130da61af418845b99326163c53a86130b2a074c2dc89f692af317418e8c2491570adc52c4297856e0a5c52c465b8b22165410881f28ba31744028865a90af22ac5e1465b8c4218ac1d990d30ba31b4c88c43b5807a16542c9809101e600c21bdc18b01fd0a7e2c88595042a07ca14bc37b0cb60a7c63186131896215c36986bd052e2e1c2e883b5062603c40c59053178e2d1c03e8133119b03144aa80b28ba3255c1d389b6852f255c3098c4b056e1b4c2c785910b2a1af40238323025a304c0f981f7052e3fdc7fc81f9042a2d1c616831118ee031c4668a11143217448b24957856e16442ca895718260e9c0fb49578c26312c1a88323170e06040c58ba5178e2d1c062938912ab1da4467c791033d215e027805110ad0a7e14f837b056e18ac30c8591115a27ac15c82631ff2255a456c62b0da613548d688ad20e5135653f84d514450a7e1bd86130da61af4188829f0d7a184c3698311119e3ff44aa86130da60ed490d89bf1395277e5c08b990b6a2e2a4aac8cf0d7a184c36983111ffa25524abc6210c56590a4aac9bf02be27a2467c6130c56186445d82670da60ed435e916291770ae44f5429f856e16447fc86210c56163c2ca8063009a22f40e782b9053d22ae9938bba8cb70dec2c889e30da646b453b815f15f916e60da8bf486f716442ca82b704da07dc2dc8c2706f607742c88955056e09b4964921a86f716e41bd85910b2a0adc13681f7134a309a2dcc37b0b22165415b826d03ee163c45d865b03ba30541e288ab14ea16e453e48ab9826303431586d320e6233c4ab8b19049222aa4abcc130c26303c369858f0b2a1af44ab816d0626074c4c0824517e1233e369862b20e6184c607861904824d9413389570da618ac83986130d7a233c0b691cc92af05b49ae48bb86f616444ab8955243629da42bcb870646304a1bdc9df1176485411482d70b22165415b826d03ee184c32d81dd0dfa448c6128c0f182a215c42e83c50fc21d3c6068bbb06f60a0c06880ed2586020c3c887690efa02d499d8409232a306245dc26d056e164445d85910b2a0adc13681f7184d277e2c88afe9177057c5794613856e4b6430983c314962be445d838d14a2305245dc8bb0c42184c1e3862b056e4b641e1829d0b1e16444f189df0b9e27a257cc8bb0da6184c31583c31f8a163c2c88a7514ee173c53e4a518b222be452581dd15fd292e45d82b70b1e16445258a510b9e295a57cc8bb0c42184c1e3862b056e4b641e1829d0b1e16444f189df0b9e2bca4d2ca7703ba272a45dc6d30c2618ac1e18fc50c420f1c15b92d9053a48d46128c771882322c13889cb138622ec1b9832517664e0c5cc4613a46a26943094af395fa295c0ee89e8934b16542c792350c32188434d82cb0592073c369862b07823f1434c82b71816339c4d28c79049a2cdc57991c306da50ac95846138c26339a575d2ed17a5184e575858f0b222c043098af8a5df33442178cae88ef163c2c98476a5db2eec2da8be8a5cb10b464a52df97f64e3c60b52d98b22165498052d38b22164c20d52d1849209345f95119a8324462964c8e312ae077445e52b58b363012958cce7193e))) (q (q (ReplayFast.packedGroup 6 0x328a583c20d18ad2bf61058203041230249aa8c5c95f32c5c9aa8b1c86f7013c1bd4a7583f630324d2c007134a29d2579c0d101962c6a566c12b172529d699988ac94a3012c0248c18914322840034a4b8266315a50ac1f910c644424f1c0d3169917de2c8936f0bee278a509c2212025278e2c88a1526dd0fe609483f8935305449c049a588724cb24c7c58f0b221a5488748cf866a4b62456c00728ba2f72455c58f0b264f5a450c58f0b260ff22dccce7230a33022cecccb194613ac5c94165a4aa026a003c007192903ae36286d1009e014c28a40078b3a139c0758591265613fc64793391712001c02680511692305c5e7812b018a059464e84290b6a080445087490b721df45d380ed0229059600380b780c601944dd4007800e2d942ce80eb09fe2e2405b8c9702ca04f4314861921f242d424147c38a922b7a05bc00716ca05bc05b4165800e2d9401e85950b26461c0b280b7974e02dc5e7459d81d6001c5b2803d0c521b44315859d009e03c40c1818d20a6025c0528173192e150c87c459d971216e42ce8ba68b7303ac0038b65007a1b1436980f30262054c0c49053169231f402891271432305c2dc8325115d1eee02691f28f4704ac07693408edf1df4467459d979e02dc64b800716ca15ec64883b5192902de095800716ca05cc6328b23019602dc87b936287d709d43dd43b5827a510a1bdc0f120a50ace0c6851485631a442f940eb81d6001c5b28c95053f10fc5b14131809a0ed208bc5910b263dca075cc91193215e45e740b7848209341248bfb1ffa30ba003c007016e313c0808209040a30bc45d8bfa800f03ac05b8c4f0262001c5c480e507d6041457e80e5008e324405b8c4f026200d42c885930ee61de43be875908464d642138c8f083a139c08b831b06460a7c60b400781d6324405b8c4f026200d402782b30ede1de457c8007169201143a9879b05622fec17d939b020a2e9c071800f036e0dec3d18b2286f716542c9803b0b390ac60758c9115f20acc05b80071692040436986bd062602dc08088bb185e01146278131006a163c2ca83192662074c60b8c9d04820ac2003c76f0ef2013c05b8c4f0262001c5fd803f222e2e9c073837b0209001e3b787790f8630bc0758c9115f20acc02780b7189e04c401a82fb273604145d38007001e445c3a9803b0f362c8c12381b68f8702dc627810111762fec9cd817f174d1dbe0758afd0edd1efe108828d10c51dbe0758c91056602dc6278131006a1d640258c8f0ede10d464a476f806a03ac64882b3016e313c098875900964b4c64742b38846109c4c78c9481d72f3c0758ba701ce02dc62782b305e2040436986bd062a04c408287750f2622ec3b742b381d62e9c07380b7189e04c41f581050eea1e4c5e782b30edf22b461742b3816e040445d80eb174e039c627813107d604143bd87dd0ef21e7c159859125220d8c18d88ab0cb6327c64e92df0d2e17de2ec8a128b0b0204066809a87d702dc627837b85f23192075cbcf016e313c098810101d6034406580c5185e2c8c5a488bb007601340c3911716b632645c48a4b07f103ae05b8c4f026203ac0cf42b38b1e16440fc820d041232746178695088217da075c0b7189e2c1c2c2879505662fec1bd82f101d50dee05b8c4f020222ec6178209026200d42c785910b2a164c99881d1193a01e49378a7481d702dc62781010b0a2c1c1598bfb117630bc10487950fb21e4c3ba8131006a04141b1835b000e039407580e90de61b743ab8b8910f2269419bc8830e210ace3ca87d90f261e6c3ba8131006a081417d810506c60d6c003800f01d603a437986dd0eae06dc0dd875b0c7a212c1f540b78b2202dc1598c2f179e04bc4568795066e32747fd8c9e866f0acc617820b179e0344097837b006a2bcc3ab42b580fe026a159c337056a1dd42c7859505662c8c01d808b244a2fec63282fd179e04bc08280e301ca414c0278b8885670ad48708b4305662d2403f809b04823ff43d18bfa85672d0c15982b50ede2fec5e7812f24c21e8e1268c6486f701244d492d9182d0cde5d380e7056a1dd45e7812f020a0ace178931d17f60bf463240b7820200d436886d30b2a164c64882b3016e305c0248afd066e30bc0fe8bcf025e1efc63e87c304e62d2402689e30f4600ec044837b00611e8e4f180b7182e0cdc61781fd00920acc01a8b230f462b324f1c337185e02dc60b803500922bf40fe8bcf025e324415987bf18fa1f0c139818516911f0e6488b47056645923dfc1fd009209c45a391648f47163c2ca8241048e49145fd4337979e0cdc5a487bf164601fc15a80b7182e2bf402482b31922438401a812f0f462fec9fb81fb0eae1db425080b48f7f16542c7922517f602dc60b82b50f361dd463282fd26da09043e1808b0f7d1f0e31486192962120c0b887bf974e2f3c3dec0e70f7d0cde15a8afd0eea01343b78bfb179e04bc19b803b0112414c0718c650f070bf40824337816e305c15a879b15fa1dbc5fd8b23066e31923b7c04d043a0ad4870858f0b2a00fc98e81cf244a0bc41208b2324c24d840948ba7222e2e2219bc24d26d902de1598c910426218c05b80d5019230bc1468b488567108c3de40b7816e4b6419a8b89025226a418d80350eb21e0c9ba40b78426218c136858f0b2a0cdc3c287830f861dbc1598c2f051a) (ReplayFast.packedGroup 6 0xf9c36886d30b1e165407f814d16ae2cf407280c9018e2f5c5df843f244a0e5408b8bb722be2eec5e382fd020a49649c7439789b22f820a6c03b0b2a164c3dd4107820e04c602a8bdc820f041c0a681308373001c1f3859b24464c8c1918b7e829b10fc08380cd00aa03045df84bb0d2e2fb2098c0cf00aa2f5a083c0551625016e3be811480ab016c00380cb018a0e5c02a8b2716160e543df8b35163206ec59283d50b6a05345878131162203b408381b9081e1e1c99d41b989ce0ed4596410780aa032c0a68b0f164e031458583970f7e2c641ca8b3503762c942da8107009a030436985910d7a2c34596843f219e22ec58e8315237e2c5c17d832313d904c600381bb164a0f540988187161a2cc427593e310e505360658055072e2c9c1ca8b35018a2c2c3df8b1903762c942da8107009a445c0a64107800e163c2c8803f020e24e20a6c05501960e5c0628b0b0f7e2c645938395166a06ec59285b50c561b4c2c88b11163e41cc53b837303162c82083c59b162d01561cb80d300ae030400383e70b1e16442ca86bd0076489402a89e31802013404487bf18d2414c60d80e3029a166c65d84770bce041c1bd818b03722da4640877b05fa1f749b9818d18a21f4c9a545e78b2a163c9128c01000e0f9c314861926362da49b68241112a02b2083c0d300aa0e5c00385950b1e4894600814d0b3632ec10f89e3009a00ec044905301821b4436980ff020e05cc03d8443266511de06980550b2a0e5c2c792251802278c3df8c1b009a00ec044905301c6015c3cc879f0ef206e45c6928908ee0c8c64083c118a106e6634803b0bcd05360698595072e163c91280551802278c3df8c1b009a00ec044905301c631a402b862b0da605346408fc503721e643cf877908ee2e342f3c37b0f062da223bc057064a4a220dcc1a300b2163c9c781b9070e29ca0a6c39707820154069839713c61efc60d8c690b2a163c9128c0100ae016436985910d7a314418882f714164e3c3cd87d706b64dcc0ee8c81052226ca02ac0c500aa2d44062805503762d2c0038397072a2d4c2ca858f244a2cfc2cd803b0182164421f814d1676045c5a085b5127a433c8df8b450646291a0a6c43f000e031402a81bb16960f541cb839516a616542c79225167e166c01d80c1009e04e4867807b168a08445a085b5029a1fec6628459263d05360d1805b00b21eac3d087f703c64e3c1a985e6822f014432d90cf237d015602a804d007602240a8905280ab013401d808920a60e5c3df83950b2a163c912805501821b4c2c8814d017e09b4148887d0e8a06ec23b811717e22e845fe8bf90b6a29dc1b98bf688ef038c00386290da21b4c2c88b7901fe2dfc5c08b8b13be05cc0d183d5251e29dc2a184770f4906ee2c885932825045e00387450b36022406080bf072e013401d90530f7e1b1436886d30b1e164435e837b031a048457791e5022e0a5c0dd8b7116ba1fc45b341bb81121b1406080bf23ca0a5c36986bd0da22bbc003859b009a00ec82980e30f7e163c2c881bb05fa31cc6098c670fe32a942da8ada8377015c02c858f020a1dcc3bc87890f3e4e3c0dd8ba318460034552814a8e8b0e5c04480c1017e0a44136814d009a00ec82980e30f7e0e542ca858f244a015c02c8b99184a3024645837b16ea339c3a281050ee61d749f983c712ad1d165ba85950b1e489460482fd18ed11de00380390b1e16440d1859b0e8a051c56d43958882263a0a6c0890182053405f41e187aa102a0a6c595072e163c9128089009a00ec82980e30da21b4c08780ff02e611dc3df805904da0a441ca8785029a1eac5d18ba103c24fca1cac0e3072e1efc02680570182044c1ca83250646313410e813b213e32121cacc15063e303c60f821d27dd05361cb829104da01343df85950b1e489402c87850efe1eac3c5839503c2305460983730a9205320f0c5950b1e489401d805901820c941918bf9189a068c10e91750276078403d8c8b086616d463f43958fe21eac450839517f24fcc60a48a198264fcc5fb4477872e1efc02b80590182301c61081a3017e09b41488c87064a077e0ef8112872f034406980c10da21b4c1cb8af318660134044803b20a611dc08788a1187605c40b980fe914303440698c33000e30e421f84d916c62d7a23bcb83031a30f42bb8c39187610fca1642b18b1e164415840a185224d42003c00728ba001c4558007134a163c2c9935701410ff62c78595269e489488840a18142334410383fd03f2082c23b83c719a911de315858f0c3216548ff8bf28143001c2c7930d160e2cb44568007134a11dc9a58caf01a64bbc65188a108b24cb40508baf27ce4f145c9875f0ed24fa40c68b508143001c4d2847725de2c1c59683fd069e2be446788a108b222b465780d30b1e165403c816f26d21d4c87080a10482073c602824d18dd2d0e9fe875296474d4415c924295f300d401b803315f22c32467ca51119e4ce2583c007134a163c2c9935687fb001c4d28b070b1e164c1fe847f16592c1e4568a4b000e269423b92ef0b1e33445838b6d18ae2c8c9868ca29647083445680cb0066001c025926f0ec600cc3a987750b1e16542c9932d07fa01e422c809d1fd2002c1208105039e4692583c8ad019600cc5258007134a163c2c983fd261a11640b78baf010202743b18b0724de)) (q (ReplayFast.packedGroup 6 0xfc31c88a9094a1fdc2918e9a8077005447f88c90dbe245c033806d0e8a056c25d803b008212147dc886f10425324a2d892d2a8a237a00ac91711421fec2508015055209da00ac63f044a019c3a2801700d600541678661088e01b422c84b7186a30c47da886d0cee256a3fdc8a9002b005413bc74512b50056033806d0e8a116425b815b002a005c05f803f09461fdc5ff8c031a8e07a41d58e8e83d318dc13a827703d2569c43547f7919200f401d803f0fee36dc1308da5078e0bdc6ce47f791920bf417d8f0311920bf401d803f04c20f1c7a147bb8c62121a3c3c6c916111d16464815b2af61cfc035806906de1d14034806d116d056e0ad896c8e6f1c141d287368e8b235c42b453d9dca343c1268e7a84fb08a413e42e585ca1eea26bc6e3240111de29e902b2a45117e0ee873085cb17642e7894882b7056c1a4878709ad056e46482e502b6117c391801700ce00fc0358477059e1d0473d447792ca0b9422f895b1142197c01d803f008211dc3fb93151286226c324883d0b56172c33a86790c6e127443f88fe88ef0e4c3a242e588be256c17288a082b7117c4ad88a102b60b96153847682b7056c01d896505ca343ca5c88a9049a3b92172c45f12b6228400b806700d60b3c172894325561fdc1c987fb11910b96033845f002e01ac16786ed12b6228401f80410c9247142d785ab11921b642e5922911be0b94455415b88be256c450801700ce00f401f804100d6056c15382cf078e0c3c46489650dda1b7c3fb89430c9216ac9b285cb046222ae477839111a60bdca3647f78dbe518c955874591be0e4417288ee82b7117c4ad88a102b611de154874482b7117c4ad88a112ca11dc435889320de4c5446f839102b511de455845f12b6228432f867508ee1fda455c45f12b618e43a2d4b9115111de33a85cb112a23fc0f4891688bf11dc22f88ab00d200ec0368745048e148c6894745914211dc45688c912ca1bb4469815b00d200fc035836f0e8a39f223bc8ab007a00fc4b28477119204441a48fdf11be02e447748d7807a00fc17b82f91b2d215e01e803f1d0a0bf46d1445f807a00fc22f88c902220d247ef84d791be23bc05c896488bf117c4558477870e215c477445f914222ac11288ad1192117c4a1896509ae1bb44a8847702b6234e16a924888ef259437688c90cbe237c3a2839305a651fa22fc8ad1192228445582250cbe1c5c31e81b5227611dc3d787fd1f92111401d803f00823a3473a8d030d2e1a3422f848711fd22de2918f48915b228445582250cbe0d243c388df25ba23ba455c03b007e219c45448a1802e22da44ac03f00824b3a43fd4bb090d215e01e803b02aa05d226bc641007e010426b4787822244522ddc2d30839106e0ab8174876b048c1a143ad8a0214721cdc6510ce9056e84188ee802f005c1cd803b007e23fc454822d0c960ae4132401792ca215c464839b11fe005c0348067007600fc035806d0b7623bc3908237075a226443f815b06de1d141da866705823954636841a876b01ac034806700da056c46f801712b651944a1858f076a191c335863308a2106a1d6c82112ca0e6c47f85bb11de215c00b86ed0dba0eb43a287148b77215c464801700d2019c035806d06e2089c1c382d50f0e056c43f88970fc20de40a1801700d601a4033806d02b621fc44c8821112e1bb438b889512a216ec93648958dba53049048935097e46ea43fd08b122d21f62618fba873701ac034806700da0e6c0ad801712ca153c3f889168737259422c806900d61e1c1cd836f0e8a01a403685231b3e42a42a94857802e0e6c47780b90ff70d2446f47f7928617644ad42bf808e0afa3f8cfc71fa2422a3e9c56121151eee2e989388f4319042d7441d8b0e43ba00cce0905fa388a00bc96d12ca426400b801b2392006497b873f122e2544496918312b500664b290990f0d005e43f8069003601b429180170032139c20c87a102be234c20e918b11b11e86036801b09ce106447283a9217a23ac20ec4091efd006600c915511d1006643f815f0f41005e43f88db00d2019c00b801b00d601b41d48ff3217a1c0c00c894d083a0494493891108123b146ee83251ea91e9620481688f43472446b478791be057c47747838dde174c861474591be23241a989648bcf01fc0618165210911de2c387510f5a44ea230c6e122b1106e48b856712690ed601f80410c8e106a0adc15b0aaa148c38581230a26555c36a94e082b7056c03d892d0aaa52d41da8569122d106e2fd85aa876b157448e43978e16044416e84fa8693044416e9568854b014402686310c4a0a920adc04d009e15541dc819a82630364abf41178862056a06dc0db08664e4420d4107a53649649cd405780aa2dec0838055000e0f9c314862b0da6186402b816d02e62e745f08bc720e6045c0988bd7090603242308b3d14be0dcc0508bca8263015408380570b2a163c08b922502da001c1f3839522be04c40dd858f0b221654574819310ca2baa098c5950b1e489400383e7072a457c2c887bf03762bac5744117820e015c0b680550da61b4431481730a861b142c78591177e031c06a8b3d17ae05340dd810917a6045c9aa831926620d2442b92ed149d045e30c8be10c56098c5db8399253d015e0838055000e015c0b8839716ad015e09881070076015402b80c1000e) (q (ReplayFast.packedGroup 6 0x4bea006c273001931f6040807f1a6531ce6a984911ddd31b67c18493091e35aa4a8cd2d092236ca29ec53d22922542418c5591062419a3a8c2290ea131a65c591f498cf312c53b4c658cb24b02452c5e5114a426a631c4c722d2419a628c0dd1f79313e08885910e124afa626c5751cc1312e8f7906e9677013459d425984b21fe60d381cc8ecf1694a10937e881b037c21c93ca813f10941ea8491013e10343fc8766987b039499d49a180ea57f24ced1c10abe3f924bbc539032520a62c486fb0982102443c882902d125d64ba8976835b06b40f94999933a156c2af8998933b26842ab899c94771be437a86f7147525de4bb899284fb0aa413e4c3781b201ea61ac5a5258d30ce0278051068530c641f857e87db06d41f68e92985f048c25b447788ee27fa5c3c4c3170d309e113961094131954329864f13a128062ad855f1401281650485571409284637086e51421308e1268c1f8b36268a52ec07300f20b3a52dca5d094e129452d4983848e344a4bdc5791f1925de4bb8393130525d64ba897a864f1be41934a25832a58dc05f49f180f201d428e4989944a0b4c4f8497b93120e344bd497587220e3c4ba437586ea21ea60dd3510325306617081ce924f249c41a4b278aae5324338857c86ff1154593416385da058c1bf4c178dba1c523a5c74b22a130567818f2b063a3ad23a8c6550ea1304e2ec88c8981b130c1f691571759300e31e9490980318dc2538caa883b0b5420e4bff8256067a507c6e10dca283a5fec22f281d2fee21e8bf987ba0fea07bc54301ee04325e7c08102912e9e06587a2974b087410c82609747039c8da4ba183be0c4417081ee84e309c49d54b9981ca4dda22ec637107a11744274b938dda156c39247f18ac21fc25c6c0d30e2a1c4445291b69717182c30395b8971303b40a54b8796d2156c8ce4b8396d2156cab241df85ba0c42006c1fd0f4e1db4059800b001a077a5c0c39124312dfe10b831096f31be45b488390ab61c5c2a484c30a56182c307872d21aa225a5b8c433283d2da62ad889d24261cac32e8ac094cb29ec4d692bd14410ffe1d183ca822f045c9d083ff0a1d25162aa8a65128a156455d4b6782020d3c18941c38386522a5b2c20f29dd29962ac855b158905969de807f02c919ae04780ac87730ee40918fab03da19ac532841705ce02f4ad64b5f8552527a5aec0e1263245ec25d4b53815652ec8d54b4d86461e8a5a4cea51d3216d47384b4781ba0b3a4a4c3931291168601b80390dc616825a2c303223a094a5a1c2df16112d06191921c967f0be494849a98df6102432c85630896131c8188496802b00544d4437b802a0dea59dc015213d174600a85d0966b005490d4b31802a461a593c015197d2c9600a90069643005483c42ad802a0ab258ec015256d2c6600a9618962300547d64b0f802a57da173c01505cd2c3600a907096170054ad24b07802a4e3257cc0151f9d2bce00a949c8a7f005429f42e3802a0b8a56dc01528e52a9600a9056948f005497c4a29802a5092505c015219d0e0e00a838293db00547f849e3802a4ab24eec01520c1133600a84cc857b005415e49c7802a450a4d9c0152289269600a90fe931f00547d7496d802a3f9a4b2c0152195256e00a905e92af00548294031802a00c203dc01500f525260ee894892a334541238e8c8fe71fcc1c9839114512326a2d88c9110125360aa83b720e925263989055186d250e12d836525fd24e600a843f217124d609681128c1b1164306492d81b23f520e4c6630391249e38c89dc84e30c94138491d806e333a2dbc6db0b6d0ebe38c83ae80db128c036406b8a9601aa1efc62507bd13c632f84f0911f15b444748df870e237a45bc6db116d22d609488b4851b039c9bb41e1884a0782098c28d0261245e0fd93f2922303149c4423b8e0a08ea373c3b7138d0ea61d486e691ff190c83248fd822246e247ac111282923be08892ae86230444188431782220c5a374c1110dd1168e08885a291d71aec35e86bf0d720c2a474c6ef11f9239631292728627044418948df8dc64cfa46dc61d2ae5236638c94f691af1904a2a48c98dbe4b1245bc6ed28dd22d607281049167005412d9225011652c40b89618915b0ae44df48ab8a9224da454c8d5280622d2452c1330e292286028804d009e0e841a183c7053522568ae91530be9068e0d1810684e309c40fe87a6862b044418a487f8266020c06292c306e61e4484d87890006052242bc1112045161612485848ff700548fb47f780662d0a177c213060a06b4177908703dd1d160d1938f0b9e078a351c21906121a8c94246a7827a4f22324c13d2051139606580d31a451376204923a896f0d0c903834686933d5c6b184911eb90b9606593c484ef18d4378908882b7194c41e88150946467a036c4470ca6125a035c4a722ba155c4184069825a3c72033c4e50d4e1372020c26104ce069c0e8403f802a013c87e403d863e4dd201dc03301964ed200dc6170c4e09a200ac015022200f401f8fdf00360d2400a401b91de237c0af8964802f12447c240158e8a256c4b2891700ce01b43a284bb002a005c034803f008201ac13b803b0b96176400d88b311ea12942d585230c920b3c45282a91de1006e0ad891704ee00ec2e5806d0e8a006c44a82e506aa2a7420c427780ce01b43a284bb00d2) (ReplayFast.packedGroup 6 0xcda546c5d90ba62a3221ac435083d2f4e93f866d296a576a04fc00715d62cf45eb8bd3013e2c4a5f1c6350db64b6c9704bdf894a28da5bed4b5077a2df25ecc38d0df92f3601a812f213509be21684291ee1090e121826f0bcd006600c8d871b120bdc6c54bb1979a2ec46d282fb1d0d2f564d283c897a3396c69e84951c992f365d882f905ee364a5e4c5790af63d2a5e2c639295d2ee691094a715d12ec673f8d9d05fa3c0a599d3d524c62cca150c32d0dae18ac15045a78096169a5d5c1f903ea325a58acb4f16292e7e33785910be645fa58dc5cd0bb22932431c00704c22c6c6168c4118462fca150c2a110c52e5e18f83251d612e3e01a80391b5d2df638284b696e7020c1d640ff81fe255a5b5c70512b92d663b7933a823304ac08c819e969f082c101820916523a0a58acb2916292cce2ca86d6965307e49898c96962b08141068e78955b00e484d401980320be417d8e0a950f15e477c497b92f63e7a540cc8b0a29296e3a083ca87530ea49a84a05819e034c680467b81a619ea500c04d186d27469db80ac8ee7085c10e830e8ecb1dcc3bc87690eca4ef425193f6937b16d44e8495da3ca4d4233dc0c51ae519e673d938f1d5917fe33d85ff0cf108d63288235147641224aac5fb0f5201ea218c053086201ea3c5c78b0f7906b60d68ff9062d1fde1b98a5a8f171dd43c980d121811e067c5857b1f311dae09793ba866b04dc19a812484e304ac13845a7808a34ba205c247183d0eb64aa80b4856f03e409241af8f26434202dc71f056e016c0d783ad0af2169c6588b6b02e605bc21a813d0aa614745948bab08b2139c28082e5171e1d8c076878126750eb60d782b716e6333421a8b62835f016c15b81af075a4d2466643ad8af24d2465841af80b606bc62d857918a506be02d81af075a15e4080871f0e3a1b3c635831305f2102a1d6c1af0a3633320d7c05b025e0adc0d78cb901a633342808b9701ca31d417c93ce835f139c2bc8cb10a022e3c1fc82f918d5016e15b81af0e3e1c743678bd917ce2f7c2ba8be3075a016c06780d5162a2f040b88173078e2e7c5ac8bc906262f1414682f90ee61df420584e70a0221cc5be440b940228121d6c435024e102c1d68b7c881704a45b18b5880b72f9c02d8b7d0a022ab202dc76b086a2f64205805b085e513c5f5405b808e1e2c5ac817302de147458a8b9f09ce4a1c076805a8f17011c01a87490c471df428e84e710e5102e3b5813f027a2f145ac871d0c46186c3a0840b0d3a1e2c1fc921d1682139c18d900117791e2e17c8bc888170f145e6840b17911dae21a871d0a4604fc5e28209041a2f0499b8bea8b4f15e42bb8cb6856f1dac36186cd0e3e1c7415b90cd0a3204e42d385228c5b257453442b78b4e1dac0d7871d17ce32e4653857b01a6012c2138cdd056e0f1c62d8133266e338c106909b006a00cc5b9817316650ade65c8c3f056e45dc62d42b7994e109c02580d30e3e0824099855308b20adc5b9816f02e62ec43fb8b32856f04cc10480d3056d169e3b58623035e1c7430d84430b4e1a743a045a78ed6110c21d842300f206bc38e83c70e820b2416089bd0b4e15e45408c528b4f1aec30d85a70e3e1b3c3168bd917aa2f445f58575091e2f8c55b85530b36121c5dc81730f152a0638f862d0c3615e42bb81331942324c65e8cb7009600e410685532136121c0629351169d26f65f38cb9194e326c6718c5b01a6012c01c916e8f170c4c0ea476b8d9a1b0c2878aad19991616316861b090e154a205c2f919110cee1c78391137906be6618bef0af23392008cc4d035e2a040c0818b1ca637d46a184270922020c9f4876d0ed61fd43c5833b09ce102c9fa801107a6391c21d83f70b0a05cc22c924f19fd1616733854902950cee5408e5301e204d409286a70676391c70993a30a3a110c73541af989a15d42c28181150239440d7817a950304d498341af8aea16145f28c9f189a03c409a804f0302062c6f98d4127d21db43fa8a8109ce32fc092853f0a820cec30e862508a252647f681af0cd52a06247813527ea40a47224585989a04d40b781730b0a33cc9848cfb0316123c67493e90eda1fd454093f5205233e2540cc4d0ebf139c28d4585989a32ec2c2875f08ca4c240c590331a751d7e9848e428b0b313465d817302de1274540846519ee392c6f780810b0a1d7c3b4818b275234e22c2c16f1bde16141e28e189503123c0788c4d293205cc0b78857067e04d40278cc5031626cc63e82e309f64a84540855f150d33162a8818b18f9330630c8629090d31f62478c4d1976033c0b78c7d013a1d8c3fa8cbf27ea493c69c4cbf81e204d4273855f254243aa65dc1352051327e6268135093a186c316871f17ce15d45f1855302e640a42434be597c215d45f2433f867e50e2626cc4d02e639941e28c9e9957033c3a487570ed21d8c9de84a10139327e0c5849d189a05bc7308d3f1c3a33f46f892390926161492a93bc989b313472f4c9d82220c1c36b4c9984b652c264bcc971932082c0fe8eb29933325c75382011db1325e0ff820d04123aaa64ac1a520410cce19995e29923499c0564c8f841a53f2645c1830a1d1fb610881ee8ef753a41b9877b0fda0e22644c129063e240401e4c87a3d200c2640c7070a29059e0b38030919316242e988c898ff3eac97b9193005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc1ef8c550dd615068618e528a7f49ac0d884450e3e1c342cf830d20b2236a220cab50e2e19142a1896d097e13442678663208200c40d881c10b3e2ba472986dd125e482422390f313110c067b28f5b0af638ea046c2cd1be901a60ab817b02f21c7c06f8e43263e10cc2208069060202b49ce868b004e009404685430a8203dc94292f30d7e1b1ca2f8555282e1f1c9fd83cd101a0e2c55a9131225a1cb444d88511e9214fc7cd8efb048a11c229fcb4915d10c060bd931f0882390c0bc864505920c0434d9633081b410418480f6860305ec1648645069e4c7c2208433081a127404c817902021a044b6844524d616040d892850d4600ac988853f0d721b642aa85c106022a8456c8ac515fe153c7bd4301a262312c46e854f1b0e0b5418087cb0f8a202c44991a708d923765448a9925062a12034c15702f6037c38f8069015a4e74345808d25e60f42034d2f502f64c7c2208433084601e42068e43093a191416483d10d0225b4222926b00d216068d98ada80d306c41c5817902020434811802b0a7e4f542aa81910d721b644df83a30b4e17045d58ab5159e44b462588990f92208472a8d8700d216048798a5721360c0446e835312c539568988e510a9e305c1a98a2e975b057c5274ae995322eb45744e53953e2eb45784e518a9e2a7a429c6910d2a0f42127ca21049e26b22cfc5b70b3e214a55acab516090d9e1b4836700f53936567922d11322becaa78ad08b3f1b842cf4d879b0e29ea705ca5f153e02e45174c4b93fa280c4fc8a1709424a0a4d3c979130e312c4d34acf8e52484c55bc6f715a91c4e37692a90e251b6e36d87128b6f2c1456c8af515fe16dc562459fa26258bc392889b113220842cf4853956e2a4c2508ace8b3f167c5368a7710a629ea567cab7159e4a0c574459f8b3e2a2454f88531531167e428863b2cba167c4f385cf13c138267048e0a883b1c6c20e499d894e153c4ce4e199c323d12709c54f0fe137be6f78f449bc3384c7cd4dc39bc23e6a661d00b218901a666180691b85382e72f8f970af23e1a704ce0b1c1137be6f78f469c8b12c4257807a9c8701dc929468b8d021a2a0d3c1a7042e50f270cce310af63cea70bc22f0061384e84a8e649c1338247304de19bc23e7a705c5770aea3962704c57b1f112dce0628b729beb1a34335468b8d1637ce06f866a8a672da441c85329bdf15dc718497f934610744bf4de18aee39926eeca670942297a6cac6811b2937262bc857b1ed936ce30e86250d3d36be4f590e714fd2df62b89545024619a45be4da78dda3f2a6d0c39d032d367e00383e701563132634c55b0a9231a26ced2bd1f9a484a634c4c318d1365634586329b27110c21f869c95472b8c5518ae69b17110c21f86a0890310ec2404ca9800e10b42128ca89b130b54879957b1439361e52f87f114cd35ce1d18367079d35be0e2807a913f42dc44f4d6b820235a626190e49ac73e049528ed49aa32da441c95609a8f1c5c37a9179214d350e33380bb240935065338a372806275269ed0ab107d21d67e68b808d57197431f8227257a21d485b86ab229534ee2a48ae0891334ec244445388a602fa69dc44f299934e6249848f1a7534ce06287a28e733e8c39c8e5d0aee3e4a39cc5750af639b2149c7030e710a1e14382930c6534be1c68a769a47414422b80be881f1ffc20741af85ca43840d74d038af23bd25acc0ed16b133fe076933a99c333f467042e785ce0d1a67ecb3121f132fe8e88cbe970f15245c34b5f8e325462177c63916bd03d607a82ee83f707ec92b426f885e09ba3b3c21b0ecd33ee22795988dcf15bc3734cf98caa479a587c643161d1d161008744960f1c7c5834b1d82222c72552c631154933de53b85cd14e533ce0cd948f01f200c2674c04b008a35a2672d35119b9338e381952e99bb064c27f819896531254777431f863e046258acb291629333e439877d0f2243025c4c08317112b2618f831d1b9129f62a489da94af03140688d50909321242cf47f38fe62b2453e838d14ad2b263f989e895230d9461b4a8d951a2a422b2d48d1592159c2b28aa895932ac42b48ac88737412c821839a999b185c30f829c998b4bfc8cb83448ce33b8c7a786711e7d330e099812b1ba113ce37b872520da13ca65fd2bb03ee0b8418841d5842e075260ccda71b420bdc6ca4361806a0d8254bc6350c72268a0eacc1903a92a4654b8a90997b00b41fd4cbb8846426a65cc443207532de0738dbe98db31b47bc8f82996308140ff8e7089a7134c7634ca7825e04cc6d14481887e1202650c0c5019633b2269c3231bbd0f861f084d2993f389c6e283231c29005e00b8f94993706ac0f74c8b99163c0264bc64b04cd324e09581331ba5322e75685b51ddd32260ff8eb8801b35bc77980c7001917f62fe8f00801b378478c8ecb1ade04b40064c87811602b23ddc61f0f7531f629c855298eb314c0b98cc098d7114c04b4c5ba52e48440924c538c3218a42414c4d8c3218a42454c1998320c4a5f5cbeb1c6931061758163190d306660c830e81ff1b4c36880fe987f28a41894c3781e2586a006c3230019169e02385a6969f43ec2434b15962a2d3c73982071db109a630c862b04d1097e12b825f0c6530b61d58196983f1864315826697d7385c3388e2e97cf18748e94be58c2e567a19bc6df10f2) (ReplayFast.packedGroup 6 0x260e36f966e92ff0bcc44c47cb873a1f2a424c635109116be32585af04cd25ee1638fd492db20e444e908a84a318e4154822504a125262ec8be2928316246a3492f9d2a2b5246ed0dd1b5d0ade0cd82b7033122de09b929890eb130443a487793de02e451048758e360b543728fee904f270405c89e6901b24bc56047fb9586057c51c433785aa0cda3e6ca35157119ce260841c8ba3209c33943b38fca19a467c42a58ba20ecc4a082a516411f2e0b592f11621056e31b815a8f8f1c3424147a1a5160a6a3c0c39d23d51cae1c8887510ed0fee5c08fcd07f51ca68f5851f06dd1c3630e86250d311b6661982e6835b084c0d6836e8d8700d48e3828c8d4732840618d448d17001c1f38cc080df01dc037468792f6399233ec081010633b21f5c08307d517c611c8c6a8b830b7418945b79dc635741398eb68b5f11ec02d84748b4f2f94a1a459f9932096c013944a8b031c7c29b938b0c65073634281cc84bf037412f866a801b00342c090cd0ae6332a2c0cb310019150e0cc8195074630da2a0c3a306ce0f2229fc3652b66077a29dc9a1079111c61e4868d079511ae2598e0880df01bc25d445784b6075222ac0c501ca110617c93fe87db0834937424f826604ac6e740df849e3a244c18ee0801b003406f84411b86382422a83c5078e05e41f68c3688ab037c0068179186e0e8c1e4840d86ca408a1ffc0c505f250121f6d2f50e820ffa06fc00d02f6110470480df07da022451243ed801a11040ca434781a61e8a0f7c6c30d9e0d1a0e6c68f059237ca046c697262d00360068441081a11047048def1b860734006808d219a4a7c693824908ae3be2046c4411c12023423c816d001a43340f78d8f09b2391a0f7c57703dd023622081cd1c1202341f68d251bde370c006845504924dec77b44578d2e1d0222ac9991f2d1056994819e87db003487c41cd839a11043a08dc287bb50cc90141cd801a0fb41648645082a12c425780ab23fa05f44338be7046608bc079848b0062464c1ee8cfb039910560068415088300342b94415a1f210368668f9687f70e4482643ed8ae638221efc2c90c8a219c1338ba5045e07421d6c451096502a65ae84b2801b02a46f0800d0e810a1e9218192846b174c53b41c98f02398a054c383001a1c7c0e4815720c63f64a2b817902f61afc36384d10aaa4c94054847d1ffe0a1c1a7813b250a04343fd85af0e820dac1b29299046a0f046288193052a2c1a11acf49093a0f341c583a7156a08d464d92670c9a1cac44d8899107a20841d68a970cee0f7c1228ea087bf268c45b89ac875b2c043768c16846b171c11a8af7075a322a11aca97177208d21d6caf7135609145a442879fb213440bd80a5099e00c423e80a902f21144831871f0e820f441e5828714ba268408682e102160c4410b807a849f093c686824d1ced093e12482451a0907be6dd8f9709b23dda0e6d60f021635ba0e4c00d096506f606283ac815b29bc520815f15ad023606f8c8680d304b46e0400d87060034228864300d254746f084832c4249d470480a90aaa02340ab8b0b1fb205e425f86c709a2133c0859351015a17c457c40ad82020f9c32183fb27ae02b461b8193078a1a7433185b72c5e44c43928899100606f45608ad514aa2bec4a489e6837b1b7427040ad87460d940ef94372b5d02360348e090aaa003422886430906547470c92752c4213540ab8b0b1fb205e435f86c709a2133c080902301ee00c49c9935103263ecc1c581c914761ca444c88970fc22994adf8e9480d300340ab8b0b1fb2515c0bc817b26a21b5426884cf0aaa029423c803100d2042c722836b037a0c42034c4af1fb2431436384bf0d7e114481180f703263ecc09d838b10a653ac04683d10d0a01a2046c68100d3170455a8acf226a44c438b889900d2283c53d90f310f501a689a86dd10f643cc4e48a2b14ee1f34539400d82ae05ec0bc871f00d237842069243011a00341e181931522408a046c683011900360ab817b081a01a470481791bc204044df83c907160e8c0c780ad11de0032047c31125721b541bf8542801b155455a8acf11362264428880b1042003430e862508ae115429d837f0d3a585c37592b90b9606c42a0400d82221c7c2a186d50d8e0c440d892bb001a190434391070399003695d81b1156a490c04c808f0cfa003433181cc801b56741f3824f001a07bc54f84a1158107be49784a103dd093e2388e51125e07bc31f8447094211aa0f7d5bf1511073655a859f1ca62ba44978447139a2a4c3e68a2e811f18cc0478414815b490c70485551c321c7c26a80ad0c3a1894335807300e201bc806810d0b4e00ac0f7861d0c4a1a742e58445159e226441081cd07be315437590c314f62bc44b1824e839b2b3c44b87e1134e312c72692bd0b5a319c51540ad8a8603dc35f84bf0d8e133c03b807500de10648d880ad004e07344068a3b0e5222643d08a3b0e2e44d41f68d8721e625fc1c3887b0dba28821f6c4711ca21b7443d90f313ea297c6ee83ed14e51036034815702f605e432282c9014e110409d853f081a25b229fc62524d650d435185ef142511060ab817b01460b2432280691c1205e42aa89bf07920e2c1d1853f156a2b3c44d889910a2110229fc17b014646cc47785810062133c2a1444190420b24220862524d650d40d892bb0b96)) (q (ReplayFast.packedGroup 6 0x218c57e81bb119e0cc40b781730f7e2b3420682b283a3001c1f386210c3231d434e81d1048a33520e8c6190c421a749aa831519aa1d043998baf195e1fdc64240978b1e16442f980972496214a04bc62b0c3205cc13385950b1e1fa42c885f30b9605bc31086d30d3e025c5258311135e074402483c90e7e0e2c14b8885119629dc45392771275025e2c8858f0c3218ac0b982670b2a1fa40b78629276610dc467820303a2025c56642038b2a163c3f48c05040630e20e8cc2b019a001c01c875321c231bc59692d117510536315861904c6001c1f3858f0731002600481d10c3218840a6869d1b262cc460541d183a200240a68245053a00240e88245027e42d414382a197ae05d2143c62b0c32098c00481d10e821ccc1dd817117c60a1a0e8c3d1029a00240e8829d9776307c0518171077603fa0e8c6190c56098c59b86190c421a6c0e885b9087e49ea0e8cb010da60c5c2c7859115ee2d843008ce6829b002422191d91375002600a86190c42002466a814d048a1a740dd8331000e0f9c35e86d306262c540ba847b03a2490c2298bdd00aa2ab20e8ccd5029a09140ba86190c42002434e86d30626163c2ca903703a201e4598424596561d020a6c0150012300466a8175078605340dd847b0662233c259824517764c7412080a305e24d9c9a781fd178e2d5c4618b9c848b19bc315861904c6490c8648a1503fa2efc5ce8bcb07d62cf20fecc01000e00e4618414d99aa0024310862b0da6186434e8741029a0c5c5dd907f1721053666a86190c42002434e8741084a30ac0ba83c31802001c01c862b17222f8c945934f053a4d449a9909b17b900266008cd50da60ac45eb814d06264cc45ad8bdd001231bc6028245187105362c78cd5078630043698595029a0bc418b87e9048231bc5b6877b190905360ba85910b1e17cc66a83c3276610dc46782210cde0ac4315861926620dbc13181fd2486053408f8be283fb10946158c01000e00e436286210da21b2c35e82a103fa32145a88a6921362efa3bdc77b020a2e723aac5910b1e17cc3aa86210c32214c34f49dfa6aa0f1c13441fd83fa29d45f948c58d322be2461c77b17950c56345800707ce163c2c8920b062a31dc5468a8e86f718a4315809786f6063404b48bf97ea001a04fcb4b013d07ee6548c0f170a2f0c0fd8bb6862b001c5fb859b18ed06e69c2805300a2013c369858f0b2222ec18a8b5b117e230c46281b913be317463b8b9916e9309684d8c0f984a08341008c0e984b31740ff8c24981700540ba4be3814a05c407f4b77a6aa05cc134c269166f001c2c78c7919ce2cdc6118c0a96c331e45bb82fd18152ab6003803915592c5e1228249162d2d2e02a8b850f7d2ab684d87ab825e04cc5b042658c561864132800707ce163c3d547bf955a001a20ac05508291e7e5a587bf14a110565d78c050102093420a410580aa2f8a004cc2b000e00e402a8b6d175e301407381050ef21dd43cf8009040a315a004c0090ea52f8e5b69405175d0e665db915f0732268a159c0f10d8a1b440278c37136606ec1594b1f84d2001c2c78be28817001c2c78b1f17ee102c63b40cd80aa2efc0668b129863015484d4bf589b22db25ebcc7d02e21a2a5d4c00726c24de45d44bbb800e0f9c30c8595043250f2212c05517ae03545df4331884a001a150c331054126be5dd89af04062fd2566cacd17b9292e5258bdc9697012c0228b4a9857001c2158cae98034da45ee4bf199b632d42bc8be097c72edc5e38b1318462fa246ed0db11ba43d20a7c6210c32053a5ddc9af185507f610181fd17e114fe28d800c838714fc1b28641022214fc0ef940906861c240e14b7b80f6589c0f947aba56231144d147558c4218645f1869a83f72eec5bd8057000e00e499c87550f562bac0fd4b85970a2f0c0968b7a970b04ac0998b8497c7492c34f4bdf8cce45aa5e8cd191d22091c7744bc1809201146a646898cfe1a225d5c2cb1c892e5e09681331b8926e613c89b8850b044436482dd253107c62858c36835718bc10890bf050a06ac62781f096bb10cc598436f80ee01e41b74b4988f612ca598c47b263d2cae39983c8884b109465143f7805e0fda127ce0b154101a612780691c492c86130925d04cd059e0b38c4096231bb49658714960f0e8c1b742e78e160b9a098c13103252be68028c610bed1a8e65086a31a012ac62b0855b156109fe32f827e95cb453c3434ac395ca15645614adba54641446d995e12c652b5e1068c888b7f16fc8cd4ac9972e2b246e8482793d6209c4e44a4d8dda1be45264acfa7be1eea55cc70b096d2a5e3378e49215a2f045df8d9494d309d48b24493a3b24d2481693da819303242499230949b1bd452642b38566143a2decd3917a1114e02580451acd07de2de8453090e01cc8a0407183ee07d40138071017d1fee3fd8a6888a7114c2434a939df2082c7ce4a91809201146a54a6f845e1332532c9c102be272252bcd371c5209e47074a41aab601cc8a795568083192c0204a3b827e147251ccbdf14a508b6333822d057616ba4b6c96d2ac128d688190770be91e9637d87a4942742ac61849bf844e1c6ca6b4927924e443244fcb2b29911c462be8711093a172c3ed43578722227c1ab498f931e42824d3c4a12299266653d89ad160209f64f38a5504fa2bea4c4c5d31801) (ReplayFast.packedGroup 6 0x7e600386d683e7159c4b641e58ace405c88641d38b963baa0e7c66703c906ee7768b0082cf0bac0b341b9858244920b2c95915fd053e2c485d3066d049e1b285c0820b30cc17340ff8aaa16f207ac65f06ad015e2a4805681d7030c0b240cd8576350a05bc0d104e1025e19680f4811b0114655405d80ba47d203eccf3033101763048b8a80af1b8460640558df613d2025c209055d00562b18c62801308145d140078b2200540288053016e001c5758952800f005405b806100c60194004800707ce18642ca80550096367ca1e8523016e014c02880070b1e1644602922f0b3624f2025c01500aa012c2a7808c8097005404b804b09ce417202ac015016e0184032852319a1012e05b80531952013c02b8051008600240038039172a30846528cdf025608041ea85b5081e1d2200ac009000e0f9c066804b18a610fc5b180090096001c1f389d7019a314c21f85230272005407f404b81d600245f08055019a001c1f3851b229e47642739113020a01ec592843f194a32d45f8804b07aa0eec5ca812b00fa314c02e407d8096001c0048cdf085a00e42c88595094211940f08b2f0ffe1d24106820b040e0ff462c8c3b180e250c0f9405d800e002466f842d17c201541f386210b1e18642ca807d0d3a0174a1e9441024e09040a78b2f26aa44246078fe880bb001c216800900720f9c8b38c0707de081c02e41278012163ca20817c820b001c004911319be10b401c85910b2a049c09e813f02722dbc62c8b9501ca083415f831b064607cc61040cd8012001c1f380cd020a313404b8549117e4c6c852858f0b222b8c3e185cf15b9041604b80eb801233f2066ccd10012001c1f380cd18a60ac466a40cd801203341588ce0819b002499a40978012331a046c58f0b2223ec47c85cf11ed01f62c8858f151a2a3c1c28a948013002403080650a460024032807d19aa0234004804f159a02dc0298ca900ae01440218063000e00e4315858f0c3216549a7809702e6099c0e7909b163d025e0048cd500fa025c39f809f80be019425d409799aa002404b807d009e2b340758741013e14e42b9409f8012014405b934f00a632a4027805700c2017c021806300ca001c01c83e70c5218ac0ba847b213627441208a9680fb002405b80630c42163c30c859519aa01f434e809f02e605bc16483c7039e091204fc6190c42002405b807d0d3a33540278acd012e014c654805700a2010c003803917ae05d41fe87590ef20f1c0dc407d8012335404b80b700a632a402f80510086013402780630c561b4c3a0807d0e6628647e280cd078e0b3c6078105048205cc04f40cd809e2b3405b80531952015c0288043000e00e42c7934f21362e7a04bc0b700a6013c36286d10b1e1644487905d0b3a24a449189250b9e334203ec0b70b1e164449f894b070a3342004c0090d8a025c03e862103760a7c0668cd48377025c0b98214819b1a5c0fd407d83fa025c004800700720f9c36286d10c561b4c2c786190b2a164c35e80cd02de099c5778215053e09941019355287a074c8078a4b03f204242a9803108b201f40dd8ca914a21d4c8708262840718ac30c82670b1e218c2058b170406268a132c1fd042a0ac43aa42158da61af436880090d8a025c0b78aef0d16154a101c007256a33420fec173012f302c00486c50da21b4c35e817115de025c00481710da61af436886c515de154c5f180a5269a255c090851a83f7472c3a0409788f6154a004c00904060e540dd8ca90f3e07f40fd829f02e605bc52580970d2e08547fe8241057212cc884837b08b2303c02b8fe90f7e2c4a10ac009040607f40fd8173072a2c7c02a86d306220a7c52581bb19521e7c0038039204646fc14b4097872a0f2c134935f11de025a0fdc1fd0012080c1ca81bb19521e7c8d488bb03f61a5c5ad85f717d231746048055040a2ab20fdc1fd0012080c1ca85950b220f2c4328c0f117606ec654879f031e07ea0fec00904060e541e38b7700120f1c10181d1072a06ec654879f18160e542c78595244a099410a911103fa2fb2101cb350012001c1f38287020a05cc0b78c7504064d7c7fe88ef0592154c4d981910ade296a101c00707ce002459a8287020a05bc0b982030f8200e458f8055048a4cac28d879f09fe46fc5c282978cb63092122cb1f18de292c20a8b2c820b080c15088bb23522d6c12283c5000e0f9c3e08171020a4cac3cf82970bee0b048848a15077607ea14ec025296107ee02b8aad03f50a5e63b8be918ba30245ba8bb300aa1eac10286c2820b22ec5ad800707ce163c5d78c6f190a0dcc082915f13e50a1e0048203050e05cc4ef4287878e188430c86990b1e1654132922518150996673800707ce1b4c2c7859125620c5c5b0935a848b188430c88c48407163c2c8924d26d633520e8c0e1087e282a0a6c13f1675025e0c889b28013002400383e70c4218a431586190b2a05cc0b78267012e0a7c28d8b6318ea01e42218d930aa650f4ab6874104c9025e0048173019a18ac30c826702de2cd400380390b1e16542c9809703a206ec198814d14960f44122866f0406074c0e7900f021201e40fc8a51006226cc3a9807d283e438422c8263813a2cb2101c62b0c32099c003803907ce163c43189af08162c5c4d190ad009644fa0a6c00902e62cd40b7809703a203342c79355029a))) (q (q (ReplayFast.packedGroup 6 0x3b346f18f61064a09e428b456391e61cfc2aa89710172238428688a112a622e42c490a7113222743a6856309f7055c27d4563926e200c1c886ed0e361b7445583fd09862e1c8a882f3281914f6252891a8a570e740aa95f48a2f238445088b8881b10341d5948e881b246c0308065081a145c2b0855d1265145e03280610a3a014c0268f7c881b148c206450d80a60144283c66328a513ee1d195f489eb129476744a38ca6416a229c559220911060bd962b02f910de2e590ae886b3c2478185791c4510662bc8e1c8807044451481f887f3192c0fd823314dd0fce53c8a1d070e26aa0cec2d7071a08a432a90e90ba657440ee81430dfa2174087874f2aba06721e9ccbf1d810e6637294c4867f173442443338ca6111c2518498860b130c224918e842b0b5c37c83fa83e3193c2528fd70a2d076e41b889b1119076605285f0835f0bf43de414b8b4a2fec15d40fd81e20494a1c84fa81d7018403285231af5025e3b8923080273bec71080131aa6025c77a85791dfe02d60c883cc812f025c6e680131aa614ac59d813d027e366c76d80e5016a3ba401e877f0eea4ddc77240b59b36004c6a98e21030a06446fe8eff0aee3bf405a8b7108b211ec0d78d0e816b025c6e68eef09d60fe417c8ee4812f3bec0098d531c42063477f852b02722cec68140139c42004c6fe83cd030237340c48eff1df6031404b816f1b3603942bc8ef5087e02d409f83f2816b3b9471080c508823b6a04bce21002637f41e68189012d00d63b78872802738840098dcd0256050c0578195006a031405a83ab033e15cc3c885250f122e2205ac0131b9a388409580c509ce2d62009c0350026388462480f1016a04cc77d8edb067e13ec19940b5806a063c77f801301e231248118111016a05cc68780fd250a0c14199853d042a2ca407540fd802602d40b98d0f20460bc401a818f1dfe03c409a838b1c4231246238c431db64b0c5b984370f26125418d90e11dde04949b185070a1a0aec29e40b59c4200d40c7809789ea3bfa01ac013012e050c0578c491dd206640c982791d5a0f3c0f880f1066a141413140139c4203146cd876b1b3638840978b731c42366c06290c11b363884097814329d2004c6e680e7010602bc3c887890296149401a838b033202d46398ef527623bea05ac5090ae60e6421a8efa806b020c6cd80e70f221e240a5844b012e0524114879321c219840098dcd1c42311c6218ee9031e3bfc2bc84950a4e3bd47778efd16ba343c17293630c7e40e495e40139b36039c710812f006a050c04b8083018a01140578c43021e064c1c580fd0f221e4c3cb87690efa1e243ba80b519fe14e40a486610dfe114c16b801304520a34a3e40fd9b36388406290c08027139c0ec81db0eb2004c211840307a6106477740979c42244404b8dcd02561da43c8929c812f16047108911028631242c885630b263b6c04b8efb01e223ac07e833f03f1164e3b48791258638822b1c5910b02388448887690f22050c06280af0332158c0f880f10286312404b83350a0a215c0fc45919c4224443b48791018a164a2c0c0af286216022c7c3230a71160671089110ed21e442c78e21018a244475685911cf61db42ca87690f221e742c082f10cf2489c29e81731dfa29f477d95770c924f4c2fe45958ed21e442c98e208b23388448887690f2203142c88593a182366a2c8ce2112221da43c880c50b020c242c7d2c31db51606710902317fe37322b1cedb0266067a29cc12b2465078624a81e08a5b1f74178835a8a57476477d44fb89f2098a27ac5771df90fce86086230f2108c6a1c84f903f1057678f82f91b7505662bc8f16815302a40aa929281534204055864b02b208c49238aa51fc257ec163815d00620fcc24380a90d7e3ffc67d40a987e6192c054848682b30bb40ac917088eb19542e985d12ba1114e04180e50f221e4c3b4877d0f121dd49c48873029222d437f8874811b01fc019808c886f01fc06581bd203a23343c987950cc243843ec93f701360d6c22382250c7e07fc3da442584ea233220acd4f064634c21eac21107a9101620285d52459103e538899f070e281a206c04f226d05ae0b5898e86ff18dca63434189920dfc82840878de2475438c86dd098220cc40f80870a560d0416a860f10f1021e2608833103e14b42959603010e03b4a799374881715241f543fd8986156c50943ef8dda56d4909414f8dde053a1f5c8390e9a20bc997857f0afa0d1c84b43418aae131c8ea8549243a137a0f8c34103e10d7609693bf06b90f5695d8ba0873342f40c791ae872f08cc70b43958d820d121c2c40900290dee5228ae302be29c20fec64503f90d5eac28196866f0e1c355433182de150a197c1551b420e747f087812a2d0cb661b8312861b0c344f443158e420554584839d1fc2421c1e583cd0d921b541768c5104c605d2186c9cb02be270a048c0912851001e0038688850b001c142422d800e08b2185c007116d0b9e00385ae84bf001c12f42bf800e160215dc0071939073600381cc8567001c6ca42b1800e316a157c00719210a86003866a84ab001c12a4297800e0cba143c007072d09c600384fa84d3001c8a34267800e23f2132c007273d098e003830a848b001c9794215800e4c0a104c00708e9081e003830c8407001c80d41fd800e40220fdc0070c65) (ReplayFast.packedGroup 6 0x2a405582c907be0f241d18ab480af040c067805700422c0c53f80a9160a27ac60189b08207015c53f8237019e2c0c90784c30b0e1c6452c8c131609033e02b89f7213226dc02b89f7004202a44c08225143e18d42c389ff11b220dca91405780ae287ca9c89fe80af2c0c02b83710b2e2844010845909aa26c43e88227036a18d416a884b0f5a1f142d08a0d12560c0c4b785db0bba040c12940578042161c581863523c227ac02b83af1589015e41b86a4804314c47ee8a7f1542008440e846100ae166c23b86e30986153426d402188ee118429880571542112483e859b0366166401b82d504821b8c2c38719098615344268f110eb605140a382ff09d20f5c01084db1046202c23780cf26c225bc3a142ff88ee11842988057154241f47888147028a0b5437185870e32130c3ad884d0a9a11242cd81b30b3200dc120802109b610bc411880b08de033c9b0896f0ec61fd43a383d7091e16cc208405780ae2a82129c227070e0b540da863d09861b8c3ab8763089a0de412987af0f5a1f2420e87df05fe4af4387832106c10de61bc809c889b089c1c382d5036a18f437188df168a051c04e4379870e020422683788a6311dc55089b1036a015a230caa109861534230447788ee27ea1bcc4c3044e0b5446f83790fca1f9c42888391f92136429845d59ada15ec69f45cd8a92249a11ac2350baa173428d8a6d0c1a299a2e6c73f0b99175668d82358b9a08d439f8a78846b29ec11a84a70aaa1d2c53842358ad6173439785550cda29b45338235108a440a2e6d15b0ade17322e8c4a10bea41dc2be45cd94e217348aa8a6c846b18dc41e815b046a531a2e6c4591bba299c2dec54b106116e642c85f48b5f18dc25388e8845f1ae4a0340b3845e52b2051c029004a028c059459daa464dc42514595a0222da22c9cf5f1b9238fa0aec15d1e8d083e5d28261041e0d0a01fc221007d01460288e24810f200404345918942197400f4203840604322c0c157068115060ab888e83730d9c0dc453f8e0a56ba29ec0f9006114ce05d83668a5704e41c145178cbe2012288c3870e550dde16b83768807146c7044017802e100a1fcc01707f10ee600b83b88153005c054416b802e05aa1a0c01706810e5e00b839682cf005c0b341d1802e0742286c017175513ee00b853e89a7005c5bd400d802e0032266c0171c890d9e00b83668977005c2a0408f802e023a20cc0172911103600b8c3e880b005c62043bf802e2f521c1c01712710c9600b88b2837f005c0df42ad802e0ab2182c01716390b8e00b8b1885b3005c58742bd802e236a151c017161909ce00b8b0a8457005c1714159802e291a089c017141503be00b838281d7005c4f640b3802e278a058c01713b9027e00b84cc810b005c15e407b802e2692032c01712c9018e00b895a80c3005c8094031802e00c202fc01700f5014e5438ef080a3056478f404f85b23d9a021cf5d1b9238f2011ce1f0832386a00ec66503f5005e01180431156005c24e801d0abe130437b857d107e42ac49b40438086007400b849d1252248426185490dda01362ad8d3d0af9008e00e852b09f6008a021c053009e010c83485108087005c02f80650976010c0a18555003a246c0ab818902aa24dc28b88f3089622e403084f10a65010e026804f032614ac1d1801d0047238447980b912d1007e7f28724803b25c400f873f0039008631d8304803f25c400b805f00ca12ec48d87a912a6014c028804f2a9a21a4470893108123b1c6ef8063064a0efc7ac401d813e005e00b80430162258400f801d0042008c485865d0109018e03188b8816308ac3298085881a134c05880170a1a155402680eb00a614ac8c4867b0256067c3c887690efa0a8c20283a3074e03bc191853d0782004c1398c5f016622f44588085110d03be095819f0f221df43d181190226238c46888af0dee03bc1fd42a3864a0a8c9d6422b881a005c2868555009a03ac0298051009e247c328852b11ce1604afa814304562354a0b8c3311820d3c48986df247e172c2e994d1121108ae1c788871bb23904115812b0379160629588e70746235405c89128a1b017c029801d009a013c636891f0a56239ca478a2507460e9c0a188a880c7254c0ee88e0802f1034021891b12d2257c3d4895300c601942fd8053009a174c00b80ea8087010c48d406187220182021c40d0162013407580530086101413c85171171134e02680eb00a6013c8fc8dde880b3d8c2488f5880c314ac4794043881a010c029804d0aaa31b42aa806100a6013c03285230a22379c7bf84eb1209010e02183ab12e102c602680eb00a6014476384911d9d010e206804d01d60e2c028804f00c6019448d907b1136216c02180b112d2251c26984911bca3b3c19188e10a1a17e4202895289a7014c028804f09a62af4470850d12a510162e78abd09223e52058c38b20f6226441089690dda014c02889470db645cc2e5962912a5010e1c5907b1136216c206896900861b742c04043871610349668953080a19041a791611146014c206804d01d6010c0279091117202c48c48c932135160632e804d01d6014c389853d0b963faa2b1d38f24b6245a29ecf1b09223c5228bc051009a400a206c40d12d2145c29585628a2f018402f8051009a013c031806512be1d043d4873312aa254c29e85d31ae2)) (q (ReplayFast.packedGroup 6 0xb042eac68304d1170e05391fa8b7722644108982882f105c6404383827a0e0a2d9c443027e017a19fc5b3067e29cc16b8a48867f28243548849067e33dc16b8a4e8b6729e416b8a52867f282419f45a58ade15b400645a18e3e15b4185425f8d061a3412f459b9e8a3dd46928f9918463a7a15fc6830d1a0afa2ccc977033514be65c89030791030e03f80c30ec2026a278ca2113ea057c4f742fd85fa30621f1c3e302f9014e57d8bad14ed008e029802289db1bc44168889113e13b2201ca0d14910856a05840282c32b042b0816114aa08541c7815514f508562b0816114aa08540ab8ae2842b197437c85610e5a225c3f08833028614bc2a58155153e29ec10a8c27250105860a1837d0772420c51089e714f60b541c884f1209a055c3f38ae3107252aa058c0ef2af2058429b80b08b271574414445d844a1ec422e825087270e4c5bc44dd898e1bc42c4918d09b915d638b8893239e1d6a02bc55700ad158e36f92d7141915365548a6102be28c20ecc153017a076229fc3b918fd0e1637d83848a6307045fe86c1251914a61d090b289ff0d9416e87090742532a274c25b168d136e10b8cc489af423c5814487832a3f6c1344321846a27220f5c1eb064110f6580898d02be261218cc43d1ff20d941b385ef063110f62f685e9087a0c62241c13d00f5069e12d8217273a2d1c0e682450d1e11e40d3448181a6032c6904231846230da23ec12f0ede4dd223bc5490dba1bb42ad8289098621f416890ab069e0c4c40e94de80bb1b7c37687170ab6130c5c9805d12fd118605c8a4880bb1ac4359805c865b11848584285850a0cb2239ca710ab2299a237ca270ab628b2230cab11585114e37682da889b36ec2bc8d8c887b0db41b5805e843b08745bf42db8986156c2a490ab1102207436e815f10fa430c14484df041a0b5416d929080df19bc03744258e6e0dba17ece8b1d020bf4783441d82aa05ea208c16f00190fe674f82fd1b710f8e09d94a287af190c21d84430f8d06fe165813d00ca0e0c21d8443037e05bc0b983d70e1a146c82885530c86121a1ebc1bf02de0f1466e851a8693286c55041bf837e1cfc1e2813d00ca0b2c1c182cd164a0b0428d8cdd2aee050c0b694a302aa12041be90f907ae0bfc1a443d79a821fea1ddc54d06f506fe09e82cb07060194221870d037e428c28d41bf859604f41c182cd164a01942218423037e146cb13873907760f5c67482c11fea358c76a8fa51cd237ac4a782010cf628f20dfc2cd027a0b2c1c180650876110c38690f9294206fa1ebc13d282e0e8ca518cdc8087010c2c985750aee38e200ec71d0039013e0278e3a875f0ebc5578557154d0ebe2ae8559158d0e568ee838886f31d0401e43618baa35d2190c5c927a2170a181c0e5167d0bfe46e8dae8297052c2e041f78e361d4207ec13501f9036e06d81f685a71b341fc42b1874a14fa142c6cf05090abe36e8a0e854b0e7439441f7a6a207da144c71918d10116022887e84cb1c841584255882a355a129c2690325090e0ba8c7d02f9008657a802115cd086e32184828397261c515838713dd05960b28afa80c72b2403141298d720e5208ac30f0ee6115c0e582ce811302ac1308b53108e10e403d40818fb61d02031cebf1592375c1918f0e807b3d2401e80891baa02046d580630ebe21ca031cf43010236ac3be879100c6430471b406381a638da01ec081087e00f40318b3102e9018e01e808102f100f601e84e7010236ac71b8063043634540b884791e9a13647994063807a139c0448dd5010236ac0728129022a1df43c88e37087e4c7c8688d14807b38dc031843f14763c2c0448dd5010236ac07293ff17fe446c01e87910efa4dd418d832325763aea10dc0891baa02046d580e526761df43c890d081033d2409e8e3701023d342bd821a8103146c71b80891baa05bc700812b09ce33fc3bf817321c2345404082e50f1a1164292855281133d2409c8e3701123d442bc821ba16a3d0a031c0cb00c634520a3c5b5148502267a4818d0306380471b8d5f0106022479c821b1b5604bc0a3818f1e5e109477281d11e8612445b9414781123ce40c18e011abe04e40a3818f1e5d022609c80892609086e0c18e0102720224078818f186e0634797831b1abe051c19a90230d4e3aec17883091e6609e49e98e8d1ea6166c2b14147810638dc785813316e62334212849104f23b947a181471d75022627f8f4880c703440628ee51abe2c8c0628d5f0112034477280d31e86030463d847308fa086a025c0632a0900f60808f0b026631ec178911b00963cbc01e877d0f222ffc80e80c101a603440628d151e863b946af825b01160a5414482ae809709b4099804b1d760c8c0ff87a70f2a2ffc06281851abd012e13692ff051609040258012846f11643b3421b84ca02fa0dac0f302f506ce2b69240829710f40ef814b043616949f0416784aa0af41f1414784220e0a04bc495012d051632e85610931040e41b80cf888e194c31b880b102a20f4427846d2266090c25140a982c6059a043c52924d9015e441808711010086562844b00ae152426185970042161c38c8a2308a620dc41a883b10a21f2485b80a9136218f4506902f0b9627ac0678a590b76040c0aa82a48207288c16989b109aa29fc26b83212579033e9368aff16be089c8418a7e8153) (q (ReplayFast.packedGroup 6 0x9ac17c8d9729323a82135c3a309e1078601a83a3078a09ac01e41a3853e00f2083c3a3006a0f140c5902303c237dc7068d91020e068c0d093a71c29078601e826b072d00261d18035078a00f40f0818b2046002417283979bf235241ff8d9683c30e8c1e2803d057200d414f82e51b8e37e40f08ba726a2341a172c2f713dd0a7e706826b85ee13c2004cd911bee002470641e19c1a371c6a48d331bf100d61e083c51c4e00d468881e1030a06240c08d571e52324c6e980c5033e1e443be826b1e2a0a7c61e816d1b450a7e273816d02e2368c79384d9072d09ae062819f0f221df424a84eb037a002c99d41e187460f141e08e271bfe0a7c6e9818b031e355c79480c501060b9413581bd2462329c3b680f1186e1fd498784e71e2a07843248f1284d712541358f1485cb0f041e28f22853f0f041e28dff1c4e0eac09582e50322355c062819f0f221df43c48cff1712139c14f4397a3263c4a172c3c50782043c01a96251a2100d61d383c50782389c06582e51e360e5c1658034853f14942b940359e460a7c2958da3194e374c3af8034872f0384791829f087e12f4653845907ba09044d0852285cb389c1728191031e355c64982f4871b085c27442a3872e325a073c39d02aa0e0411e8631080a2c2436a86c90d8257fc5a18fdd21320e1c0cc8193071a142415183e501ce154a1c6c5730b4230dc2a883c9296205d21c3c92d017d0b9679485791c4d0a6637688d30a2e03d41c8887711321ad41688da710561ee40eb8a032a760d0a14ac70b185d09662539520843300ccae94209823a065a0d7c0e115c905a62db8d5d1e7e3cdc24889d2829310ec5a740e7a04605d423f8178816f05d423d8178816b399409781011f1a034c0cf87910ed21e2417280b51af602dc70380e727d2020c7bf814902d20dcc7b540b782e2378205ac2e51bc202d40b88e06816b0b94732812f1f1a034c0cf87930eea33646f08687280a0a340d782f11e463a8410c8259016a08249a88191031a0a5414c8f6b1bce02dc00940b58b3e02d2172ce65025e3e34069819f0f2643843c88789020234a41728459071a381c0739405179e0e1c9b1438d9bc231f434342e59cca3e346de812f1a520bd46bd80d3033e1e4c870868705ca061c70342f581a6067c3c990e100fe10540de41698d0e063c6de8e651c0e3d242008f8d01a6334c66b8de7199e1a1c2aa838d280a1bfc26086e502d20bd48c640b7816e3b4a20ac4a127ed0e366f3847d1b7909ee1c68165104e2ad4526839104f50e361c68a7684f7557c44d87b704fe09ec11281dd130d0e364e48991037629ec17f87b314550d7626a80b903950aa629285570c5a47245304283ac062d9ca674161902a158432e816108024b8c1548a9f089657745714161a10629ec1be8a2105aa048c1d18561205a2b8c141819302c22bec2c486f50b990a0e8168ae30896420c53d88150f6e158432e80af09321294580903d15f60ee428389e703ae08a41c882828553420c53d837d14420b5409183a310b620542b0865d25c6126c24b8a9f015e127425281931602050c0b0864315f61bd443883fb0b961f6c4f342518d621ab443041f1935a01a603482a913cd04c6337874080d304c43378741048207c4034835d04a219bc0098fbd168609721aec3c30782004a128c24100d204c40f887f306ba0944510836b06da19bc1c68a5d1f7a0f1c6288a0101c239047b1947b1a32359418487651b5a05d42bc88b51ede060c6ec438d826219bc3a0801286bb00f41e183c71db9094609881f10fe601a4120866f05e20ecc12e803d1f7a4f72115ca552bda29ea034c1310cde1d040344115873a0554acd841c80d3004c1e58069031e090433789a114ba148c98b868680d3004c115803d048219bc1e5839d076628840f883d5134229742918069022a09443438de71e460624703867d01da0d7464f8415064613d40de425194ba4c5a08ac52301ba04540b992791bc108ae01e82410cde0f2c1ce83b31442268452e8131032206140c58a01042e087495c86d504560944291851284a315942908f9e83e304c44f3908303e21c5c32a82a90c7219bc1c68a210766117c128860507220b542ee92bd0c2203d443587e508ba19dc3db90332455117e1d987ad0bba29ea1d9c38714f50e363a0941683e32c14098c9e7075604c40f8866905521c1431c96010b3907c60f88605026107c6098870507562bec0f88a2104fb56bc5b288f483e31c6c11282a90c720b543728ac10b2607c456a846915c504c613e83b304fa117c4f3822505520eac12086390cde29541c685ed0cd233e493f87e5105a155442a81430bde2b5437f816923aa100408785c90a3604c477345efa5ce1676560859d15c517b64f3845f14aa0e341c38a2105520eac120866f15f632fc0ee8ea914ba26842918ebc84fb117c4f383ab0e061c0428d827d070e288452a8afb197e0e340ee8ebc84fb1c0413e845e8767117c1b889e7044a0aa431c82410cde29544cc838d07660dda22fcac113ce0aa41d58639094621bc415904514f625341758ad50aba295437f845f15f6514420081688bbb08a41c8865f0e4d033e06788448b7329f41548d3a83a7294c5278a45146e131c44a89a918ca28bc24e81d2891b16e439840078c3e187430d926d000e12322edc3cb0e3e055c1e484710332) (ReplayFast.packedGroup 6 0xe9c00283c5000200d401e83c1071a4d440df8d9108ae039459f8011841a07fc7378e150bd22d92004c31b192a327a002c3c51cc9000601a83c5007a000470682f7078200240ef831105c258b470a8037193e06040c58df7000a3404351824d29ea184a002c009078a0f0495c8001061e077c18882e12c5a00dc64f818f002239bc61b8e1505be0eac002803b0a02395c97e85b502c900ee0b98dc2800b00241e283c1000a000418781df06220b84b168037193e0e9c0c58b47007306fc7324011826a03ac0088e5c806f00041e283c10012077c1878e0d007a00144c3810b049a340406e8037043e017c2218e64806f00041e2803d0782077c0028311061e38344c3824d1a0205b46fb81731cd2023c08582e12c5a385495c8035040a0bdc737803706b62e5c732818b031e0a140df8501074e39b45a38e5725fa149c0a340378faa1f5c3ae879b0e8a2952004c3a3006a0f1401e80011c1a0bdc01b4001806a0f1401e800905ee00041d18037873a13c2000c0390746002401a83c507820c4418782e12c5a000401b842302160192000c3a3078a0f0418882e12c5a00e401a8009040a00f417b8133000a00ec52e819f0f261e543cd80010fb20d6c1b1803701424e3c04b85970bbe063ca248fa70af24c5c7ca40a19a162d1c10f8ed7085e10b47678ec308f24e9204bc323271e165c2ef94491bd900de099819f0f2e081401b909b06960124985818b1b9500ee1e28291261600e401a8009040a00dc09983c1061e426c211810b010900e601c8291030a03041d1818b032200ec3f68027144900ee01c818b0522061406580d3006a002410283c5007a0bdc00280a1284e025c6958cf11a1633d4191803a814304cc6f28e05020e3b3a04bc0a1007303141d18035078a00f400482f7000a0f04351867b16aa0e9ca138d810192353c01c8d3104aa2d041af8d2d0f0a05b429c8d34807300141e28b55074e03240c08039012d03269ce8211217e09145a34039826a00e204bc3c5031e35fc0c08d35000a0e9ca13839d273a2d5401e8097007205cc07b8d7d0a4e103a04bc00507825374187828507560f1415381731b864c3c0df943f04f500ee2c7835f0f0900e605b8179039a297493d40018f36438417b824d0002026a004c3a3074e0f1401c8e71006a32c40998005007a0f041ce80091b8e0c8c0e582f1061e09ac1ad816d030a1f6465093aa801300140048a5d078a063c7518579262e3a72004c035078a00f416682cb007606040c5818f001100ee1ce83c5007239c40028035007a0eac1e08dc70646072c178830f04d606140c4803a80730e7414583c107aa075c01c8005078a00f41d5838b054e13540e586f901060d744e4865f2abe089481240838766288201cc3c5000a00f41d583c100720dc4041821105162e841d1835d1359020e1d183c51ce200d40998005007a0f044c383231b8e06040c5818f1bf2352475192c3010603142bc80c91d3a037400482cb24e100e60028035078a0eac1e080971ce20e8c1d3839d130e0c8c6e38133007a264c4e481dd0302062c0c78a77072e37e401c85431d46408c5b987070ace0d044c5409787460f04108828b1742075c1e280350266001401e83ab0716261c3f680e91b2e04b49498185012e00e2096c35112f903a617c839512e6260407280e920de1be41954005873a001201cc03d1a920bdc1c487eb0f3a00e491381a12c5a353a064c7930192438404d8d068193081401e82f70f261e54870879b0fb200e4000922706b6068404d8d0b063658b204bc0c502da067c80f81e080730bdc10281b6801304cc6a48df9072e3a8c5b981350af2125402f8e9d08663a62002c2b90586090401a83c5007a0f0400480051b8a383409682f7040a00e41ad87d50fae1df43cd81b7001e24d201cc31b193e2e840d140058012001416482c7078a0eac01c80f3012e23d40b6810d293252ec00d816f00ee03220f0cd49056a341a064cde1001a49f47ff870b05a6145204bc039006a04cc00483c5000a061498582c705720b0c120803d07560f040c4803b006e0bdc10281e117420a7c12a810b018a32ec02f403b8266371c6a48ea3018a2ffc3c8803b1ce20c8c08c94110ad2296201dc0f3174252640b78dc2807300240028185006a0f1401e83c1061e07846e38d4908aa365a004c181000b0b1c15c82c304820f141e0800905e2537447a831125722e8418786d50216017c01d81250316063c0028df71c1a38546a28e6d244e1e643b480c91cba14ac219850e800b0f1415c800911ea00ec0c5930b07825374187810b024a139c0c782c3058e017c2118035174232c40998257213600e401b80051d2e37e46a48ea3012e10c474c4257994219ec0b9852b1b8500ee15c8009006a0f141e082c3174232c41788241007637147068c9f025a0a7a01dc2c3058e00241e0830f0216017c21182b9006a0f145d08cb105e20904099826b006e0a7c01d804906462474ae98cf1018a4d4412a403b878a00d4120800905e20f0416182b9174232c4099826b053e0b1c187810b00be108c6e5803b1a16095c18788f5206a05cc0478ed50776297c172c15f153d0a7e1ad87d50fae1df43cd81b7244e003c49a8dca84d704cc6588dc71bf239c4083c3231202163a004c241006a0f1401e83c10746002408381e11b8e0c8c738962d0056))))) (q (q (q (ReplayFast.packedGroup 6 0xb04166807f00b2055c691407f809615b43434059809655dc38f81cd083600040b7856d0331012e00083cb006a438c2a9803b03a23e6a019c2c9006500ee1648af31bc21ce40df8033a48600ca00cc51b00321c7439f803b1bc2003e34a81cd001d00ee2718552801f0aac12180010e7e0f2c16582cd00c2003c184910b0d724fec1648de10872166c27190f88033146c00c82c905820b3400084fb0aa61c7c01d83c70d2e1a0c349868d054209a40ab85db0b3205d429a8537026a408c0fd80650356108c5e08049008e3c3471d8f5b1ed2345c1068133011901266aa8ceb1a7e35e410690150431011e13c8d091c223b240088eae807700041e584fb0aa60b2416581570076166409b82a509aa56ac092829d001100ee00082c9271653ec26a95ab1569006601e82c1078e1a5c39f86830d1a13ec28d855324723cec6388e310a6e097c134801880731bb455b40358e7e5072019c18702f500ae00081d125e9009e16582cd000216cc34983ca80333c146898d5b002304cc17a400f8e7e199421283ca80174bd400c8bb10af60bf2002c6f7147d000e04189ac80030e8c0078111000a000c0c0800104b6002408e807b0242085c0ba817b060e002c2958503087608c41388584801f000c000800504b60604ac24009986e05d2002c00300020f040048139001e0a140028124801f000c0008217001214ac0c58501073a0f140c78c6d075620343fd40098006063c1e28181000200240058687204605d405b859e8017000c0c783c503164c2c0008217006a0f04189810b1b8605cc0d786871a521a8c02f80eb0066108c732916f1f410026001818f078a06041d3839d00021b3c36486d501f64ee415d8175011e1a1a002c02b2895000e0088001000a096c15c8241078a00d45cb8217007a0f0400486a3000634046a2803300fe026c3b18777173236440058e6f1cca110c241400b808e323c01d8e5c8007011c12d8241007a2ffc3c887930f2a1df43ae90e10eea1f645cc80270072002c59c8cef01e6012408c893509ce000c007804b1a16069495d8339067a01641068d2b0b460a3c0b381f880b30d6c17894991a51012e27381ff03c6426c2d884070846107c68e404986360c8c95d8d0a80171e4c87087910efa026c005807f126a0c6c95d8254807333d415a8d34804f2d343d19361007100260088001000a096c15c8217006a0f1401e802700b2002406584e507464aec6858323060633bc1c18d2880130f14000800504b6009c5028059002200d410b803d0782002472e83031b2200ee1c18e64804f06140088001000a096c15c8241006a0f141e08027001234046fb80ed26c2436449a4027804e33d45a687a300732654685402797fe1e4c87087910efa026c9b1800b126a0e8c19192bb1bf50046000800504b609041e28035172e371467880cb033e1e4c870809b26c601fc6df81851a61001601a83c50022009c6e581ff009237140028cf1019600cc1d38b970002085c01e819f2ba61e4c3ca842321c21dd401c8d3100fe06f49fb849f08b23794a138ded07da10b46ef92511bb500e60c28a011b7e0a346c1813d1bcd009e1d38027000100461d380010022009e1d192ba802300d401381ff041a016400883a7000a00041e28ed71a16509c76780391a9e2ffc03f879321c24f1c04e82371d8500e61e28035004e07fc1d3820d1dae30a4000821701b20b3ca1d867f04d1009e00883a7000a0f1401a8b970002085c01e8027134229741678a010182038401d8bff0f2a1f6401c835a80772e5c18d83232576342c76782f51a9d009e0088047074e00141e28035172e000410b803d059a009c18d83232576342c01980cb17fe574c3c984230eea017c5cc8d99027a3b4a013c011000a0f1401a8b97004e1a8c95383c5007a00e61788037873a00da013c001006a0f1401e8185004e0d6c178944b252600de1d181ca804f1f543ec877d0f2a14e480e8cf480230e9c00283c5006a2e5c0008217007a0f04004802701b206141678df701da00441ce83a3126a072c2968784802307fc008900f1c29009e1e28d0117de000401a83c1004e397401b820d03fe39bc70a81a525764bfc807833d0b7e052c2e082072312392c0258465150900de1e28d010d46009c72e8d4500fe011c0008035007a0c0c6c880371cde00e4213842b1cae392c1ec9264807300cc3a9939721c20bc49e38c351c9500de1e28e5d1a02351403f86a30066000401a842f191e4e5c3b18e6505e24fdc9e381bf289611647258a5d07ed009e0008217006a0f1401e80e1284e0b3c737820d060600e46c84005874e00140008035078a00f41e0838d26a2009c18d92bb04aa00dc86f808e806f031401b832317fe1e4c3ba8b991b3206fc76940379bca379c2bd81bf1bd6360c0b882f9280a36fa013c001071a4d4401383c5000a00d401e80371736023c9668b651b9607fc6f28de70af606fc6f58d8302e20be465b9290806f00041c68005006a0f140138037011605b401d9427011e4fe435d959c80772e5c9668b650cf6011c23e8bff023234b46cc8db70f221e5c27381ff27e250446d8902712a100de1c6803b011e19ec3d1803708fa06fc6c2408fa84e069a01dcb551a662ed201bc67b0f46381a013c3c5078244840ea9181037e009c64c8173021614346f04005878a00041e08dc50012) (ReplayFast.packedGroup 6 0x12747ff84fd237a0c4c01482af003a014c4208a64804f2f9416386250c2e57ac03d814905860a5400d8b6503622c040128fff09fa46f40dd4025890a0fc40548024803f556c2598117003e38240478552803f13e48948017166500765248b1b14722122007d27f003a338c30b91c9098a06641409351032e007c0bd855301b6151c090811d021a0444080829302461c0c007871d004e00ac1e49269061203f413184bf1f8600b40f88b00805b1b7426f80df104a261c4d1843d11161bcc970402b81b20b3c10e91d909f9009e312861726a205645f2801b078e0b1c03d81b1029201c4013402996022ee452a89e715f629ec19f8bd8804f17cc0128b0106f62ee456085591f3900962f98eed073e2ee44a48f211ed23b4418e8a48803f00740cc91c926a205d200ec4c50332065c007927f003a05d45b593510a3600940bc8b492472007c27892430396000caa4913d1dda24bc02984c11191009628d8199001e00740ba93510e7619b44ae86c70d92035c5b5819724fe1c741788313062e04dc1e381ad17a6049466683a90c6200b407182a10a8a10840bc847b2472013c01180251c0639643c58db4804b035422693ff1cc237c47278373091e0aa4531401f87524a2c456401d8332065c93f8c37296a1c145b5827d06ad003e3c3916c801744a42098a808013002c00880090aa2151c007401994e2276c20788d3140d003e1608001001e1554111912b0556162c56c81231569003e16482c10cde000400780190e7e55ec85e803506f624bc0e98053070a2b040af8a668033006400f801d13d6276c0f989e6803f0094562401d803a145c44c8897100620844199523081e0dec571837d05ba0a0c565401d956a2c1457384d5024e1b742258d6a801f003c39f803c801f003c00c82c905820004153803d078e007c00e80259582114c559401f8d260f1c1648001156a048c1be870b045e136c9fd8020803b58bc00e89ad15c608ac0b081da803b07cc1bd89db06fa08a414c401994ce29c453d81f314fd004684180e6801f146c2b98f468017003c00482c905820004005851b09f61c7439f86652af6138c1e58019007a378416c8025081e1a54278817d034e15241fc400b8012588c00782c105960b340008035003e002c008806480170004004801f004a0f2c34992f5006a002cb11800f05820b2c2119627052a07d400e814302f6009c8118ce5060238640e48e090fe60dcc0c685050a16272453b8361002e09e42eb8bbd008a304200ec2cb00020b04004801f004a589c14a95dd006a003c00e4027983605ea012c2cb059a0f1c00c8060803f0024aee8001006a002cb11800f05820b340bc8143003e019408e8025078e0d9c08982ff1ed5009601a81050039007e000803505820b2cb138019078e0a5400ecaa305fe2e1c55a4019895e0f5c6f0400b8012588c007864305920b0416582cd000200b401788ff089e08fc032801d09f60474008817902fa0064005814106da0c3c015832480170b24a25800a80331c2c1b381ef213a12da005c2c105960004278800b078e4f6c6f082ff191a0912008c11d00c204f497a8026801f002432182c100021c84a868155070205e4313902304a5002616480010012420c073841d015200a4a58400980120b24166805900b6003c4e381750aa614dc38f856d04be146c7a480b51b79003e02d805900120b24166800f0ada154c87c803b02f600cc3418018801f004402d800f0e460b2416082cd0002012c28d84fb186e05cc2cc80bf004a0afc1e58f6b1e924a144ba8ea1049a34a2008c05b0aaa0164004800f0e460b040008063037e064c08781352046048c032941706ca012c27d803908461a0c349868d0e3e151c29a853702e607ec0d58bc1003e011c6b08e3b1eb6345c0088f0c808f0e44023401f809201fc4ea865d003e1244279407f95aa2a243f889ce808f2f044e480470091018e02d82c905820b340008033031a154c0e1871f017e0094086813b079611c42ea405b80b20b2416082cd000206640cb924302f605d41ab8553026a03c4047807f02490166004800f0e460b2416082cd0002321c0ab81530aa643e40258af30076139c1e386830d1a016402d80431c12156c0df844102fe0df41ea833b00c611ba02cc7230096154c16082cb0002061c0c181bf004f0c0417f870b2b762ae436c86d5082d00660df868d0105002601586970012154c87c8f9a8013006401586850d1e000497a82c905820b3438f81570b4a15b41508269032605d429a8857052e002200cc02b0d2e1a1434782c10002370c2a9871f04d2055c0cc400f804e154c0078019058227aa007c0010e3a1cfc01a803b0a36003a013c05900320b0401384e309f6039c186402780320b04abd89ea80330b04166800100321554013808d011f055c6918198811b00042aa82c902ae06640cb924300120d5c03fc3650bb5009e00c85550556009c025c55309f5009e15582c90002154c0258af30d2e0cbc2c68e0929320df455a4019800200642738035004e0f1c34b86830d1a01642a982c915e6438c166805b006606fc70c807f02f6020e66482a080ff0b24160800102aa060c26a81c31569016e1648af3059a000402d8e671eda3c9470482a109020c7c0df817b02fe37a202cc027078e00042b685da804f012c02c802700561c3481f40598096)) (q (ReplayFast.packedGroup 6 0x52079d401002903c62d3801481db19bc1d640eba1920052074c2b30029039e1ef801481cb133400a40e38cde59b2066c0cd002903866c5801481bf19bc25e40dda8be005206dd6330029036696a801481af589c00a40d58cde1832069c735002903468fe80148197138c00a40c998aa0052062c2ad002902d616280148153424400a40a1ac8a005204fd5a10029027613980148137235c00a4097ab520052048d5130029023ea1a8014811b219c00a408b8bd20052041c691002901fe340801480fb199c00a407b8cc60052039c645002901c6321801480cb190400a406389620052030c73f0029016e34f801480b31a7400a40558d420052024d5ff0049011e0aa802900120e7458491eb00220bb40bc951b079100a60128028808b3f040aa950d0796147c12e8fbd079900f64ed89d900d62732012d52b129a009201dc4cb082d00d611085b28067155c205402f8aba1742016c54907f900ae38d814e804f124c28d40258f0e0eac38e908302aa3f7490b909916120e0436086d5047a0e1ca9f8265061614ea00fc3ab005500761d1959280370f4400083ca802b00541d58b030716009200bc553134e3e3a00ac01f003a0054013801b0ae2472400b944d1e59005e8e48571024638ac6168091002d006e580801f14f2006c0168ae0804f2c0400f8a7900362b8400a802706fa0fcc015802d88a62c0a013c02713ca2c0400f801d002a294c26b944d153a15c457b800b03ba0f4c1f9402b8ae2002a013cb01003e00548e484d70e82505c29483f2804b006c5708b69107234ecab08abe803f006c570801502aa420c5299087168627944a68a1d07262c0a00ec01b15c2156455f401b802a11a400a8abf2bba2a6c5818e1316010056569801516061bdc00f81d70036279400e8a530abe0094570958d14f22a0c15383a32cd900965698525002a2c0c2af801b13ca197c37b801d16022e4c44e8d3b07d500560128ae1157e112c569801d14a6155c5808015024e040469d86dd1ad1005600e8a53210629e40128ae1157e2b4c2ab871916021bc450e8d890dbe137457b801506aa172ca64840b111500562008d3b0029009600e8a53074a007c0eb8ad3157e15bc93f8af7091a552454d401f803a294c0128b03074a2c041588a1d003e009c570401f8dbe2b4c00e8a530e0a1c6401582d1003e2afa015c557098e1bc41a68345021e0d3c277923d2935007e00e8a5315a61b7c26e8af70cd252fc00f9452804f15bc0ab800e804b2b4c013802b15a61bdc00d89e5005a2d0c53c8b81113220ac012402d943a00ac00d89e5003a294c569802d210629e2016c6f70e2e2e0416a8399113100ae56986f70e46006c4f2801d14a62bdc38483a32b5e28748418a7917021cac44c83f300561b04016802f0ce62bb2017c5eb29a2464c988402d874600b41b4807b2cd900b61d1834302360efa015cad30dee006c4f2801d14a62bdc38483a3210629e45c0889910560d34087951f1601006e00e8a53074200acad5874115a600ac00e8a53098213fc57b870504764f0c1588abf075e043c0eb801a8057287458086df00562c0c00e8a5307422b4c3a0855f07960d3ca4d88811126422c55f402b803a294c8418a7905aa1c6c569870527862afc5808ae10dbe137457b8fab24da007e20085cb247648f4a64401d803a42640158b03003a0edc3738ae1157e1e1c18d8ad313ca007c13381631a760f841c28af6803f0edc3738ae10e322afc2258a1d2a4a2c244d580a90d822c0400f8983190622244048aec8057007439180298e820c52013c569157d00963d28abe803f2a6c4d385bc803b0c6c0dd401b8812196402a401780361c0c39e866d001e48e400b8f3f2bd60074aac80730a4500766ac90ed092a3cd200bc2930e061cf433692390036003c93f95eb0a5e009471590ed003a0f1c7fa843515222b5c00f8016803b003c91c8025003a0f22012c7030e7a19b48a79558803b006c25292390e061cf4336927f1c5643b48e881690af203fa00dd23924fe0a4c381873d0cda14bc00795eb00360f1c2c5843502fe4c240918ff515222b5c00e801f1e56356460a89b91d69007e91c8bc901a615e40b790291b523d3c1378bcc803b38d47168e0f14ae26f200dd23924fe14bc007801b003a2fac55f401d9792034c2bc816f0ce236a47a78ee3121a082c2178bcc80371c0c39e866d001657ac91c927f0a5e003c76f8f411c5e3cfc068820b0aee3cf40b790291b4a2e3c798812f085a006c4868bcc8037082c06881f10ba6241c84d401781fe38ca005c00f0016022c381873d0cda1894313802523b2005c175901907624f6c1e495eb0035005e012914f21f6009c10a800b001e05b48ec927f0a5e1c0c4ae801d01161cf433686250c4e185c38e95eb033638ac29180f9138a44a421d8031002e528429893db09e243e4374801f05f9009e007817100150096007800b0e06257400e9529103605c4704401d833605c405584f908d5002e0058153001d002e38e927f001e1c0c149873d0cda2f941e3800a8037027c16182c700f62c94894853d0a31002e5f282c72ab2006c31295eb00f600740e0807d013e002a00ecbe500360b1c16195eb00f6556c087829516ca06c432686250c2e17cc374801f11ca05240b78027003a121491c8051004a0fc4054840d005213c417c844c803b) (ReplayFast.packedGroup 6 0x1dc037864b015612245a99621029d010632580ab002e151c5f382a30f1e010200bc0170a8e43e4055864b016605e408581090112106418481c501ca04c400d4179815605f200bc5472aee0592007c00f002d05c60078170815b003c0564141801e050208dc00f0235038e00780e28263003c098404b801e012a0b7c00f0659020600780808043003c0104167801e1fea0b2c00f09f5058e00782fe82c3003c55a400d801e00320afc00f2199056e00784d482b3003c89c413b801e25ba09cc00f15e90476007896a8227003c2b94107801e2c12081c00f13d503b60078ad881bf003c53f40d5801e2bfa067c00f158902c600789b0810f003c5734061801e288a02cc15720a2189430e95470e3e453c07d8057023a121a02bd44f08ce016200fc0b10225003e03080570756003c0ab801e80af15bc00fc057003e29c4a9c815e80db04fca21406b8a9e002a024c9f10a3a039421d8138807b130c2ad85490b2900be93a9583087202ac2a8871f02ae160c35f86c717f201bc0ac8106802f2b64562855d001600548719103005e210c57f8b0502222ad200ac01514fe1c6c00b803d15b22b149f2855d0016129c8719103195a033a01ec015007a29fc38d8ae7158a15649f283490016129c2a995231966040a01ec0150262005c81f856d01da1a1a00bc015156a005428d801727ca002c253803d0262438c7c880270aa500f6098828721c6453c2a980df1f21005e00a8131003500560058015002e03542b7806b009200f2035c00b002a005c12c93e501aa15bc035815b0ca615541de851b195a021c7ad406b94da01ac53840498016005400b825902b603542b780490aaa18dc11a806d1f72172c93681630ba62b440358ade80db09b431b886d10d620cc403880f00da0ccc2008fab02c22b4456589bf027505868ae85f515bd056e06a856f02bd03561de94b524fe035455d85af1581035693f851b01aa29b453b815b112a29c206ac44724fe146c31b871b01aa2764568822929ae21ac4c48ad4810f1c6c2238637045207a430a90bb0665005e00b80150a36002c0438a6d02b715bc06a8a66810f005c00a851b001615bc49780d502b5005e1bd8015125e01ac0054015810e299c00b93e5001615c41de94470a8229c4239854b0029021e00b83bd288e15040b34049888e1124559401788d2472400586370092058419089db13aa112400b81f1010e25e20b0c2590016162431b815f02c611d422385d3145607dc435837e80934f9412c91c90092002c31b816f02c243e42a981651eba0f0c7c8416182c62a740b08a4e82df2a744f04165a1f2154c78c415b82b62b02043c16513110126024831b0756338c312903f02be54e41bd4049875647241a7800b0c6e338ca238625207e01245158a371382293c52282291fae152c2ac883f2c7501265be83b504222062005c16f154201840b78aa102f20e9454f80491516021c0bd8a8925ce15ac334800b15322f14474417b82de2a840248a8b27ca2a1404384e70aba146c2b78f88809305bc550804914be14940b78057154105e60b78aa10092297c1728a2e80c30eac030417186ca56ac0988170811f0024047416f82de060444c882102f227e40bd8a9f0dbe1bb40048715069e20620c0c181153e422c542417b82f606062b08a8482f72a7c391813102f227e436f86ed212622644108715069e006a0bcc7230e2e420c0938a5f153e1bb423b86dd15160a1c544851b0abe130420881790262046cae48cd31c0e0dd444c417986ca05c6004881882df1c8c54f824f213227340b78b4313f105be51785bb20dd016e02d805500ca4b1a0b4cd29048e3a820afc05714cd055668f82471d3504ce2b6811d04120e9c0aa405980120162056c55d0ac202b2065c0392b9502a603880a8810f552412c80ca80af021c0b38163026654e40af8abb1556152402b87828267059c04381630b621c04334813302d20c6c4a29539122a246455586dd0a92561c3788835108621bc42f857d0afe180c3058057095612a4452867482d3021c0b481628267021c0b1813302d354e40adc15f146d04ce04385b1128a0c6c334870102ce058c2a4953915561b74ac3884300ae2c9a043c16702c6007c565837b15661b748c184c10e0a2b7c33483bd1f52155413b84ed2b0e2b7440a883d02b6210c54593eb0a8e05a4153816f133e18e4043813282df056405583c902db0f8c0bd4169894a194c25185ff0c06172c519849682cf059c0b191c9153a15c4381801f075605a40918a4082d3014c532819d2a7228da0b3ca9d02c62acc56f84a511d2005c31c899e82cb26fc435416395c654e4560416188ea34ba074ca6513cd025604a9429012603a20aacd230329018600480610799054e3d0819280a30be40284095812a50a20a7c1c105c5052e0ab855282931bd457d4147930e264405c89ac8283475c4d8413d8806261a09dc5e70fc5041e1018176808b1fe497f8106805319bc01440258cde011200fc66f0049005e337801e802b19bc00b400b8cde002a008c011002900260048014800f001c00a41398436005209ac5c3002904ce33785b8825f073c00a412d8a0e0052092c3190029046e337837882332f7c00a411783720052089c1fd00290446ae18014820f423400a40ff89a6005207ec22d002903ee56d801481f31f6c00a40f78e22))) (q (q (ReplayFast.packedGroup 6 0x29c25d80d7001e21f4010c021158100fe0008fdd0012478406880ab0082189c046803f06fa0e8c0918819041e0da407380e5011e0324567403f82c6018201ec00f00ee2bc2012c00f0cba195c012962e8077051c0074031801e156c406800f0cba422c39286f914a9009e00083a7001201cc1e491e1014203343f78213034a03fc0928e4301f1006e0008239017a03aa009c001001e006c0138013282e03744068015089600f2009c0010012004c1d183cc8027009c007801b101a112c00980150079004e00080270036003c406844b0012004c03e83a7079e09741b780530152034c24e822100620464057814500ea57a44084031800200241d383cf04ba0dbc03e805301a600fc01a85cb015212740ec8a6b004e006c007880d089613c40099295012e01540a280af02a6066c0a88113007600c202ac00f1026205485d87fd11362da409e87d3071e29ea029c00100120e9c1e78013096a015401a805e804f0004009801b1566003c895800915c60dec376908b074622641e78821004d006e0008009073a0f32009c00f0036004c5a19417008b24bc406804523da003a009c01b00260124022c0790015006e0008013099215b4975800b008a00240078049050e1f2c4068e1314aa29ec1c782d7060a40fc06e80530036036c074834f086d012600789fd1c262882022c56d00020162009c001001201ec178800f02ae0214037838b079e016c6b983e92b46011489780130016154422880e500923782009c001010e003cb17838b0026032c44d881522664b8c05782750802064c2d6812d023e0cd2043c00f13aa0e4453340458002055c0048d73079e090404e8153008a02ec921811701c205a4009405b800200241c583cf010a055c120800f06de097400a80fb00fa02740a984f7001612d440692430026016c250815480df0004042815700120904178800f010e0e9c04e83cf0016054c05780bb248603ec01c912f01162034223806e811700041d38009048235cc0228bd0810f02140ab808707460fa428d8f6a810f003c07480870ac22032043c00f010e29ec52a86f90a21021e00786ed0dbe36749098fbf145501ee000800f001201ec4d686df02ae02144c880b9130e0e8c1f483cf13360d3ca4d88811126413c4cb408580020044077407b85e20004062800b1fba003c00d809f016a2c1c1d18e43027e20342508f8c80c3003c6a8880c8043003c0f281f30291003e007804702c1007e37785cf0ac5003e000806100160084067808501da021c51a80d500f6007c00740878002021407680cf00c2002c010871f232204e40328a3501aa1c2404d808b0d7e036407993cd0b56313c97f4085803a0082030c0210b06000401084c901da133c26886c70d7e041c36e85510e3e055caa3816b019e155406f8fb307461c6c0b8806104060b540bb8829014a0354018807b03d501a6000858308a215440388cc28043000404384c302b2002484180df020e1b742a480cf2a46112c2ac92e9106a35a424e8101024e018401082d50192482406a405f8aa63782014c57d0a8e0032012c3b91575001637c8004802b011c0b1400182620094014838b002a00041e5834f00561bb460b888111265724017d12b02ae0fa4897402b8dda305c44088930fa62032014c001002a4c5444c88210dda04c400d8027869e305a000c131004a005453d802913ce006c1c8834f005629542e286f905ae22643e78327065207740878afb0002002c4ce8b8315aa2b8c3838581004e06ca000c0150ca204c40128a7b0052279c0f8839100562954a0181430b8a226c3db801b069e1be416b88990f9e0ca4087805f000200bc055837b04c205d45bc83091441017e1e683db032500ae098802514f600a44f38229002a0e440f880690746038c153802b001600bc0558ae302de346401e8b8711361edc13f844b24bd00ae01483a301c604c40128a7b002a279c1c8801b094e26745c18f6315aa2b8c0e882e8805304c401283a714d60f2c015802914a900ae0128a7b14d626b41138015071e171444b87e106ee0e9c00a802514f60e3c720834f0df20b5c2e288990f9e0ca40958327113620f453589ad0c72258c4b3865100060f341b682a7010a19dc1cd84230402476a014c1710006046a00ac0150052058200ad083002a00acaee80872a72033a015c10900c2420c06f82d50e36005418d81070dbe03b437884c1005600bc04381310a3600cc66986b68057042403080ed0982420c06f81070056035438486f1002a042c32382d50e360e8c36f813b023a02c40ad8639044e040c2e585e30bca49b40a0810d03ce4bfc2d585a907ce0fd43608fb100be1484060812911060d6484d8e308253207c43c84e1179a2f6a086c7090c8e171c8c985ab29d606c4094834f223d040e05886390212018407684c12106037c083802b01aa0054085864705aa1c6c1d1953329a6181c444883d05de19d408182a724da07b429f829b0bd614cc9a3410b8212018484180df05aa1c6c00a81070272176409c8587004254ccaee80ec82132d0c0b080b3874605c2044c7cd14ed009684c839d004901e62a8816480ef118453940758a920dea037c4a1102d01ae03580418156151c020807500f2005c1618089038e508c32580ab17ce32f424540418156151c02081b502f901060558547008205f40048017021a) (ReplayFast.packedGroup 5 0xd4c0014011808e003c00d892f23da2032006c00f001a2d0c00d80450029003600b801b09ee003400880470226006c00780390a8e155400ec5510076002a00bc00100120f2200ac0110036044a008c0010022007400d807300120f24010803506d6028c015800d002e009c011801523c2477c05087ef019a00c40058b5d1ff204948cc86eb001e00ee2c8880c806b00040048011003a0f2400d802100e625ec27b836f001a00ec005801f01fa00d201dc0010022007400483c9004e0dbc4bd8459096a0054018c00100e6028409781250fdd00be000815706ae065c9a8928b0141009e0008009002200741e4801b0042009c017897b09ee0dbc0278031006b0004009807f002200740048387096a024c1734031a3c212d2017c0010012004400e83c900360084039836b014600ac0118f668057006c0098fed006a053404080be804f000400483c90036003403680428023000484c80110229009600d815e8047006c05681670abe153200ec00100120f2400d851b0036008400e8023186e05fc05b95148047000400e801b001a065c011836b06da03940a540238036055c0af8f47069e056c015800280430adc09b819a803b000400d800d2472002401185470036003c01d912f101a032c12582491136202c7f1800b0aa20dec8f8892e8037006c00e801b010a009c012802f003600840ab856d074e545c0cb4027804a00bc01080150016003c278880d007600fc2b0833714f50096000802f0036004c0048073004e0f0caee81572aee15b481f84f10c6218945f3813502e604cc02b8025093a11340289238804b000400d8009004e40fc9358025035241643748c1d17ce026422295dd001601ac1c5800f0082226c405846d0c7600f2013c027005e006c0ab856d033225ec691402f8002006c004802f001e006c14380312546002c81f808506821114383803f007629ec52a8afb071e3eda020d06b2ca2022201fce13101900c60ab801a805f01cc8d98025800200240ab856d207e2f9c15e81212c490086aee801a803f000400480d1015603c459087ba803700fc00d801f004a011c2a4802f2a4612e4010402f801e299c2298ac080430df4007855b008e2e4c392800314f6008435780f50772279a00fc00f0036011c01888971066548c406401b8036011c1bd401b80022b8c00786ed007e267c004908306fa0e8c0918a07003200bc00d83b915662b7c709908b003e002c44c8add1042478c256834f1906041201fc001001e00247ee803f15c60dec37686dd10320d3c38a888111261f4c559403f9fba003c01f800b0aa643e4020802702c62e0a020c00100120df440c834f02da)) (q (ReplayFast.packedGroup 4 0xb6c4fa40138002004c00880070016003400d800f0072000c841831b002a29c453688ed11e2130c2a48033005a0794026888b171900560098011000e002c006801b001e00e4002800305aa0b6c56584c1128215d456f888122fa49b2006c0010019004e00880070016006c0078039000a000c8418a7b15aa0b54260894105122bec57180691f55004636e86e51441001e02480010022116403e801b001e00e438b80050006420c2a78e13002629b426080070d660bcc44c90a714ee1c2404891a314e5004e00d82d51556001e00080030742006c0078039000a13044a085751096207441f8881243e1c5407b82fb00ca001c57440118002006c00780390e2e0014001908314f62b5426082d512823f4c57d809115e10026000807304820014009801b0a360024025801f015603448f0808300c6044c1198a93017e3be469380c31aed00360ab809c800b00042aa800300120e8c0b880252a8e055c0cc881906ae490c0ab802f0331000e023802300062d0c00d800f000a05942a3801d001a006c0b28547071601841bd400380360594008800b0aa20094000800d008e0e9c00984f100360594008800b0aa201c428d83c30006007c06881130c5e057404a83308007011c00d81650022002c2a88113002613c400d851b001a0f0c7a38f1f006e) (q (ReplayFast.packedGroup 3 0x20ac0888a770f4a299a004c001001a001c008801b001e001400182d500122764260894113c2044444c87d313a9002600680090022006c00780390e2e00141c895c11702197c1148899113a2c440b288030e9a0be42a385510afa019c26f800b08b6118c128400d800e004400d800f00721c5c002851b0006420c18d8a7b15aa279c16a84c117020fec2ba8899107e20ac43d802923aa0d1c5ed4009800e004400d800f0072000c841800900320034144801305aa29ea009c01b0072000c84182db0a92272432f805c801b006c00780390006420c00a40078022006c00780390006420c003800b001a004c50380159442) (ReplayFast.packedGroup 2 0x301660004002800321060c6c00d800f0072004400380091442280c4fa88c7119626d426083911702197c1f78b111132083441581110bc2431c50b84290b6a4e5c54180c711210026000800d000e006c0078039000a000c841800914da272432f87251132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31407 : (runProg 6 (evenMask 217) (s31407,get4 s31407 0) p31407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h44 h48 h62 h64 h78 h79 h94 h96 h103 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31407 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z5382,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,Z6378,Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R (R Z7361 u64 64) u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3858,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1154,(R Z5654 u103 103),Z1154,Z1154⟩,⟨Z1970,Z6578,Z1970,Z1970⟩,⟨Z2893,Z7518,Z2893,Z2893⟩⟩,⟨⟨Z440,(R (R Z4507 u62 62) u126 126),Z440,Z440⟩,⟨Z1312,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1312,Z1312⟩,⟨Z2224,(R (R Z6792 u64 64) u80 80),Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R Z7687 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z743 79),Z5087,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1497 u94 94),Z6182,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z7036 u64 64),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3425,(R Z7829 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1817 u103 103),Z6434,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2742 117),(R (R Z7433 u64 64) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3954,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1179,(R (R Z5707 u62 62) u126 126),Z1179,Z1179⟩,⟨(R u48 Z2032 48),Z6632,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2910,(R (R Z7560 u44 44) u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u79 Z532 79),Z4592,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1348,Z5994,Z1348,Z1348⟩,⟨(R (R Z2292 u106 106) u124 124),Z6871,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7725 u44 44),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z811,Z5171,Z811,Z811⟩,⟨(R u96 Z1584 96),Z6238,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2585,Z7124,Z2585,Z2585⟩,⟨Z3495,(R (R Z7848 u44 44) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z5480,Z1076,Z1076⟩,⟨(R u68 Z1863 68),Z6486,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2780 117),(R (R Z7460 u64 64) u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,(R Z4272 u103 103),Z334,Z334⟩,⟨(R u96 Z1217 96),(R (R (R (R Z5750 u62 62) u103 103) u124 124) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6670 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2934 121),Z7602,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4685 u62 62) u126 126),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1387,Z6050,Z1387,Z1387⟩,⟨Z2345,(R Z6942 u80 80),Z2345,Z2345⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),(R Z7757 u94 94),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z897,(R (R Z5220 u62 62) u126 126),Z897,Z897⟩,⟨(R u96 Z1637 96),(R Z6304 u80 80),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2660,(R (R Z7197 u44 44) u80 80),Z2660,Z2660⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3801,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),(R Z5533 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1935,(R Z6530 u64 64),Z1935,Z1935⟩,⟨(R u53 Z2822 53),(R (R Z7480 u44 44) u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4364 u62 62) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),(R (R Z5833 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u42 Z2160 42) u44 44),(R Z6698 u64 64),(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7647 u44 44) u94 94),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4720,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1419 u32 32),Z6126,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u48 Z2409 48),(R Z7004 u44 44),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3373,Z7785,Z3373,Z3373⟩⟩,⟨⟨Z940,(R (R Z5305 u62 62) u126 126),Z940,Z940⟩,⟨(R u65 Z1700 65),(R Z6334 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,Z7279,Z2681,Z2681⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3674,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z987 4),Z5396,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,Z6394,Z1782,Z1782⟩,⟨(R u53 Z2727 53),(R Z7400 u80 80),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3862,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,(R (R Z5678 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1974,Z6589,Z1974,Z1974⟩,⟨Z2898,(R (R Z7526 u44 44) u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z472 78),(R Z4536 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,(R Z5934 u44 44),Z1328,Z1328⟩,⟨Z2233,(R Z6813 u44 44),Z2233,Z2233⟩,⟨(R u121 Z3040 121),(R Z7694 u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z747 79),Z5101,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6202,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7071 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3441,(R Z7834 u44 44),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z5428 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),(R Z6448 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R (R Z7444 u80 80) u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4182 u62 62) u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1186,(R (R Z5722 u103 103) u124 124),Z1186,Z1186⟩,⟨(R u48 Z2047 48),Z6646,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2918 57),Z7569,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4612 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,Z6008,Z1364,Z1364⟩,⟨Z2313,(R (R Z6877 u44 44) u64 64),Z2313,Z2313⟩,⟨(R Z3234 u64 64),(R Z7731 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z5186,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1588 96),Z6270,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2608,(R Z7134 u94 94),Z2608,Z2608⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R (R Z5497 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u53 Z1879 53),(R Z6492 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2786 117),(R Z7466 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4306 u62 62) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1223 96),(R Z5793 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2121 121),(R Z6676 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2938 121),(R Z7618 u44 44),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4694,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1391,Z6070,Z1391,Z1391⟩,⟨(R u48 (R u42 Z2349 42) 48),(R Z6958 u64 64),(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨Z3323,(R (R (R Z7762 u44 44) u64 64) u94 94),Z3323,Z3323⟩⟩,⟨⟨Z905,(R (R Z5233 u62 62) u126 126),Z905,Z905⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R Z6312 u80 80) u94 94),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2665,Z7223,Z2665,Z2665⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3823,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1127 u94 94),(R Z5541 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1946,(R Z6546 u94 94),Z1946,Z1946⟩,⟨(R u117 Z2843 117),(R (R Z7485 u64 64) u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4386,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1277 121),(R (R Z5855 u62 62) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2206,(R Z6716 u80 80),Z2206,Z2206⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7659 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z640 79),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1426 96),Z6146,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2418,Z7018,Z2418,Z2418⟩,⟨Z3382,(R Z7789 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z956,(R Z5311 u124 124),Z956,Z956⟩,⟨(R u42 Z1720 42),(R Z6342 u80 80),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2693,Z7287,Z2693,Z2693⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3682,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),Z5407,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1790,Z6408,Z1790,Z1790⟩,⟨(R u53 Z2732 53),(R (R Z7418 u44 44) u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1163,(R Z5695 u124 124),Z1163,Z1163⟩,⟨Z1984,Z6606,Z1984,Z1984⟩,⟨Z2902,(R Z7538 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z509,(R (R Z4542 u103 103) u124 124),Z509,Z509⟩,⟨(R Z1336 u94 94),Z5966,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2237,(R Z6838 u64 64),Z2237,Z2237⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7707 u44 44),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5113 u62 62) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1568,(R Z6213 u44 44),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7081 u64 64) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R Z7839 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z5455 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),Z6469,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R (R (R Z7448 u44 44) u80 80) u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z291,Z4200,Z291,Z291⟩,⟨Z1205,(R (R Z5729 u103 103) u124 124),Z1205,Z1205⟩,⟨Z2072,(R Z6656 u44 44),Z2072,Z2072⟩,⟨(R u57 Z2926 57),Z7584,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4616 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1372,Z6018,Z1372,Z1372⟩,⟨Z2320,(R Z6916 u64 64),Z2320,Z2320⟩,⟨Z3245,(R Z7742 u94 94),Z3245,Z3245⟩⟩,⟨⟨Z864,(R (R Z5192 u62 62) u126 126),Z864,Z864⟩,⟨Z1592,Z6284,Z1592,Z1592⟩,⟨Z2613,(R Z7151 u64 64),Z2613,Z2613⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,Z5502,Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z6510,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),(R Z7470 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4316,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R (R Z5809 u62 62) u126 126),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z6682 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),(R Z7625 u44 44),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4702 u62 62) u126 126),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1397,(R Z6082 u44 44),Z1397,Z1397⟩,⟨(R u78 Z2383 78),Z6978,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3341,(R (R Z7767 u64 64) u94 94),Z3341,Z3341⟩⟩,⟨⟨Z914,(R Z5263 u103 103),Z914,Z914⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),(R Z6320 u80 80),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨Z2669,Z7244,Z2669,Z2669⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3829,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,(R (R Z5564 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1950,(R (R Z6552 u44 44) u94 94),Z1950,Z1950⟩,⟨Z2878,(R Z7500 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4415 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1288,Z1288⟩,⟨(R Z2213 u44 44),(R Z6763 u64 64),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3002 57),(R Z7673 u44 44),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4732 u62 62) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1447,Z6158,Z1447,Z1447⟩,⟨(R u79 Z2446 79),Z7025,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3390,Z7797,Z3390,Z3390⟩⟩,⟨⟨Z966,Z5328,Z966,Z966⟩,⟨Z1739,Z6350,Z1739,Z1739⟩,⟨Z2705,(R (R Z7302 u44 44) u80 80),Z2705,Z2705⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),Z5411,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1813 u103 103),Z6422,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2738 117),(R Z7426 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z228,Z3883,Z228,Z228⟩,⟨Z1174,(R (R Z5700 u62 62) u126 126),Z1174,Z1174⟩,⟨Z2001,Z6618,Z2001,Z2001⟩,⟨Z2906,(R Z7551 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4547 u62 62) u103 103) u126 126),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1340 u94 94),Z5978,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2241,(R Z6855 u64 64),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7719,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z5157,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 Z1580 96),Z6226,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2573,(R Z7106 u64 64),Z2573,Z2573⟩,⟨Z3488,(R Z7844 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5463 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1857 68),(R Z6474 u44 44),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),(R Z7455 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z310,(R (R Z4248 u62 62) u126 126),Z310,Z310⟩,⟨(R u96 Z1210 96),(R (R Z5744 u103 103) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6664,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2930 121),(R Z7595 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4674,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1378,(R Z6028 u64 64),Z1378,Z1378⟩,⟨Z2325,(R Z6938 u80 80),Z2325,Z2325⟩,⟨Z3260,(R (R Z7753 u64 64) u94 94),Z3260,Z3260⟩⟩,⟨⟨Z887,(R Z5211 u103 103),Z887,Z887⟩,⟨(R u79 Z1596 79),(R Z6296 u80 80),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2635,(R Z7163 u44 44),Z2635,Z2635⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1108,(R (R Z5508 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1924,Z6518,Z1924,Z1924⟩,⟨(R u53 Z2818 53),(R (R Z7474 u44 44) u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4350,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1250 57),(R (R Z5816 u62 62) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u42 Z2154 42),(R (R Z6688 u44 44) u64 64),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2946,Z7641,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4713 u62 62) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1410,(R Z6112 u80 80),Z1410,Z1410⟩,⟨(R u48 Z2403 48),(R Z6995 u94 94),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3355,(R Z7781 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z922,(R (R Z5283 u62 62) u126 126),Z922,Z922⟩,⟨(R u65 Z1689 65),(R Z6328 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R Z7264 u64 64),Z2677,Z2677⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3835,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,(R (R Z5582 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1963,(R (R Z6566 u64 64) u94 94),Z1963,Z1963⟩,⟨(R Z2884 u64 64),Z7510,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4496,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1300,Z5865,Z1300,Z1300⟩,⟨Z2219,(R Z6785 u80 80),Z2219,Z2219⟩,⟨(R u57 Z3012 57),(R Z7679 u44 44),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z5071 u62 62) u126 126),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1472,Z6170,Z1472,Z1472⟩,⟨(R u48 Z2463 48),(R Z7029 u44 44),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3417,(R Z7822 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z970,(R (R Z5361 u62 62) u126 126),Z970,Z970⟩,⟨Z1761,Z6366,Z1761,Z1761⟩,⟨(R Z2716 u124 124),(R Z7319 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R (R Z5388 u62 62) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1770,Z6379,Z1770,Z1770⟩,⟨(R u53 Z2724 53),(R Z7383 u44 44),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3859,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1155,(R (R Z5660 u103 103) u124 124),Z1155,Z1155⟩,⟨Z1971,(R Z6581 u44 44),Z1971,Z1971⟩,⟨Z2894,Z7520,Z2894,Z2894⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4508 u62 62) u126 126),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1313,(R (R Z5871 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2225,(R Z6796 u94 94),Z2225,Z2225⟩,⟨(R u121 Z3037 121),(R Z7691 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z744 79),Z5088,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1498 u94 94),Z6186,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R Z7052 u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,⟨Z3427,(R Z7831 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z5417 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1818,Z6438,Z1818,Z1818⟩,⟨(R u117 Z2743 117),(R (R Z7434 u80 80) u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z3966 u62 62) u126 126),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1180,(R Z5717 u103 103),Z1180,Z1180⟩,⟨Z2033,(R Z6634 u44 44),Z2033,Z2033⟩,⟨Z2911,(R Z7565 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u79 Z538 79),Z4600,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1349,Z5998,Z1349,Z1349⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6873 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3211,(R (R Z7726 u44 44) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5181 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z6242,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2601,(R Z7127 u64 64),Z2601,Z2601⟩,⟨Z3498,(R Z7850 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z1079,Z5483,Z1079,Z1079⟩,⟨(R u68 Z1864 68),(R Z6489 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2782 117),(R Z7461 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4292,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),(R (R Z5751 u103 103) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6672 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2935 121),(R Z7611 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z599,(R (R Z4686 u62 62) u126 126),Z599,Z599⟩,⟨Z1388,Z6054,Z1388,Z1388⟩,⟨Z2346,(R Z6943 u80 80),Z2346,Z2346⟩,⟨Z3317,(R (R Z7758 u64 64) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z899,Z5221,Z899,Z899⟩,⟨(R u96 Z1639 96),(R Z6306 u80 80),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2661,(R Z7198 u80 80),Z2661,Z2661⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3803,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),(R Z5534 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1936,(R Z6534 u94 94),Z1936,Z1936⟩,⟨(R u117 Z2833 117),(R (R Z7481 u44 44) u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z387,Z4368,Z387,Z387⟩,⟨(R u121 Z1271 121),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2161 42),Z6704,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 Z2955 57),(R Z7649 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4721 u62 62) u124 124) u126 126),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1420 u32 32),(R Z6130 u94 94),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2412,Z7005,Z2412,Z2412⟩,⟨Z3375,(R Z7786 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z941,Z5306,Z941,Z941⟩,⟨(R u65 Z1703 65),(R Z6336 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,Z7281,Z2683,Z2683⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z5403,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,(R Z6398 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2728 53),(R (R Z7401 u80 80) u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3863,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,(R (R Z5685 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1975,Z6594,Z1975,Z1975⟩,⟨Z2899,(R Z7527 u94 94),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z478 78),(R Z4538 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1330,Z5954,Z1330,Z1330⟩,⟨Z2234,(R Z6817 u64 64),Z2234,Z2234⟩,⟨(R u121 Z3041 121),(R (R Z7696 u64 64) u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z748 79),Z5107,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1553,Z6206,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7072 u80 80) u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3443,(R Z7835 u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R (R Z5429 u62 62) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1831 4),Z6450,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),(R (R Z7445 u80 80) u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4186,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1195,(R (R (R Z5723 u62 62) u103 103) u126 126),Z1195,Z1195⟩,⟨(R u48 Z2050 48),(R Z6649 u64 64),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2920 57),Z7576,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4613 u62 62) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,(R Z6009 u44 44),Z1367,Z1367⟩,⟨Z2316,(R Z6883 u64 64),Z2316,Z2316⟩,⟨(R Z3235 u64 64),(R Z7735 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5188 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z6272,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2609,(R (R Z7136 u64 64) u94 94),Z2609,Z2609⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1091,Z5498,Z1091,Z1091⟩,⟨(R u53 Z1885 53),(R Z6494 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2789 117),(R (R Z7467 u64 64) u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4307 u62 62) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1226 96),(R (R Z5794 u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2123 121),(R Z6678 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2939 121),Z7619,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4696,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1392,Z6074,Z1392,Z1392⟩,⟨(R u48 Z2350 48),(R Z6961 u94 94),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R Z7763 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z908,Z5234,Z908,Z908⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z6314 u80 80),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨Z2666,(R Z7226 u64 64),Z2666,Z2666⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3826,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1128 u94 94),Z5555,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1947,(R Z6548 u94 94),Z1947,Z1947⟩,⟨(R u117 Z2845 117),(R Z7486 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4402,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),Z5856,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z6726 u44 44),Z2207,Z2207⟩,⟨Z2999,(R Z7662 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4729 u62 62) u126 126),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1431 96),Z6148,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2439,(R Z7021 u64 64),Z2439,Z2439⟩,⟨Z3384,(R (R Z7790 u44 44) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z958,(R (R Z5312 u62 62) u126 126),Z958,Z958⟩,⟨(R u42 Z1726 42),(R Z6344 u80 80),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2695,(R Z7289 u64 64),Z2695,Z2695⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),Z5408,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1793,(R Z6410 u94 94),Z1793,Z1793⟩,⟨(R u53 Z2735 53),(R Z7420 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1164,(R (R Z5696 u62 62) u126 126),Z1164,Z1164⟩,⟨Z1986,Z6608,Z1986,Z1986⟩,⟨Z2903,Z7540,Z2903,Z2903⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4544 u103 103) u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1337 u94 94),(R Z5970 u80 80),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2238,(R (R Z6843 u44 44) u94 94),Z2238,Z2238⟩,⟨(R Z3074 u64 64),(R Z7711 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z5114,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1571,(R Z6214 u44 44),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7089,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R Z7841 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5456 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),Z6470,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),(R (R Z7450 u80 80) u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4206,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1206 u32 32),(R (R (R Z5730 u62 62) u103 103) u126 126),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6657,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2927 57),Z7586,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4620,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1373,Z6020,Z1373,Z1373⟩,⟨Z2321,(R Z6917 u80 80),Z2321,Z2321⟩,⟨Z3247,(R (R Z7747 u64 64) u94 94),Z3247,Z3247⟩⟩,⟨⟨Z873,Z5202,Z873,Z873⟩,⟨(R u79 Z1593 79),Z6286,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2621,(R Z7157 u64 64),Z2621,Z2621⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R (R Z5504 u62 62) u126 126),Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z6512,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),(R Z7471 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4326 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),(R (R Z5812 u62 62) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2131 u106 106),(R (R Z6685 u44 44) u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2943 121),(R (R Z7626 u44 44) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4704 u62 62) u126 126),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1398,Z6094,Z1398,Z1398⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z6981 u64 64),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3351,(R (R Z7768 u64 64) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z915,(R Z5264 u103 103),Z915,Z915⟩,⟨Z1659,(R Z6322 u80 80),Z1659,Z1659⟩,⟨Z2671,(R Z7247 u64 64),Z2671,Z2671⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,(R (R Z5575 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1954,(R Z6558 u94 94),Z1954,Z1954⟩,⟨(R Z2880 u64 64),Z7501,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4416 u62 62) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1291,(R Z5861 u124 124),Z1291,Z1291⟩,⟨(R Z2214 u44 44),(R Z6764 u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u57 Z3003 57),Z7674,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z696 78),Z5057,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1450,Z6160,Z1450,Z1450⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7026 u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3412,(R Z7807 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z967,Z5334,Z967,Z967⟩,⟨Z1744,Z6354,Z1744,Z1744⟩,⟨(R Z2713 u124 124),(R Z7303 u80 80),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R Z5412 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1814 u103 103),Z6426,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2739 117),(R Z7428 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3884,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1176,(R (R Z5703 u62 62) u126 126),Z1176,Z1176⟩,⟨Z2003,Z6620,Z2003,Z2003⟩,⟨Z2907,(R Z7552 u44 44),Z2907,Z2907⟩⟩,⟨⟨(R u79 Z525 79),(R (R (R Z4548 u62 62) u103 103) u126 126),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1341,Z5982,Z1341,Z1341⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6858 u44 44),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7722 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z5163 u62 62) u126 126),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 Z1581 96),(R Z6232 u64 64),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2576,(R Z7117 u64 64),Z2576,Z2576⟩,⟨Z3489,(R (R Z7845 u44 44) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z5476,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),Z6478,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R (R Z7456 u44 44) u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4250,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1212,(R (R (R Z5745 u62 62) u103 103) u126 126),Z1212,Z1212⟩,⟨(R (R Z2081 u103 103) u112 112),Z6666,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2931 121),(R (R Z7596 u64 64) u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4675,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1384,Z6034,Z1384,Z1384⟩,⟨Z2332,(R Z6939 u80 80),Z2332,Z2332⟩,⟨Z3261,(R (R Z7754 u44 44) u94 94),Z3261,Z3261⟩⟩,⟨⟨Z888,Z5213,Z888,Z888⟩,⟨Z1597,(R Z6298 u80 80),Z1597,Z1597⟩,⟨Z2639,(R Z7164 u44 44),Z2639,Z2639⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R Z5521 u103 103),Z1114,Z1114⟩,⟨Z1925,Z6524,Z1925,Z1925⟩,⟨(R u53 Z2819 53),(R Z7476 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4358 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1254 57),Z5823,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u42 Z2157 42) u44 44),Z6690,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u57 Z2948 57),(R Z7642 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4714 u62 62) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1415 u32 32),Z6114,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 Z2404 48),(R (R Z6996 u44 44) u94 94),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3357,(R Z7782 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z928,(R (R Z5290 u62 62) u126 126),Z928,Z928⟩,⟨(R u65 Z1692 65),(R (R Z6329 u44 44) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z7271 u64 64),Z2678,Z2678⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3837,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1150,(R (R (R Z5584 u62 62) u124 124) u126 126),Z1150,Z1150⟩,⟨Z1965,(R (R Z6568 u64 64) u94 94),Z1965,Z1965⟩,⟨(R Z2885 u64 64),(R Z7511 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4504 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1302,Z1302⟩,⟨Z2220,(R Z6786 u80 80),Z2220,Z2220⟩,⟨(R u57 Z3013 57),(R (R Z7681 u44 44) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5072,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1473,(R Z6174 u80 80),Z1473,Z1473⟩,⟨(R u48 Z2469 48),(R (R Z7030 u44 44) u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3418,(R Z7823 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z973 4),Z5362,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1762 u106 106),Z6370,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2717 u124 124),(R Z7331 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),Z5389,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1771,(R Z6382 u44 44),Z1771,Z1771⟩,⟨(R u53 Z2725 53),(R Z7387 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3860,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1156,(R (R (R Z5661 u62 62) u103 103) u126 126),Z1156,Z1156⟩,⟨Z1972,(R Z6582 u44 44),Z1972,Z1972⟩,⟨Z2895,(R Z7521 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R Z461 u14 14),(R Z4520 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1317,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1317,Z1317⟩,⟨Z2228,(R Z6801 u44 44),Z2228,Z2228⟩,⟨(R u121 Z3038 121),(R (R Z7692 u44 44) u94 94),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z745 79),Z5098,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1499,Z6190,Z1499,Z1499⟩,⟨Z2507,(R Z7067 u64 64),Z2507,Z2507⟩,⟨Z3428,(R Z7832 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z5419,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),Z6442,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R (R Z7439 u44 44) u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4142,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1181,(R Z5719 u103 103),Z1181,Z1181⟩,⟨(R u48 Z2038 48),Z6638,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2916 57),(R Z7566 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z543,Z4604,Z543,Z543⟩,⟨Z1358,Z6002,Z1358,Z1358⟩,⟨Z2295,(R Z6874 u44 44),Z2295,Z2295⟩,⟨(R Z3232 u64 64),Z7727,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z5182,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1586 96),(R Z6254 u94 94),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2602,(R Z7131 u94 94),Z2602,Z2602⟩,⟨Z3500,(R Z7851 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R (R Z5486 u62 62) u126 126),Z1087,Z1087⟩,⟨Z1871,(R Z6490 u64 64),Z1871,Z1871⟩,⟨(R u117 Z2783 117),(R Z7464 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4296,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1221,(R (R (R Z5752 u62 62) u103 103) u126 126),Z1221,Z1221⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6673 u44 44),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2936 121),(R Z7613 u44 44),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z618,(R (R Z4687 u62 62) u126 126),Z618,Z618⟩,⟨Z1389,Z6058,Z1389,Z1389⟩,⟨Z2347,(R (R Z6945 u64 64) u80 80),Z2347,Z2347⟩,⟨Z3319,(R (R Z7759 u44 44) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z901,Z5226,Z901,Z901⟩,⟨(R u96 Z1641 96),(R Z6308 u80 80),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2662,(R (R Z7201 u64 64) u80 80),Z2662,Z2662⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,(R Z5538 u103 103),Z1125,Z1125⟩,⟨Z1937,(R Z6538 u94 94),Z1937,Z1937⟩,⟨(R u117 Z2834 117),(R (R (R Z7482 u44 44) u64 64) u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4378 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5836 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u42 Z2162 42) u44 44),(R Z6708 u64 64),(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7651 u64 64) u94 94),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1421 96),Z6138,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2413,(R Z7008 u64 64),Z2413,Z2413⟩,⟨Z3376,(R Z7787 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z950,(R (R Z5308 u62 62) u126 126),Z950,Z950⟩,⟨Z1706,(R Z6338 u80 80),Z1706,Z1706⟩,⟨Z2684,(R Z7282 u64 64),Z2684,Z2684⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z5404,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,Z6402,Z1788,Z1788⟩,⟨(R u53 Z2729 53),(R (R Z7410 u64 64) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3866,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,Z5693,Z1161,Z1161⟩,⟨Z1976,(R Z6600 u64 64),Z1976,Z1976⟩,⟨Z2900,(R (R Z7530 u64 64) u94 94),Z2900,Z2900⟩⟩,⟨⟨(R Z490 u106 106),(R Z4539 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1334,Z5958,Z1334,Z1334⟩,⟨Z2235,(R Z6824 u44 44),Z2235,Z2235⟩,⟨(R Z3050 u124 124),(R Z7700 u44 44),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u79 Z749 79),Z5111,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1564,Z6210,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7077 u44 44) u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3445,(R (R Z7836 u44 44) u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),Z5430,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),(R Z6454 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),(R (R Z7446 u80 80) u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z277,Z4188,Z277,Z277⟩,⟨Z1198,(R Z5724 u103 103),Z1198,Z1198⟩,⟨Z2053,(R Z6653 u44 44),Z2053,Z2053⟩,⟨(R u57 Z2921 57),(R Z7577 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4614 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1369,(R Z6010 u44 44),Z1369,Z1369⟩,⟨Z2318,(R Z6900 u64 64),Z2318,Z2318⟩,⟨Z3237,(R Z7738 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5190 u62 62) u124 124) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1590,(R Z6273 u44 44),Z1590,Z1590⟩,⟨Z2610,(R Z7144 u64 64),Z2610,Z2610⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R Z5500 u124 124),Z1093,Z1093⟩,⟨(R u53 Z1891 53),Z6498,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2806,(R Z7468 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z4309,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1228 96),Z5795,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2125 121),(R Z6680 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2940 121),Z7621,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4698 u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1393,Z6078,Z1393,Z1393⟩,⟨(R u42 Z2353 42),(R Z6966 u44 44),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3337,(R (R Z7765 u64 64) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z911,(R (R Z5256 u62 62) u126 126),Z911,Z911⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z6316 u80 80),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2667,(R Z7237 u64 64),Z2667,Z2667⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3827,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,(R (R Z5557 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1948,(R (R Z6549 u44 44) u94 94),Z1948,Z1948⟩,⟨(R u117 Z2847 117),(R (R Z7487 u64 64) u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4413 u62 62) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5858 u62 62) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u44 44),(R Z6730 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3000 57),(R Z7666 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4730 u62 62) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1432 96),(R Z6150 u44 44),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u79 Z2440 79),(R Z7022 u44 44),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3385,Z7791,Z3385,Z3385⟩⟩,⟨⟨Z961,Z5322,Z961,Z961⟩,⟨(R u42 Z1729 42),(R (R Z6346 u64 64) u80 80),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2698,(R Z7292 u64 64),Z2698,Z2698⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R Z5409 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1799,Z6414,Z1799,Z1799⟩,⟨(R u53 Z2736 53),(R (R Z7422 u64 64) u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1165,Z5698,Z1165,Z1165⟩,⟨Z1995,(R Z6610 u44 44),Z1995,Z1995⟩,⟨Z2904,(R Z7541 u44 44),Z2904,Z2904⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4545 u62 62) u103 103) u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1338,(R Z5972 u80 80),Z1338,Z1338⟩,⟨Z2239,(R (R Z6847 u64 64) u94 94),Z2239,Z2239⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7717 u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z5136 u62 62) u126 126),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6218,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7091,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R Z7842 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5459 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),Z6471,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R (R Z7451 u80 80) u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4212 u103 103),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1207 u32 32),(R Z5731 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6658,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2928 57),(R Z7591 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4642 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1375,Z6022,Z1375,Z1375⟩,⟨Z2322,(R Z6931 u64 64),Z2322,Z2322⟩,⟨Z3258,(R Z7748 u94 94),Z3258,Z3258⟩⟩,⟨⟨Z882,(R (R Z5206 u62 62) u126 126),Z882,Z882⟩,⟨Z1594,(R Z6292 u64 64),Z1594,Z1594⟩,⟨Z2623,(R Z7158 u44 44),Z2623,Z2623⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3784,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1103,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1103,Z1103⟩,⟨(R u117 Z1914 117),(R Z6513 u44 44),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),(R Z7472 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4328 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2141 42),(R (R Z6686 u44 44) u64 64),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2944 121),(R Z7629 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4706,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1403,(R Z6100 u64 64),Z1403,Z1403⟩,⟨Z2401,(R Z6987 u44 44),Z2401,Z2401⟩,⟨Z3352,(R Z7777 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z916,(R (R (R Z5266 u62 62) u103 103) u126 126),Z916,Z916⟩,⟨(R u1 Z1663 1),(R Z6324 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,(R (R Z7256 u64 64) u94 94),Z2674,Z2674⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3831,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,Z5576,Z1137,Z1137⟩,⟨Z1959,(R Z6560 u94 94),Z1959,Z1959⟩,⟨(R Z2881 u64 64),(R Z7502 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4490,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1294,(R (R Z5862 u62 62) u126 126),Z1294,Z1294⟩,⟨Z2215,(R Z6778 u64 64),Z2215,Z2215⟩,⟨(R u57 Z3010 57),(R Z7677 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5058,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1453,Z6162,Z1453,Z1453⟩,⟨(R u48 Z2456 48),(R Z7027 u44 44),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3413,(R Z7808 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z968,(R (R Z5338 u62 62) u126 126),Z968,Z968⟩,⟨Z1750,Z6358,Z1750,Z1750⟩,⟨(R Z2714 u124 124),(R Z7304 u80 80),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z5413 u62 62) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,(R Z6429 u44 44),Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R (R Z7429 u44 44) u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3885,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1177,Z5704,Z1177,Z1177⟩,⟨Z2030,Z6622,Z2030,Z2030⟩,⟨Z2908,(R Z7556 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z526 79),(R Z4550 u103 103),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1346,Z5986,Z1346,Z1346⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6868 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7723 u44 44),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z757 79),Z5164,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z6234 u80 80),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2581,Z7122,Z2581,Z2581⟩,⟨Z3491,(R Z7846 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z5477,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),Z6482,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),(R Z7457 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4252,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1213 96),(R (R Z5747 u103 103) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2082 u112 112),Z6668,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2932 121),(R Z7600 u44 44),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4676,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1385,(R Z6042 u80 80),Z1385,Z1385⟩,⟨Z2342,(R Z6940 u80 80),Z2342,Z2342⟩,⟨Z3263,(R Z7755 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z892,Z5214,Z892,Z892⟩,⟨(R u79 Z1598 79),(R Z6300 u80 80),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2646,(R (R Z7166 u44 44) u64 64),Z2646,Z2646⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,Z5528,Z1115,Z1115⟩,⟨Z1928,Z6526,Z1928,Z1928⟩,⟨(R u53 Z2820 53),(R (R Z7478 u64 64) u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4361 u62 62) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1265 121),(R (R Z5826 u62 62) u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u42 Z2158 42) u44 44),Z6692,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7643 u94 94),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4715 u62 62) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1417 u32 32),Z6118,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u48 Z2406 48),(R Z6998 u94 94),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3359,Z7783,Z3359,Z3359⟩⟩,⟨⟨Z935,(R (R Z5301 u62 62) u126 126),Z935,Z935⟩,⟨(R u65 Z1694 65),(R (R Z6330 u44 44) u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,(R Z7273 u44 44),Z2679,Z2679⟩,Z3586⟩⟩,⟨⟨⟨Z175,Z3840,Z175,Z175⟩,⟨Z1151,(R Z5585 u124 124),Z1151,Z1151⟩,⟨Z1966,Z6570,Z1966,Z1966⟩,⟨Z2890,(R Z7512 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4505 u62 62) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,(R Z5867 u124 124),Z1305,Z1305⟩,⟨Z2221,(R (R Z6788 u44 44) u80 80),Z2221,Z2221⟩,⟨(R u57 Z3014 57),(R Z7684 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5074,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R Z1495 u94 94),(R Z6176 u80 80),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),(R Z7033 u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,⟨Z3422,(R Z7824 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5371 u62 62) u103 103) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1763 u106 106),Z6374,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2718 u124 124),(R Z7342 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R (R Z5395 u62 62) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1773,Z6386,Z1773,Z1773⟩,⟨(R u53 Z2726 53),(R (R Z7391 u44 44) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3861,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1157,(R Z5662 u103 103),Z1157,Z1157⟩,⟨Z1973,Z6586,Z1973,Z1973⟩,⟨Z2896,(R Z7525 u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u78 Z467 78),(R Z4535 u103 103),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1322,Z5923,Z1322,Z1322⟩,⟨Z2230,(R Z6805 u64 64),Z2230,Z2230⟩,⟨(R u121 Z3039 121),(R Z7693 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5100 u62 62) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1505,(R Z6194 u94 94),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7068 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,(R Z7833 u44 44),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z5423,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),(R Z6446 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),(R (R Z7443 u64 64) u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4171,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1182,(R Z5721 u103 103),Z1182,Z1182⟩,⟨(R u48 Z2044 48),Z6644,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2917 57),Z7567,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,(R Z4610 u124 124),Z546,Z546⟩,⟨Z1363,Z6006,Z1363,Z1363⟩,⟨Z2299,(R Z6875 u44 44),Z2299,Z2299⟩,⟨(R Z3233 u64 64),(R Z7729 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5185 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z6262,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2607,(R Z7133 u94 94),Z2607,Z2607⟩,⟨Z3501,(R Z7852 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z5494,Z1088,Z1088⟩,⟨(R u53 Z1874 53),(R Z6491 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),(R Z7465 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4305 u62 62) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),Z5792,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),(R Z6674 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),(R Z7617 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z619,(R (R Z4688 u62 62) u126 126),Z619,Z619⟩,⟨Z1390,(R Z6062 u94 94),Z1390,Z1390⟩,⟨Z2348,Z6953,Z2348,Z2348⟩,⟨Z3321,(R (R Z7760 u44 44) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z903,(R Z5232 u124 124),Z903,Z903⟩,⟨(R u96 Z1650 96),(R (R Z6310 u80 80) u94 94),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2663,(R Z7214 u64 64),Z2663,Z2663⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3808,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1126 u94 94),(R (R (R Z5540 u62 62) u103 103) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1945,(R Z6542 u94 94),Z1945,Z1945⟩,⟨(R u117 Z2836 117),(R Z7483 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4380 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5837 u62 62) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z6710 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2981 121),(R Z7655 u44 44),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4723 u62 62) u124 124) u126 126),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1425 96),Z6142,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2415,(R Z7017 u44 44),Z2415,Z2415⟩,⟨Z3380,(R Z7788 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z952,(R (R (R Z5310 u62 62) u124 124) u126 126),Z952,Z952⟩,⟨Z1712,(R Z6340 u80 80),Z1712,Z1712⟩,⟨Z2690,(R (R Z7286 u44 44) u64 64),Z2690,Z2690⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3680,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R Z5405 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,Z6406,Z1789,Z1789⟩,⟨(R u53 Z2731 53),(R (R Z7413 u80 80) u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3868,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1162,Z5694,Z1162,Z1162⟩,⟨Z1982,Z6602,Z1982,Z1982⟩,⟨Z2901,Z7533,Z2901,Z2901⟩⟩,⟨⟨Z493,(R Z4540 u103 103),Z493,Z493⟩,⟨(R Z1335 u94 94),Z5962,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2236,(R Z6828 u64 64),Z2236,Z2236⟩,⟨Z3061,Z7701,Z3061,Z3061⟩⟩,⟨⟨(R u79 Z750 79),(R Z5112 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1566,Z6212,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7079 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3446,Z7837,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R Z5452 u62 62) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),Z6462,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),(R (R Z7447 u80 80) u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z281,Z4196,Z281,Z281⟩,⟨(R Z1203 u32 32),(R Z5728 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2068,(R Z6654 u44 44),Z2068,Z2068⟩,⟨(R u57 Z2922 57),(R Z7583 u44 44),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4615 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1370,Z6014,Z1370,Z1370⟩,⟨Z2319,Z6910,Z2319,Z2319⟩,⟨Z3243,(R (R Z7740 u64 64) u94 94),Z3243,Z3243⟩⟩,⟨⟨Z859,(R Z5191 u124 124),Z859,Z859⟩,⟨(R u79 Z1591 79),(R Z6274 u44 44),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2611,Z7146,Z2611,Z2611⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R (R Z5501 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z6502,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),(R (R Z7469 u44 44) u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4312,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1231,(R (R Z5805 u62 62) u126 126),Z1231,Z1231⟩,⟨(R u121 Z2126 121),(R Z6681 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2941 121),(R Z7622 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4701 u62 62) u126 126),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1394,Z6080,Z1394,Z1394⟩,⟨(R u48 (R u42 Z2359 42) 48),(R Z6970 u64 64),(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨Z3339,(R Z7766 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z913,(R Z5259 u103 103),Z913,Z913⟩,⟨(R u96 (R Z1657 u80 80) 96),(R Z6318 u80 80),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨Z2668,(R Z7243 u44 44),Z2668,Z2668⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3828,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1132,Z5558,Z1132,Z1132⟩,⟨Z1949,(R (R Z6550 u44 44) u94 94),Z1949,Z1949⟩,⟨Z2859,(R (R Z7488 u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4414 u62 62) u126 126),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1282,Z5859,Z1282,Z1282⟩,⟨(R Z2212 u44 44),(R Z6747 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3001 57),(R Z7672 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4731 u62 62) u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1444 u124 124),Z6154,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u79 Z2443 79),Z7023,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3386,(R Z7795 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z964,(R (R Z5325 u62 62) u126 126),Z964,Z964⟩,⟨Z1735,(R (R Z6348 u64 64) u80 80),Z1735,Z1735⟩,⟨Z2704,(R Z7299 u80 80),Z2704,Z2704⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z5410 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,Z6418,Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R (R Z7424 u80 80) u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z225,Z3882,Z225,Z225⟩,⟨Z1172,(R Z5699 u124 124),Z1172,Z1172⟩,⟨Z1998,Z6614,Z1998,Z1998⟩,⟨Z2905,(R Z7545 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z517,(R (R (R Z4546 u62 62) u103 103) u126 126),Z517,Z517⟩,⟨(R Z1339 u94 94),Z5974,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2240,(R Z6851 u44 44),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7718 u44 44),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R (R Z5146 u62 62) u103 103) u126 126),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R (R Z1577 u15 15) u32 32),Z6224,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2560,(R Z7094 u64 64),Z2560,Z2560⟩,⟨Z3472,(R Z7843 u44 44),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5462 u62 62) u103 103) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),(R Z6473 u44 44),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),(R (R (R Z7452 u64 64) u80 80) u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4246 u62 62) u126 126),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1208 u32 32),(R (R (R Z5741 u62 62) u103 103) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2079 u103 103),Z6660,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2929 57),(R Z7594 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4644 u62 62) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1377,(R Z6026 u64 64),Z1377,Z1377⟩,⟨Z2323,(R (R Z6936 u80 80) u94 94),Z2323,Z2323⟩,⟨Z3259,(R Z7751 u94 94),Z3259,Z3259⟩⟩,⟨⟨Z885,Z5207,Z885,Z885⟩,⟨(R u79 Z1595 79),(R Z6294 u80 80),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2634,(R Z7162 u64 64),Z2634,Z2634⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1105,(R Z5507 u124 124),Z1105,Z1105⟩,⟨(R u117 Z1917 117),(R Z6514 u44 44),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),(R (R Z7473 u64 64) u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4334,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z5815 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2145 42),(R (R Z6687 u44 44) u64 64),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2945 121),(R Z7632 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4708,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1404,(R Z6110 u80 80),Z1404,Z1404⟩,⟨(R u48 Z2402 48),(R Z6991 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3353,Z7778,Z3353,Z3353⟩⟩,⟨⟨Z917,Z5281,Z917,Z917⟩,⟨Z1680,(R Z6326 u80 80),Z1680,Z1680⟩,⟨Z2675,Z7261,Z2675,Z2675⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3833,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1143,(R (R Z5579 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1961,(R Z6562 u94 94),Z1961,Z1961⟩,⟨(R Z2883 u64 64),(R Z7507 u44 44),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4492,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1299,(R (R Z5864 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2216,(R (R Z6783 u80 80) u94 94),Z2216,Z2216⟩,⟨(R u57 Z3011 57),(R Z7678 u44 44),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5059,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1469,(R Z6166 u64 64),Z1469,Z1469⟩,⟨(R u48 Z2458 48),(R Z7028 u44 44),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3415,(R Z7809 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z969,Z5339,Z969,Z969⟩,⟨(R Z1760 u106 106),(R Z6362 u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2715,(R (R Z7306 u64 64) u80 80),Z2715,Z2715⟩,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z5414,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1816 u103 103),(R Z6430 u44 44),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2741 117),(R Z7431 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,Z3886,Z251,Z251⟩,⟨Z1178,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1178,Z1178⟩,⟨Z2031,(R Z6626 u64 64),Z2031,Z2031⟩,⟨Z2909,(R Z7557 u44 44),Z2909,Z2909⟩⟩,⟨⟨(R u79 Z531 79),(R Z4552 u103 103),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1347,(R Z5990 u94 94),Z1347,Z1347⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6869 u44 44),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7724 u44 44),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5170 u62 62) u126 126),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1583 96),(R Z6236 u80 80),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2582,(R Z7123 u44 44),Z2582,Z2582⟩,⟨Z3493,(R (R Z7847 u44 44) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,(R (R Z5479 u62 62) u126 126),Z1070,Z1070⟩,⟨(R u68 Z1862 68),Z6484,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),(R Z7458 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4256,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u96 Z1216 96),(R (R (R Z5748 u62 62) u103 103) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2083,(R Z6669 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z7601,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4680,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1386,Z6046,Z1386,Z1386⟩,⟨Z2344,(R (R Z6941 u44 44) u80 80),Z2344,Z2344⟩,⟨(R u96 Z3299 96),(R Z7756 u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z895,(R Z5219 u124 124),Z895,Z895⟩,⟨(R u79 Z1599 79),(R Z6302 u80 80),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2649,(R Z7187 u64 64),Z2649,Z2649⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3799,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,(R (R Z5530 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1931,(R Z6529 u64 64),Z1931,Z1931⟩,⟨(R u53 Z2821 53),(R (R Z7479 u44 44) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4362 u62 62) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R (R Z5830 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u42 Z2159 42) u44 44),Z6694,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u57 Z2950 57),(R Z7646 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4716 u62 62) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1418,Z6122,Z1418,Z1418⟩,⟨(R u48 Z2407 48),(R (R Z7000 u64 64) u94 94),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3372,Z7784,Z3372,Z3372⟩⟩,⟨⟨Z938,Z5302,Z938,Z938⟩,⟨(R u65 Z1698 65),(R (R Z6332 u44 44) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R Z7277 u64 64),Z2680,Z2680⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3854,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1153,(R (R Z5586 u62 62) u126 126),Z1153,Z1153⟩,⟨Z1968,Z6574,Z1968,Z1968⟩,⟨Z2892,Z7516,Z2892,Z2892⟩⟩,⟨⟨Z436,(R (R Z4506 u62 62) u126 126),Z436,Z436⟩,⟨Z1310,(R (R Z5868 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2222,(R Z6790 u80 80),Z2222,Z2222⟩,⟨(R u57 Z3015 57),(R Z7686 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5086 u62 62) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1496 u94 94),Z6178,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),(R Z7035 u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,⟨Z3424,(R (R Z7826 u44 44) u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z978 4),(R Z5372 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1764 u106 106),Z6377,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2721 53),(R Z7352 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31407 ok31407)
