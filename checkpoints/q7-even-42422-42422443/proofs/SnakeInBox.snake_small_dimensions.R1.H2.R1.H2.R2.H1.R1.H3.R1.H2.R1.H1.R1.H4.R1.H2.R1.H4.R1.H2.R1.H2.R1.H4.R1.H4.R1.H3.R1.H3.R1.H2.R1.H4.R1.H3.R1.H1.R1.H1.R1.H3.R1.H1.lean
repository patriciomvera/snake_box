import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s26990 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1015813) (lf 90117) (lf 90117)) (node (lf 12550758539) (lf 98967723884590) (lf 12550758539) (lf 12550758539)) (node (lf 52232641470535) (lf 1130522264463933472) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 855775192826560532) (lf 7986798679) (lf 7986798679))) (node (node (lf 1384601) (lf 102263507484730) (lf 1384601) (lf 1384601)) (node (lf 16174686383) (lf 1035953270701211748) (lf 16174686383) (lf 16174686383)) (node (lf 811043) (lf 124808529051708) (lf 811043) (lf 811043)) (node (lf 141304291852528) (lf 7674638250666331865110) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 5570256915) (lf 126452763689062) (lf 5570256915) (lf 5570256915)) (node (lf 12819325103) (lf 1117010363654537302) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579048063176) (lf 140746883760140) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424567) (lf 140748226232352) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 15234170900) (lf 6107537483) (lf 6107537483)) (node (lf 62129722499121) (lf 7674539167076483022862) (lf 62129722499121) (lf 62129722499121)) (node (lf 3178857) (lf 7674701315354766327856) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1204359) (lf 94566926254124) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 963865986091106350) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191327264458147414166) (lf 1022439172210409508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956299993) (lf 17180327956) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11476787339) (lf 9060433996) (lf 11476787339) (lf 11476787339)) (node (lf 837768498751226002) (lf 136347495530550) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 130307497435301) (lf 1044959920871243838) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195149) (lf 8191237156723686408214) (lf 3195149) (lf 3195149))) (node (node (lf 963853893275631750) (lf 125355869110316) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5033746499) (lf 9150621013826612281444) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133264657432618) (lf 7231844329804901122060) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3547567) (lf 8191291205416773091360) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 131955757547606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040730767) (lf 1022405086409916438) (lf 16040730767) (lf 16040730767)) (node (lf 141303419117745) (lf 8560081961807954444302) (lf 141303419117745) (lf 141303419117745)) (node (lf 3424627) (lf 936853181466918968) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1613957) (lf 95666572050478) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169894) (lf 963872586918969402) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564384921) (lf 124806381371440) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 140751447654420) (lf 1007675) (lf 1007675))) (node (node (lf 1215997189164187654) (lf 117656804655190) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93696104730988573316399126) (lf 1144040757645852726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8781695141208057757862) (lf 140754334302278) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162391) (lf 7674638252865355120666) (lf 3162391) (lf 3162391))) (node (node (lf 14563942553) (lf 11677958190) (lf 14563942553) (lf 14563942553)) (node (lf 1630279) (lf 124803965452300) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 936825693676175372) (lf 7584194661) (lf 7584194661)) (node (lf 3162451) (lf 936838887815741476) (lf 3162451) (lf 3162451))) (node (node (lf 1035923583082487942) (lf 17046683744) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62127843418185) (lf 140754333909014) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056437) (lf 747680004065902612) (lf 2056437) (lf 2056437)) (node (lf 3506557) (lf 140750776483900) (lf 3506557) (lf 3506557)))) (node (node (node (lf 335889) (lf 126455917895782) (lf 335889) (lf 335889)) (node (lf 8781505959783715651726) (lf 1026938374865059926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 69825498701911) (lf 124807320944696) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358953183) (lf 7674566193072293806102) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10805715087) (lf 8926494810) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124557991190806554) (lf 125351037190220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108807456308923179341512744) (lf 140754334498910) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 747685502832132128) (lf 3227941) (lf 3227941))) (node (node (lf 10738679948) (lf 14362001462) (lf 10738679948) (lf 10738679948)) (node (lf 7047028805) (lf 1022407284896333838) (lf 7047028805) (lf 7047028805)) (node (lf 8523751535) (lf 792711602964168718) (lf 8523751535) (lf 8523751535)) (node (lf 3473755) (lf 140748628918310) (lf 3473755) (lf 3473755))) (node (node (lf 11879653541) (lf 810743601981407276) (lf 11879653541) (lf 11879653541)) (node (lf 12470404365078690807826) (lf 140754333941786) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121131109) (lf 792721498568917012) (lf 8121131109) (lf 8121131109)) (node (lf 1105974) (lf 1153035867104346182) (lf 1105974) (lf 1105974))))) (node (node (node (node (lf 155655) (lf 17046741118) (lf 155655) (lf 155655)) (node (lf 33538393350181) (lf 1026919682764734510) (lf 33538393350181) (lf 33538393350181)) (node (lf 103367511405016791359471638) (lf 1130531060557086752) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130791) (lf 96760781733908) (lf 16712130791) (lf 16712130791))) (node (node (lf 1138699) (lf 102263641866298) (lf 1138699) (lf 1138699)) (node (lf 16174686381) (lf 1144039661758300260) (lf 16174686381) (lf 16174686381)) (node (lf 1859747) (lf 122052435230780) (lf 1859747) (lf 1859747)) (node (lf 3260675) (lf 1153018271696814102) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 1144050653250650119) (lf 12013756563) (lf 12013756563)) (node (lf 139650796044462) (lf 8322285658) (lf 139650796044462) (lf 139650796044462)) (node (lf 9150666052579047833768) (lf 675616913677795340) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277113) (lf 999887084515196960) (lf 3277113) (lf 3277113))) (node (node (lf 10773096719422698307588) (lf 737356) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388921869) (lf 138001460477972) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510795824) (lf 7010483402019495477262) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3342697) (lf 1153029268558086192) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335435) (lf 1035922479140667399) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907596) (lf 1144009971320225838) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798001593970114710) (lf 1022413883576811558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238745) (lf 127550328635412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7453250302387237781643) (lf 125353386082380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152566751396) (lf 117656066375734) (lf 134152566751396) (lf 134152566751396)) (node (lf 9003074083391570215076) (lf 1022425980218163268) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 1153035863883120662) (lf 3326221) (lf 3326221))) (node (node (lf 1677910037) (lf 11543740460) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 1117019159747559526) (lf 13624729795) (lf 13624729795)) (node (lf 1941707) (lf 7674584201973245181964) (lf 1941707) (lf 1941707)) (node (lf 3260741) (lf 1153040262600785952) (lf 3260741) (lf 3260741))) (node (node (lf 30239724216359) (lf 786522) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040845511) (lf 124804636540950) (lf 16040845511) (lf 16040845511)) (node (lf 9445818464107209818288) (lf 855761998687207438) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3375481) (lf 936856480001851448) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 1144009971924451374) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 1080966177230815290) (lf 105015240155303) (lf 105015240155303)) (node (lf 16711884953) (lf 1022424879364341808) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347516) (lf 1044957166320730132) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1187857) (lf 1117010364392734806) (lf 1187857) (lf 1187857)) (node (lf 11511308765289750265880) (lf 963872583160873018) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 62129454243941) (lf 1130525566220091472) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293463) (lf 140747823579162) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707979) (lf 1474636) (lf 50031738707979) (lf 50031738707979)) (node (lf 14430052551) (lf 1022424876948422668) (lf 14430052551) (lf 14430052551)) (node (lf 8389501029) (lf 7674701295563557027852) (lf 8389501029) (lf 8389501029)) (node (lf 3408215) (lf 1153040262869221412) (lf 3408215) (lf 3408215))) (node (node (lf 3288670247) (lf 15301836900) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192777) (lf 124804904976410) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056439) (lf 855766396733407252) (lf 2056439) (lf 2056439)) (node (lf 3408255) (lf 999917870841004092) (lf 3408255) (lf 3408255)))) (node (node (node (lf 598057) (lf 12080611335) (lf 598057) (lf 598057)) (node (lf 62125695688749) (lf 1144031965176905814) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332690018385) (lf 138002668585016) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304358756543) (lf 8191093041535610290198) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11879456909) (lf 125353386082400) (lf 11879456909) (lf 11879456909)) (node (lf 1126004372998078618) (lf 125351037239372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108608659657) (lf 6493893502061884063756) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227943) (lf 8560036935707285307424) (lf 3227943) (lf 3227943))) (node (node (lf 158336117121048) (lf 15435874358) (lf 158336117121048) (lf 158336117121048)) (node (lf 13490512069) (lf 78071969841166) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 882783596853755918) (lf 8523735087) (lf 8523735087)) (node (lf 3375457) (lf 1153029267886997542) (lf 3375457) (lf 3375457))) (node (node (lf 3154485291) (lf 98967590010924) (lf 3154485291) (lf 3154485291)) (node (lf 1777875) (lf 1130500274231050272) (lf 1777875) (lf 1777875)) (node (lf 16712114357) (lf 882793492458504212) (lf 16712114357) (lf 16712114357)) (node (lf 12483354682) (lf 1153040265822011472) (lf 12483354682) (lf 12483354682))))) (node (node (node (node (lf 286731) (lf 98967590330412) (lf 286731) (lf 286731)) (node (lf 90673421238059478307651620) (lf 98967724458030) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311441649815) (lf 1022413883442593828) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 999895880608120852) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033287691) (lf 1116994970222804999) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 1117024661063794800) (lf 1466419) (lf 1466419)) (node (lf 107598678076773038304280644) (lf 127558583386172) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3383707) (lf 1044917583901818902) (lf 3383707) (lf 3383707))) (node (node (lf 1243006692703223812) (lf 95669054717996) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 17248428193) (lf 136347764326490) (lf 17248428193) (lf 17248428193)) (node (lf 893003) (lf 1153003977374351372) (lf 893003) (lf 893003)) (node (lf 3440955) (lf 7305793446681575456800) (lf 3440955) (lf 3440955))) (node (node (lf 125905692565667) (lf 16107044940) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124496039062568972) (lf 124808529051668) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507191877809) (lf 8560009904213916385294) (lf 132507191877809) (lf 132507191877809)) (node (lf 3506539) (lf 8560262124484747264048) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597603) (lf 94566926483500) (lf 1597603) (lf 1597603)) (node (lf 26941189349415) (lf 12080218166) (lf 26941189349415) (lf 26941189349415)) (node (lf 53332287348761) (lf 1022425978204897318) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410315284696) (lf 140750239547412) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9887797121270329483268) (lf 131950455947340) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339772796951) (lf 8322236470) (lf 31339772796951) (lf 31339772796951)) (node (lf 108203214782563847118798886) (lf 1044959921273897028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260687) (lf 1153049058022850582) (lf 3260687) (lf 3260687))) (node (node (lf 2214797333) (lf 102266258800686) (lf 2214797333) (lf 2214797333)) (node (lf 55530505183301) (lf 1022395190134030348) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958091) (lf 8560036924712169029644) (lf 1958091) (lf 1958091)) (node (lf 3260743) (lf 1153012775078117412) (lf 3260743) (lf 3260743))) (node (node (lf 88858040197222780681601030) (lf 16643981402) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1071978771065159878) (lf 1022425977131155478) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 958547) (lf 1153029266276384782) (lf 958547) (lf 958547)) (node (lf 3473785) (lf 140751447654456) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 12080701516) (lf 1368199) (lf 1368199)) (node (lf 131404458762415) (lf 12080382028) (lf 131404458762415) (lf 131404458762415)) (node (lf 12765696389844703002698) (lf 1022435874480783408) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089087) (lf 7674539171474529533974) (lf 2089087) (lf 2089087))) (node (node (lf 5435957263) (lf 1144031962157006934) (lf 5435957263) (lf 5435957263)) (node (lf 34638710399003) (lf 1144016568389992506) (lf 34638710399003) (lf 34638710399003)) (node (lf 62129454243881) (lf 1022439175700070488) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178785) (lf 1153035864151556122) (lf 3178785) (lf 3178785))) (node (node (lf 1270064576834265098) (lf 15302295652) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8486466154191170060422) (lf 1022435872064864268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 8560226075896518934540) (lf 8389500973) (lf 8389500973)) (node (lf 3211609) (lf 8191147093527231856678) (lf 3211609) (lf 3211609))) (node (node (lf 3825541157) (lf 15436054630) (lf 3825541157) (lf 3825541157)) (node (lf 12396716473473078722576) (lf 1022424877887946778) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056419) (lf 1044917583901540372) (lf 2056419) (lf 2056419)) (node (lf 9060139013) (lf 1153029269497610302) (lf 9060139013) (lf 9060139013)))) (node (node (node (lf 1253511) (lf 9060319286) (lf 1253511) (lf 1253511)) (node (lf 91882494582086001678942224) (lf 131953475846234) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1585320401457315920) (lf 17181728824) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099734106302) (lf 7231871356900223533078) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14027202705) (lf 1035953267547095140) (lf 14027202705) (lf 14027202705)) (node (lf 68723570860077) (lf 136347764326476) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904835915945) (lf 675616911396077580) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522861) (lf 7674638256163890004000) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 17046683702) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 1022431474152505358) (lf 14027399365) (lf 14027399365)) (node (lf 16175194287) (lf 5903633721598635327502) (lf 16175194287) (lf 16175194287)) (node (lf 3514795) (lf 1153043561538371622) (lf 3514795) (lf 3514795))) (node (node (lf 11745468587) (lf 1116991675178090540) (lf 11745468587) (lf 11745468587)) (node (lf 2007257) (lf 124805307662368) (lf 2007257) (lf 2007257)) (node (lf 2023543) (lf 1044923081459761172) (lf 2023543) (lf 2023543)) (node (lf 14362402902) (lf 1153049062452035672) (lf 14362402902) (lf 14362402902))))) (node (node (node (node (lf 1138821) (lf 963864887183458348) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 1116988373153005614) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976533143) (lf 1022421580024102948) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 107756703383572) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403029131) (lf 1144016568389681157) (lf 10403029131) (lf 10403029131)) (node (lf 12148170915) (lf 139650057355388) (lf 12148170915) (lf 12148170915)) (node (lf 130307766132933) (lf 1022424880303865918) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260681) (lf 140747555176470) (lf 3260681) (lf 3260681))) (node (node (lf 10256632912558071889926) (lf 11543347244) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140750240481440) (lf 1080989262411497568) (lf 140750240481440) (lf 140750240481440)) (node (lf 909355) (lf 1153006176397639692) (lf 909355) (lf 909355)) (node (lf 3195197) (lf 7674737335355692335136) (lf 3195197) (lf 3195197))) (node (node (lf 125906229469349) (lf 14362034262) (lf 125906229469349) (lf 125906229469349)) (node (lf 14966988999) (lf 138003608223764) (lf 14966988999) (lf 14966988999)) (node (lf 132507057660081) (lf 1153012773601722382) (lf 132507057660081) (lf 132507057660081)) (node (lf 3457393) (lf 1153049059767681072) (lf 3457393) (lf 3457393)))) (node (node (node (lf 303109) (lf 98967723819015) (lf 303109) (lf 303109)) (node (lf 34637904994319) (lf 131953475846198) (lf 34637904994319) (lf 34637904994319)) (node (lf 12691900403601495359512) (lf 1044959919260631078) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056315) (lf 1044942872669356052) (lf 2056315) (lf 2056315))) (node (node (lf 1171471) (lf 9060712524) (lf 1171471) (lf 1171471)) (node (lf 34638307680279) (lf 1117018059967332406) (lf 34638307680279) (lf 34638307680279)) (node (lf 131407143297191) (lf 1022435875957178438) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227925) (lf 1153011674895384602) (lf 3227925) (lf 3227925))) (node (node (lf 5972959257) (lf 11677728814) (lf 5972959257) (lf 5972959257)) (node (lf 13490495683) (lf 1130491476795719692) (lf 13490495683) (lf 13490495683)) (node (lf 2056395) (lf 7674638245168773726220) (lf 2056395) (lf 2056395)) (node (lf 3457357) (lf 1153018272636338212) (lf 3457357) (lf 3457357))) (node (node (lf 127005338443943) (lf 15435874400) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978771065127054) (lf 1022439171270885398) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 811091) (lf 1153040261392826382) (lf 811091) (lf 811091)) (node (lf 3391869) (lf 140753058463800) (lf 3391869) (lf 3391869)))) (node (node (node (lf 204807) (lf 125356405981191) (lf 204807) (lf 204807)) (node (lf 131403384938639) (lf 12080611404) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825607806998102042) (lf 140752723509296) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529086) (lf 6493974572352735019030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288604689) (lf 126452897726554) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665770) (lf 1117010363385823308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62129454227529) (lf 140754334449752) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391779) (lf 7231862355198526914592) (lf 3391779) (lf 3391779))) (node (node (lf 10805797005) (lf 1474684) (lf 10805797005) (lf 10805797005)) (node (lf 5973286983) (lf 140752723214348) (lf 5973286983) (lf 5973286983)) (node (lf 15906676909) (lf 1153049057351761932) (lf 15906676909) (lf 15906676909)) (node (lf 3342681) (lf 936839987327336486) (lf 3342681) (lf 3342681))) (node (node (lf 7046897705) (lf 139654083887216) (lf 7046897705) (lf 7046897705)) (node (lf 1728595) (lf 1130522264061280282) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 936833390257324052) (lf 1859763) (lf 1859763)) (node (lf 1474693) (lf 1153043563148984382) (lf 1474693) (lf 1474693)))) (node (node (node (lf 1384581) (lf 126452763508790) (lf 1384581) (lf 1384581)) (node (lf 132503030849709) (lf 125356405981280) (lf 132503030849709) (lf 132503030849709)) (node (lf 1859683) (lf 107758783856700) (lf 1859683) (lf 1859683)) (node (lf 141304358969585) (lf 8191102048734865047574) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1812111379) (lf 125353386279012) (lf 1812111379) (lf 1812111379)) (node (lf 34638576148527) (lf 117656066457686) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904835899593) (lf 76969572204556) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211569) (lf 882793492458700832) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 12483035194) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 124805307432980) (lf 15638077641) (lf 15638077641)) (node (lf 2089199) (lf 7674521152677973508110) (lf 2089199) (lf 2089199)) (node (lf 3359079) (lf 999895880608186416) (lf 3359079) (lf 3359079))) (node (node (lf 11745452195) (lf 1144008871808434220) (lf 11745452195) (lf 11745452195)) (node (lf 48934106587207) (lf 1022425977802244128) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 1044925280483049492) (lf 8121147447) (lf 8121147447)) (lf 15436144742))))) (node (node (node (node (node (lf 155653) (lf 1089660) (lf 155653) (lf 155653)) (node (lf 6862972516324592599178) (lf 837768498414829614) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232641372183) (lf 1022439171941974048) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 936839987327189012) (lf 7986798647) (lf 7986798647))) (node (node (lf 1646745) (lf 102263641702458) (lf 1646745) (lf 1646745)) (node (lf 132503030849681) (lf 1080989266974998628) (lf 132503030849681) (lf 132503030849681)) (node (lf 1876195) (lf 138002668585020) (lf 1876195) (lf 1876195)) (node (lf 3162371) (lf 7969786155846221561878) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 126452897906790) (lf 10403111059) (lf 10403111059)) (node (lf 17114325179) (lf 9372062999808240975958) (lf 17114325179) (lf 17114325179)) (node (lf 9150666052579048063144) (lf 5682272791614206427148) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178809) (lf 855771894291857440) (lf 3178809) (lf 3178809))) (node (node (lf 8338730055520019054755) (lf 12483264570) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107521091) (lf 6644269076) (lf 6107521091) (lf 6107521091)) (node (lf 62129454063665) (lf 6125039686479826386958) (lf 62129454063665) (lf 62129454063665)) (node (lf 3211625) (lf 8191210149419573297200) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1335431) (lf 94567060471852) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 1035923578652672046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571222) (lf 1044959919126413348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456473) (lf 104457765879828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13624270987) (lf 8926265420) (lf 13624270987) (lf 13624270987)) (node (lf 12148162724) (lf 8322121782) (lf 12148162724) (lf 12148162724)) (node (lf 9003074085041039229124) (lf 140750239850558) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 8191246163922941165590) (lf 3244301) (lf 3244301))) (node (node (lf 117657945956486) (lf 126455380754476) (lf 117657945956486) (lf 117657945956486)) (node (lf 5570650179) (lf 1035953266943115364) (lf 5570650179) (lf 5570650179)) (node (lf 1958125) (lf 7674566187574735667212) (lf 1958125) (lf 1958125)) (node (lf 3178821) (lf 8560226086891635212320) (lf 3178821) (lf 3178821))) (node (node (lf 8412526040113556504708) (lf 136353804124246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966939847) (lf 1130491477466808342) (lf 14966939847) (lf 14966939847)) (node (lf 9445818464107210014928) (lf 1153018271159943182) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3473779) (lf 999903577189630008) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1105927) (lf 1116988374160179246) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 102266661716026) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136903762043081) (lf 96763667513392) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089211) (lf 999917870841004052) (lf 2089211) (lf 2089211))) (node (node (lf 11745239183) (lf 1026938371845161046) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136297) (lf 131949717749814) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076843046387410583718) (lf 1022435876628267088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211543) (lf 7969786158045244817434) (lf 3211543) (lf 3211543))) (node (node (lf 118757994471574) (lf 139649654702126) (lf 118757994471574) (lf 118757994471574)) (node (lf 12027664485213765386246) (lf 76972458213388) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8389533805) (lf 140746884055052) (lf 8389533805) (lf 8389533805)) (node (lf 3277139) (lf 140748494700580) (lf 3277139) (lf 3277139))) (node (node (lf 1035923583015338118) (lf 126459138850916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192781) (lf 1022405086678351898) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 792716001010696212) (lf 2007267) (lf 2007267)) (node (lf 3539325) (lf 972891874627551292) (lf 3539325) (lf 3539325)))) (node (node (node (lf 598033) (lf 136351522422791) (lf 598033) (lf 598033)) (node (lf 8781505959783715618958) (lf 1080981570393604182) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 69825364451415) (lf 124807723647032) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358953151) (lf 7969714098252183502870) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11879456911) (lf 8322236423) (lf 11879456911) (lf 11879456911)) (node (lf 105015911276699) (lf 131948912263244) (lf 105015911276699) (lf 105015911276699)) (node (lf 108807751456828358694338600) (lf 140753059471464) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 7010510433512864399392) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 737334) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 1022408384407977998) (lf 5973352521) (lf 5973352521)) (node (lf 7584210991) (lf 78069083832334) (lf 7584210991) (lf 7584210991)) (node (lf 3490139) (lf 7674701309857208188966) (lf 3490139) (lf 3490139))) (node (node (lf 15637749925) (lf 98967589666860) (lf 15637749925) (lf 15637749925)) (node (lf 1761491) (lf 1022407286104293408) (lf 1761491) (lf 1761491)) (node (lf 8389566565) (lf 87964688580628) (lf 8389566565) (lf 8389566565)) (node (lf 12482723845) (lf 1153040265150922822) (lf 12482723845) (lf 12482723845))))) (node (node (node (node (lf 286727) (lf 17046757502) (lf 286727) (lf 286727)) (node (lf 26941055082509) (lf 1035926882019491886) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881991) (lf 140752723378208) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 882802288551657492) (lf 16712130775) (lf 16712130775))) (node (node (lf 1006739467) (lf 1026922978548154426) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 1080990366486626406) (lf 16174686377) (lf 16174686377)) (node (lf 1876069) (lf 124809468690492) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 82467399073814) (lf 3326211) (lf 3326211))) (node (node (lf 14161240211) (lf 1144050653854679160) (lf 14161240211) (lf 14161240211)) (node (lf 12819243169) (lf 125352647884890) (lf 12819243169) (lf 12819243169)) (node (lf 9150666052578913616040) (lf 7674521151578461880332) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309881) (lf 140748226265120) (lf 3309881) (lf 3309881))) (node (node (lf 10773348921001831055364) (lf 786508) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 107758783856660) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074449) (lf 7231844330904412749838) (lf 132507192074449) (lf 132507192074449)) (node (lf 3391851) (lf 1153030368069730352) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597579) (lf 1080958476085460999) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 1035923580129165358) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 124805710282790) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 17180360724) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1155085) (lf 126452763508812) (lf 1155085) (lf 1155085)) (node (lf 134152566751396) (lf 1144031961552699446) (lf 134152566751396) (lf 134152566751396)) (node (lf 1892455) (lf 1022431477776384068) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 1153040261929697302) (lf 3162383) (lf 3162383))) (node (node (lf 2214797335) (lf 139649520484396) (lf 2214797335) (lf 2214797335)) (node (lf 14161600707) (lf 1144050653250683000) (lf 14161600707) (lf 14161600707)) (node (lf 1941675) (lf 8191093036038052151308) (lf 1941675) (lf 1941675)) (node (lf 3342661) (lf 8560289137286418513952) (lf 3342661) (lf 3342661))) (node (node (lf 30239724199971) (lf 15301640282) (lf 30239724199971) (lf 30239724199971)) (node (lf 14966907023) (lf 82470016352278) (lf 14966907023) (lf 14966907023)) (node (lf 9445818464106941382832) (lf 140747018305550) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3408249) (lf 140750776483896) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 12080685110) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 1144016572014116922) (lf 97318524477583) (lf 97318524477583)) (node (lf 1117012018962432152) (lf 1022425978875985968) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1711436586065756220) (lf 140752387293204) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1140973581) (lf 117656804884566) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289750265880) (lf 9371909862027747311674) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66527500755045) (lf 1044959922079203408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326231) (lf 140747823611930) (lf 3326231) (lf 3326231))) (node (node (lf 1270046982567772170) (lf 14362771542) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 15503777987) (lf 1022425976460066828) (lf 15503777987) (lf 15503777987)) (node (lf 7315693645) (lf 8191210129628363997196) (lf 7315693645) (lf 7315693645)) (node (lf 3424599) (lf 1153049058962374692) (lf 3424599) (lf 3424599))) (node (node (lf 3825541159) (lf 139653278580836) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192721) (lf 84669039607834) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 891795194289242132) (lf 2023651) (lf 2023651)) (node (lf 3441023) (lf 140751984590908) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79791760605869320014184452) (lf 12080701564) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695688745) (lf 12080382042) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332690018337) (lf 124809065988152) (lf 53332690018337) (lf 53332690018337)) (node (lf 140204310257855) (lf 1153011674626949142) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14026940557) (lf 126452897726560) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998013082) (lf 8322285644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136905372803303) (lf 639588116658765836) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260711) (lf 1153012774809681952) (lf 3260711) (lf 3260711))) (node (node (lf 1297089471455625232) (lf 16107044918) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399367) (lf 124804099702798) (lf 14027399367) (lf 14027399367)) (node (lf 16175194343) (lf 936826793187508238) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 1153030367398641702) (lf 3408225) (lf 3408225))) (node (node (lf 3959791659) (lf 1026919682630516780) (lf 3959791659) (lf 3959791659)) (node (lf 14564352197) (lf 124805307629600) (lf 14564352197) (lf 14564352197)) (node (lf 2007269) (lf 936836688792256532) (lf 2007269) (lf 2007269)) (node (lf 1105996) (lf 1153043564356943952) (lf 1105996) (lf 1105996))))) (node (node (node (node (lf 548875) (lf 94566926090284) (lf 548875) (lf 548875)) (node (lf 90673421238059478307651596) (lf 1144013273076580398) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135804250415255) (lf 124805576065060) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 1044931877552914452) (lf 2039929) (lf 2039929))) (node (node (lf 2885902347) (lf 1116994971229945914) (lf 2885902347) (lf 2885902347)) (node (lf 3959873587) (lf 1144046258828066928) (lf 3959873587) (lf 3959873587)) (node (lf 107598678076773038304280612) (lf 17180680252) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 140747555143702) (lf 3178761) (lf 3178761))) (node (node (lf 151734014066692) (lf 12081004588) (lf 151734014066692) (lf 151734014066692)) (node (lf 12752126112) (lf 1144050653250650202) (lf 12752126112) (lf 12752126112)) (node (lf 892971) (lf 6125012663782550487052) (lf 892971) (lf 892971)) (node (lf 3473723) (lf 7674728328156437577760) (lf 3473723) (lf 3473723))) (node (node (lf 125906229436579) (lf 16643981388) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027415751) (lf 138002668584980) (lf 14027415751) (lf 14027415751)) (node (lf 132507057856721) (lf 1153009475066789902) (lf 132507057856721) (lf 132507057856721)) (node (lf 3285391) (lf 1153040263674527792) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 1144008872278605868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 117659824472118) (lf 26941189349391) (lf 26941189349391)) (node (lf 66526963769417) (lf 1022431475763118118) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521933528) (lf 936856480001851412) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11610988683) (lf 136348502523980) (lf 11610988683) (lf 11610988683)) (node (lf 34638441930791) (lf 8322285622) (lf 34638441930791) (lf 34638441930791)) (node (lf 108203214782563297027211302) (lf 140752723673156) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326223) (lf 6493974574551758274586) (lf 3326223) (lf 3326223))) (node (node (lf 3825410069) (lf 11677564974) (lf 3825410069) (lf 3825410069)) (node (lf 11953832472922519257092) (lf 124803965157388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958059) (lf 1153012773467504652) (lf 1958059) (lf 1958059)) (node (lf 3293511) (lf 792723698129174564) (lf 3293511) (lf 3293511))) (node (node (lf 88859811084653856798556166) (lf 1015898) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 999913480043151502) (lf 1022431474689376278) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 958515) (lf 1153030365788028942) (lf 958515) (lf 958515)) (node (lf 3187075) (lf 140751984590904) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 12080701530) (lf 1630343) (lf 1630343)) (node (lf 131403519221903) (lf 125356405981260) (lf 131403519221903) (lf 131403519221903)) (node (lf 12765696389844703002650) (lf 1022439173015715888) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 69826975096895) (lf 8559982887014198624278) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214731789) (lf 9060483162) (lf 2214731789) (lf 2214731789)) (node (lf 33539064487979) (lf 9372026955618059157562) (lf 33539064487979) (lf 33539064487979)) (node (lf 66527500755017) (lf 1130525566756962392) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211553) (lf 1153043560733065242) (lf 3211553) (lf 3211553))) (node (node (lf 12550627475) (lf 15436513382) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 1022439170599796748) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 1153035863212032012) (lf 7315497005) (lf 7315497005)) (node (lf 3227993) (lf 8560081975002093977638) (lf 3227993) (lf 3227993))) (node (node (lf 7046766629) (lf 139653412798566) (lf 7046766629) (lf 7046766629)) (node (lf 16174948553) (lf 1022431474957811738) (lf 16174948553) (lf 16174948553)) (node (lf 2056403) (lf 140747554865172) (lf 2056403) (lf 2056403)) (node (lf 139647037456389) (lf 1153030369009254462) (lf 139647037456389) (lf 139647037456389)))) (node (node (node (lf 1384583) (lf 117656804573238) (lf 1384583) (lf 1384583)) (node (lf 11216124826914795094032) (lf 136351522422874) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1585320401457315872) (lf 17181925432) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 9445881521099733975230) (lf 7305658333195195957270) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7674638256168252850316) (lf 1035953267681312868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 173726931304492) (lf 1144050653250650188) (lf 173726931304492) (lf 173726931304492)) (node (lf 136905372803301) (lf 720652908340871180) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408175) (lf 8560081971703559094304) (lf 3408175) (lf 3408175))) (node (node (lf 2617548835) (lf 12482871354) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 1044959917650018318) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 6124994650483552600078) (lf 17114718439) (lf 17114718439)) (node (lf 3391845) (lf 1153049059096592422) (lf 3391845) (lf 3391845))) (node (node (lf 11611234467) (lf 98967590240300) (lf 11611234467) (lf 11611234467)) (node (lf 16443449541) (lf 1022421579755667488) (lf 16443449541) (lf 16443449541)) (node (lf 8523817079) (lf 140748226035732) (lf 8523817079) (lf 8523817079)) (node (lf 1106010) (lf 1153049062854688862) (lf 1106010) (lf 1106010))))) (node (node (node (node (lf 1204357) (lf 963864887317676076) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1144009971319881774) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068439) (lf 1022424878559035428) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466033208) (lf 114354578456596) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476770955) (lf 1144016568389681159) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 102261024309302) (lf 12148170899) (lf 12148170899)) (node (lf 130307766132901) (lf 1130517868430622782) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293449) (lf 7674701301061115166742) (lf 3293449) (lf 3293449))) (node (node (lf 10256777027746147745798) (lf 117659287601196) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17181311136) (lf 1080990361923141728) (lf 17181311136) (lf 17181311136)) (node (lf 811083) (lf 6051252709085342334988) (lf 811083) (lf 811083)) (node (lf 3244349) (lf 8560181050895361425440) (lf 3244349) (lf 3244349))) (node (node (lf 125906229502117) (lf 14362083414) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040730823) (lf 127558583386132) (lf 16040730823) (lf 16040730823)) (node (lf 141303419314385) (lf 792711603501269006) (lf 141303419314385) (lf 141303419314385)) (node (lf 3482023) (lf 104457765879864) (lf 3482023) (lf 3482023)))) (node (node (node (lf 565253) (lf 98967724548142) (lf 565253) (lf 565253)) (node (lf 25841409253391) (lf 136351522422838) (lf 25841409253391) (lf 25841409253391)) (node (lf 12691900407449987383320) (lf 140748629237798) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1024123) (lf 140750642249748) (lf 1024123) (lf 1024123))) (node (node (lf 1215980696489771014) (lf 139646903238732) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 34638307581975) (lf 125352647884854) (lf 34638307581975) (lf 34638307581975)) (node (lf 135805189808295) (lf 1022439174492110918) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277077) (lf 6494001596149522546714) (lf 3277077) (lf 3277077))) (node (node (lf 5973155865) (lf 126455514972206) (lf 5973155865) (lf 5973155865)) (node (lf 15369543875) (lf 1022407284762116108) (lf 15369543875) (lf 15369543875)) (node (lf 2056363) (lf 8191147079233580695564) (lf 2056363) (lf 2056363)) (node (lf 3178833) (lf 936838887815708708) (lf 3178833) (lf 3178833))) (node (node (lf 783718705347707014) (lf 16107044960) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1071978770662473870) (lf 1130525562327777302) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 679987) (lf 1153043559927758862) (lf 679987) (lf 679987)) (node (lf 3416479) (lf 936853181466918972) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335879) (lf 125356406268004) (lf 335879) (lf 335879)) (node (lf 7010555477762724118670) (lf 139650057355340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1826911) (lf 140754334122032) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 720658407509721110) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5436088337) (lf 131950455947354) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665754) (lf 117656066375756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454227497) (lf 1044959923018727518) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424547) (lf 8560027928508030550048) (lf 3424547) (lf 3424547))) (node (node (lf 1319067) (lf 17047126142) (lf 1319067) (lf 1319067)) (node (lf 7047028807) (lf 140754333827084) (lf 7047028807) (lf 7047028807)) (node (lf 131957302001836) (lf 675618010907705358) (lf 131957302001836) (lf 131957302001836)) (node (lf 3359067) (lf 1044926379994841126) (lf 3359067) (lf 3359067))) (node (node (lf 11342766245) (lf 16644014200) (lf 11342766245) (lf 11342766245)) (node (lf 6107619411) (lf 1130525562596212762) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1044919782924828692) (lf 1728691) (lf 1728691)) (node (lf 1474695) (lf 1153049060707205182) (lf 1474695) (lf 1474695)))) (node (node (node (lf 1253521) (lf 126452897726518) (lf 1253521) (lf 1253521)) (node (lf 11879702697) (lf 131953475846240) (lf 11879702697) (lf 11879702697)) (node (lf 827491) (lf 124807723647036) (lf 827491) (lf 827491)) (node (lf 17249067257) (lf 8560036930209727168534) (lf 17249067257) (lf 17249067257))) (node (node (lf 1812127763) (lf 1144039658738401380) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705591) (lf 1144031961552781398) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904835899561) (lf 882782497342128140) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244337) (lf 936836688792453152) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 137999446966292) (lf 15638143177) (lf 15638143177)) (node (lf 17114718383) (lf 8191029986742780477454) (lf 17114718383) (lf 17114718383)) (node (lf 3408231) (lf 1044931877552980016) (lf 3408231) (lf 3408231))) (node (node (lf 12550791339) (lf 8855473077860397006892) (lf 12550791339) (lf 12550791339)) (node (lf 52232775721031) (lf 1022431475360464928) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 140748494503956) (lf 8523800679) (lf 8523800679)) (lf 16107044871))))) (node (node (node (node (node (lf 548869) (lf 1015815) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 98967724064814) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 1130525562998865952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1044926379994693652) (lf 7986667575) (lf 7986667575))) (node (node (lf 1646761) (lf 963872583899070522) (lf 1646761) (lf 1646761)) (node (lf 11879686313) (lf 1117018063994028132) (lf 11879686313) (lf 11879686313)) (node (lf 1892579) (lf 118753900298300) (lf 1892579) (lf 1892579)) (node (lf 3195139) (lf 8191147084731138834454) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 1144040758250029158) (lf 12013723795) (lf 12013723795)) (node (lf 17114325167) (lf 1144031961553010774) (lf 17114325167) (lf 17114325167)) (node (lf 8855486620552901755048) (lf 5903633720499123699724) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211577) (lf 936836688792485920) (lf 3211577) (lf 3211577))) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 15234203668) (lf 1663171) (lf 1663171)) (node (lf 13577312605488510992464) (lf 6493974567954688507918) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3260777) (lf 7674728336952530599984) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1597575) (lf 1026915279751708679) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 95665833852974) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076770979996205891734) (lf 140752723410980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956283625) (lf 114354578489364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11476885643) (lf 9060483148) (lf 11476885643) (lf 11476885643)) (node (lf 134152566751396) (lf 139646433067062) (lf 134152566751396) (lf 134152566751396)) (node (lf 9003074085041039229092) (lf 140752723623998) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 1153030366324899862) (lf 3260685) (lf 3260685))) (node (node (lf 117657878806662) (lf 131952938975276) (lf 117657878806662) (lf 117657878806662)) (node (lf 13356277955) (lf 1117018060235931748) (lf 13356277955) (lf 13356277955)) (node (lf 1941731) (lf 8560009903114404757516) (lf 1941731) (lf 1941731)) (node (lf 3195205) (lf 1153035864554209312) (lf 3195205) (lf 3195205))) (node (node (lf 8412526040113757855876) (lf 14362312790) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624729743) (lf 1022408384944848918) (lf 13624729743) (lf 13624729743)) (node (lf 9445818464107210014896) (lf 936826793187803150) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3506547) (lf 1044939574134423608) (lf 3506547) (lf 3506547)))) (node (node (node (lf 122887) (lf 95666438111278) (lf 122887) (lf 122887)) (node (lf 97318524510375) (lf 102266661765178) (lf 97318524510375) (lf 97318524510375)) (node (lf 136903762043033) (lf 124806381404208) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056379) (lf 1044953867785797652) (lf 2056379) (lf 2056379))) (node (node (lf 11745222795) (lf 1035945571099918422) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 136347764326454) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076870067985174806694) (lf 1130522267685158992) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227927) (lf 1153018271965249562) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 1474614) (lf 1269787) (lf 1269787)) (node (lf 12027736542807803314182) (lf 124803965485068) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584194637) (lf 936825693676208140) (lf 7584194637) (lf 7584194637)) (node (lf 3342675) (lf 1153025969217847332) (lf 3342675) (lf 3342675))) (node (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (node (lf 53331750395921) (lf 1130491477735243802) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007251) (lf 82467130359828) (lf 2007251) (lf 2007251)) (node (lf 3359103) (lf 999913472794427452) (lf 3359103) (lf 3359103)))) (node (node (node (lf 335897) (lf 12080611333) (lf 335897) (lf 335897)) (node (lf 8781505959233624260750) (lf 1117010367412633686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 17114587351) (lf 124807857881144) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887647) (lf 8560009908611962896406) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14026940559) (lf 9060712538) (lf 14026940559) (lf 14026940559)) (node (lf 105015911211163) (lf 8322236492) (lf 105015911211163) (lf 105015911211163)) (node (lf 132506789404901) (lf 639588114242846732) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309861) (lf 7674593220167616217120) (lf 3309861) (lf 3309861))) (node (node (lf 158331889188880) (lf 786486) (lf 158331889188880) (lf 158331889188880)) (node (lf 7047094345) (lf 1022413881966198798) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 78069352267790) (lf 8523735143) (lf 8523735143)) (node (lf 3539291) (lf 8560145025396877279270) (lf 3539291) (lf 3539291))) (node (node (lf 15637815465) (lf 98967589847084) (lf 15637815465) (lf 15637815465)) (node (lf 1728707) (lf 1022408385615937568) (lf 1728707) (lf 1728707)) (node (lf 16712114405) (lf 87964957016084) (lf 16712114405) (lf 16712114405)) (node (lf 12483338298) (lf 1153043563685855302) (lf 12483338298) (lf 12483338298))))) (node (node (node (node (lf 548871) (lf 98967590314028) (lf 548871) (lf 548871)) (node (lf 33538393350157) (lf 1080962878293278766) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804653084887) (lf 140754333990944) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 936845484885409812) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812045835) (lf 1026922978682372154) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 1117019163505655910) (lf 16174686353) (lf 16174686353)) (node (lf 57731139018789) (lf 138003608223804) (lf 57731139018789) (lf 57731139018789)) (node (lf 3416479) (lf 936831191234314262) (lf 3416479) (lf 3416479))) (node (node (lf 945853788618670227) (lf 139646903238780) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 17248542897) (lf 126452159529050) (lf 17248542897) (lf 17248542897)) (node (lf 909421) (lf 8191029985643268849676) (lf 909421) (lf 909421)) (node (lf 3359035) (lf 7674701306558673305632) (lf 3359035) (lf 3359035))) (node (node (lf 10773348923201055662084) (lf 15301640268) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12249124497688531386436) (lf 124807723646996) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192074417) (lf 7674566188674247294990) (lf 132507192074417) (lf 132507192074417)) (node (lf 3441003) (lf 8560226095687728234544) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335443) (lf 1116987273641295879) (lf 1335443) (lf 1335443)) (node (lf 1062946280693858444) (lf 1116988373421981742) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348809) (lf 91266109374502) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360920) (lf 936853181466918932) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9887652990688889487364) (lf 126452897726540) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16376045732) (lf 6443188278) (lf 16376045732) (lf 16376045732)) (node (lf 57731273252903) (lf 1022435875822960708) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211535) (lf 8560289131788860375062) (lf 3211535) (lf 3211535))) (node (node (lf 3825410071) (lf 12081020974) (lf 3825410071) (lf 3825410071)) (node (lf 8338874188302428700867) (lf 16845135932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958115) (lf 1153011673955860492) (lf 1958115) (lf 1958115)) (node (lf 3162439) (lf 1153043561135718432) (lf 3162439) (lf 3162439))) (node (node (lf 56628540137507) (lf 15435874394) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040648847) (lf 1130507970141470742) (lf 16040648847) (lf 16040648847)) (node (lf 9445818463007429755056) (lf 7674701296663068655630) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3424633) (lf 999913472794427448) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1171591) (lf 12080701494) (lf 1171591) (lf 1171591)) (node (lf 131403519221927) (lf 117659824472140) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232909905947) (lf 1022431476434206768) (lf 52232909905947) (lf 52232909905947)) (node (lf 1711436586065690684) (lf 140753058463764) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2214731791) (lf 1144031961552699397) (lf 2214731791) (lf 2214731791)) (node (lf 1405189058262794264) (lf 102262903619642) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66528037642343) (lf 140752723771472) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162395) (lf 8191210137324945391642) (lf 3162395) (lf 3162395))) (node (node (lf 1270064574753816586) (lf 1474650) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 127008023044291) (lf 1022431474018287628) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693613) (lf 1153025967607234572) (lf 7315693613) (lf 7315693613)) (node (lf 3490135) (lf 792724797640802342) (lf 3490135) (lf 3490135))) (node (node (lf 7046766631) (lf 131956831289446) (lf 7046766631) (lf 7046766631)) (node (lf 12396644407632368042000) (lf 124804905009178) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023635) (lf 936831191234035732) (lf 2023635) (lf 2023635)) (node (lf 3473791) (lf 140752387293244) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1106053) (lf 139650057412734) (lf 1106053) (lf 1106053)) (node (lf 62125695688721) (lf 125356405981274) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332689952801) (lf 138003608223800) (lf 53332689952801) (lf 53332689952801)) (node (lf 140203773386943) (lf 6494001593950499291158) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879587985) (lf 9060712544) (lf 11879587985) (lf 11879587985)) (node (lf 1126002723126591642) (lf 125352647884876) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 132506789404841) (lf 7674485122781442850828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 792721499105919008) (lf 3309863) (lf 3309863))) (node (node (lf 1319065) (lf 16643981366) (lf 1319065) (lf 1319065)) (node (lf 14564270279) (lf 1022424877082640398) (lf 14564270279) (lf 14564270279)) (node (lf 17114734831) (lf 1044913185855012878) (lf 17114734831) (lf 17114734831)) (node (lf 3473761) (lf 1153035864956862502) (lf 3473761) (lf 3473761))) (node (node (lf 3959808043) (lf 1035926881885274156) (lf 3959808043) (lf 3959808043)) (node (lf 1728709) (lf 137999447162912) (lf 1728709) (lf 1728709)) (node (lf 16443547829) (lf 972865486348091412) (lf 16443547829) (lf 16443547829)) (node (lf 14362001413) (lf 1153049061915164752) (lf 14362001413) (lf 14362001413))))) (node (node (node (node (lf 286739) (lf 94563100622855) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 963865983540707374) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976631447) (lf 90166597746724) (lf 122609976631447) (lf 122609976631447)) (node (lf 66527500640313) (lf 140749299908628) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5033385995) (lf 102263507877946) (lf 5033385995) (lf 5033385995)) (node (lf 3691405347) (lf 136351522455672) (lf 3691405347) (lf 3691405347)) (node (lf 107598678058756990325784612) (lf 17181728828) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211529) (lf 855766396733718550) (lf 3211529) (lf 3211529))) (node (node (lf 151734215417860) (lf 11543167020) (lf 151734215417860) (lf 151734215417860)) (node (lf 17181425840) (lf 139646433460314) (lf 17181425840) (lf 17181425840)) (node (lf 909411) (lf 6493947545257412608012) (lf 909411) (lf 909411)) (node (lf 3506491) (lf 8560172043696106668064) (lf 3506491) (lf 3506491))) (node (node (lf 99517413531813) (lf 1015884) (lf 99517413531813) (lf 99517413531813)) (node (lf 14966989003) (lf 118753900298260) (lf 14966989003) (lf 14966989003)) (node (lf 132507057856689) (lf 7674584203072756809742) (lf 132507057856689) (lf 132507057856689)) (node (lf 3375473) (lf 8560289146082511536176) (lf 3375473) (lf 3375473)))) (node (node (node (lf 106501) (lf 1144008871808172039) (lf 106501) (lf 106501)) (node (lf 34637904994343) (lf 12080332854) (lf 34637904994343) (lf 34637904994343)) (node (lf 66526963769369) (lf 1022439172344627238) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315186392) (lf 972885277557686292) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 11611021453) (lf 8322121733) (lf 11611021453) (lf 11611021453)) (node (lf 34638441930775) (lf 139646433230902) (lf 34638441930775) (lf 34638441930775)) (node (lf 131407277777063) (lf 140754334285892) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178773) (lf 7674566195271317061658) (lf 3178773) (lf 3178773))) (node (node (lf 5972893717) (lf 117659421818926) (lf 5972893717) (lf 5972893717)) (node (lf 11953940559313576148996) (lf 1022399588180606988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859787) (lf 792710503989641228) (lf 1859787) (lf 1859787)) (node (lf 3342663) (lf 8191147092427720228900) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120682653817520134) (lf 17046683738) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071971074081079438) (lf 1130517865746268182) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 974931) (lf 8191291195521168441358) (lf 974931) (lf 974931)) (node (lf 3219847) (lf 1044957166320730168) (lf 3219847) (lf 3219847)))) (node (node (node (lf 57349) (lf 12080381959) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 126455917625420) (lf 96218744414351) (lf 96218744414351)) (node (lf 12765696389844702937114) (lf 1130525564072607792) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 69826438225983) (lf 1153006177068728342) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288473613) (lf 125353251864666) (lf 3288473613) (lf 3288473613)) (node (lf 33539064422427) (lf 1116994970491748410) (lf 33539064422427) (lf 33539064422427)) (node (lf 66527500754985) (lf 1044959922616074328) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244321) (lf 1153049058291286042) (lf 3244321) (lf 3244321))) (node (node (lf 12550627467) (lf 16107602032) (lf 12550627467) (lf 12550627467)) (node (lf 4899528773) (lf 1130525561656688652) (lf 4899528773) (lf 4899528773)) (node (lf 16175177957) (lf 1153040261258608652) (lf 16175177957) (lf 16175177957)) (node (lf 3277145) (lf 1153018272770555942) (lf 3277145) (lf 3277145))) (node (node (lf 3825606697) (lf 136355548954736) (lf 3825606697) (lf 3825606697)) (node (lf 16174948497) (lf 1130517866014703642) (lf 16174948497) (lf 16174948497)) (node (lf 2056371) (lf 720660604922314772) (lf 2056371) (lf 2056371)) (node (lf 11543830572) (lf 1153035866567475262) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1646727) (lf 9060433974) (lf 1646727) (lf 1646727)) (node (lf 11216124826914660876304) (lf 12080611418) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1585320401457250336) (lf 124807320944700) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 9445881521099197104318) (lf 7674593214670058078230) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1204243) (lf 1080989262411497479) (lf 1204243) (lf 1204243)) (node (lf 173731159187500) (lf 117656066408534) (lf 173731159187500) (lf 173731159187500)) (node (lf 132506789388489) (lf 738667307118788620) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440943) (lf 1153018272367902752) (lf 3440943) (lf 3440943))) (node (node (lf 2886000675) (lf 117660227125306) (lf 2886000675) (lf 2886000675)) (node (lf 15638012101) (lf 140752723230734) (lf 15638012101) (lf 15638012101)) (node (lf 1958119) (lf 6493929531958414721038) (lf 1958119) (lf 1958119)) (node (lf 3424613) (lf 936845484885475376) (lf 3424613) (lf 3424613))) (node (node (lf 12550774955) (lf 1144013272942362668) (lf 12550774955) (lf 12550774955)) (node (lf 134154915823812) (lf 1022424878290599968) (lf 134154915823812) (lf 134154915823812)) (node (lf 8121147495) (lf 90163711868948) (lf 8121147495) (lf 8121147495)) (lf 1106016)))) (node (node (node (node (lf 1335429) (lf 94566926204972) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 837765194645454894) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804116066455) (lf 1022425978070679588) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543862660726840) (lf 118753161838612) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 13624254603) (lf 1144016568994218042) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 1144016568389681206) (lf 12550824099) (lf 12550824099)) (node (lf 134705812644005) (lf 1130522266477199422) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 8560145016600784257046) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546404981246148614) (lf 11543461932) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1597507) (lf 126452159529056) (lf 1597507) (lf 1597507)) (node (lf 811051) (lf 6493974566855176880140) (lf 811051) (lf 811051)) (node (lf 3309885) (lf 1153030366995988512) (lf 3309885) (lf 3309885))) (node (node (lf 6641602578041397330052) (lf 125358687682646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027382927) (lf 17181728788) (lf 14027382927) (lf 14027382927)) (node (lf 141303419314353) (lf 7010555459613533536270) (lf 141303419314353) (lf 141303419314353)) (node (lf 3359091) (lf 114354578489400) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155205) (lf 95666571755566) (lf 1155205) (lf 1155205)) (node (lf 34637770711055) (lf 12080611382) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564384969) (lf 140752723427366) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 999913472794427412) (lf 1040507) (lf 1040507))) (node (node (lf 9961448974183116652550) (lf 139647037456460) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855654) (lf 1117019159478976566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076870068535266394310) (lf 1044959921408114758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293461) (lf 1153012774407028762) (lf 3293461) (lf 3293461))) (node (node (lf 10805780631) (lf 131953073193006) (lf 10805780631) (lf 10805780631)) (node (lf 15369576645) (lf 1022408384273760268) (lf 15369576645) (lf 15369576645)) (node (lf 1663147) (lf 8560081960708442816524) (lf 1663147) (lf 1663147)) (node (lf 3244369) (lf 1044925280483213348) (lf 3244369) (lf 3244369))) (node (node (lf 8486285992611741450374) (lf 16643981408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 1044959918186889238) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 1153049057485979662) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3441021) (lf 999903577189630012) (lf 3441021) (lf 3441021)))) (node (node (node (lf 598023) (lf 126455917879398) (lf 598023) (lf 598023)) (node (lf 8781505959783715651750) (lf 117659824504918) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332690034775) (lf 6644269112) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544365527102) (lf 7010483406417541988374) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5436219409) (lf 136348502523994) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550600218) (lf 1144031961552699468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642313) (lf 1130531064717836382) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 1153011675298037792) (lf 3178789) (lf 3178789))) (node (node (lf 1269901) (lf 12482723894) (lf 1269901) (lf 1269901)) (node (lf 5436416069) (lf 1022399588314824718) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 693632409685622798) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 140748628885542) (lf 3391835) (lf 3391835))) (node (node (lf 11879653543) (lf 139654620758136) (lf 11879653543) (lf 11879653543)) (node (lf 6107586627) (lf 1044959918455324698) (lf 6107586627) (lf 6107586627)) (node (lf 9224480056518695862450) (lf 140747823333396) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 442373) (lf 1153043563551637572) (lf 442373) (lf 442373)))) (node (node (node (lf 1384593) (lf 136347495350279) (lf 1384593) (lf 1384593)) (node (lf 132503030849705) (lf 12080611424) (lf 132503030849705) (lf 132503030849705)) (node (lf 843875) (lf 108858295500860) (lf 843875) (lf 843875)) (node (lf 17249067249) (lf 1153012774138593302) (lf 17249067249) (lf 17249067249))) (node (node (lf 3422740499) (lf 1117019159478976519) (lf 3422740499) (lf 3422740499)) (node (lf 69823216705583) (lf 8486529212276024311894) (lf 69823216705583) (lf 69823216705583)) (node (lf 136905372803273) (lf 936825693675880460) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260721) (lf 972865486348288032) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 124805575901204) (lf 1663051) (lf 1663051)) (node (lf 1958063) (lf 8559964868217642598414) (lf 1958063) (lf 1958063)) (node (lf 3424615) (lf 140749299974192) (lf 3424615) (lf 3424615))) (node (node (lf 11745452171) (lf 9150620983040286703660) (lf 11745452171) (lf 11745452171)) (node (lf 52232775720983) (lf 1130517866417356832) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 792724797103849492) (lf 8523800663) (lf 8523800663)) (lf 16107233392))))) (node (node (node (node (node (lf 90119) (lf 1106044) (lf 90119) (lf 90119)) (node (lf 33538124898317) (lf 98967724228654) (lf 33538124898317) (lf 33538124898317)) (node (lf 103367511432038939215151126) (lf 1044959918857977888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114800375) (lf 140748628738068) (lf 17114800375) (lf 17114800375))) (node (node (lf 7379454317793767374980) (lf 102263641817146) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686289) (lf 125356406177892) (lf 11879686289) (lf 11879686289)) (node (lf 1859779) (lf 138003205521468) (lf 1859779) (lf 1859779)) (node (lf 3227907) (lf 8560081966206000955414) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 136348502556792) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866543) (lf 131948912312410) (lf 140200551866543) (lf 140200551866543)) (node (lf 9150634525732254580904) (lf 6493929530858903093260) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227961) (lf 972865486348320800) (lf 3227961) (lf 3227961))) (node (node (lf 55528357404707) (lf 14362001484) (lf 55528357404707) (lf 55528357404707)) (node (lf 1663115) (lf 124807320944660) (lf 1663115) (lf 1663115)) (node (lf 13577312605488510992432) (lf 720654009463209998) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3309929) (lf 8560172052492199690288) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1204363) (lf 1035922481221517356) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 95665833902126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061472918) (lf 140754334023716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 118753161871380) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13624369291) (lf 125351037075463) (lf 13624369291) (lf 13624369291)) (node (lf 16376045746) (lf 117654187327542) (lf 16376045746) (lf 16376045746)) (node (lf 9003056068993060733092) (lf 140754334236734) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293453) (lf 8191291199919214952470) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 136350985551916) (lf 1253401) (lf 1253401)) (node (lf 13624713411) (lf 9372063007504822370404) (lf 13624713411) (lf 13624713411)) (node (lf 2056429) (lf 1153009474932572172) (lf 2056429) (lf 2056429)) (node (lf 3227973) (lf 8560262115688654241824) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (node (lf 14966939791) (lf 1022413882503069718) (lf 14966939791) (lf 14966939791)) (node (lf 8892402629997261095088) (lf 140747018272782) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3252619) (lf 140750239547448) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 95666572329006) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 1026922981702271034) (lf 97318524510351) (lf 97318524510351)) (node (lf 16711885001) (lf 1022421580829409328) (lf 16711885001) (lf 16711885001)) (node (lf 1711436586065756268) (lf 140751984590868) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 783705509597364358) (lf 1080981567373705302) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1405154423445192728) (lf 1144016568389828666) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1908841) (lf 1022439175163199568) (lf 1908841) (lf 1908841)) (node (lf 3277079) (lf 936833390257569818) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 12483723322) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217821732469624815622) (lf 1022421578413490188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194605) (lf 140746884087820) (lf 7584194605) (lf 7584194605)) (node (lf 3359063) (lf 1153035864822644772) (lf 3359063) (lf 3359063))) (node (node (lf 2751782949) (lf 136354743648356) (lf 2751782949) (lf 2751782949)) (node (lf 62127843418129) (lf 1022413882771505178) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 82467398795284) (lf 2007219) (lf 2007219)) (node (lf 3383707) (lf 140751447654460) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 12080685180) (lf 598041) (lf 598041)) (node (lf 1450033) (lf 117659824783446) (lf 1450033) (lf 1450033)) (node (lf 17047478486) (lf 124808529051704) (lf 17047478486) (lf 17047478486)) (node (lf 141304358887615) (lf 1153009475603660822) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805715085) (lf 139647037456474) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998078634) (lf 139646433181772) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136904835916005) (lf 5903597691702104670220) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162407) (lf 7969741125347505913888) (lf 3162407) (lf 3162407))) (node (node (lf 1297089471455625232) (lf 15301640246) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047159881) (lf 124804099670030) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 855761998686879758) (lf 7449927727) (lf 7449927727)) (node (lf 3318163) (lf 1153025969352065062) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 98967589961772) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 1022413883174158368) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 855771894291628052) (lf 2040053) (lf 2040053)) (node (lf 12482723847) (lf 1153049061244076102) (lf 12482723847) (lf 12482723847))))) (node (node (node (node (lf 155659) (lf 98967589584903) (lf 155659) (lf 155659)) (node (lf 33538124849165) (lf 1116991675312308270) (lf 33538124849165) (lf 33538124849165)) (node (lf 122610110881943) (lf 1022408385884373028) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 972874282441244692) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812062219) (lf 1080966174210916410) (lf 1812062219) (lf 1812062219)) (node (lf 8855234388183685070992) (lf 1144040761269928038) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64328208785445) (lf 127550328954940) (lf 64328208785445) (lf 64328208785445)) (node (lf 3514795) (lf 972859988790149142) (lf 3514795) (lf 3514795))) (node (node (lf 1243006692703223812) (lf 139647037456508) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 17248542881) (lf 131949717749850) (lf 17248542881) (lf 17248542881)) (node (lf 893027) (lf 8559964867118130970636) (lf 893027) (lf 893027)) (node (lf 3391803) (lf 1153025968949411872) (lf 3391803) (lf 3391803))) (node (node (lf 99517413499043) (lf 15435874380) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531386380) (lf 124807857881108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419363505) (lf 8191075022739054264334) (lf 141303419363505) (lf 141303419363505)) (node (lf 3457387) (lf 1153035865627951152) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 1116987274648551468) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 102266661453878) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 1022424878693253158) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284712) (lf 1044939574134423572) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9887797105876965343236) (lf 131948912148487) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772796967) (lf 136347495645238) (lf 31339772796967) (lf 31339772796967)) (node (lf 108203214782563847118798918) (lf 1022439174357893188) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244303) (lf 1153043560464629782) (lf 3244303) (lf 3244303))) (node (node (lf 5972893719) (lf 11677384750) (lf 5972893719) (lf 5972893719)) (node (lf 1613893) (lf 127558583541864) (lf 1613893) (lf 1613893)) (node (lf 2056431) (lf 6494001588452941152268) (lf 2056431) (lf 2056431)) (node (lf 3211591) (lf 1153049058693939232) (lf 3211591) (lf 3211591))) (node (node (lf 56628540203047) (lf 16107044954) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040845455) (lf 1022424877619511318) (lf 16040845455) (lf 16040845455)) (node (lf 974965) (lf 1153025967741452302) (lf 974965) (lf 974965)) (node (lf 3449251) (lf 1044949469739221048) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 102266662068282) (lf 1237127) (lf 1237127)) (node (lf 105015240155279) (lf 12080332876) (lf 105015240155279) (lf 105015240155279)) (node (lf 50033349713947) (lf 1130517867491098672) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675347516) (lf 6493947550754970746902) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288473615) (lf 1144031961552699399) (lf 3288473615) (lf 3288473615)) (node (lf 1531963) (lf 102262903668794) (lf 1531963) (lf 1531963)) (node (lf 62129454243913) (lf 140754334384208) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244315) (lf 1153025968546758682) (lf 3244315) (lf 3244315))) (node (node (lf 1270064576834265106) (lf 1474656) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 15503909063) (lf 1130517865075179532) (lf 15503909063) (lf 15503909063)) (node (lf 8389501005) (lf 7674728317161321299980) (lf 8389501005) (lf 8389501005)) (node (lf 3178841) (lf 7674638259462424887334) (lf 3178841) (lf 3178841))) (node (node (lf 3288670245) (lf 136354877866086) (lf 3288670245) (lf 3288670245)) (node (lf 12396716465226405969936) (lf 1022421579353014298) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023603) (lf 972859988789870612) (lf 2023603) (lf 2023603)) (node (lf 3506559) (lf 140753058463804) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1187975) (lf 139650057429118) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 126455917625434) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287299617) (lf 127558583386168) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445881521099734106334) (lf 747680005542428694) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14027071633) (lf 139647037456480) (lf 14027071633) (lf 14027071633)) (node (lf 9224227823600260169882) (lf 1144039658134208588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904835915977) (lf 1152999579327774732) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457325) (lf 7231916398394055458848) (lf 3457325) (lf 3457325))) (node (node (lf 1319057) (lf 1015862) (lf 1319057) (lf 1319057)) (node (lf 15638012103) (lf 1022425976594284558) (lf 15638012103) (lf 15638012103)) (node (lf 1974511) (lf 140747017977870) (lf 1974511) (lf 1974511)) (node (lf 3490145) (lf 1153040263003439142) (lf 3490145) (lf 3490145))) (node (node (lf 3154468875) (lf 1080962878159061036) (lf 3154468875) (lf 3154468875)) (node (lf 1777861) (lf 87967574491168) (lf 1777861) (lf 1777861)) (node (lf 2007221) (lf 999887084514967572) (lf 2007221) (lf 2007221)) (node (lf 14362001415) (lf 1153043564893814872) (lf 14362001415) (lf 14362001415))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567060308012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 95663954509870) (lf 97318390292621) (lf 97318390292621)) (node (lf 118211661586583) (lf 124805576097828) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 104457765847060) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9597722763) (lf 102263642095674) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 1144050656874578040) (lf 12550840499) (lf 12550840499)) (node (lf 107598678076771388835266596) (lf 17181925436) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227913) (lf 999881586957058070) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 102266124582956) (lf 1237015) (lf 1237015)) (node (lf 17181425824) (lf 1035953265466703968) (lf 17181425824) (lf 17181425824)) (node (lf 909387) (lf 693631312187310092) (lf 909387) (lf 909387)) (node (lf 3522875) (lf 1153029267484344352) (lf 3522875) (lf 3522875))) (node (node (lf 125905692598437) (lf 17046683724) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027415695) (lf 124809065988116) (lf 14027415695) (lf 14027415695)) (node (lf 141303419347121) (lf 1153011674090078222) (lf 141303419347121) (lf 141303419347121)) (node (lf 3408241) (lf 1153043562209460272) (lf 3408241) (lf 3408241)))) (node (node (node (lf 172037) (lf 98967724531758) (lf 172037) (lf 172037)) (node (lf 26941189316623) (lf 12080382006) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691792317210438467608) (lf 1130525563401519142) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153058410180968664) (lf 999906875724562452) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 774698310208405636) (lf 8926494796) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772698647) (lf 1035953265466703926) (lf 31339772698647) (lf 31339772698647)) (node (lf 128108608413863) (lf 1022431477910601798) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195157) (lf 1153009475872096282) (lf 3195157) (lf 3195157))) (node (node (lf 3825475609) (lf 11677679662) (lf 3825475609) (lf 3825475609)) (node (lf 11953940561512800755716) (lf 1022405085738827788) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859755) (lf 7010555458514021908492) (lf 1859755) (lf 1859755)) (node (lf 3375437) (lf 8560081973902582349860) (lf 3375437) (lf 3375437))) (node (node (lf 88859811120685952419553286) (lf 15301640288) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1071978771065159822) (lf 1022435872735952918) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 974899) (lf 1153035863346249742) (lf 974899) (lf 974899)) (node (lf 3375485) (lf 140752387293240) (lf 3375485) (lf 3375485)))) (node (node (node (lf 139271) (lf 125356406251620) (lf 139271) (lf 139271)) (node (lf 105015105872015) (lf 136351522422860) (lf 105015105872015) (lf 105015105872015)) (node (lf 12765696388194831515674) (lf 1044959919931719728) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529118) (lf 6125039690877872898070) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5435957261) (lf 125353386082394) (lf 5435957261) (lf 5435957261)) (node (lf 34638576115739) (lf 9372062984415078187066) (lf 34638576115739) (lf 34638576115739)) (node (lf 66528037642341) (lf 140752723837016) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277089) (lf 738678303577374752) (lf 3277089) (lf 3277089))) (node (node (lf 102264984453258) (lf 16644472952) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436416071) (lf 1044959917515800588) (lf 5436416071) (lf 5436416071)) (node (lf 16175177901) (lf 1153043559793541132) (lf 16175177901) (lf 16175177901)) (node (lf 3293529) (lf 91263492096038) (lf 3293529) (lf 3293529))) (node (node (lf 7046832169) (lf 16107143280) (lf 7046832169) (lf 7046832169)) (node (lf 131955422724240) (lf 1022435873004388378) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859795) (lf 792718200033984532) (lf 1859795) (lf 1859795)) (node (lf 11678048302) (lf 1153040264614051902) (lf 11678048302) (lf 11678048302)))) (node (node (node (lf 1253509) (lf 9060483126) (lf 1253509) (lf 1253509)) (node (lf 11879702701) (lf 139650057355354) (lf 11879702701) (lf 11879702701)) (node (lf 12986944728738332016672) (lf 138001460478012) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 9408965512754617893054) (lf 7969741119849947774998) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1543675923) (lf 1117018060974129252) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1144031961552732246) (lf 1564735) (lf 1564735)) (node (lf 132506789388457) (lf 792710503452540940) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457327) (lf 855771894291824672) (lf 3457327) (lf 3457327))) (node (node (lf 87650737709102135901454371) (lf 12482986042) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14564335817) (lf 140754333843470) (lf 14564335817) (lf 14564335817)) (node (lf 16040911023) (lf 7305586271203111387150) (lf 16040911023) (lf 16040911023)) (node (lf 3457381) (lf 972874282441310256) (lf 3457381) (lf 3457381))) (node (node (lf 11611234443) (lf 94564040409132) (lf 11611234443) (lf 11611234443)) (node (lf 1761367) (lf 1130511269347491872) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 882795691481792532) (lf 8121147479) (lf 8121147479)) (lf 15301927012)))) (node (node (node (node (lf 1138823) (lf 94567060422700) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 963865983809404974) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061571270) (lf 1022431475628900388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956300009) (lf 127550328602644) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10403045515) (lf 8926216268) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 6443073590) (lf 12550824083) (lf 12550824083)) (node (lf 128108474179749) (lf 1130525565012131902) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178765) (lf 1153025968278323222) (lf 3178765) (lf 3178765))) (node (node (lf 83573018345606) (lf 11543511084) (lf 83573018345606) (lf 83573018345606)) (node (lf 4765294659) (lf 131949717749856) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 720652909951582220) (lf 614443) (lf 614443)) (node (lf 3350935) (lf 7969930276531855818784) (lf 3350935) (lf 3350935))) (node (node (lf 8412490009117514285188) (lf 126458199326806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14966988943) (lf 17181925396) (lf 14966988943) (lf 14966988943)) (node (lf 132506789224625) (lf 7674638246268285353998) (lf 132506789224625) (lf 132506789224625)) (node (lf 3391859) (lf 17180360760) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1351813) (lf 963865986829303854) (lf 1351813) (lf 1351813)) (node (lf 61026049777679) (lf 139650057355318) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711885015) (lf 140754334040102) (lf 16711885015) (lf 16711885015)) (node (lf 1007707) (lf 1044949469739221012) (lf 1007707) (lf 1007707))) (node (node (lf 1215997189231337478) (lf 117656804606038) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 93696104730989123407855638) (lf 126452159529014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076870068535266394278) (lf 140752723689542) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326229) (lf 792718200571035674) (lf 3326229) (lf 3326229))) (node (node (lf 14563877015) (lf 136351119769646) (lf 14563877015) (lf 14563877015)) (node (lf 1026930679425286276) (lf 1022413881831981068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023323630321834) (lf 1153018271025725452) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3260753) (lf 140748494667812) (lf 3260753) (lf 3260753))) (node (node (lf 1035920284480454790) (lf 1015904) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750395977) (lf 140752723296278) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023669) (lf 720658405899026452) (lf 2023669) (lf 2023669)) (node (lf 3473789) (lf 140750642249788) (lf 3473789) (lf 3473789)))) (node (node (node (lf 204817) (lf 126455917625351) (lf 204817) (lf 204817)) (node (lf 8781442908838841073806) (lf 117659824554070) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 69825498701915) (lf 15234203704) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457101795695841518534718) (lf 7231844335302459260950) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 9731956877) (lf 8322236421) (lf 9731956877) (lf 9731956877)) (node (lf 94905178115550791936065562) (lf 6443188300) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66528037642281) (lf 140752723886174) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 6494001599448057430048) (lf 3195173) (lf 3195173))) (node (node (lf 1319053) (lf 622646) (lf 1319053) (lf 1319053)) (node (lf 5973286981) (lf 1022405085873045518) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 720654007852498958) (lf 7584211047) (lf 7584211047)) (node (lf 3440987) (lf 855775192826740774) (lf 3440987) (lf 3440987))) (node (node (lf 15637749927) (lf 17046683772) (lf 15637749927) (lf 15637749927)) (node (lf 6107586579) (lf 140752723329050) (lf 6107586579) (lf 6107586579)) (node (lf 8389599349) (lf 747685501624123412) (lf 8389599349) (lf 8389599349)) (node (lf 442375) (lf 1153049061109858372) (lf 442375) (lf 442375)))) (node (node (node (lf 1646737) (lf 136348502523958) (lf 1646737) (lf 1646737)) (node (lf 11879702673) (lf 139650057355360) (lf 11879702673) (lf 11879702673)) (node (lf 811075) (lf 114355853721660) (lf 811075) (lf 811075)) (node (lf 17249018097) (lf 792716001547780118) (lf 17249018097) (lf 17249018097))) (node (node (lf 3422773267) (lf 1117019160485757030) (lf 3422773267) (lf 3422773267)) (node (lf 69823216672815) (lf 1035945570361720918) (lf 69823216672815) (lf 69823216672815)) (node (lf 136905372803241) (lf 1044912086343385100) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309873) (lf 1044923081459957792) (lf 3309873) (lf 3309873))) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (node (lf 5167996995) (lf 124806381305876) (lf 5167996995) (lf 5167996995)) (node (lf 1974385) (lf 1153003977508569102) (lf 1974385) (lf 1974385)) (node (lf 3457383) (lf 140749300006960) (lf 3457383) (lf 3457383))) (node (node (lf 12550758563) (lf 9372062976718496792620) (lf 12550758563) (lf 12550758563)) (node (lf 48934106488855) (lf 1022435873407041568) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 91263223513108) (lf 8523800631) (lf 8523800631)) (lf 16644104312))))))
set_option maxRecDepth 524288 in
private def p26990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x109e22f84268de700f40208ccf196a0e2c5ad424384ce11ec470890d112a240445b85fb0aca0a24140854b070220c442281eb05fa14843c6878b0f5e1eec3be86f3173e090c1a0905c8d5701143d986ab01752e7e2b284ae8d2f1e9c34b806a950f0f4441ed0c100d51d4e2e085c9150e432427f852f107a16a405a90d321d213ac24585d50ba214ec2bf8613199e303406d8753051a021c222813f173e00dc66c8cc106ae0a9c1448281034a31cc80e8182a1db1dd43d787bc99b32e7c01b80db06a200c41928cb506ba0a04639cbc1008e31cc09b81bd187e0adc0e590408ea7333c2e085c921d2303406d861319b20d8c09c846f07a21cf43d38753087543ae12481bca1d3433c318474f8e9e1b063d986c0a1cf42bc3b0479f8f761e7c2de483da1922a1c2e485c1107a18c234cc69900d540ae3a886b78f6a1ada350c6a1205609d2872c06b015a434434a50e38ea61e9c870c6d502d520f61ea859f09fe1124043852f009a14ec028825f009e31cc62d8bc116ee30fc15b82371079437e07b811aa1bb04fc08f415182ca054435050db86a20eea86cc7cb0e031ebc38047a18f5e1e842de50d78da243563d986aaa1a714e429790cca1a31ed435050cf828203b404350cd809a014c1da50cb85e2203205ac5c90b8202d4861c4f30c5d2a1e2e4852f0b8213f42d183770c59235e0778086816b432c2e485c10c5e13fc27e80b49117058c18d40b5992e02d42978645111a222c86188d7010d02d62ea853b0b820a9c42d8a8710ae0bc404390bd13d602d411450cb8baa172432285c1219213cc64b863102820a9c5438a4706360bc414489eaa19317242e0862ea18f1a843da86c2a18b112431848d787aa16a246ac8d711aa021a861c88d111642f234cc69902221e4c35d44b580d612d43aa50c18d2e1e9c39e46e18f4e1b8285fc0e5010d42f6146828b010d42ee2b88260a173190c30685730ce142de32082fb0edd426e84d86708e971ebc3a550b581e2021a38bc7210e2d42ce13b825ca16309dc13050af8f361dfa828c64105f641423e2c34f097919663e2870d0c7a19642db82d8a15b40643db50ab87b6117422850738bf6159432b475d8eba41ca854c57d0a7d429e1ba80868297052c36886cd8f661b32852c6d7214712d403550a18daa1c1e3d38706a13f078c284470b8ece1c2a84ec3db080d1d6e2b0875aa137173c17350998ac2195a3c7c78f0a41425e2b6866e8f73183c337468d8d1a1ee2833c63f0702153c83346918d221edc32442eb8c8a07ec18082ea8eb718fc3ae90730eb6195c34885af0f6e191a84ac7c70eb541ce31f845508a6145c839465d8c7a1972849c56d0ce91dbe2ff865a8ebb18ec3e287c90d221a343db875d21251a3e347876ea07f01ac81f82cca127115422985110b62191a848c103024942062b085ff0cad109e2a890810cad0f961f283e700650bb632282ec8843109c2e68420a11f15a431e85ff05fe1962846c64505d5422e2b7853ea1130e1c1c28032a10f18f4323905b210b18f42fd85650cb112ce23e84b2a10712142ba834f0c221312840d05b0c9941fe0ef81db094941f62428489037941ee29082410f161eec37947638d1e1d8a83cc7bb0eb9404e809875ca0ef13242585075a0b21f2a839c5b50cad41c62438489006541be3df87398f361ce2836c5870f721eec3cb506b8a061e52834c3810c7a419e3e4868d0eba1f1434887b70c8e16c422850658ac2418e31e8658a0c31564112505f83f6098282ec0b90769416e82587c4a0b31ebc3be4ff79fee148282bc65f208f411c12050558a421d843cd878ea0a70a24112505185260b6232bc63d0cad413e228838f0eb61f1c39b504d8eb6412e3e387b6a0931e6c37b50478dee1e6c3e65045837615dc0df504380a206ec2bb9020a0830b2c035903f8e1212d63c98698849b014425a824d03790ab601f81db02f20682151c2a30b8e0ab20b4c05103ba09240dd410f826203e40878169207b1adc0a8c7b50da5053e0a8800f029d40ee0698164a0730a5c1734f278b9e176c20f4f239e463bb40ec8ef29e4707540eb8efe9e3f3c8c79383651e3d3c8e1b383631e4540de25b836f205140d60bc819ea06317bc1534f1983ba076c1124f13a0623c541ae8f229e233c441ab83551e253c4678c835d1e2140ce8198f1b06aa3c52819c35b06c23c42818c36506c23c4a814c051205140be0ea82c6a05b004400081d1031140ae3da86f8a05306fc0188350a04f014c1b780869e573cac3348f2ea04b1214321860d0bb91b7e3da86dea043076c8105023802200040c4854d031540860288179037d407e124901d80a207740e0472d8f661cb280dc6430c0e1c462bd83050ce1193e1bc80868a3b1c4432787b70d221c343ce82d90a3a16f2388c50f0a2616f416c87a10f5e1c4280cc7c70e19405e31e82930bfe0b848038658a02b402c23850138d1a1f22800c645200140262f79008a0230a5c155500f8906128a806c6c50f4e1aba805c5030ed140260cd82aca00f1f24387c7bb0e1d401632282e6a00718f43ad875d0d221a343db87c90c8e143432b500183ea0baa7ffc4c70c311cee35587b30e753ff631e865b0f921a343ae83810aa63fec2dc84509ff718f42b481e90cb23fe629087c91fef1eec3c54ff5853a06fa281c7c70f89140628080850a05) (q (ReplayFast.packedGroup 6 0x406e0f28504a02f0a1c1428086a023040c08f4fe3870211525cfc6950dfe09d2436c54f210d20ce2178616903b079428448138c0e1ed21d9c53107651f1e7b784ad1fc51eee19283508f6b15e433747b39fee1dea11dc23b0f0d1ebe26586168f5b18f482b47a78c7e413a28ec63b0a391e96026886c870f007c1c347a38c86426a3cec54320d11e6e17d90168f3311f44194793808e437a3c8c47d173d1e3e2ab88128f13014487547858c7a20723bcc63f21551dbe31e876e85bb190416e449188f61242257c47d095d062e01c818a831300e40c4433380760cca19ac03b066902b601a80ac815f00d405740b1806a02c208ec0470239046e023811a8233011c08c40bd808a02f205dc0450175030602280c0817f011405f41b3809206ca0dac049036906c602481b0822b00dc08a433780760cda0c6c039031906de02481b6822700dc0894111806e04421a2c04b06890d1e02583468687012c1a1465b8c7a196a258c47d096105de3dd81768ee71eec3b946db8f8e1b6a3b8c7c70ef11d1e3e387468d131e4c34447298f261ca2375c7930dd51b8e3c986e28d4b1e4c352473f8f261e1237ec7930df91ac63c986b08e631e4c39f47278f261cc2343c7a70d0d1c863d387268dd31e9c37446c58f4e1b1235cc7a70d711bc639086f08e9b1dc43a647878f361e3a3bac79b0f311a6e3d7869a8ecf1ebc3d6471f8f5e1dd21f0c71f07c11cae38f872a8eb31c7c3c447458e3e1d6239ac71f0e691d0e3b387868e3b1d9c38e46ff8ece1bfa376c7670dd91b963b386e48d0b1ed434247258f6a1c9238cc7b50e311a763d9869c8d071ecc34146e78f661b9a2dec7a50b791d063d185bc8db71e742de45218f2214821f0c74507c11b663a183e08d3b1d041f041778db205da34dc6db02ed01ae34e806a8d2b1a6c03546938d2a01aa345c69300d5005e34580168d131a2400b46878d0e005a342c685002d3fd62af847d20ed0b6632082d885c3190417042db8c820b6a16fc64105bd191e31d86468c9b18ec326465f8c7a197a22ac63f08a9116631f845888a318fc22844538c7e114a22bc63f08ad124e23d8492892b11ec24a449788f6125a755c04f21b9219e32188668de7190c37944a3890a128a66cc6432125330632190968f73190c3dc424d83ba093265ac1db208531ce028904496b7120c83f4b15809e4242515c645207124360ed90349203077c81b47118c861c420ddc051037506f602881bc837f01440df41c380a2070a1a8c05306a119ce32186728ce3190c33846758c8619d2337c6430cdd19de3218676838301440e0419f807e067a177c64505dd060e2448182865b121c19644c5890a1312090c04f0241049602781248247013c09140c7809a031a05bc03d016d047e027811e894b120c25244a78906129a261c4850985130624284c0897f121425f44bd890a12f20cec03f0339069601f81a4834300fc0d041a3807e068a19fc041067d0ba632282e88953120c254478d8c761e3203cc03f00f1090e2aa824291c3014483e48bb8cf6406a45bc20d041234b2341c683002d22ae30388a38bce18ba44fc0d901ba3bea44acfb9056e3ac2436c0c701422176051853e90af3dcc2c18f6c909f10bc755484b9f323e4c30a8f7c86570d44243832b0bb921162ee810d015120de7858fc708de3f2a054c5370a6a02a483848338aca12c2418c5c30b9618b2406c04d00a2097a3f2c5e509e618b23e2c9bf08be26ca3c6c63f0c7a2c523c5c60b0ade121427587c48eff179c86246f79b5e08dc7b346378c16179c21f86308c6b15a42b28a2a870f00ac1c390da85cf0f8c1fa40b58c6a16fc31b407980e6008c0d0401d816a01e401f806d0f16007421384eb05ce1bdc151889e8def00fc15186f68d2318ec34846f7816a00743c5804104861bdc42b8079084e13ac03682e720361f94436884b05f615442f1884f03d621b442e85650cb11bde00e878d10190b9e140857103f60c0412e8ff505cd007601f82a30039180e23e85670c06228a00ec0b50f1620cc0208243113e0074433883710ae213c43685490bc607b417e8894803b1e2c419889f0c760104121806d003a01e417b884b037620c441b8857109e217423d81ed05260b640d786030ace1c4c3cd86f70efe15bc12088450961228e0d784b0913f00f401f88132196213a44ac5690cb318ec32c483390661f62440c5e30a92192631d86489063121441848678c0e1bca422c4c704ce1692377c79b0ddd20ce01f85e92021192e31d864a906313ac30484a2904f099c12048218ad6169240ec3db08c6114a32cc64920961962386c4630cad1a46348870c903319040f682f905b1204e144822c900700fc151478d807a00fc13c81f1044d1e2e01f82a310cd1df682487128ea7071c61c46f38ada19c231cc56f0b49128e2b584be884f15c414085a48487120c2f284f3094502d63a9803d007e432405a853b0486167c113859f09d6190c31c8645084e200c02086430c72174c2e085e307ea10fc3798833103a208441388190702117c2fd900321551bce01e803f0de51dde3cd87768de7316c613820b16b5109e45d88ab110222dc409889f0bf6159417884271145090e3a9803f219213ac26380b50c8618e42ea85390a5e19142e085a904860a2415486f3117622ac4408813113e228c2fd85652196) (ReplayFast.packedGroup 6 0x36cc237846b1b6e0e646dd526382f206727e1c3db1f8549860d082ad03c612fa92fc29d03fe4012878c4c521e212f292ec4a903c6403a915c5e12455494e3039252a4b70c5c2d08312a4b316642c8853e88b30f6c22c52578512169292ac5ff20c541362fe83db220916b682690428b5716b429185aaa4a70c0c928c67b0ce1493e2fb842f21a7191c8698616a49b0d3c8bb92450852131475581df005a06ea925c341077a0ec2924c7710f6d491e3df87750b0949161a78611083d1c362fe870ca4871a5c87052418ab208a291ec4d70c2d471e0f981f7238d09c6056923d04e148fe06a826f015a48f686886f8a477418c28c82d8a47313942b585a2a46f078c0d2523586ea0cfa919c4e70c6548c63b187c10c9948be2b0854507861612916c1790375443e2ed9219221e0bb2830c19b20c148ae26b8490a453140c831479d8ac2117c3ce8656831f08b4114818f03ee00ca913d06b0cad45562ac9154803b13fc00e8086a44b0f5c07283ba820f041408386238c52188c2ee5223819a0592910c121243f041c08285dc8d671cd4359521da4221a2a90dc50522b6142a90cc29d03fe0bb290bc111058e485638586bc83230644909c559094948463608118a41f00d406b868aa41b126419f520b81a600d402380f70d31162e2c9858b0a7d48260b592078da6438e35b811480cb01a403280610d97438c21b43b98e6a1b2a1d9c3b307713a8e02580471d4547a62b986768dff1a5437f82709fdf11bc7f746dda3d21b72354c3330e561aa2902c50924070204225520187d217728ffc0f107ad3fc603d844a8f8f1f1c7f851fd823200540d851fb822247e639586bea3ef050422551f58b063fca836c54320d947ce1ad8696a3e314a429e8224a3df074401c8047025a428a8f6c44b0bce18242ee43eb87d60fcc2ee51eb825203dc08891e7017547a637381b2a237037c88d51e78d721aba8f2c1090bb9478e07b8110a3c303dc8cc51df804a429a355c17d03411a7e05686ab0d3d477624e81a0a3b7127c28546a780ce018c03481890dca1af435391d98222003c05651d180ce018c008801523a1475e03e83d50a09475637091d38d4602b28e8c0ad231a04428e7c0f90221473635b8110a3971b9435e41b5856e05cc0da51c38116470a8e4d0d10d59466608891990235471e14d8032a38b022c05e51c38176470c35646cf81f6053408d86c50d9d470e86880aea383418c803d00705b146fe0f081a0a0db41b43235197a112465a853c041214d2a1e1b1846f01b62a1a88dc097016d3f26231911a9f8717dc217845d08093c1e7e48fc308da3c1a8dec5ef07ca0fd28ddc50d20c546e68768490a36f16dc16c51b5991a11a464151b381f604628d8c0cf019a3bc28d7c08f017546b606d80d11b0946ae36281189bef00dc01d80391bed46a601b803b1ad1469e1b18ccaa34b143432347918bf6421483a87908f770da43dd51a382e606228d0c21b033d467e2f19086a33b04f4091519b8222466635b86c2a32f15d429f51958ad2197a8c9c5df0c954646181918f85d242342e785330ce1463635286baa30f428c8c3518b8be6196a8c4c14505d91e8e18387a2a30f1d5421c51858bfa196a8c1c103024146062da851708a145fe3e787c10cba196c286917d8b5e191a8bdc32f0856453a8bcc5f322c91eb62b487aca2ef15d4308834f097945d61bd850aa2e7131c24951718bea1e828a8d15105bd45be0f88228a2db099c0b18312a2d715ec1838676a2d3404c22a5167a11214fa855c5ed21554596323905b0cb5442e2ba910aa2c717b4807451b8a3611428b0c2972279457e04b8032a25715ec895515d8aa2191a8adc609098945261809148a2b3181c2f4504d8a9e41322f4c5e90c61455e801875ca2ab066c2525153852e0ba28a8c51f08a9453e2f783f4a29b0804846514b898e12fa8a4c1fb1455451e0928b15020a0ba28a2c6db0f6d42968528164a28706bc7b351418af219c289fc5df20d144f62f482a6a27704fc09147a38af607ec3d151398af219da89bc07b07ad44d614b82a6a267183c33b51318af20eda897c30d0ced44b609e811ea2570c1433b51298d6e1a4a893c19b224b156425451238606444a890c1f52009447e14b85dc907b20f41e7511d8ec61f3c32d511b8be6177c88251198f92445e3468646a22b15242f18646a22707d4515511183fe443e10083e4a21b063c112510b869e0ec2884c60d0ae619ba883c3012135441680184510a22145c323905b0cad440e3b587690d1a140c880c64721ff143432b50fd8a06114487bc5170cad130e25e84c30a4615dc5ad90f7037543ee82d8648a1f305f40ce50f782f2129287ac5730c1a0db41bd84bca1e715cc30684c5097a077c28550f183be06ea877d07908a143ae199872b00d543a63d283b4a1bf1e7c3e445bd8ec616f286ec09f018d436e2f384470c61434e34687aaa19717842658618a19307d417650c584c2098c0fc81bea1831bfc34a42738d2a1bfc13950ab83360a92826d04d0c91426e0fd9004a12f07640e58798a1271a143565091823a1b04345507f8bd6403a83ec27f04f6021a83bc3810ef11ee62bd87b88ceb0c142bd8674a0d3153c323505d8c1e1c4282bc5df209f153c821904ba09a191a822c40b0895410e1ed90398702114281bc60f08ca1ed281ac1e10349))) (q (q (ReplayFast.packedGroup 6 0xdd4986485d833a458c0cf42598b2a087414741fd83fa096442e53578afa0ed29aac49f03414d4e07c813502211c860ec813b0d2d0cce01d87210d2e0034199473b81c643721e6c0cb011611b405d873b07994d46299853d077547468e886a6a1e743cc280534f8dfa1b5a9a6c0eb016d193e0f2864ea697029c052853e87270e4c29f53498bd64c9a9a3c0f103ca167c147534581de0f5a9a1c59f10394d0614c8032a67f128419f533d8062067a99dc54f07020e3246bc13d11ad4ce630786f2a23f191488f533785320a6c844533582aa054c8385333848e4cc607187a4a65f17142e68630a01b46bc07d900c9fe3435436080bb001e0462131c07f1fe1096e131853304b54cb689c830f0f6942ee14090ba8f3707b43cd529781ee4a5a995c41902414ca633e86f2a64f155425251e589960b32085c10b23c94c9610c853ea6470c7c97d532180760d74851531f86da021a98ec12b25bd4c6e02592428e6b1cd4035462786c24292310c6270c42487a354c38b0d524c028f5c08b23d54c6635e822d8e160b32111c2230a5608b28dec04b0d31006e0138021003600b48de52d186ea4b4298bc3b9068d4c5636193138d6e478e09491e2a6231b1c3938342a01b403408c530f853640c23a8c15d021910e63a88438a61b127c283530b896e06fa984c31f06854c1e1bd844aa60b17ac0d05303833a1ee40d04b19963205928e6d1cd0e5d4c0606b838b015d4bfe04680aea5df04c497752fd8c1e119489c52fb86ae0d0a364c70b0d914a5e094919b252d470e06591c2a5f3022c06580baa5ef13cc2aa85a4a5eb03dc97942cb82ca428416552f382224bc635b86d302c9219e33c8866a5df03dc81e52ed83c6409a404c80b1012021a975c6b902294ba61bb844aa5cf1abc8d751f3809647ca972c01b0042021a971c17d0541006600c801f010d476686891d8a5c304cc8179215a42a045296fc04721490c9e193833ea5bb182c3048350a5b715d425f52d98262473a96bc09b013a14fa96ac40f25914b4e01b816b0da61b5435b869700120442968c49f067d498e0ed9262a59f02040914699806e1a62966c037026a0d8c34c52cb863e12b41a252c9827e460a963c397074214fa962c37707ad0e962ef864884a70e941d6853e848f091c129853ea587020404184b70a11476e1ba91daa58304fc2078120a57f1a5438582c6a57b03e4815c135022240ac21b52bb82063aaa95cc1d1056a0b1a95bc1bd256b00a406352b3838e05cc0c552b187c610fc2f383f4a55f04a48f040058e4e428c0028342a55b03ec07e85bd08ad40f60b3903d0221193e078864ea557023c05e477b87fe2ef23b9c4930ee61dea954c58324d14a9e01d90a2a54b33542358cdaa547027c8384bd397ae11bc5e9529f8a6e4a7a5b8c0cd16e14a861a9890925014a7e11591bf04514a762c18bfa81630e2c06b80b0a53704cc088529982524a5e07b8118a52b0ddc8ff529389061214941ca81150a13345415281a50232c41ae8cca8ea74a0c3a98c22a52300540c4528f8b3a1402946c0df2517025c0635289a146185438482cca50f034c942c08d015946fe2418489237d2a465488a8ca507074c0e68c0ea5030d941b08caaa4ff438c349527d81a6036c5a6527b8d2e1a4c35191d98d6e476293cc6bb022149de665846f19a949d6024804516c51bfe2c186fea2ab0db48aa4cd199a2330c2358cc699a311bc2368cd0a4e72e5c2378b90a4e31b1c08d474f82361d3c21b4a9189922a42908c4cb15152c6e06590a2963348443684b1796322c5c26b8b1a9633132c2668b18a4df12345fa526d8256046a935c04b008e2ec2934c0d9173d499e2428489037d4996241848903c60682229c45d07b6114a8aac485090e102c1a846ff846e1bfa86cc371067d40a61b8890981d60f5a448ccbb19a20ffc5dc486384f2169225dc0830102141225ac5610be6418a20ec5ed22a90fae02383eb1afd105e25a843687d7012c0248db31b32105c25b84bb07d618bc20e80491b32369c0258db3082e12dc6de889110c636e2448c0491b322dd45bb804b1b66105c25d83eb243e21f21f5c04b1b6601246cc8417096e36f425d841d16ee2dd42e385eb055a369c6cb88911b720fac6d8848d10b123f615692630f7315648074417809236640258db316ee2dd43dc81bf005a060447e84172052048247ec04b1b6601246cc87b9037e00b443e8db9083a179c2f58da7112236f41b785069123179c431c61510c521f609f841102411ee60258db3010a02043dc8db908220d4401781208f7301246cc8da703be36f420e842b0c2a02d4431441d809236640258db3022e2ddc5ba85ef24d2107420c8411082e36e41488181052e49940df81c303be1ee46de8da70c2a21f4448890911fa17fc17d82c121b24212932c04b1b660d3c20ec0491b32012c6d99265083a04fc8148da71b7212dc30a8dbca4cb002402c841d24ca35bc3a8d1cd0ea1107693385ef009236640258db316ee2dd420e526580b2017409e813f1b2636e4932843aa4d3499c2f780491b32012c6d9800900b22ddc5ba86131ade044435f874524d2240420e813f016949a60258db300b201741fb8411087236e2933c04b1b660db41b480830bde0fd41f183e702411076090802f243e12ec1a84417882e10742ee50298106020481452658096) (ReplayFast.packedGroup 6 0xafc0d58b0a857f117c85b87c920f240e4576900914b106362878497031a06ae8048a74831b17e49b0850f0f1e151c3e4870f0f961d9c38084970916081417d82930c82117c28f93ab0292051c1ee83db20120a4c2fc82fb26e6143c508886503da470415f82f505861c6c3708687031a06aa3c7c497279e143c4ac44978a1e26cc287936105f617e4149864108be42dc9d587cd0f961f243e783d90eee1ce438087670e1e1a3c28f844f092d12569cd8a2310da10ac24a832f229d06ae0d58176892f17e49b9880113922654511854b085625648a7832f0722125c91580ab030a1e3c4eb4547a16e4f5c22f8a248a1f0bec2fc85df0a1e151c9b090510a9e2462828d3ff1239288e2fc86170c3621b630a847308e2036c1b293768a1f177c17d85f9052621b480489490a9e143c4a64a1fa69e0592436d1190bbe4d8417d85f927fa41442a493ff280241a443691650f7e1edc23087770a064f5c4d782890aae07cc8b98a1f2762288a8b9c1f1044a26b44cc818522e645daa00c5f905f64d842ef90510a924ffc4c4505193560a4c17d85f90bbe41444c651678ade459a9fec5df26c217e417d93fd0a9225349ffc45f22c94ff617d829314da4144529511985f644623a7c12f0e9d4dce0248047058144662ef9118a6c326fc2ef82fb0bf20a4c4d4905113150f861f08016a0a3153c287d16520d2143c22687b70a0640649b9454785e2414225ac5e105f612d43e4870f0f9a15842a39360a71319042b481ed0f0d0afe2fc82bd057e186c0d5812f27114dde16282c321494d869bb9254a47b178491e451f85c2146428f9360a7f717842a58492a7f307c411253f7885e11c213cc1f10ae209e412e425f8a7a097a828c5f90bbe41429fac45f20711b760b986dd03154f961a78428a0a30a4c17d85130c9241449f253f3874e14fa9f8c215043a14fa9b9d37305c14fbe18d8169062d4fb62b584c0a7d70a04184479b8ad21e6a9f4c4c7099a45dc58653e7a2ee25f214ac481052a1b6a920c1f524814f9628990faa0a31edc28c901920a14f8e26689b8a7c3041409253c78d220b62914c56b278d1e7e33e90368a1f1e7c28785152452191a9bbc4d726ed4f7e1a684c4a16315ec85853dd8a86191a82ac47d0ace41529edc07b051d4f6623d914522294f5e17f93a6a79f09dc9e7451b8f7a1edc3d090950a354f5690f8124a7a74084112425b84b6077c86253c78aaa4f1a88cc56122314f46810825ca79f07c483053aba16e4eac3e585150f4146ee0d7938c8f3f18ec3cf87a10f921ef48dd53cd899a12ba9e5c5f32131404e3c290130e194eae31f86570f964eac3e453c9890a140467151c185fa15a40f691c0a78f13942d253c58502096a9e1c53304514f062aa900ea37746ec32353bf89961e629dec557045112ce2b284b2a777118c4cd53b983ba0a3a9dbc5730a7d4ed60be85dca7673f2c7e786151f3d4ec61a786110aea43c29d7c5651ff141ee23e8567035e41ea9d6c4e522ed4eae3d090790a354ea686a80bea74f15a48315229a4521eda3b9c5710ee54e961a690f0a7470c1c84d53a18ae612f29cfc3bd07654e269c4811aa73b058c0b0539b830a0a8a1c6c739071945c623e9170871f0ef41c74ff58c023fd2109c1610156084a9ccc3650d2d4e5e30484bca72b171c2e78632a727014402984c48dd706c437586c6a6ff157c9bf539187020e3a9c7c17903794e362af84cd0bea12c20b3d0d702cd4e2e26685f50c314e2634486c685bb115c28f82dca29741243ba82410b0e069c8a544bf8ae6183425f5387875609929c2c02f02ad4e0e085815689471844251538181d202da9bfc4cd0b0d4df60fd908c9653135c594479593a225bc0d78940869b014c1a680328ee31dc43ca50e98a6614dc29e90e896b72d6c0df537b9e4e3aac21450ef8e1a0f6c23190ef0f914de614485570b5144367a2820f1a9907ce0f9910ca6ef1ddc3ba84930412161a9bac18526e14dce28c9062a6e315242f18492a6df00cc0299084a5a7132c301477383e2155c29f45418a8213243b992d28de31bc43e150fba1f6418a969c4c90c054ab609892d287bf0f7c956401d89fa00728f6c48523d9465e24291969ff318f47fc40a78a72029a88cc543223110e609a8438800b012c002503d826240f290bc133242d2a1e09c8a868657014c19547a787021e9a390c3670e414ae609592b8a41704ac9055223826e488a902c37b2409043e01b810ea4ab0a4c92a50858ae6421212cc1e504b14db6099811491af013c46b536b8266473a9b4c0d101754b2e1b092caa6cf04c4088536583a20622865c5f5219505de24081768d37120434d516383c6458a9aac1e326a948361bc920ca6870de49a151dd83c647729b1c14125d1476e0f191daa617077c98551a3838e468a915c54124554a7e292929ea473155491c522d819647128d0c1e1234146c606891b0a35b03748d650978bf6425a8acc67b22b11e662fd87988f2704a43c9478983ba1e228f4c1db24590fae02283eaa24f18348f445ed8bda449a65ac1791969243601f890ca4ab07ac17d82d8a10b18348784ff988fa3fe484240a78216029c0ab5119a23249529a0c29b268145be13c916ea6c31154809865e8a27143428991c0a6bf07840ce535d86f2167c9adc1e50a154d661b180dd0d154c362f584a6a2c7)) (q (ReplayFast.packedGroup 6 0x507e6208c1304162d02a0ec1d103aa3042a0dc5cb0b8618cc2cd8630a8331214243841106a1303e607848d185d505e2eb85c307e94cd699a82eca4df49bc5f144b1a42a0b1a248c60109610af615e8490a7d303649f45415984a31641058b58a827120c242941180fe01f4282540f83c2067a94ecc07253a2f9aa06c5d90b860a9aa05c63106f6406a9b0cc1d197a123465452a382064a8a923c63106f614128ebc483090a475a90ec52b0a66169285fc4cd13a541d60698fc982620592449c377217d12ce839907509650e962a883a4911f0f6c7e448898a9e177c266924720d113fe27e84ff010d01b60368888911b177c9b04885898e4f02251c06f00a6013403a84a280db01b444b44a387ae0eca036c887110601b4029804d076601b421583bd081a117422f8885113a183c1f1937a881b5024251406d8856116c4448897110e220c825806d0af2487444e406d8856222444b88871106116c02980510042007c0368023009a419ca04876b08e20ef41e183b5111e22343db909520862214232840d27be2274839897c911b44fc88a8893111a13cc33f9404a81341e434690390b6241a290ec55d0ade195c90e888e8f5f17d43d754078ae618349c954058ade14a41ca85a2a8070db41bb83b0a80313ac9cb52ed807e4bb29bdc04f00a610a2849c5cf26f50e6e84980ba87270e6c1c9531f80a64c7a9ffc9b108be27723bec5670ef916ce17881eb05fa15a42d9514d818e43748a6465f8bf6197a831c7b70c991a4634882dea00f121424185068cb3153c9c845b38cb2418c2d99006a0c7418c2d78658a7fb150c324523b8bfe48ea9fdc54b0bc619223bec2f906fe06bc3be8240847f07c411f53f983c6067a9dfc29d03fe0bba904c131241142ce23185fd220908fe2bd90b2847708fc11d519f813200ca88ed11d08a942b62a4919e877342b417042b1880a42741a282b107720462343c6b90d0e0164088537186064bf237dc1cf04de1bec3708697001606223bbd115030a1efc3bb9370906717dc41950f18ad643c28b7c55722dd495e0bd8202a197155c92b4acd8f7e1ef48578767277e0acc8654ab1959a040455850fda12a43f29f4c13702d6428416351b785fa197228cc65d0cb614648db53e586064ca29ebc4c9139d4f2e2b0865ca793036c9d8c0f902624bca9d5c30526514e861b7939f83c6142a926c57524994e262ca853ea707169c29483b0a6e715c414085a6a6c317d42a184cd21a549262a1938d2492191a9a7c0e1018d2c9626684c9164949562f38630a187179430390c2a4574f2c90ec3c3202947f62bc83b0a38f0db41a8427384e607540eb8618a097153c2da85af209640e28bfd06722fe196c3b185b527e947069a59382a2e746348f15135813e055a88cc47106824e7a876c461215317f484c44a58bd61292828c67d0f6941360a0808706da0ddc1d94fff8272075c8524ffd83ba05fc12281ba8dd3181c33b46c58d8a1ba48fe4ff98246047c305921e8f671ecc30145bd8c7e41dc1ed85bc855717bc1554f2781ae4b325adc5ef22692bb60fd90a894474dc487691148e1f17b438790ab0676471a436c0f70d3121961c087868dbb071c36e486389064f2240cc45f209912ce2fd84b28f1f012490e470f8ab217b40cd822b21560cec05993408e0309dc9fc46d982621a62367c5230d3b14ac132469b8c1a4e822a6c1e30545151e1a590f08a3f19f466c450f899a132c54144b5a0f21de2204c04b008e1022251c76b08e1125e2af8584892b0be450943e1a22a492496943dd860a4bf21dfc6430c1e17742148f27027e487c08f437f85262062170c1ed05b10b0630893e4857b43b432341ad864a0cfa0c6c5eb0f71061e35c91e282ef155c2b888628203143c08087c5216d0406160829305f61f24387818d03d60b8432087cb057a17842fc847b0f4204042a684b5035a1c049b987cf0d1e1d9c3e6850f26c2237c5128ae5161e4e2404a837f030e237c1fb817707c10c8e2b783b4857b0af4160c50f132a0bec0c6936108be06b42fc850f1ffa250215ec29305f617e43e5870126e61f3c34787670e96143c9b088df16162b941608af508c210bc511847108e616c41df83c5080e4ddc98e82bd039a1872160c18d0a1e2b942a981ad144a15a414982fb0f921c3c0f582e10f961c043e6877526c217e41fb83dd275a2c340d78ff9057a0b0404a82c50d9d06b632082930f960c8c23d85f90bc21e841ec818d0a9a0bec3e4870f03d60b8438093730f9e1a3c3b387cd0eee143c9b081ad08be0f6c22787870aca26942f085f912b220044e884951ffe45da0d6c50f1365061e57a8461085e288a0bbc7cd0eee1f240c3817727f6069c0d684c709462c32191c50f132a1f2483c850f26c20c8c83b89b28647143c4d2850f1392143c3e2829305f61f24387818d03d6154c2fc87cb0e024dcc83c87cd0a1e4d8424b82810aaa4eb4191903913650c8e2a981eb0c8216e4191838113a215943c344978f9241e43e6877507ba125c2dc903886470a4c17d81eb05c204042f5925511be2c342b28ff90646025434e86d90d6a1a240898171161a2d6c0d68dfd04121a6a24bc7cd0eea19041ee83810f0e15844eb43dd961e15841e193e90b0906360c6850f12510bd62b08584857f0234106923e8357116c23a418d8a1e4d840c685b10bc2) (ReplayFast.packedGroup 6 0xeac0544b7181f246f2548c483090a401ca0d850491c303640698b3e9123012c0248c30906304e409b8c6a8f1f071447087528ef7036c5b842bd99aa1dec65e42a9857a20c403b943b07de1e3c2e5852d0906149424485c302be22440428311281a169c31981a11516315c5ab8c91184608341544a8b890a4a4c54884c909ae2a2a5efc2b5252d27ae07d874e8f1f306c03b42bd80ee32ac5af8483090e48d43c742a98a6e176424185250b860614154822713e60af44f5478fa876301c5fd836516f231ec59b80d717fe1e3c0998bea8f1f2f7c5f1885517ca012460381d30072010434986b70f1e473c5e1478f90aa2f94071804d0912121c04f92a300662e8407a878f057651ac5f94bff97f631ec59b80d716f2301c1b28bdf17c6074c01c804d008214b429b8525253a169ca12822710562ffc951886d17412ffe4158b3716f22f0c94286a317fe1a5a63dcb7918f62ffe09a83ef17fd31ee02684870912010404b803301ea2de45fd8c0717be2f8c0e98c7b01ba2f9c42a8be502e6044435d86e30312081488d4c7b980e2f7c5f181d317f60d9463d804d090e12240208097006603d434c8b7898f7120c243804b18f52f7e6038beb2876172c2e183ef17fe18cc30a945b0a5a149494e85a713a920c6655883118151ae635c8112906301dc1f780771836457c5ba8bdf10612a462428a9125252f7e1d5815b02be32fc6668cd719c62d645ef8b9d0096035c07c92cd03b231c2448c483090e0cfa418c5250a5a168c4188ce311221bfa8afd43b00ed32ce2e5852d06160c443384cb1856e4a5a657c0f7195b0adc90b4c7b98f62fe2655c0770906121c86c8077017214b429a8c99076932a635280ac9933120c2438c7b86d20cfa631c13d202121b6094886c989314b429a83b4985f120c242859f2035306e241848724692ec61788648815350ec020852d0a6a175c2ec848500a61eec05483b70832043215ec5e30a920af2448cccd19be11a466b43fb9122306c1fd83fd1761306e65c8403176d2fd60278103195d2f4631585008d3f022c34f4bbda39202b25d7c5350a5a0eda5c6c36d283101de03b8b8c8dff1bfc4de4b6d809a457a58cc12b01f62c625a4c6c117792c5e2d091fe8dff120c2428b16854b166c280407780ee318c0ea81d11892516c60d407798f632ac631813300ee2ebc07b81110d760a943718cac854b03dc0238cab18c604cc01b8485090e1ad435d86c121460d4c940835719520d441fb811d056e512c617407798f632ac6318133006e013c64c82a50d762fd403b8b6d008a1a4c36f86ff18364dac0888bd101ea00540c48caf28da2d22657c489090e00f48cf46ff98f632ac5fa8c9900ee2db42ec85c3054e516c624804518c604cc01b848309120ab493281a3185e32c410286fe80ef0a9435d804f18c604cc9b5811117a203d49518077023d2fd606e80db1892517c5fa42a598f632ac37182a5195b0374068946718922db4617885583ba092c47042a598f632ac64c8c63026600dc2e5852d0a4a170c851804b009201146548c2f16da0a94042836d06de23846568cb10c66092c30a8c490b4e160c4ea42a5806e31ec6558c9918c604cc851804516da012c6549419075632b46578469009230bc42a85d9090a170c1524c9986a60d8c1ab945d195931eea06946317a203e4631813302221adc3698c7b17ea3264a298c489933516ca318bd101f2318c09981110d7a1c2c35d86e328ea1214166928f289a32cc65894370b42135c9084c7ba8be312464c8c1b28c62f4407c8c630266044435e870b0d761b8ca3a945123ca082463d51e5890612144f589ed23464794617944b1961514664c9450a3cb318c09991e49933518c5e880f918c604cc08886bd0e16120ca2d82ad189230bc81782b319320c3c6595473811a03540565463a8c6056c5fa546398c604cca3980d3019a2d245b6803d009a0e7c9518caf175e518c8f0547398c604cca398164a8eb120c24281c503b207546588c490b3e0de4282547398c651c636986b726d951be04580aca8db083c63d546b849e4372a34c0f526cd519e65584830912037406880d718922db45a491a12236306c10291a2a8cb0dbc1d8546387ee121424383fd080632b48e38ca8a8c301240e68692a8bf0c44659545da83232a2a2dc5d90b860a9c8df528f8c26120c242928f196551661a9942f2501515e0e582b70361287e09b80d9143e09baa2ac0cd01b22d92264c4cb09922752a29c0d902c9514629b85250449513ea06895a854b4084152401d8a5a14942d480ef0039502e2e58483090a170ca05862ea89b121424481dd037d4f1e0f593c6a897121424481df037d51260669447a88202f2a22c08b247d510e9559441a1aa2ef63688164974b2e945de84ad176150fe29b85d9061a4012a1ec309062942868508164a28b0f6c3029144a87350e45fc51a7a34e0d9c1b28cc2a34f469c66a543b8906121c86c543997ca12b46034c3d987a338aa1bcc1b256630ba60ecca9091a307261ecc3d095a32faa1acce3196612346125433a4de301a99ac5370bb24cd224ac495149543362968535219950c61bd942f83ca401aa16cbe704122fc2a15ca99285350a44fa50538a6e1494829542985e2292aa13cb4518f60e2c6405425966e2f9c1058be2a84708a40cf41bd83be06f2a10c1dd11c1)))) (q (q (ReplayFast.packedGroup 6 0x30c0228d7b04aa039475380df1a1a038c742807d009239e475181bb038247a40bf84b9096e39a41138ead0b4e082c0c4882a80170154006800b0012001c02b868723a506260c485831d0909567518bbb008a35ec12a8bb9075a1e9212ac0451af6012473c8ea317762ee412a82528313012473c80451af62ee45dd8ea303123ff412941898afe012473c80451af6092c0ee80e3051e087c68680451af60814003805700b64754751800b17762ee4102865504a608540c44655840a08740c4c1891cd1194e01a80451635123e9b28479a3964daa214c23704dd1006068932081271194922403d807e024c01e815f174100f6049815d012600fc02f8041065e175c2ec84830912043401e840116f22d7c07b80d1019e2fec5f391a10ea251345f19433176e2f92200c15f012500f601e8489090e2db2049c041065e175c2e1809307e906de61c82b718dd024e04980d7036e333406b803f17f603541888c4c836f01040db809301aa032c5b2839d18960c7c5d38063073e314c20183430e5e1adc8f18b7e836f06dc04980cb019210041ce831116e910062008751289a10a45b98b6f095a2d8a200c75106ee513420084298ea20ddc2e585d70b8611e431791f7073e10a223cc5a1258910060208483090a2d745b98b6316ce0adc43d8ab710f2123486781e116c106de04980d5019600fc5af8be7073e0e7401f875110aa50e46038bf91742010419785cb0bae120c2428c030852100c57e945b24dd043e1fe89ea8127024c5a58b3500be043c1fb91e11665043e020832f0b96175c2ec85d1090a170c195836d07e9024e59a8b3301ee024c2018041063e06da049cb3501262cc40878b4d01ba2cfc42a8b3d166603dc0308cad1681043e5a98093073e2cc2049cb3300820c7c59a806301a2033c5a68b3f0ea22d5c049848d28b62cea049c041066a1cac35f91e2807f018c06980cd021e024c93e8b310ea221545ab8b3d073a2d2c256803f166a01041ce8b4b063e0e7c5998b5308060b5e98b8792807f034c049810f24fa1d445ab80cd1662215459e839d169612b401f804d25460b5a01fc0410906121401f88f1091a2cea16bd39d0127043c06d80c901261dec04b885518660b5c24484832342307c8d18205016d0b5e06d80930ef6013401e809720e203d402f86e30d7604445c8414f8dca4aca049c041019a024c0a78b6f063e043c3a88b730912120c8d08b61091a00f403180c905ae013c1778377027e021c19a81dd0e462d8c39692ca85df0104197941685af03345b780cd021e1d445b980cd16ba01040878061289a2d8c96584ad0e661bb40da8b66836f017c03186ea829f043c066809306d624242d08b7481270574049409580820cbc60e84ad181d024e026803d012e41c407a810f10aa1d4424484832342015c02f806300c20324020803b0b9614b423c839f073a23840db8cbd18722f746118b2f063e2f1c0b98b9b0cee3284a2786530caa044435a86bb0e5a1b3434186e3068602540499023256610042318787091e053c16b8740836f1224087848323421d4404b839f073a23842ec85cb10aa01840648041065e14b429b8485178e19dc177944f018e08bc5e48c0f091a30749658c19095a1ccc4be86ed05f606da5e4c4831356117c4db4bc7849e031a5dbd2b30dc649e2470c10f10aa01042418485186a308465d8cdb091a12b44e1475186f230ba375d3110235045e3758118821f036406d80c90bae1764a2a88e1189a013404b803d20e2043c08b8750821f2dfc5d38bf5178e043c5d3839f18a62fd45e3804d007a025c8388b7f008214dc292846b18a231641bb813f283205ac9728c4b2236315c78c8c2925b24b2c39386ba857b07140eb81d3057905ae241848502d50a962418485054905ae2cd8bd080ef03640b5404180ee0fbc0204b97a31a4bfa5b8c0f920792d461ab90a290630d6c851404180ee306c02042bd8a6e120c292848928463042154c0e328d502a601b927e808301dca1d91a70552120c2438831015201045a88cd519962d5c93b80db17360cfc01b8369197a012c20b8693057a1adc5fa92d917b92d4603b80a900820aa4418943b234e120c2438b5118d6319c5a08b8108de036c01b833f06d2319402584170d260ffc35b8ba925b22fd45e44b5180ee02a402085cb0b8618cc15488312876469c2418487067e0da45b88bb719862e5c5a880db02ba1a6407c8bd6976f176424185c30c2a26f4235846f24e62d3465b815d17a60a9c07c8a57150a29cc21c854b07f21e9a5b8c0770906121c2e1833f06d250ec2e586330552012c65c8cb708de2dc25d9c0f90d3102a605481d703b2074c620945b182502a663781d503a2315ca2d8c228083010415480d300ee50ec8d380a9255a2e6a054c077287602a402082a901a600d441891a719324c6c63240a98082172c2e1863301522dc45cb40a980820aa42e585c30c6620c403b943b234e32640548b718c2a26f2054c0a919710106154883100ee50ec8d3848519a249dc939804118d607640548cb90f7610649058bb68153076415480d3006a012c93f4041855201dca1d927724e6334406980351062469c020846f18ce07640548b71196e012c34986b70a5a14d48f18bb3009e4a8c1da4b71855201dc24287bb0832482c5d940a9855201dca1d8cd101a602ac5e98b71196e) (q (ReplayFast.packedGroup 6 0x221441940fd88c203f432b87b7234903f63a385df0be610bc2308409080e440c20286570cb611cc238850d0a2a04ac1ab80db0c8e1b6c3de82b901fa1d9c94b81191066186c71a86c703b24a9a501c5df111e0f8c2f983d916c2266a0a5c0fb02560b440a58164892b125417d82ff14053a5e1558299037539e607b929a9cd3032c9424e4381ae4bfa6f7c5f308be195a6bdc2ed2432176414f8c589a53120c2f285dc8d8b117c32f865b0cba1d8c8c0411783921b1435780bd001e004408b41678196059c9164ac385fa46523c5c31503c20aaa3b7c60909ce179431742db8b760b6a32fc45f0f9e462c32f87c10cb619743b785af0a1a191c562465f88be1f3c9e587c10cbe34a46bd865b0cba16bc28686470f162b0a6bdc45f0f9e4612694c45f0f9e1dba686c6090ad613ac1a0862d0856101232fc45f0f9e1dbc22f87cf0cba1f3c3e0845f0a1a197c8be865a8cbf117c3e7865f157d1e2e3c58aa88cbf159432f4cd783b64e3a66ad2d7016d33461bc83d690cb18fc4324ccb856e2c62661c16f02da13fa65dc4f30b4532e63038630995b0a7c5ff4cab81d20a3a12fc25f26ad326618183168d9304b415a8bc90d9240ba449c0d916311f663ec889298f71f649514c6b8fb24cd227fc7d909fd319e3ec931e98cb1f64826470f8fb21c3a62cc7d922cd31463ec93a4989b1f649ef434d8fb20d32625c7d926dd235e3ec88d6986b1f6499b4c338fb24d02327c7d90c9d063e3ec818e98631f648884c2f8fb2443a614c7d9232d307e3ec907c908b1f644224c1d8fb2405a60dc7d9219d303e3ec90bc97ff1f6484443e58fb20f9227ec7d920e10a6e3ec902680671f6401940878fb2021a00cc5ef061e44f45ad82a30b9e0a6c2f4862f0282078c27e816f0032055a5fcc20d173d2fd610682091a512fce6a3820b1e852b362a485e1222a2b348434bd784c64b125e9c5d70b9a174c2e293d497a31f641bb90b4979304b408c4b5180962d42214c0cf08512f1e2ed9092977b117c8bf4b678bc62d9a5b2c53b16c92bb63228aec880301142004a9186f22a425d8c55117612ee62ef9248976f0d5498440578496015a005c20f00152e9e03f91d6847f0c1411f486d860a21b25b9c5ef223d0156023805496db17bc8ee4b678c764f6228dc63f0a352d9629590e887bf18fc1ef4b638c224932053c535014d2d8622f910490db07c485843338fb20dec0f290ce815f4da4236816680270e2c19986a3015e001c009886c96a3036c5a84b5f825203dc201834324e12d76029804f0c1610fc5a6c3e308492d2e291852907692d060e490c108512cf62df85c508492cd608087e8891f04e409b861a82e705cc24743af875e4fca599c40f227520861d7933089db13b44104b31841a51ca358c13328e240ea1a1c6b10e4e02ec0098342965f0c7c1aa8334963700d406b8694962f00d4065868a95fb034c06d8d5293d701fc03e850891eb0ddc58b48f1806e00d467948e18bee10bc91e48af878641dc22e90950ed24fda08dc12f0235229e3ec808703ca18ba43dc7d90c9e18ba05fc0d1017d21e615a9298854f17bc15182a703c205f40cf486d80760e2c1ae90ea906b177c83648038cf618ba3ecc8030fb120b630392509057022c872477d83da1df2414c5f70b79209679c8d3f041e3dfa2b5c56b2801205684c87fba0b64f723bdcdef1c7a11bc72147738ac2161a3a0c04710d91bee2f190688dd719fc31646e9870243ba343c047212119562da90988b2b083479a45938c1a4eaa1d6c5db07e90dbe0e98361241509c609b8e1c84ab183489541ad8bbe493a0c4c551278d05fe04580cb177a471202cc051009a14f4298826480af038c9dc405582fe3a8c02a85550caa015c75380491cf20dbc0bf80550aaa243473480591a1a0e2c40a88a70416123474285951d59015e0248e7906de05fc02a8555121a39a402c8d0d1d460dac2cc8593035a3a147568ea1041612344124055808a35ec751825500aa3ab40c4827080ab015c1b780591a1a01540bf80451af6012473c81df0932126c7508e69071620541058e8501c60a3a138c05706de0164686817f105622bc1c58ea1094239a41078e9680af0dbc02c8d0d009239e4751890d04e239a4756818911ea22bc2468057035a3a821b7c0591a1a05fc0248e791d46155c2ac82711d5a0dbc1b580571d4e0624457436f82fe15640228d7b1d4606b475082551d46012473c817f0aae15641388ead00b234340c4838b115d01660bf80451af6012473c8ea3073a3a9c02c82210aae156473482711d5a062434388f484e3077c1b784b70a090166022911b1af5015e1b583691d4e0e2c7504055808a35ec0248e7904963a14117805500ae016402e83ad204239a413882050df509c60248e79075a408473480451af6092c742827104123a5a138c271075a01146bd80491cf2095c0bf85231d4620a441586eb106a19dc374860f105a24042668eac8dd7012402584b284e3012473c83ad204239a40228d7b04963a14117817f0a52001c02b805b17762ee42bf8773223634341058270875b012473c80451af6092c742817f0a523a8c5dd8bb9096e3ab41d687730aaa243488d8e691a1a082c4128687891a195675084b986d206b21d6cea3009239e425b8ead008a35ec1258e850ff6160c12ac39d1d4d05fe0228d7b04aa) (ReplayFast.packedGroup 6 0x4cf49684a3f808e3fc405d80010d150c9e09c86ca849b05e41268375093e243419393f0947303dc9364a2d87fe03dc21c4a29a3d2077c74b48cf81024f6a275c029119d06fe0c081be86570cac2758350944f363477282371de1289609981371b7d288699783f4943b11bc7204a0381c6021a500ca0119fa03547064a0181ae037467b49ff856a40324fcc2b72019238e233882d8af220b23fdc70d0ff6270246fc49f246d233e01382a0919b01440ef80868e8f2fd43a348b5916a117c2308a5c916b29ac2318a5e907b29fc53b845d14d11fee9dd89a88b2b1654104820f1a7516562ca8d2a8f4f3fbc7f5479d841e1e3624689208f0b01fc042828e8e933b1476885831da91d1e7a0820b1a891c3638689b508ba269a386c46108be2662379c46d08d63fa2375c9c113b20f0c4cb461d928a0bfc496460b8c162b4455a82f91451182e3058a1d05fe2a6a305c2fd05f6285a2dec60b0aba16f42ae895c8c1724c450085c585f6250a2dec2ff1309157617e82f912e113ae01780310541135628885b108a112be14c819e892f1174419858327ed124e197804087f317dc82c876722e212bc1fc861688af178438f8493030a0aaa1f6c339088e0fd217ace01061e377a15cc6070de642e4923862e852b182c7fc84450c65064e041913682272d2c2d440fd8bc6413a00bc0fd002e102453f4017852a044c00b819301fa176c1ec82b915ce2a94563845d0526296c89e8af30bbe2d9c28d8aef176242ac4fc42b9852a153c0898017032603f41f685db0572115c24b913d05ea2c4a24bc54f0226005c0c980fd07da175c2e685d307b2171453b8a3f14962a4c22e907705260f0c3b09095028e2d9c3d387750ed250a454480ab08ea15640b1900f02c2131c8e0855d0b09115e24b913d048629dc51f8a4b15120a4c22b44978a9e2c4c54b82f595ae41dc3b187c105e9115e23d85e30b790bd688a864d164e0bc485589fe857344fc3db909520ee40c453b429581fa176c8188a98829315141e18496822703f408989de828f153c91890768227044c00b80fd136a265c83b87630f8244fc4ee916112b5044e07e89c0802f03f41f18aab01fa0f8c57b8add0702234446688cf160a064c3c683e907da176c1ec8a6905ea1ef43db909508ae05146178acb05720a54149814702921e8423d847f0d12005c35d872b02262e2c5ca840586be0cd215cc5df05710bd61f185db227e0ae689e8b02832703f41f185db05720bd40c98af714ee17dc89e8b1285eb29fc57d85f70c390ae65828a990bee44f459541938bb60f8c07e819314b62b742fb913d15e5064e07e83e3209611745348193160617e455541938bb644f207ec3e3080a102437580fd0bfa29342758a5c81fb1014375840901fa0fa41f683e30b9a0f642e2819309aa2974527846105ea29b42f191150e1a1ef43db8a710e96140c83982b914dd0bd62a7824314e243b41e187cd0eea0bd426386328dd3279c1788a4289ab17141ec83e307da03f420284090dd6064c5b085e312921e7426a8a630486298226ac3d9080a1bac22f8b610bc617141f183ed01fa10240c985db0dd21e7483394090aca15a432d874905ee135454182b9150113561218a0d2136292485b8a38832729945398a5709aa1ba43ce85e30aca2754542819315191c363fd90ec8dd7102420280fd07da0f8c1ec89bd14be29ac52890b30dd2178c2b08a79048629ea30ed13d137914562b286e889d7117c82544d588be441440c904b15b110262ed9030880f4e4c47f440587b20f8c2e285db01fa1014204840715e244f452c440988c2117c57a44078b8a0f641f180fd080a101c20490390ec61f3c4eb908121da2aa2204caf511be238c58785fd0a8a0f0c2b090990f9a1f3c3ba868f0b120bd423a847101b2075c1b381392149101e2e283d907c603f420284070ec64fd4588867f14ea0fa42e685e8880f0fa41f185cd0b8a1f3c20485fd21ee101a204c7cf20e62c042048afe880f41cc1f485cd0b8a101c5888b0d081313ac37544078bfa196c17b865720e6176c1ec85c50ef21d7c3a584070cfe343431a909b12fa42dc55f44078bfa196c17b86570ad2176c516909b15aa42dc5624405937a2be45848aeb0bfa280c1c087470ebe1d8c3a587cf21de41cc2b08b1d163e0ae633f8d0c832713949e040fd81fa0f642ed83e30572280c2f983e907da1c343e687cb0f921f3c857874b0ece41e43478747085e11cc2388405080e10241de80db06820d5c095851503261e1481c88b5144220f426a90970c3928869c684cd199618720c9c42f0b8a2b949158b0f032620cc26384cb27822c2a0c9c56f11ca0f9c2eb85d30b8a17845858a750aaa12a40c98bff18b20f9405083b4940711842318b088a2b17cc3a3842f08e611c4202840701b61452442c12b02c91d1e584903915d51c362f987471612118c386865b0ad20bdc513909b159e040455947478be6118432b865b0ad20bdc3a38a2521362ac23a3c5f308c2195c28b9073085e43f422887690ebe11cc238874b01b63f0c203851586ae04ac0b286d10da61cb435b834523c60c7c71a42b995ea2b6c57c93f50ec61f3c32f8def05ee15a4510909b1592040455440fd8f1a0f8c501899907d20fb41ec85c5057226a42ef85f301f90ae62ef87cb0f921d9c346911520d24f7456f8ae115c6))) (q (q (ReplayFast.packedGroup 6 0x4c3c5ad85ef162a047c14a808300f60f5c0ab8e4100561a0450f86672695005600a81fd1dfe387c06c8709826210a6978811483fb00540ea81fd113604b421487090962478c15b86b71dd21b4ca2947099c0a37c46ed82b7112510a60ea815d085212c48f182b70d6e3ba469886d320e910a6096804703aa15fc7028df11c5228e467f82b701b2083401a902f257e1c241a983c90dfa38fc21483d701ca35b251cc1d51c0a37c415b93e8913707f400a857f113628e2567c90920522b261bb83f4947305840ea90310b9e4c3c13385ef06260c6c51c8133022a1af435b870b0da60b3430984b90d0219a4333928d1592013c5624ac99afa488c7324ac5823e064c61a83b6947338146e88df11bb604dc51c8a9d8c66112421f8120947337c406c826709724a346b682372885226e0fe801503aa099c2bf889b0266045435e86b70e161b4c166861302ba40c42ed85d90b9e1754151930f16b617bc189831b0d02199c0ab91c10056287c73290751a1d287e95d811f229e020c99f489ba61e2d6c7028dd11be238a402480d9026e047c755808300f639140ae83d702ae33fc71f809f006a08341b18b411ad907f600a81d50546099c2bf91e903fa04b444d91e30d7a1c2c16686130971226e096822f1be2036450f815d1136376c12b94431ad9287e714822f03aa33fc1068a1e83fb005481882a323d2075498781fd0266045435e870b059a184c133857f097121f620c812489730c4c18d83050d0107f68f4822f196a173c81084bd00a2176c2ec85d51ba221f48a78325097230cc25081fd25ae28e200ac83d002928e60ea8e2919fe35b41069444913738bc6ed889981f61b2241ec05102de05b481882a32042173c2ed8cb503b612f40438c6706d2453a2e9c08d14dd00562e980151c3e3d6c41e8fa5061e3ee241ec2bb252d00562e982671562005425882b5056e3d941878f72802b174c70280151c5e0c3c7264015825a0adc81787030dce08d4a2b80150d91174e2e98dd10f2304f435cd30f023d1a8e35c86a2896304cc25845d382da4c3c08f8e7b1d623a4418792e105663a7215fcdf10e823992004c79100120afc2368b92857f2e64004c791001231b42368c68801320f42e9800882a304c40a840098f222b1415f8acf199211bc66980db026200dc0b292f30daa002407b8a931776337431586ea907b1e4456283f7107a33242378cd308222eec07b8131233120f61fb813108d611b46628411176a28e407b919a8f232b1415f8acf0c8617545fe8c0515921e4406b8b3902ba2f145bd903117da4dac35a86c1107a0fdc2088793174520f645a883c8f2330143218791174610443fd47918f222ff444c835d07de2fda44cc74116f51e463218bed03aa07645f484b318111c3622583f7255d1bae1b684110a7704fc22544b38b3a18ac34042bf8a760c4418782bf191a056c0af84b2857f0afc2e9c6430ff514ee15f86430ff63382293c16f010d12ce5aa8c5518da2f6c5cc8c9f041a04cc38e42bf89660bdc29c852f07620d0488582bf0a4e0c3c18585a90a76338462d845f135a26bc2c187908a77190c2ea853b0a4e191464b815f20622b4a259c5390a5e0edc07083b10692174c2e4937b057e12cc44c846911361c342118141010e2a7432186ea95a708a4a154a9d81c2190c2ea853b0a5e149c322828b0b4e4bb4466825d05560894a158c770c8619142de489b8c8619144c24899896614e429783b701c20ec41a482bf0c86149c3228c9f15aa3384636831111321a042d38a9d056a0acc5dd8c37027a233244ccce1062231540ea80dd0c86191444d88990ba61724309867f15a60f242c18cdd0c56334c211813b027a410446682b3186d2b5664f8c8d05a2056c5ed44b38a7214bc1d8834122160afc56a8c9f15ae0bf417d8ce115b2069c259896895b314ec297892f0622097256bcc9f0c8a25f42598c6d0566257256ac3f70c8a11a422f89770e1a2b545d692af17112b56322897705f6258a386c411193a318c5ec82d1190d0afe15f8bb50e1a056c5ea470d999e19141878c9b18d2320c16882b512b90afe2e985c91992190c386937b0a7214bc09e811f004e040c5ea8ad101c2031c11783b108220d2466292e5183e0714627815f236a0afc5a74ad18a7214bc1db4acf999e30342368ce09597190c23346a986ba0c7c3544ac9980a11a46004ac7a1aa4be2562c52f0a720ec255fc21b27012ad602480451b052ac65588ab503ae07247ad4ab595623d340e68f7a9563072c0ec81d51ea52aae0e681d91dc12aa677481cb1dfd2a960bc816895370d7404586a8953347e45974415882a2f4a54bc13f18cd2a4e0ec9398951b07441664a8984962a160ee81ba8233074415a92b90e061c1436086df2522046238ed1cf05a21af438e82f295073de47d685831f6929ee14f8bc694f318442124a7788be45a46f74a738aea19148028c290b9e4e4a538c301220e2bb492f8cac822f08dc08b4a6fa2e602b2536c1330d3129a61968c3294cb0d740094825904a22de45b8bf293f338846b78ddd1ba6381c09689f89007173c2e3880294c70dc41eb4a61865a00ca33cc6792185297680c850305260bec91d45b38aa216ca52dc3e3087a0fd23ecc04d0fb129461b891fe82f705ec0ce4a4f826a04e409d8de2949b14bc29c83b4949700dc93d4a43893e) (ReplayFast.packedGroup 6 0x35d46cd8d9d0d8221e25c5cb3916812e260ec874096f7478c08a81351d052d560ec8012821f383c6eb8dc31c2638441b3810e969f07841514b41a3c604540998e7e96732b1c35a4b2b99ee33a469e8d391a0e03445874b2796562c9c6814b2b8196035c6c04b279a2632c468b4b1f963e034c06d8d38963f347406b8ef0963b2c7458f80d701a2339a58fcd230196363258ec0d301b603346764b139eea0ad47c04b119de23bcc72c8b0f86ca1d02549c045006e34147328e5b245a04cc54986ae961b36946bc88791b592c2e67e8b098116511a582c1d915cd2c0e01b8d871b1a35c46c88133008e478c0ec836522512bd66918e61245a479c8f14af1826e04ac6e24ae3819a36da569d1b1235a367a534d06f267528a62ba921a94033afc7618ebb1bae3b047278d150092072c07b8f2691030acc94b4015881200522bbc8810bc646e2135c04d074e0eac5344015802a15dc5148ae315ea18dc9878af108920484309857f0546078c1bd82670bde0c6c293804d02be056c44c826b04ce01845008ae715a509ae309804d13f21f5c134826b15ce2bfa580ce1b1a82369451c8e8c95ff38847498d431472369a2bbcae315ea18dc8188af10afe005415181e30b9e0dec13385ef063622ec293804d00a615dc282849f02be119c3fd889915f12bee15b92e095f33f747f28dbb1fd6355c18f8a9a8aef15dc9c94af58afe005457882a303c60dec5ad8ae304ce142457a8af78a4e501ca1e4af5854615fc00a81e315e20dec28490310b9e2b8c13385772726149e18d81410a4d2bc657185ef15e218c4579c5cf20612bc6204857f002a453c8ed82a295df15e49a54aed8c8615cc9a58c4a95cf04cc90a82cc95c72d6c57180150bde15fc81882a30baa173c2ec81e315ce0dec315850b0a121a0424d8573238205840a0816f15c12b9e00a82a32062176c0f1930f16b62b8c8a792d1004a00ac575816f15cd2bae1ba808702da2b9e0ab8160819f033c6c64ae18a12501c043434da0624c3c15185d50bb20a640f1815f15c20dec31586810a16142418983050ae6066c24d908519aa4b5c1a6826295cb00946144ae3802a099c2bf9031261e0a8c2ea85cf0bb20a640f1815f15c60dec315850b0a121a040cd849b06260c142b98a2925ae3354626826295c715fc00a8ae1854640c42ed85d503c60a64987914f093e0dd49688a430a0a009410c822118512b7e2ad8cd4892717bc8a784930bb92b760298369010d189e67e8dcd1c6600d4023812b0c4d2b6e0228d768f1b082c3c64ad7a7521b4208ec0f702392b162e687b5002d28e60458a6e8037039404f90dd14c60c1c00d8156913f04d40948e628d47510405d4257825604e46e741fd9ada022c67f40158bde15fc00a858304ae07f40ad815f2062176c44c8e1b1d8e35047ce80f90d462cc20fec257002a160c0fe8e1b1df604c408a86b70da6227c0b241fd84ae15fc51c81fd1e02388456c8d4283fb15fc51c8257158a00542c1826703fa108e0b0930f08464b140728eab15ae2b646c391eb1cb52b66098920720e92b5e68f8d0915ab04c497a4423862640c42ed85cf05464c3c0c98b5b0bde18cc8a784b90d020dc453191e90af219a407284bf023e055c211838683fb28e40b08ac503ae099c6f18313147233e401a81fd1b8a011c0958ad507de189c70c4ad59b8a04ac0238e1d06ce4292418c04b10612b4e06780d519d52b261fe92ae958b036406a8d1e8c4318cc59b882b0c422a7251cc5ef08122b3a415cd051a421b261b0874084db0394531425784ae00540eb858304ce17bc2bf90310546176c3648133022a12c435e870b059a184c266800d019209b451c8791107a20ac50f4a39863612e434091e9097e24ea006c133022a1af438582cd09ba185426b86130d761ca435b803705464c3c2bf822d21465184006833514721e4441e8e7707de39c251cc4b923d2395c7558ee6943f287c15a82b71ec60c3c7b64a1f9cea3aa4159830f1d351b2681885db04ae00542c182670afe287c56286c9019228e45004ac5a062176c2f7831b1c8222660b7882b87ae298c56446c9a062176c50f882b02c205bc3c8830f0d92226451cd2c5147122666ec88991c5906663ee819906a64afa364c16f1b9a1b2451cc3d706e2453a50fc5ef02be2b3c6f5482b84ce075c0ad815d1bd60c4c6f28cf311e207f41068dbf008e04b44498ded07de4b146f480e506c220ac6af489386ce4a220ccc7dd0fc24afc04384d90332259a3a4c2b5056e0bd2364d2c51b99095e09b80d902c600540eb85830bde15fc81882a30bb61d24116889302c22b3c6ec80fb19961b240b28e031c5a1b448f490d5045e095c9558d6a845b04543a086bd09ba08b2449d30f16b6057402380d903ae055c044809f026e059436886d521aa1c1c05d82c7059a339426e803526ed1d2681885db026e03640b180150b06099c2f7857f1126058456787491b9a287c72847498afe17bc81885db02c60584567813711361d247208a1f81f24bca44dc5ef261e40c42e78a9d009e05843408313097219a4333928d1589224e09b80d9085240c42e782a3261e00540eb858316b615fc8b681fd1b8e0574678820d112637040288cb5204247a425e822f069648fc0448c329127055c044809f247e08dc6ad4295a1a2001c05641fda062176c2ec85d50546)) (q (ReplayFast.packedGroup 6 0x5fe2bf8015000e059c81885cf0baa0a8ca068b5b0bde0c6c189816102fe0dec0f1862b0a161a0424d8667238105fe00a857f000e059c58f930f1d562ff415183ef161202c45ea91e9168218849048ab10d760f243298b9482cf0a8c1f7815f02ba2b4c18d834d178e226c05891e915621c247098e0b1b860d9401d931c81630c4c25c83050c2610fc3fd84671f2a3de45828e10800f15fc94a8006803f035c06d8d26800f2d3c1f783e90afe503481885d50b9e0a64003801f009a2a24058815f06161e441998c1b087a059c05ec7fb08ce02f47f541678e2219cc3388523104102f63fd846711023edc7f98eaf1c96035c09981d9045902c607182a3281a2d3c18b824f0552059c14780b302c1007e5a783ef0afe007c0b6816f0616319c058837b06662334129828f0bda28a428240b1817a007c3c8830b02b6057c0b7800720620a641518b4f07de15fc41e80b1051e081415c8d011c5a35ac701823d02fd0ae615c8b0102662e2408a91d90d761b0c352946f16190ae602f8b27022a1ad435d86c10d4a2c347348d490e3a351205ec01f02da2d3c0b78c670616057c00383ef0bde15fc05e837b0666094c14785ed0a160ae421f88e30ff62be2129c05926ad02f600f816d169e05bc63387910616056c0af800720620a6415183ef0afe20f4058828f040a02f44fc80bd006e2e8c26d40bd81ae2202058c2770d9e217200fc00720620a642e785d516b64c3ca0683ef062e02f40b080b104a60dec00f44b381164da200fc2a3169e15fc0ab83090056007c18e8309054617bc3bf8c1d054e126c19bc57923810c76285850909362bb2129c2a3281a17bc13b8251054e126c8e040b19d562c749f780b104a6340457893ef1c8238847268e3b1c0e072c5e24253963a1c22058cb1d11e237cc31081150d6e02c205ed3ef02ba3aac05e81fd13f21c240fec0db15c502f67338df31e0232c47754007a0620a642e785d505464c3ca068b5b169e17bc2bf8311061a02f40b09135000d059e0268c3301c61754147821d042a01fe61a82530659001e188857f0bde2d3ca0682a3206217542e78299061a02f40b0930f16b60fbc0038287033e01fc42e81670a462a7496a86770d0101fe03f862b103a12cc24d85732381059e143819f091609fc0dd8311163a059c5aa8af117d2059436886d321aa1c9497c8d6b066e35a20b3c311163a00dc31081150d6e1c2405840c183962b9a058cf13156a052c3494007862215fc2f78b4f281a0a8c81885d50b9e0a6418680bd163a05841f780b1000e0dec315881d0966142c2b98ae1280e122c2f6849b2696049c1478c33045e0c74060816702ca1b4436990d50e4a07f46b58bf71ad107f69168b0b17ee33ea0b3cdeb19e637a454d8d5e81832c7408a87090d6a1aec86a8729018236345fb8d8a81832bd49168bf71a4102c6027813f230610f40434007862215fc2f78b4f281a0a8c81885d50b9e0a6418680bd163a0fbc26180b106a6111c34090f501822d545f48af1006a40ec0b386d3045e434414782050bda02b400381fd09a24292060c311163a0304310c133026204a472d44c3862215fc2f78b4f281a0a8c81885d50b9e0a6418680bd163a0fbc09384490d02130c5aa8be92076059c36986d7045e434446781bb040a17b425f80ad000e07f404584d11ad64c846b444c3824e0c4458e80c198021c2402281150d6e00dc7898693018206ec0a5caab155103061178a9281632c742bf80c116aa2fa4578816502ce1b4c11790d1051e0814056808b1ad602c46b440c198ce2c742bf8709144a3c445818a93045e0a3c1028a390c422ce43868d04817b0fbc0ae821b23422afc88d80e9051e022404e809b017a0dec315881d0966126c9db40bd845e217429182652042130c6338a97024e030405e89ff1aba357c6ad8d650296359a4ffc6a31baa378c6df89ff1bcd02f608a86b521aa02f4600c709160503060608c011abe036c6b54c01819a03446f540c1822a1ad486a86c10182300406d8b0c980336246b888791b0d2ff668e870919ed2fde1ae833497eb3e3c7be8f891c2a34fc762936b01ae0e2c5cb46c99c1a3e347c28f750d923a0257fc12d0025136e1f58aff0266045435d86a5214607645fa44d189be136c2688b2097eb35640588fde971335446a786c91a1528e66f58d23160628e47304a03809a280a310cf1316aa289431086bb0d4a02c478a8e5f17123be219bc35d07160cda5eace0d1c2633dc7048bd51c152fce01b83650e8251847364bed9f1a0d847c24b09963e3bc47778f131dda37847918b091a392f1e7788eef1dda37847918eb31b0a04cc9b584010d752c26099801282cf059c5848d6a82cf059c6b18d69178e35b20b3c1670786470a5f4caf119f233ec6788cff03b200ec5edc36125bd1b260ec86c8944b478c08a8a251cb52f6686a922c8c43349468f81d90c412a4e57a8a9323c61d0459c8d2503b2347a5eac137178f07645e2c36100252d566f58f131bc636fc6798df11bd204b45aa4bbb87461a6a50dc5c514352ed60ca82a2961f2b9c7bd8f75161e39fa5d8ccf715ce34d2164c2b705912c3e06b8b0e975b32c47a74ba397463fb41ad8fe097470d941ab8fe6910334046a18d4d1a6622046884b99802a2cac41e8ab0972b367c6d08b0f1ae92e4e06580d71b3d2e2e5a08b8b0d6a) (ReplayFast.packedGroup 6 0x5fc02f80f3021d05fe1de8f13057e2d54310882b0e82004c72f410f9a363b6406b801281e7035c1e583c71a4a34842468ae880ff07440ec8eda804b46fc0f093b52605006e02881dd010d005600a8e1f03a637d200ac1d103b237e2006c57f0bde0054003807f004a003400d81990f223e4c70a8f8f1dea036c079401b801a009402680070afe1e4400d80170d02453c89e817f261e0a8c2ea85cf05324e5404b911b044208640ca849f045a30a4282401b804a01fc2bf801b04ae05fa00dc00722b10036012807f000e00542f7857f00360664087815f02b6003400b914f04e23e4c70a8e891f1e34fc762836316f6035c04687410d7629bc0e286a5040a20947218a4307863e6426f89bc84e3184c7c98e151d123e3c1b180f7145a10e47c583fd07563e5a006c01b00fe005470a857f0bde001c012801b0332005403f8f8f002a01fc00d857f0bde001c0128199021e057c0fc827102c640c418a82a30bb60c148a791e923b60032138c0d71a7d06660728a63073e2b141fa410f8036009403f8007002a3e4c77a8e151d123e3c1b1846f01ee40ac1fe83ff1f2e0eac7c5401b804a001c2f7857f021e0ae40728a63073e0fd42e69139061e17bc003857f004a01fc08782b901ca298c1fa839f0b9a44e400d8270821f1a040cc903102fe173c08742b980fe001c00a857f0cf60ae40b1815f02b60c3c81882a30bb6453c8ed883d1562280418e8e0d1eea03e450f9216863b01fc003801509b600347078cf71b8638247098035008e04bc058400d80fe2ac4003801516f61adc0068363026a1d045f98e86801b01fc00380151eee00347c842b9804a01fc2bf827102ba05fe5ad930f02fd09c633d816104af12e4946410f809a037c087911a845b17bc24983ed1865043e2f790310546050c31985db032a429c8a74025804a1e4408741f9a27a173c2f4410f821e00940af807f000e005470a8da3045a34fa087c025000e15fc0cc8791021d066600b8681229e05b40b7903105464e542a691df25a1043e012815f02c601fc00380150bde15fc187816d02de19ec81882a30bb6453c44c91db107a2e640878ab11716383c7048d611b86384c09d8749008a0662087c06117262caa012c5ef000e07e42bf8025032640a4087901102c1043e2bf802500fe001c00a8a63019240a4087870919ee358412b808b0d4508b659c8b7a804b001c01285ef03f310241fa410f9a3a378444f81f8804b005403f8007004a2b4c7c98ef51f1e3854079c46f2411009603f80070afe043c079822d0d022d6c818930f05464e5496881e3004a00ac5754251860a47a4151422d80fe0c4c08781610bde198c33486670606029c1db41f99bc2361459c8114821f005403f80070afe05740878681069a4e54818410f8cf62b4c1a682a3062612e444d91e90cd20ae43848e0f1c1a11bc08741678de61e9a05ec52b03f207c442e407f800e17bc2bf807f02be03b45a790310546173c2ed914f113205b418583110f222b74318842523b620f48a080bc829704cc09a8fb280ff2d6c00385ef0afe50345a79031261e0a8c2e785db0532453c528816702c244d458e82510c62476c0a58d011be600d403f83eb1c9a391c0588e2082974fbc384822d156a052c78f80a884a315fc003940d169e40c415182990bb6453c0b38b5b261e05842ea85ef04a2402410e821504e20dd49688ae5203509c62e785d50afe4e5419b868084a3001c5ad8b4f2062176c8a7857f281a0a8c14c816702c2067c521833b272a1a041518299169e067c250857f0baa5034128828f00de2bbc61942518b9e17542f7857b238108b652781331df9059e2ea80e9043646841478a4309424e5466a82510af61a0418b40b183b2224a03fca4f04e1001e2bf807f06ee0f5c037807d0bde0fa4567889902c2001ca069031261e0a8c2938299016218ac28484b90d020c741a59084816300542bf85ef07d201fc5678899000e0ddc1eb80c9261e3aac5fe803505460fbc05891e91562059c7098de11c16370c5788bda82cf001c2bf80150bde0fa403f8899159e0ddc1eb80c917fa2b642bf85ef07d201fc567837707ae032444c806f000e01f429384230546005405891e915620034779407f800e00540b3822d00fe38345ad930f1eea05fc0998791022a3a0435a86c110f23e041878f8e8573378476f8ef3039a2c42116c07f02ce01345ad930f054605fc0b6816f045a0dec0f18086845b001c0b3807f16b64c3c0bf815b07de00545fa800702ce01fc5ad930f02fe20f4558879102de05b40b1804d07de00542bf830f09b60ae4116808706a615cc2618cf68ae7001c00a87411d0e003473f42b98d020ae43098bb0845b021411644db81ae0f2c1e38d351a5e34dc1598a9e82ff44d40b0407f82ce0fbc1f4911b012e0134a069031054630cc11082190baa013403f4167800e00540b38d9f1c1a0fbc7ba8133022a1adc369817f1a722e4c26d816d02de1e443648e8106f623345d644db9c1a1c24778417f82be488c7784167800e0fbc00a857f0546059c0bf816d02de056c26d81e317ea0dec3158ae10d01136e0bf815b0afe0054003816707de2fd40bf857f002a001c0b387911732035c41e8ab102da0fbc18782b9045a0d4c5c584c39c12382c57f8dc285731a04309843f161e238c3fd8e10845b40c440192fd0895))))) (q (q (q (ReplayFast.packedGroup 6 0xa6671f92e11f5d091e70684b11ee908b609890a4819f00cc1f2832c8027033c5998012833318ac9834119a60a4c0a067c0130cf61bac06786670afe0fc41f4913b077e10f429a80f3a44a47f2067c013027e4bf409140a7964a2ca4591409f813e09a449084d713e1027e50484d7141d017e4be8a471fea290202dc1311765009609b82ca802715fc00686430cf6017c009805b0cd219841f783f107d2058418991bf03c200942ee810b0d560dec24d850902fa43e4a038215185101fe014822c80b7016c89383ef002619ec1f6831307e215fc006807f03c24c0c014802d24be055a03fc37b213d01f601b803b006a33ea02dc6630cce0fbc009805f0cf6190c006857f07e20fa4181830502c20d34053805b00fa0dec9cf407d8c86005403e90dd076d016e1bb92c5244a01f49d08015a6061aac2114013802a19ec2bf83c7002a1994330866900be19ec2bf83f107de0c4c009837b103a020489284a90a56016c20584b7270e1bca02dc3ef07e212a429491250afe131402b83b4802700340b083f107d20fbc1898643013e01fc25c930d019e0eac02d857308522fa40b284010dae189c1b280130ca635a2067c5730626190c2bf869b019e1cec1d382770496156c0ca824728b21d4c54580a91735033e25c80f300b7016c03480ce81e715cc25c816508021b4c36a86b723e60a6408a80471b9501fe2bf811908160ca41d5807f01024b0c89284a90d3a1bca03fd30d01e62d5477d807f033104662bf811906f6207404084c5224a12a402b8b4a82334c34079869b16aa04640cc409f807a2c742ee810b009a027c1d59135053a0e9c530449380962b6a1e3c46517ad0f0631084931b7d02061bd850b21e60204194436f89ae27f215fc4db078d0a6626882bf0d2d00561b7805f0cf615fc1e091270a020fbc18988f5099e15cc26c829901b6059436986b7022a005471c8a6519fd0a6614c8e3f0d623542200c573163a059436986d70d6e045400a8e3f080238e226cd12705e9133e0798f0d1df639845ef8dea897300dc01c803519e91286015938487db017c0b0438587660db41c243c18cc6199c1b7805f0cf6190c006857f061a0c0c11183c0879301041118b3f188a315c3ce8c10878305841f8855b238212142808a8b16ae2e6c56c8c0686df15fc33d836f07de449c2f5930d09524814291913286df017c00686630c860c0c1a6c5eb090648042f5848302c20cde085827085eb0bd44e384cd13850ca61b6904480bf057402f42bf89b213742678b20819f15cc8528165240e005202fc0cf0cd20c4c2bf805f06ee242208bc1171f423a6c15b8f62850b2aec55b888d1571045e08b8e8d056639d208bc2b505763d6204dc2b505763b8202fc05f223609dc946405f8afe003433d83ef019e19a433283f10136198402f409b81d2190ca1f82eb200209bc56f405f87d20fc4006857f0136119413786f3040a086c10b821f050a45d408b871d0ae6017c0b286d30d6e1ca46b58dd9011e27fa08bcdf706de0f0408b857301b6059436986b7022a00548528047008a356a08bc1170c8650cc29f83a30d36046415f82f589ae4f5a137c0e904ae00a4059935f0f0a233c26f84a684af4e0455f91248137190c13b827b2702026c13292670bd1033e0ae80ce8407080c116c02d02ad04662bf850100fe134477f41178796253a02fc05f019a36946d68d95023235e2067c3ef0cf6190c006857f07e20fa4567822d040a0ca418984b904ae0bdc333866306060edc294853523e217748f492e301ea033c33b8573022e059436986b70e5235ac6ec817f811e1a8a08bc57302fe05941e086d30dae1adc08886c9022e07540e48dfe822f059436b90a5264200048d480af1c6d033e0bf80cf0d9e0d3419b8b63260e049c08b803702221aec37e82f5214609bc1e08a2685eb07540e48ee0822f36fc6f18d5f05ea1d2408b43c187920f044c5410d821a13f2194c22d0afe0fc41f48acf061a09dc893928d0af20edc1d992fd0652471a116c57f07e20fa456783ef0cf6190c006911b10060c4c3338663076e14a429a8cd50bba01f4064826321f20b0436789eb037e05fc55885731bee059485286d307da1adc08a84a106ba08b2401d11b27020274898471d9cc23bec0968eb51e0a37ac38e8f0c8de71e14467844a8d9f15fc06786f3066e142436785008f4f3f2436986b723c64b647294729a5b2478c72846f386f60ddc06783368d9f17ac92e46c99c1638246fe81cb26411a4e931818d055910062008d6c869b3bb472c8edf1962378219bc337069905fe023817e8303060401943379e263c8c19b8198870b15e41a8c3b707660e141a84195808e065233bc0d915a50d361a68dea8ce70acc72b40cf819e2b4a2f4c4eb0bb915ce0988af0819f037406744df83ca2b8226dc1d7039e07542048f3c898740ec86b92f8894338cc2c18e38892704b46f143ed87da2fb21e3c409078d0afe15f83571e3510969a58032884712242ee4409838a23f455843ed86ba0d947c343c783a2076479b436f931a0f0c4db434d9bc2160c6f84337877a0afc2c18b10863b074457342b983aa2b9a14cce8d1c363ebc7d48f3b06de3502138c4eb02ad08b61b08e3e84332f6458b41999e261d04730419580960124739417f809201146b940f381e6043e03f8eff03a63b5a079c3bd1e26) (q (ReplayFast.packedGroup 6 0x1e148ff469383f60c0485d45778aa215da348c53f25ae495a33bc59b0b3e0c6a336c5df22f1199633289da82ff03340bf40eb81d63352333c557211519964c1810112dd198e37f8862895b04044b2420b84162792250cea51d6212b473e442580fe1284081842483d715440f5462986f60ddc2d341eb83d61a42311d11b0c45189e6bf82371cf9188e2b783ba8c43075c0ea8fb48bd30dec1bb85aa85c301041b0835519790b66026805307650a0e17082d903d6244213ec27d0506021a26ac64d09aa192a2e9c56f2705171631e85fb21be41ca2ddd06720e5162687e87688aef1524490457388be26ba2a0cc3d11e514e62bd81fb048e0992297c2b51c41148e0668b188a1f150c3ad423989ce0bfc49842358dee08d411c8d9881cb0394962450b863e0d541a345098e5a0d1a1a1c79306861b1a05dc6b3017513ee06b8a64815f036c05744f18a9215da275c1331519139e17c85c4836b071c0da429985322eba08ec1290239137e0f18a4289b7013463d42b18b760ac226cc5632295135e2af888889a3184462844cf8a5e14e41dd44098bca13ec317418383c6060a0e9c40903a512e606b8b9689633fac8fa8f96859715f416544afa0ca41ac3b941978a4614ac12e40a3832e028a254c0db019a36d2249ce111c92160c71e447785c60c22200c1e10349060602992db069606021f4d2270b110e1e4ad891312b2251c2d9892c834b0f940d242639232257c499898f12e62654178877c816f446c1c380b6821303e472a40f381a203746d140078212001c2bf8bd6800f001c0099109021219d43da85cb0afe098c0794337805e0cfa150c1d103963cc2138c131026e3882084c0070026204a040cc330555001e003826304e215fc5eb80810c860a84335830521ba0a6408483e907e21772150c01309260c5a138c08102b6004c64c410b819a034c67740078afe02043038007002610048a083030c8604241f48623174e3342084c10904e1001e1508303092619b420086070102004c321857f000e1124314837b02160fa418d901b28160cdc8f6410b8c52120c273810b226a11da249c15b010109c6003827088ef12848e091c71695100600988aa8543181c0099140850b3c0473382b71dd509be09481331d25095e4ac891305e2251a11fc12b026e3a4a0c6c2bb056e3e9a08bce9f1cfa0acc749408188b6004c321842b0afe001c1f883ef04ae2f5c13183bf084615e489d811702c20c6c18b84af060a085c059821f251a09bc086853f01020e8c5dd82a1047d045e009800704ae0efc89d857f17ae0fbc215814102be47dc983832921ea116c142830b047e0a842bf82f50926063402b840107863aa47208117252d10069f189bc85432d2c83f82f4847f08fc7f64285862a2fd423b830501aa070425888570b062254142425787de0fa41f880070026190c2bf8607088e112415081611212464445d928d0af20a642ee84eb080203a400d84a904ae18bc039805324351006009831b0543112422386070c260fa41f880070026190c2bf815f232222ec0b788e3233a19b4185862f054213ec0f182230ab6071420087a5173a2b9c638440180e62114148840085432bdc15044b19f8e3aa46a98ed11c8208342e944af860a0a3a254c0e9114d124e4c984cd131d11de69f8d590b06354a211c07500e2112a205c1d521490a8604392e50a0a008c1508d28870b13c404340f38af2190c1c287a5018e14a40159403238e03ca200c951129a25644a5894508f6178c88a863f22890fb604c80b6837f40840df82aa87cb40c425782a2821b17642eb810c878330cc81842bf808e124a0e9c2bf09b63ccc0e98f7a877f021490143b5a0662fac5368b78869b079450140f38af203ca14cd1551891098609b903e848f07740df422b8a4a14dc1154199842e087c29f41198a4a14dc11440bd8a464f0a053c5730781017e893857b27a1004e02f8013061e4bf2051c5eb2425017e33d805e813f2ffc1da405f84c2004c0a0830f062247dc87a837306da02149b180a70332091c215800d0af2057c0ad809f05d6017c9869263017a097202fc1a500be028c1f287471225028e5188a3b146a28cc4578a3680bf15e411f845b23fa44e429e85f104ba069c02f8118813f0dcc042826308564adc063802901460674a01930d08b6027a02fc959069a177c30b87b10f5642bc346938d00be4ff417889ec84c3004c0a0830f0622029c0cc824704c647dc87a837306da021403a9363085600342bc8c65076a2d2c22d853d20fe09840e0809f847e027a142c45b0802102a11fc285023326f41e18a56813f2ac408b809e814f004c0a08199001a029c07083110cf647dc042837302be088c3498119047e4ad2142c28514b20f0c53e42858846223452a40a78cf615e400981410332091c0b1842b001a098c8fb936306220c3c4368075010a0db41b990f518ca0ed40c681c108b647c40c283ed022e0efc51b828508ee1dac3468299222a029a1f6c45b07da2a5453a8a5914fa22bc53343ed87da108c52b8a0514aa294c2ef854088470f0c4de8a6b20ae297a1f6c3ed1461102e55183c3156510064af83ed878626f45569057154d0f965898e80878f3a2c7cd82bb1ead08861109324877f383494b8e80869b15fc28784d715010b2e130853d0769091e009830f25fa467204fc247013e) (ReplayFast.packedGroup 6 0x2a43968b9126462e3a0dbc6690d01068688d8bae812b010401d803f248501e6020832f17e232045a2942716d60f34645401d85de00740298051009e17642418485034218ac818807910b621844268095036e2e920d0c1a105de00742e5852d0a6e176424185c30572056c0af82ed00da40c4317929f0ea2203442d884d10d6204441d829305f2178c0c4c2f103110ae617785370bb206840ad82ed003a01b40af8041065e40c494f885110d620441789426803b068451f85cb0b860ae40a0801d062221ea00ec1a109121764818848302be4a7c0d18c6b0572007431583c904ae1e3200ec1a10572050451f85cb0b8618bc00e8a3a8573068451f86130b9614b429b85d90b8618c43198a910ea2077c0f182ab18d60c3c33d825d0b7a311c63082b9170d28fe63581a105de172c2e18a3f06660c443174a3f8342057c29b85d90906149424482292062068c12b820b8bb240c494f8041065e311460b8b45284e082a434c0410906336c5a9879d184106d617081cd143e2fac0da8be2890f010460b848d1921073624381d9039a30aa243cc6f039630e20d0c86903420bbc47a82ef10d20104197852d0a6a121424392b1238e19ec23383b090d306842e585c30c5e1d448668868945b0574086486985de11240d085cb0b8618bc177837b181e502a2a0c041065e120c24294350a81217e11586d98082120c64a8ce316b21e746124695a89e117c4a64261890612144348859215a217a0d0c2ef0636176481881a106ee120c24482610346046433f89088533010401d803f14721b645cf8b7e84c3010419782ef063618ac2e185d92062074c24284872562471c0d0867f05de18ac17083770c26010401d92c501ca24240648a2d1452098451c80a917010686177831b0c5601041979281146200ec2ec8483090a122424385c32062074c95891c70532068c0d0807903b6081408c8891016600cc07a83b50db228e45bf8b9b25522e4226dc041007628fa14cc041065e0bbc18d862b0b86176481881d32502149451886130a6e120c11282992236058451483c909b628e493580a90d2a2e6c2c18b90841b08241068b3a948301041aa835d196d28fe51c90a494770ddca0983d6947304c409b8b8090ab28b442a8890946f2f8ca19942d124128a61158041090628a23c6c04109062d1460b878d192128d601f8be701aa2cda519c419024528c601f8bfb01ba2f9a2bec57d283a073c6094a2d809601145b74695808200ec34a870b059a3104a0f8b9e94532f8c5f88b370f3a301a2bed41d1881097e2be825e8d2301d403783d6844308843484a278bd2112a512c9bd11d2132c47549f98a5a14944fc46ed80ea01cc80341b597ca2e8401e8041007649ac34a86ed287206d250fca1b17d604b45d04a1b825604dc5d44a19874e15bc1cf93330b51285e2c69388942b045c15a82ba941f04b409b8e6694130a34299852b181e13d42d18371278127e620789f8940b03b41474a01943228542178a1693ff27fc2fc85ff13b927fe4b685f312e127f630e895a93f318a429d49f18ade14fc1ca85a88def3bdc15b8ee2831b3d9c0c68e9e8cd319a418946ab8882050a097c12f0dee1aac77e49eb922e24ac48a8101124d27a61a78a7893cf27544b589d9020225fa4e1c1cd106123c62fc88f092e707440ec8f4a896f00dc01d8e3a85770aec7ae43c7896e0f1c74a82b71ebd208608588211a4d0dae1f1836b06e2107c2df8a5a8e931d246aa44ed837613b40e144b7878e0ad41598e6e837b12dc0de49339b8a37fc15d8e1691e317d456045c185de0fd42e092d6896b3c1c47884b4825f04e40974445826604dc6f64443888a110c04344ef93ea27a422f89e6870b13bc1c248fd937a29fc51b8101148919ce3398e5a91e311ac2348f04896b3f142378f08835b20cc0d687ab0a2212d230bc4710c2e0ef426393728a370f6c22e851a917710bc44648158be6177c40a48298bc220a2453c5551975227e607831490cb11f42b388648b8b11f42e2489b8bbe185a3b8c5f3274d0fe63b8937e85bb17ac9e042db85b60b72157d38b055e0fe244cca2b18622dca44ac5cf0c61224e7e58e9907fa3f32444c571050219fc97b4505a822141414d83790765220630485e5246514c62248447183d086602282188a5314a429885a28c17182c7de48798bde40c4431c5cf0c5d215ea028322907b436c46688a2905700dc894936a9043042c0658d92903b0c9496842038b42298a052c0a504051ec69be914c82cf059c3d847499a4e11bc6a9416782ce1d223d8c1671e5118ce2e185cb0c6516660ea8bf889ef03540ea880289eb13dc27a80868b231ec47694397872e16642c893328f633e5c6ab8e4b1f9a1ec47db4803841a1a8459847b1a6d64634598477386ea23323adc24f06111d4e140873a8b3f03c42cf8cd08e933cb42348f248e8f2afc10d802926bd1b3e2c886ce833303a40cc8cd48e5309dc189471d8cfe0c6a37ec3130b2e0c5a357ca7d148a0bc44f4440184361002097c12f0df9000e7f88a3f0d161abc00191aa8dff000485246fd8276396a37bc13702563a3a379c0cd27611bae06d8b188d9f166414480ea8c4b1b3c4ec461f8c4a187c2ee46cf92d60bec4bf46c985e226120c1c18324351b1e7f886d08d47033435146b1943624c2058c13b01611aae0968e628d3b))) (q (q (ReplayFast.packedGroup 6 0x4d2a13ec00b266109d600592c684c3002c92c425d8016487a083c00b020d08ae00587a48453002c29f42278016177208cc1190285083618f8346833f0cec0cf420ba0ae2472101c1ed03d2245a020c55703ea01020e9c2890635073e2ef93dd0f7a1d9c31d855f099a0abc5dc41cd8abe4f320dad0bf13b9068e4c082fb12d906862e3889483032a14276416b90ae0eca0a4c77f107904669f09030821b0ddc1b540e181e2080a05bc0cb0d3d00f6096803c812b17cc47840858276111203cc5b7056101b692f8a72808319146bd403f8b9e060201ec1cb059100ee2f38a20803b035440140158a121a2a005c00b0076175c2e582ef003a01d48fb937b02b61bb4039852d0a6e17642418525091200f4176815f06220c3c406822902925034994819f0b7a005201ec00b0076007403a86ed00a60144296852500824d142d2945b0a8100ee005801d0dda014c170804f007a01c403980750a6e120c292848905de112c01f80410d2223d42bf803b02ba08a40cf8a1f04b900ee0058075003a01c4177844b00760104232944f0a6e14b401f88f5101a1764176806d0fe61fd43eb88070fd60bf45de4041a19a002a01fc3f7003a1bb402982e1009e00f40268bbf16ea32fc1a18b9c80770074376805300a2013c2e585d7090612149bd842307f6232446088c3118a132c9529438802b01042418ca1168e30643ce8c74801700ec005801500f20c4401f4079879a00ee29b85d90906149400a82290076068c1e482ab00f21e3201dc5370a4a0054114801d0bb2120c24493f9055600ec152820b00f331ac12b403b8bb214dc29280150452122424193f905560384113401582be002e00a80e1001600ec2e5852d0bb20584042945b206228a451c912f145208ac00e8041065e1a043a982810b4250843c7945924ea025403c869510d1021601d803fa8b6217a01dc01d0a5a14d43a89465285d005600580e10b9614b42ec8483090a12248d080e9055631ac0ae8015007600fc2d0866f05de0ddc05b844104fa0e1a01fc00b090612248d083cd02ba005400e8041065e516463585d90556095c2ec82ab09062fc460b8b85179a121c62f803f03a2216402d403b890612248d083cd0bb20aac00e8a8b180e2e6c5ee803f2761005600582890b86175c070800b159e00742e5852d036a44bc340400b808200ec29b84830a4a068400a8229146a068c0b583c90f1a0834490800b06c20af415c848d0afe2cec5be827502621be414a9268801708346118b9b16ae073c005813123a2292a00ac1a10232010419785cb0bae17642e88483090a170c81881d3039a068c00a82ad040a02140ae80b309fa043417780f5171a0b8444882610afe0a64a1c895284c30b84177801d00820cbc3408909002628c414c83b4839b010419781a10b86176481881d301c2172c29a85370a4a08940b5803f02ba07348288313289e0bdc177826109b6188c1b08b8d0f4e2e6a0e6c5370a4a08942ec9031003a010419792a11516315c6488c230b4e082440741a18232038400e82a518d606842ec8489090614dc292822927f20aac00e84850a0215fc020803b0b96082c2be86af20a20c4c34a944f05ee300c6298cc70b2a098451c835d24d1068600e8483090a06840f1850706f60bba0d0c5370a4a0894070801d02320a940d0411981c214b42eb85250b8607341b785a50992068c567811886df007424184850cee1402113c5370a4a089c29685cb0cde337ca0a84ee839b14b429285a9036b00743318cdf199a11b460540e181c2168c0da815f0622516c11587510db106d607085a30ea20e641708855003a5034a2d81b50b422a2c6038c6f184600fc0e884da836b0384a2d940d0b461d441b787510912121418b8789039a516ca06839905c2215400e852d02ba06d42d38a8b21964e0401392c105dd168e070801d0a5a1764292862918d640c41888cb3061618cc2d18a8b19c518ce2ec9031003a120c2428501050216f4652462981c20f3400e8041065e5164a2d8629145200fc177915510aa51340e684da8c53516ca06801d00820cbca2c815d05de455442a85a71516414c14094210f1e06d409f840f0242009c9c041b5807a136c0da45a7980e31bc6118b9b17ba00fc51c81d110551326671801d00820cbc2ec8483090a50d41559282879b0074a1882ee86df4a7c36c42b9803a120c242892109920dbc4fd425d8a6e1494114804100760cbc24183c90afa1e341068921173e012c9b0416b8a6e14941128041065e120c51b40e185de455400e85cb0a5a175c29b85d90ba214942e1816b028231ac0ad815f029218a44fc803d24d6211481880e1073e021c2d485a7148207140ef830f0cfa09742de8b87179e31840dbc1331055052629b852502be08a40b1842b08b600742ec8483090a14040d182ab07921e34357820d08e61db43ba8a8b13de27940a489ec82d70bbc00e81b713f205ac0d18119016628b20d1c5d90906122481881a282d70bbc8aa801d036e27e4935803d0a4a14b40b585a70c5215fc18d82e1008200ec29b8483044a0ae451483c914361e34106867d173e119c0e283d50882021a15cd15524d600f4170815d143e15f426d8b79178620ac5f541b7863600740db416b85de455400e80410076120c242837b0a02401c4fc81c5077e00f450f926b07ee0c6c0b58a410d16) (ReplayFast.packedGroup 6 0x1a1a079c88b1dea05cc744825d1f260e941ff8f8b06523e5c0ad8ec501e60dbc35640f3875603ca1b7c88b1dea056c7628e150d6e4dac7be43299c2a09747c9888b1dea05cc194425d9efa222c77a81731d1238546588f5500a20974077837706dd09764458ef502be34fc0ad8ec5011a38547be936b0d761a947c7930104b90e964458ef502e63a249578e1486df222c77a8141010e07140b98e8902521c343098f7d263239e214cc12b236503ce6d18399235e03cc7c7425d87de3e220b9c13d202238540b981331ef905ce7be8e151d8a03e412e8f8f02e60d4c1bb83791f26212c21c83f7233905ce76282990d6a1cb412e8f8f01de04f4027808706de3e240b992cf07ee10445db8f8a82e70dbc7c4813d009e09747c780ef010e3b1470a80f91f260d7c8ce83f70872212c0f188cd1e723d540b9815f10490dbe1b7813d009e09747c780ef010e071470a934515ce047c425802f09ea0cfa1b7c13d009e09747c780ef010e4b3c2098c5b07e60a9a14cd1cf1c29097670a8f7d18c63b149b5919d04ba103c7c984191f160d64099804b009e04f408f802f004e0f0435d86a502de057c69f80d7011a02b44159301040a0a647c4425d9f2e013c09e811f005e009c1e0919d18b6253c2348f9308260fc412e435186f2233219bc1d910610c9e1fb832686532b2474442f581ee47bc93c42998532237c3b982a08533072c0ec897324c63dca141c1cb015109f62f9915684c7287472342219aae349c2358d54842707a413484d8840715ec3384193a04205e46399396824f0dec2a680868233366415b8d7e80ff080c11084fd060a0c3418582f7206e0dbc0b3808300f6049c03f8193023216fc2f587b526b6116c0a18305024a2c54016802727de031c25f821305ea36f476a817f1e55084e10989a0832740dc00389a109de064a109c4d3135d064e28987b482330c340b3830500fe15e481b830b0c86046413e8143010615e43218bd327c20ec4812866b03260d4208cc30d060a059c03f88cf061640dc08c80830ab22554292812517a60cdc1fa407f861613f414482f7061a0c14110820306de15e481b83030c86099c131866b05321094144829305061c543b18267074a01fc10989a5136641dc4ca421385260a0c38b87c3065207b438986ef0426249c48e891b0bf2177c1ed851c84271544109429985120a621d2c29305061c5c3e183290efa273c4e883a512450ca649f8941074a2442131c29322121ed42e7903104c6095c14187170f860ca43be893f227e2502194c9cf227e27420b3c50909fa303c2bc830d05120bdc182822104060dbc14983030616190c0b3866b084a142417b830d060a13f4110820306de0c2c1498289181e0f4c0b3866b0af240dc18186430a524c1c194816b055214b694681608a530a24186830b106e0a6614c8256884b0a644a7416787a615e42128167137a26fc48f85df0311142618690370246080c11084fd060a0bdc2848525861a40dc00384fd05ee0c14110820306de14944cc89a91362213c2178fb3056e25341fc8f6e8a4b0c3481b84fd05ee0c14110820306de1484006894b129e003445789488a4300344ab450986de1424289c5cf20622552284d03713421ed4277c9af08b6134e4eb84c993aa415c4c8436fa06e0a4c13386070bce1dfc86d84ef1972307400389d7124a24f4178877d139a06243b785e31389084617889e084070884182830312de0844133896d125e25141fc8203051225ac2b18835098e133425f8968854f0974755421189fa0c341b7848512d5080e4b6892f040624542ef82f104224e6c4a24299851a0a2418585ef054e155414c84ab855e0582242c60709a50886181895d061a0c0c1108485095640dc52486070991134e81b84c9800e4952255c221061a45642428303206e001c4bf448589fa0884186836f8c0e13ba110c303044225f41b7828b05120c144a383f9097e13941f2422186de0a242b685090c760c1418683030616190c13382f70956407c4c089310fc61f9c1018917035e159c26485511ec23bac7ae86f520f6095c09b82c320b20df42f792d30c0625ec26384d30aaa4c9c852827d0442042a1b7c509060a0c0c4c0897f0bbe150c1b791170f2d0fe60ee848486df099c4988543014a25f42b18587098e12fc0ee91e91d2e251a052c3f9237501fe14491090c8601fc052908527de12fc1d1836e8a130c0c4c144fd86061fa427e880705e21f5414485018fb600343fe44fd860a099c3f087d7280e1df43fc44ef8efe436c60744ed998618ba26dc6e914e908462a884830de20842264c31706360bdc41343bb90161f5c3ea85b30fd10ec612e812484db0eec13683b0891b15e492944898a26297483144878ec61a3c3a6845308e611c4375909c890b47a474b44838aa21922211c42313b111162ef90d2884b0dec29494028847268423189ae87f71ac42ae8984879b07d4864815d27790f260a2911c876b15442a789f6875f420c547439788fa159c290439388fa07b43d9400b801628621c3c00b0b150dbe0058a1686d7002c4f8435d801622620ccc00b03310c7e005839685df002c36742e18016187a075c00b01d50b2600586668443002c11042bd8016109215cc00b24410ac60058a70849b002c12642af80163352156c00b075d0a9600583928533002c8e042958016)) (q (ReplayFast.packedGroup 6 0x47b58f6d101203441ab8c3b0ac60bdc31e93cb0f9a1f2482490af000603cc11985830b021e647fb8321012202ec1a2400385ee099c18582411dd607bc0e4400180da008c026803d00a60144027823701e60c2c0008f1d1e4a0a147808357039604b400140018046013401e8053008607f409581650d461b440008ff103520adc8528fab06ae3ec2036c023009a00f402980510086013c7548e7d1d4a189c068835701e60c2c7338e93047e072c37f86a2804300840e383b48043044c02680531696008c0e3806f03da2d943f0805100a6008417f8f67035e1fe42ba806d098a0f5430487fe83db044c3eb41c982561a8a0e3c0590046014c02683b30ffa1194003832900a6013c3f887eb07863f8475483ff1fd105ae0298051009e3f9c3e383ff0941044e029804d04a501660118113100e05ac02c933910ce336422d8187812a1fc202cc07100de014c026807300ea0c8c02c88090fae0bfc3f0416b8046044c403816b038e15fc029804d009e00f474f8fd51fa603441ab83cf1c62061c39e41c790ce4ce40388075038e22fc46e88d3089610bc7eb41c790ce501c02881c909a6071c2ef88ff1086450c43f41c980a6013429e8322838f336422d9339280e134c0288f67209e21cc41f81af118905ae403863b0226008c0298051009a071c19188bd06fa01642a7884902d6242c2ef9069007a328c7b3823b0f7d05ae02680530646016442488e7117a153c29e837d05b2116c2b7863b0ad6229c21c816b11f6159c2f18b5d11a218041ed90430ec21d7c3c387a103da0a44802889c838f044c0118e310226008c7ea80531fa60d5c026803d01a201447b3804f1d3e201c2bf807100de010c0398075006e2d7c09491e30d761cc44e190a307a20f3c7ed81c9038e2ef42a780f3144619b42c682d3114e23520b5c47b08fa23ca089c053009a044c22d83b2822705ac0118053009a15bc089807f0769101e3f587f10fe603f43fb416b804605ac40382f7009a014c2b7811305a6462c2ef87c90d1a101c8ae8289102d101e3e4868d227d0b4e46e88b320ce41cc32d85f1080d05ae029856b05ee008c038806f009a01cc03a816b064613cc1be853d16ba0b4c22c87c920f21a3422a9067090f445446a4459a0e6196c2fe88c485a722e445688a11152261c2fd856520e6178c2a483db0f9243ec2e293af20f20a4416984592312220a22ac4ad11710eee833898684fb26f4452905711a502563ff87eb20ae1fca011c023012a19ec3ff409584fa025424387fc84fb201c04a868105b209f43fe42c1801a214a13ec45b0ac22d74006827d0f9242a432b8987209622fa13ed0790d1a4f742d888512072214a04ac023100e0b6422d867d0cfe242c4de88b311ba419c8258bbd0cae0bdc2b483cd1085008e40382d90046184c34085df08b6119404a93dd0f821a3c13e88a511a6415c460427da80e09f445688bb130d09f61e184d727ee231204ac8b111b6415c4634023900e0b6404a8022833b221c43a879b1081008e1e68023058201bc02984cf02b60c4a011c67d079a177c22d807100de014c0288023009a01cc03a82890b2e16749f683bb09b2051413e8b5b20d20c8c0ce87b706fa129484a845511aa239c46c8acd10e913660378053099d0f36028804d27890b0633e83d484fb177c45e827d1141025616c8807061a19f404a804d00a6014412f8308812b014c011804d0d260b042f890f101290b0616082f70bbe116c1da91650a9e0f3414b8850879b01bc0298b6505d90ed6038806f00e601d440442c185ee177c22d8051028a0b8c16083cd16b6025443790030eba0ed48b244d380a201342b88264899f2d9484643d587aa1f82256cb5d119623b483b88e4890f0034437443980a60144482857522b50f56038806f00e601d459a88088583420c23341df8ada501c026807305020c1486240c3a2ee0dec84181df0c2215d49c983e3058204fc04383d50766030c5b143d587c60b0409f9177087e18442ba939306f6420c0ef808707aa1f648ba84cf0bd60a9a212d0770c7e0e040f4905484db1eec1364413885e117483b875f212a1d2c3b491191f850fce24387c0878b181428d43b993c60bc451e43b188be1d843e6865508a1017e321830510da07c413b82ad00be08921d2c1d503b2161a1c9c963020226c2153c2a7082644ea1b7c3b90c910ca61c983a50652253c4e0836f12f21fd44b28309020226f433f81f9088e112444f43a587262704194836f12f20e9425689bc874b0a043fa85e70cfe253c89e831b0b9e13b21c9c9bf065225944a78393136e1fd433c89bd0bbe0dbc4bc870f123e0bc414983a512720be40c44393931626fc2a4894f12ca0ca42b6836f12f219044d4838107620bc448f867d0aae0a249bc90cb03e60c54263830512720f144dc856707250f163069109073243c21d8c5e306de25e49fd87b720320dfc49c83a58cfa26a433a905d08b6266c2d6898a86530ca44dd436f96b6253a194c00d129d000e02380d100050976245811d9532044201ecda700a2013c6bf8119007a04746b7403d809e35fc01e83290d760972194c0531b6636dc1ab8051009e04643e88d7f1b32072c09683eb214621dc1e28870807b01440278d7f00a636cc1ff8db907ee366403892e90c2600f438286b704bb478c6b7411da62a04720b9c1cb056e) (ReplayFast.packedGroup 6 0x11f41ba8369191e31f411887810e5a0d1c1fb81228317120423d818a8477079402c423388fe11ec202423188fa11ec30a81d906ce138a10cc47f08f60cd2109c1dd009d07e62088c7d0096077c0f7835b0e6907be23f847d07ee104463e835b068d07b609f847f08f60cd45fb8b2f06a60d8463f8c7d191e03bc9a2841100e247da0efcc5d02662e0a075c30301d507367ff84748023011c0e88a4b23c61a9c35d80111951072603c921c838f1a2493c41b187ce0a7c113400388be0f0c00141ad833a15cc58341a984020554846419d88be0ca20c7c5df12ae00344ea40b38aea151a036c02b004e02cc036418788ce106419141758cfa432a061c34f018505ce146807082d715a48db41678bbe06b2093c07f217100060008126825b0004276404180020102095c0011411027e000809e822700041c240ff8002110a07ec0010a6103ae000835c819f000427a40bf80020af205dc00107810206000808081370004067409580020ac2043c0010a4d01e60008cc280eb00045e8407380020cca038c00109fd01be000864e80db00040c740598002429a029c001183d01460008c1c809f000460d404d8002303a021c00117fd00ce0008032807b000404340238046026c37b40238ce63972010c96f0fba1f7c2bc863b004625b401e896108ca4bf40108969210609444a2403d804625b42ef85430c761f743ef85790c8e1efc3de87670086008401e8969125e449c30682f704262454194896d0bbe20cc47084c712ce10744a24043804625b42ef85430c8e1f0434787b7212a1ef43b3874b0bee116c1948963106610bc28d877908a6133426e84730c3603fc1c1848f00f100f6011896d0c761f743ef8579004209544b440238cf640dc0039159128900862ef85430c8e1ef43b387bf0eea42bc23e855f099a2ee444685f526fe4e2c01083a50b0a04ec1be93590f0e1b9c1188175036100862af84cd039a492c2c240038ac20fa2000c04f00060ca4036805900a2000c2fe8023059e0ca4010800100860ef4038806f009a01cc03a88e511b2159483987c90f9e1a3434782c111b619fc01e88a10df6024423a88d5086205fc444819c80a3000c02c85fd07b6014c01183290006000434888b920721d8c3e7865f15860bdc028405380b20f6c00185fd065200041de805321fa10c439b876908ea000c000802100860ef402686910cfe00f4351817f0116404c32c8565115901660108043009e000c46288cb117e0eec83940238042008c8b087da8047000c0108043110e225c4be907320ce220a010c04f0fe2000c01088ed137a223c4694021812a241c00184610bfa013c01188dd16c2178c47b8957001a275401088b30a2a016204ac42f000611842fe8001077a11c4048876b0ed2145c2b4856120f2140c3bc865b1082236c17b83cc80a71624238404f809e201a028c3cd108d013e1948003017e014c0278095084210ac00083bd00a2420c238900b017502fe22f87f28177000c00083bd20e6236420688ac812b201c22d800300a21fac84187f30b761fe2048d0150cad01b6230845f117d010e2ba805300a2456a001c3b50006501c33e867b0946119419487f90ffa1fc440388bb0ffd008e46e83db1191008602980510041000e0018023280e14040009037077a01c403980750086112c28387f100da23ac512816a80db01d4a0380730a0e1fc4038844b00a6014403688d911ba10bc3e3406d8fe211740368090808740dc32183bd0c0e179c409845b072a0244215862d070e079c3f89037280e02543f9863f080e240c47c88b90a9641dc1c08763072e010a048c07100de01cc03a8091012a11c43b590790d1a02ec83b848711c902ee45c91151151025647688d3114a03f447440919196230445f840d130d008e0008501206e01c401192e907de090a011c501009a00042aa9407206e190c01e83bd017602449a184c701e602fc22d836b00b2079c01188cb118222fc4c388c9081a153ca04904b0bbe10cc89f84350f561efc30c873910ca075410c865880471804011827d11d9008e01188e511ba22842a7842f0889008e04a88b9116610bc0114095a0ee42543b4847100db025403640bf80021404029804d0aaa0244a0380bb268603cc2f590370af2190c66093510b9a02fc11280eb116e205c411881f1036104c41740bfa2c60fd2048c0bb0aaa40dc2bc80710b4a024422d816719b102ee30387e48123501c029805100b21f1c0c3806d91da232c217890680b323644568903118a415c47f404383be211a011c40d0fd5000e4878001117a008c47d85e30005008e4378501121e239c01185df1216090c1f781f8804722f42a7801700020ef4834802300861efc48284c709e61ce4485933b0bea45ec222404380020ef416e88bd065e29a4834402380a60144280802189ca4fb2001c90f11de239c47d91150f6e42543de87670f7e1ce423d87d3009a00f41de805300a2013c039807507024cec32c90770662032c4688b5d2106242c48285070bea132c30c84a107be3dcc0968172800301643fe8023009a013c01e80210002000c0218e671d5207f405f90d50da208fc0b24043804200040018023009a00f40218051009e0a143f0404383fa2b5c442400380a60144026830b04be1f5a000c0210046071c16c845b009a00f4038806f00a60144039807500da)))) (q (q (ReplayFast.packedGroup 6 0x3f1c1b18fcd08d24af2002c04b01de467431b815b1d960fdc02d8fcb027a3f34715810d026a03e401e81c50222013c35d815f1a8e4d1481b93ff009a10cc079865301aa36ac0028077873a3f02027c0ef20560d7c1b3804f268a3efc7e780cf21b1016e64b83f1054d012e599804b00b601dc6a340bb81a2047202dc15f00b501961cf8fc680973f2c0328d4701be3b2c71580f91f3e04ec05d8fc100960d6434c81d503a2035c7bf8f431f7e097420040bb81be3b2c07c805b01ce3e7c09d813d0756053c1f58699038a076414d8fce80cb3e7c7e5813b01be3b2c02d813d00ca3f040a7932b01ea38ac1cc8fc7008a0e2c7df80bb01ae1a62032cf9f1f9604ec1ac80350096019485186bb01be3b2c8e78e2a80cb037c765808d1f3e016c09e81d503b2035c7bf8fcf00ca01bc7e340df98c6016a032c6a91f7d016e0328ecb1f3e3c2c0728b33106e3f2c06f8139011e38ac01b839f07d6102c7bf859f1f9e076402d406580ca2c520c5c3ab1b550396785808f01ca38aa06bcf9f03a2035a072d2091e150196785808f07ee103c20c8fcb1f8204e402583591c5600dc0c58d4701ca019420b40d781ae3d0a072cfcb06b2012c7858139106e067c41b839f01c9067e7cf8e2b006e3f2c2cf8fcf276607648c3418b9f3e38ac01b840f1f9610647e0835900963c2c09c808f031620dc1cf8dab02ba3b2c2058f7f0b3e3f3c39092e683173f2c1ac83271e15053e1b1811d87323f1a072cdab1e163e7c04580ab01e604dc06c816528921b4c117823721a23d8405691e91049037e1ac846b1f820e647e64097812e037c06380e502be3c2a072c11d2236155c1cf8fcd065203942358fca824704c4715411da23607c464b827481c3325c06d80d9019a3f1c7bf8dab2236085c10f827481af3e7c64b81cb03aa07647b08f7f049a3f3a05dc04b07d60eac7e0407781ae032c03b408f81b6033403bcfc7073e36aa035c21d09364fe2027c35906be3f041928fbe808b12e48e7401b8062067a00ac01b190a011400a8bab170603dc08d86c3002a2eac9898b82808b011400a8bab07fa0ffc644839918f901160228c850037006c1f78c78808b01ac5f78c7f170600545d58047006e03dc03b8c89008a013c5b480d10176022c0478b4302b22f2a05dc48108fe0e6a022c077191200545d580f7006e0d8c023848108fe11f43c982d70d8631f4342815f1686022c0224077802a2eac07b836307fa11a43a7406b98fe036c2378b83002a4bbc5d5404f802a2eac1ff83ab18f9006e62e8b83003600545d5847f08f60cd45979297255e0d8463e82b707ee323c4808c2c808b0eac5b4401b8e561afc00a8bab23c62e0a00acb830036318c5e580f9002a31e40ef847d233a0fdc022872f0a1631f42088c8523f608ca022c01b002a31e4392823303da321200dcbef06522e0c00a8c7908fa006c642835f08d6086464487230e561cb435f92d926ce2f2c07a8b1510fa0fdc1068c7c80372e0c00a8c7903be11ec755913b082203d408e8c7c802b005463f804f00362fbc237846d190a2ccc644401b808a2f2c5c1801b188644b40358c8f00ee11e462e406ba33a0fdc09e804f170600dc00d8c43002a31fc06e847f08fa11ec0eb83650b0607e42708c850f0211a43968c89068e28cc63e404f802a31fc00d8c4308fa11ec027912d00d61cfc3718077191e075c1b2858309c101de013802d005e317405d81d503164d5460a406b808a2f2c5c186bb26d63172027c01b1886077c5f7804f0dae01da027c01518fe11fc393804f22760fdc20892fb18f9013e00a8c7f190a0d8c371873f0e62011400d8c4301ba2cb402783f717a64f8462e83d103aa08c40c5857f1926323c60a82e123b5013e6428b83257a2f2a022cb83006e006c621801518fe03740ef8c6325762c545f78c5d190a0fdc23781d506c601143ab87550dca1d0c5a890a3031608c463e8049182a323c61681792615005600a83ef1909005600d8c4303be01ac5f780d901c22e0c62e81d5002a31f41cc8c8908d6013c9568c1506ce2074647401583aa03640258359002a428c1fb86bb28d2049200ac47f08fa0d6400a40e1806e2e0a035c3710036310c09e88d718c603bc8968c5d004e11f423d806b191e078c1a88c15185a1b741178237018e2da2035cb83179608c43c186b726a5013e0e8818b23964db200dc01b01c2324a022c1df086d006e00d804f008a0fdc5f78c7f190a11bc1b180db190a2fbc0ef86ca808b01ac5b48045170600dc00d8bef18fe013c642846f06c6036c62e81df21c2077c59687210d2e323c0e881cb182a0934616406b9706006c5f78c7f009e32141b180db18ba049401b802d151230b402481cb0459013e00d8bef18ba31fc0ef848108fe04fc1b9804f191e07941a6805916d203a40228b43006a022c035812101ea071c5c1406b88fe0fdc2088c7d09661acc97d404f827e036c0ef848108fe07641b2804f182a078401e8a0301d22da45a18045006a483c04581f90d0603d4090404f83b200e40fc92c917962e0c23c818a8037006c642837300e6013c1098c8f03c230b460a913b08f607bc0a78732803703b409e8c5d18fe077c240847d06c6048c00d803d185a07140f281e10092323c60a823100721e043ac874300d61b9c58d80d103662d0c5b4822f2515048e1b1813d08fe) (q (ReplayFast.packedGroup 6 0x30c92240e1862a004418b40db81aa166206bc3070a71033e25d85048183176c13540bb8232369a03bc447089200f2039c53d076d01ae33f8636802301ac008896e80d70c44039816d00d602ec002801100ed02ee008894500220a24006896a811f25bc03bc95d05e2245203ac3fb12ba0bf4497407380222512037c3b9145d01ae2f7830b0622497c8a4911314560a5c3c582ab140a04aca074065867a033c9e0405b942a0632008c0bb06160c4406d805b16b6497c03280051f4e09bc74f818d1ffa2a1412580d7211a36bc7a281591a9a4434065801080cb318c03b405b80de016c0b6805304f6036c05d80ed06160c447d3813300e601944ab87911d3e01ac73c81bf0d7a13a43858fdb03b20b32032cfa7194e13e42f28065054e0dcc633806b0326129a039c311000a016c13d827707ca095a037c05b02da014c13d80db01760c2c188806f011e0dcc03a8fa71faa3f4409980c080df05b406d80bb01da0c2c188807300de08ec7d3814b1faa3f44060c2c309f6057c6a6405b81b60c2c1888fa70622001406d830b0622016c073894680b702ec099805b01b60c2c18880c101c203e48f48a851e8a00b40b881d1225a3a7c73c86bb0d7a1b8c3859365059a0814080942a81f304cc7b3806b039606bc631919d1d9e4dac35e870b059a04041d740e1a17240747b381af12a5030606d830b0622039a02dc0db01760c2c18880e100b60304073c3f90f2201aa060c13312620c2c1888a11140e20e4108816d05120144506835301820b0c0808a13015242e41e58a0b1faa13340378fda81830bc40608f4503a213ac38286b70dbe4a4494d40c1a3d203047b340e181b60c2c1888fa681b703b4185831101b60384073800501f2318c8968027020a031c1748f5d1d92369c168823d126103e6188830b01b6038407382bb1d25039e542901d24be42e4072c23907f50386188800505020c2c18880e120622d6c2e78203001a1892070c0db04ee0c2c18880e10ca2037c489925f05d64d7c0ac8f3f041e350a070c31104ee256c3d1825681b70c2c18882b501b609dc02d80e101ca2d6c92f82eb26be05644898e6b041e3442072c31101b6016c13b80e50e22173c818825681cb036c1408625001a037a070cc63233a1e44175905d01bf251c17d895a81b70acc15a830b0622036c5ad925f0c3a2a144ad918f18c639f206dc30b0622037c17c84e7217224b480e80da81bf0c2c188894707f2036e3c88116817702ec06d83110566388205dc0bb0622381a05dc30b062238c405d879101ae0c4400280bb18c63774168830b1ffa4234151894681b70c2c1888e3081af47a413b926281770c2c1888e310622374c188852e812f24cc04b8e01056e372204bc2b505663702035c06b1d3d023e7d38fd70c2a3f6a046c5c7075901de174829f225901ae15b8f6680cb13e405a405b86220012025c67b1155011e9b98680808b0dec4664005809e3f2c0028e9900b6224c1ff8fc10316013c7e580051d32016c1ff8fc1112602ec0028e991c5603dc0948111009e3f2c0028e9900b60ffc7e08065008a3f1c2348fcd06c638ac0948037008e325c35d90a31f3e0bd40e581d503b23d0c7b08f7f1f9e05e40de83a900d60e8c1228228808b0114002804f1f963a6403b8fc107fe36ac715804b068501de02780051d3238ac1cc8893255d012e032804f1f9638ac0028e99085a4aba022c065009e3f2c0228fcd08d23f1c025835900ed012e0278fcb00ca01147e684691f8e00144498e991c5603dc0948037008e0e747e0804b176e3efc06b868b0d82046a025c0051d3238ac07b8129239901160278fcb00960194027839f1f8e20dc0ad8ecb02be351c0228e2b000a3a6406b8740808b001474c8e2b02523efc1c5804480cb016c0278fcb000a3a6471580f7008e224c1ff8fc100ca4b3408e4065800a3a6471580f70252044435f8745009e3f2c034843b252e0b0c7cf404f800a3a6471580f7025204440328fc7011a3f340028e99065211b4785804f028238ac35a86c10f260fdc20184611f820db4225881312b5013e0a080051d3202347e68e2b23c64abc35a83f708061b047e0929906da112c7cf8879056e013a046c08d02b6023a046c0651f8e38ac765808d27923c2a046c0651f8e10ac765845b0652001474c8e2b01ee04a408886b50d9a4abc0b1815f08e6351c3b58045011a41e41c487790299023e0328fc7000a3a647158f0b01b62b52032c0051d3238ac09480651d96023c0b18161012e05fc6d5408f9e163e7c1bb80ef0282001474c8e2b0e1a023c6588f60811f184c7cf803d1c56076c18e8f4280cb01940ad80051d3238ac07b81291e16023c979406582ba351c7e680051d3238ac07b812902b601947e08111073a1ad45638daa80cb3c2c0028e991c5603dc201926d0d821b4483a405b9c5600149578e98809f24047b0404b86c60192002c0051e16012c715804f16e23b2c02d8b14809f00140278f0a80970014785804b1f9a11ac7e5846d1f8e0ddc02d813f1c5604c41f784b70a76179c0278c972592048415c8ecb005e041c96c92dd1f9e3e7c35d83371f81016e0258fcd000a3c2c02d8fcb08d60ca202dc05b000a048c785405b88223f041fb83ef1c563efc5db90e30e5d013e06980e11a8d001602d8005009646740278c631d95013e7e58e2b07ee) (ReplayFast.packedGroup 6 0x39c04d813702220c34002807f05ee099ca15806f0bfe015c0178957033624c42b493a7015f07a4823405783ba069c133805719560a3c6cb8d2d01e2022c1038f47289202bc3d640e7861a0444002807f023a0b3c09681dd04923a5c0cd8957005e015c6558dfb021605440734113819a044c0658d96825b0c3404d82a1023a0b3c088809b061a001403f82a31bf6066c573411d81360c3409b81410009044604d830d0022081408882cf023a048409c812c828337ec17992eb0e3504f626e84ae82730b3c102800505e61c643699222825b00146cb82f30e361b849b291a302e24fbc6cc4121800a3b74179871b0dc24d948d1817127de3baa08ec011022f0aa4065816082273b740698d2c822309dc03f830881cf365ca378d2c81b73ae46cb86f31bf5026e18680111e02026c6a180cb1b4e03343848e208197093c946409b861a02ac00880cb01360582065c30d00223c0413884c281370aa46d3407d83c204e203ac53d0a6614ac0cc40738a5a1cec189407181ca01d2027d38102c101162bb8646803b3c0479480b11e5d001e0d689d88003001c00e91f702de0004070867f2589001e0b78141003a00f40e291f70c26001c000801100e2056c0af80e111c61fec3158045009e01cc312404f82e63ef2022ca8315ce124a00ec0070002111c00e868101c100761b6837706f6001c00884670ba5001e00e8447000e19f4090401d800220b48fb400782b600041b9800721ea0db41bd83f1008a007498687b9233a25ac81083c700162494178897e808b016c073809a803b001c87a844713aa0ca400589a1135e273408e89c480030074223804f00fa007403c800712d6467430383050c8605bc0008045061e00440a0803d0bce012c0a481c50812044c19581e3258a2d940af82230ab60ab407980bb104a032c088407d803a013c303932c809f057c187801102b6013a00ec15b061e00440af801d009f119c3fd8590803b47dc1b9815f00fa00741878121002205049749307025a27541b68353077e04f48ce896b032a0b14079804f01b6044200ec3bf23ee045c00e813d860a43d40e0401d82be0044187815b02824ba4983812d08ce1fec07986210039045e0a0930725d20c3c0088117025b001c0964117802205049838ab1061e056c0af801d809e03cc6a1801d1d9104466998d011a222bec6a14045861e0c04088816f0282011408b815b2431045e0dd81c3077e1824451411186061fec8ce830f002204f40888116827b0c0c23341179ef238447428f51022e32ba038c67f00e100060a0830f000221e2096c4670ff612c207ec00b13bd02ce17881ea8033256407e8941003202ca07ec5ef027a03f4006831b15e604b44eb413d834244f44ac412787c6030a005c959001602ce00689d6801701e40d989a512de18140c68983052626cc1ed863f0652276c217813d13a211f400589c90bc21b6c3d480b2801704f40938941036215b432185550cfa109c14083050016096a09ec1270b262502093c1b3134a25bc0c68983052626cc194807913b6049c09e89c8824f19f42aa81bd024e48a20dec67d031a260c4b782f9045e06cc4d289b3065227443ca8567037a01fc80e8f66837b18e44ca84c720ee439c24841b388ca06c209ec13d132906c64ac8af320a105a6124816924320c2205ec223017a490493041af8eca1f0c26a419f8c9619342d790fe833750ac080806e810317b40cd9061067607dc040419388c60412089c609022618ba075c05b01d5063602d93e482f3016c8b54125a0f21a3426a405b8652016c0c9891502f21834303860f0b9e04942178abd220e2abc500818d1541049648a81790c0e17c44b7896d12c615442ef845d0249064e2e7818a80b7183430785cf0606441c92f91470386064c330805a8327173c18182e9200a14f4299860d220e183c0c586070b9a16fc28f815b06261e14467844b04da0fd20c6c5530849062e181912082ff06bc5dc417996b6183c4a5416d8f921a3488a4121a3ee00442f4405982da05bc000816d024205bc2a6805882eb4efc9be908d05d214cc100829f09a1002656580088137026c84641739f063b347d184f71a9501c60388a2680d301a457384332411058e14f803282b33794713846f1c49053e12b84b48197022c06586a1015905362c785970529052e1be83c8827b11ec414413b9fae3f642358f0e81df15b49bc80ed03a605b42a680ee810f0dec070807f0a9a021a08dc5450235035e5a5834b01ad01ce84687b10a6601ca01fc03f097904e610d8caa81df0de4077803c826b249480489c4826715ec82f4131843607841778caa825712a479080d11b1d04a60988b49253104961f986468247154c7fd4121802e453a00dc0330036217204dc53d040207fc04d407180e216aa08ec4cb02cd046e1c083c3071a0ec208cc7bd0f96440208bc1d503963d42088ce4b1d5e3edc57d8f70821b110421e804c820f0bec14985ff091104162fe83db21fa1edc326850d0a2243ba07cc56f0455006633f802f0636038400c8079045e0c2414b81c905d901e603b8079009501de017871c80d703dc90b402f8cfe0a34145802f02e601dc05a403b8b8e218a017c08300d6004433f828d051601dc01d80b5028613cc19f802f024901962f58064816717843d74031806202ca076c56d02e9039e32281b08187))) (q (q (ReplayFast.packedGroup 6 0xa3c066816506521b4486a815d007209841ca92f9044100e60078011061a00d495d800504ae1914180815d0652045c00e803784c62b643a44035804a0c34002801102c2086c01a903104ae48649af40358022003c0128161043600d40f0830d00fe43e40d08b5b005b4fac00689e6803b0c340088df3006e0fac012802d007600e4410801c805b003c808807b00fe0c2458a8025154a420c016821b07d900b6186809b002237cc5ad80371e520fac0128aa503c22084016801d206a074c067403b801e040c0128aa500fe0c34008830920222c5423b841510fa2d6c17280830836089c5b6849d206a074c0c18575203500e603f830902aa2afa01ac13f1d561ae401d402d806e0214775801d0396127c01a8f16803f026c1868025001e2a946cc81cb0022364c09b801f16ee078403f803d061206946b78b5b26be00e40168eab1b7100f6410813103f900ee016935e807300dc1f580b11b7a127c6d8803586be02a200fc09b061a00446c9813707d6003c01281e1040a09dc143821b104233bc8f48d990396007c6d98a971b7235bc0348a4a803f026c186802504ee47a46cc81cb043633bc0088821051208146c981371ade476438283eb14960b341ad83550c2636f48ed8db0801f00ec0128039043609dc1028011061a026c507801f1042003c69380b71b25003e10d8205110a1b440078cef1fe20adc022400f8da6434436886c1015a003c0458bc923d202ea00fc03b004a00e410d827701360c3401a8061003e034c8f48d33056e01ac680401f861a009401c821b002200d400f8215043a303413a8f24806b0aa401d80250072086c13b820501360c34008803d006a349c75b80fb250a431c5e4403d807a34646658045a3d234ca01ec8850da6434436886c1015a4a1c0078bc9056e47a475e403b804a00e410d820500220c3404d8a0f1cce344406981650da643440569287011639541548d7e8073026c186803b0022399c01c8d1101a6283c0b286d30d6e00f42618d7e807b0aa472a936b1ba500ee01d802523d2026c02281cb03b2018401e803b007200941868f731a664d1c7b680491b32221404586d321a24c0426f8f6880930c3404d8045039600ec0ec8f73187e00940f080e3051e096407c4045807a00ec01c830d0136009402282b723d234cc0698048808b00f401c8011061a026c507804510424284163404581360c3415482c70e061c1c36086d5053240ec68c403d807600441868025006a00441868025013600f40e591e91dd500f6008830d013601ac6f9403b80720044186809b141e0094002822f06020924127803d007600d46938eeb1b26072c1638bd90e0500ee507803b0176023a01eca0f1cce35fc688808b289100ee0479449056e022c6994039861a026c01c803d045e0924127803b01760044507944901124e0201ec039004a026c186911b007a47a405d80cd008a0adc024c8850da61adc73c8e06808b374c0ae93b11ca900f6012807d223600f4186809b008a2f04098923919ae39f40e58dd302ba042490b4045804a00e404d830d008a02649a68011141e07f409488850d8e35ba022c045026207f458c81291bb901165bb852317c100f6a078029157d00e6008830d004a399c01a803900770c340028301011d00e6008830d004a026c03e8df3080203dc90b81d903963cbc77584e519ad00d65528284804b026c186807f002204440128edd03a200d403180670076349c6f98039007a399c07b9217050a09245428029270100e60088025061a01fc04d8111006a018c033803b1a4e017476e8039181a3ca400e836306be0d647928f171e3a01d4192920d054900f604d830d0022009403f8111006a018c033803b1a4e03a41a98c0d027e014c01e805703ca3c941b28f2e80773b740e88005041e012438282cd02420b3c151819a806b0a8c04d830d000a0044012811100fe0bdc133803513e627d44f181210bfe0b3c0cd8957005e27bc2a184af098e02d403f830d00220c2413f827b049203fc89d8284806b00d418680050022009476e820f1a4e303408880cb1b26034479280b904ad00d60088025061a3b74002820f1a4e026c0e880cb07d6057475b81b71be5009604d830d000a0094151803503a204dc088807f05ee099c0b286d30daa1b7c38382c7059a256c4ac891304ae177c180892d015e423c95987c909161a340224035861a044403f80c901a600d4154824f0eb6032c06381690c8a2bf4050831f073e4d1c1ce83a105da355c6ac8a7b09820a5c01d8423116a06d201ac111061a001401a8011061a208408881fd019a2ddc05cc30100af0bbc3c2890880931b7c868820f205a02b2012c111061a00140128301006b0a8c12b4025861a015c798809b0542039c088807f00220c240898025051a2d6c01a80491cd60adc4a24049861a004408980571e62012404d81371bf6036c95d8f4900d20a0a01ac57f0092309c15480cb063e031c75c8d2d1e8e009c66580351cd62a1c7558f48804b0bdc13388cf004a365c07182a9018e3ae40138ccb023e39aa012c0b9004a39ac80880da804b012409b82b712de25ac4b887dd004a15442f9813d2149015e186809b026e04440ee8249150a015c90c82a91b2e03c465584c31a5903c612483f9034e039c03f82f7005e255c13380af92b624b43b88569015d015e12483f9034e) (ReplayFast.packedGroup 6 0x3e003800f12ee258c4d88003229224dc84787c90d1a44fc4c4400f800e000c0ce800f16b626044478974801f2d6c001800f0ca227fc4ae89810bbe046438f8017122e15448ae866d0f6e0394281907312fa420c01981b907c9005e00480030ca2009c040897b0a922b3433693e701ca131c9ba87008023067409287c9033d003e0078002800f253400383290ca227f40018bbd1291001e32883290006001c4a2894901be2ef44a6400780060c041758945028a17fc4a6819d0a1e455c0038012800725640018023001a0042001c995002e151407e856112de17fc402880113660e0419487c507860ec408d80032102024439c87750f9e0d7c9c8922f0d1e03540e6401781fa25bc00c894105fe00ec49480fd13661f1400b403b81fa25bc00c894105fe17fc32281f5008200ec4d987c5029500668a48958802300b400c40078022001a004c009000d013e0778006809b01e4003404b81da001a024c79f000d011603b80068083010400340438302001a01fd373000d00f630b800680770b24003403982ee001a01bd16f000d00d69d5800680674eb4003403184f2001a017d229000d00b633f80068057166c00340298ada001a013c557000d00962aa8006804319f4003401f8b4a001a00dc5ab000d004e2ef89568017063400540118cfe0382007c8150a41002e003830325fa003c246800b0ca2004401380fd0a42008449d81cf126900461819153001e002c496400f86064df40ad93a3060606a400785db03f605e43228011074e0eac156832d00261ca42ad401383520cec0074011860606a49d1857b03f60c0c132801b048e003c14f85db24be123402180950696009406b832d09324d72007c29d02c5002e003800d060606a4181800b0052054c005800f06060044003801324be00cc00f818b011a0ce4028814325fa451a00fc3030016497c014815d045e1cec0088a85119e1a7408f8b1d003d00a60089001009d002e003830324be12340058520804f054c92f81550066016c018400b800e002c134805b0ca20ca407e92fd0bbe00840bf93dd0f7a1f043b3868f004e125c48d899f224640040ae80bc804f2474891894c8017002c00680068017002c19480070a8608bc181848d0a42497c2ef92fd004202944a686470f7a1d2c4a9908506823f0c4a54001800218c2012c5cf007d000e2a280028047199407e401b860e04ca00bc3810ad219743e4907908a216e42da8122800f006c00b800725fa0bdc1f1845b0186273481b860f13ae25ac89583030cf624f44bf89d512aa0a4c2ef83e1031204d200bc9d7135e0ca400b81250f92006c011864b0f6e425401289d90d8a41cc3ae82f7139a0514312817500350096012937112fd00964eb89af035e1c5c97e830512d60dfc49e401793ae26bc194801b0046009c3df87b7212a00944ec89910a9e3f8c9b8897f05aa4bf4182893d10ca005c4e6402793ae41a44c8402593ae26bc84a85030eba1b14839814505a20bdc4e6817512fd008e00d89af13ae177c2f189d512aa271421f9159110226444ec85bb1399006e4d789d713420ca422e802312fe00944ec8819020a178c178801a804b268419489d7135e117426485e70cf6012c65c808712a9008e19489a113ae26bc01189d91032063c8b08954804703ac4aa401b826a255200bc465024d003e02d83032281002600780e10b1e002400d801700221bf4086802305120a341a48b4d0b9212aa00bc00f01c2163c00886fd24b6006c0118009002e04341448281051a0f8c0b0928d27020abc04e85c10b92061c1b4841e8037008c004810d07c6006c144800f0022038437e858f0b3a05849c08747005617049a4833e804700243a9800f0022008c01286ab00990096004810d07c60044007828d0502006c3a9802313d20ca42b78145002e0a24017808306a601941e98349206a2d2c1918a4d16ca2d3415f8b3d052a0df42e782e707da40141ba8b1d02ae04bc07a802d02b2045434c86b70069008e081856f004a106492d86fd013e293401140258ade040c92d86fd076e2b440218023a4be02fa00bc67d26710026007801b002e0094140828d002244ec92d800924be1fec8a68a8508ce04ac00fc0a7128a008c2148096801300bc007802511fa003c00886fd24b60a04146801f001203e200fc00f0022496c89d802505120a04053825700e236a474a8fbb1c463c0c06892f4802f003c0128017003e003c008804d228e050a00fc01b05120a0400780110ff6119c01385a1003e04ec19440278502003c0088289029e1abc305401f800a125403740178022020c00f85a10b1e165c01b80172306058200bc01705120a2c146911b270200a401385c115ba027a01bc01f0b3a1684144801b01060a34032903506a60a04007801108ce1fec194807302560154097877b022a1adc05480358da60594087402d92ae50ac26d8a770aca15a431a821112f9009633e80e080370a24145828d0022007c2cb859d0b1e4c3c81882a30baa05f400d82af029a058200fc00f01c1007649586c901f9003e0078025061a01fc01a92bb0206007417192e3034200b200ec00f006a404403d80832576004408b8025061a01fc818801f04ee0a2410d83090c8a00741eb80370651007e0078035202201ec008809b2576021408b802503c20c34002825702f61914180801d003e)) (q (ReplayFast.packedGroup 5 0x254a006c001000e000c0048013001a1ef43b38521128a17e491e889b12a2131c26685590bd60644051895300be06ec25f400da7ba000a004c001009a19ec24240018002256c003c001000e00245ad8984801300040038971001a00241948003059e0a4c007802d13ba27fc2ef8011128601c44da81891256009c0f99009176a272c0dd911507c2146c4e99083134d00460038001001a003c016800313ba177c4b882930012004401380251256062417b8197121a0a8a008c0030002001c4da82cf001a003c01680090022007480481f1044a00dc4e58997030a02ac2a486fb0702288c3df84c70e720e3c02340118652000c0008007136a0034007802d13ba177c4ff8971052618ec8c980150f7e1ef43db87c10db61ce43b3868f07b200440a2844f089a00f4215914f132e0cbc2a7933b07220ef4055803f00b20582008c3290006000400389b5001a003c01689dd23261edc31d8971052627fc2ef80150db60f6428d89a72032425400482db22a20b7c05982f708b6079c495803101864f4a007c2cf000e003400480010006001400e802703e601b400793cf00721c044e584c70eed003e002801d004e002407989430612010c11a934f0631001e007800b001a001c0108009005e000c4bd804f122e001407982092212288c263869b0732006a007c00f001a001c01091090006013c00282f10092116c48d800304162462007c00b001a0134003860d006a008485c82f7001200bc001898112da271c49f82930a92178c1b782f1009e249a003c00d0092001c006804d001600241948003001e26044d18993052618144d883db028e2d9c17889c70102249a007c00700160ca400185df0bf2003c4cf897d131e0a4c834851b1359003e001800d00420024003802900160ca400784c70996012c00f802512f624844c6899d05e2051c4d5400f8006003c4c381671311003e2fc80030bbe002401080f30a9e41a422287bf0f7a1f04219842f086a42bc3b3868f0fda1fbc301893504e619d406c80dd0355001e0068029009a00840048329000625a44b685df000e003c4b088330f561a3489f895e801f00340244007898e132c00f802512cd000600780070022258c0808001136100461678017000e0ca4001819d032604940d78011020e1f2438b87bd12c205ac28c9073000200341f1892f05ee068c4b480050012030c6f79177069e00cc015850d098e0b2c4b384f108ae031419780c0802f003c00380010726001c0018651059e0bc400089eb201227fc0ce801712da259c2ef854922ae0b4433640178006040485b816d138d003e003800f000317bc0069031005a01142e786370001) (ReplayFast.packedGroup 2 0xe000400480030016095c4ab867b0009000e000800b000e002412b83290006177c4a2894712260a4c24187b720320dfc49683dd12960f144a640098012000400383290006003402584c7009225344a5816712ad003619480090a420034217842b0002001c4a583e3000625241e184d70126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26990 : (runProg 6 (evenMask 217) (s26990,get4 s26990 0) p26990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h79 h91 h92 h94 h96 h103 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26990 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4113 u15 15) u79 79) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1069 117),(R (R Z5193 u26 26) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2200,Z6332,Z2200,Z2200⟩,⟨(R u57 Z3013 57),(R Z7098 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4374 u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1217 96),(R Z5403 u26 26),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6546 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3311 u112 112) u126 126),Z7232,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4702 u126 126),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1581 96),(R Z5814 u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2713,(R (R Z6747 u64 64) u74 74),Z2713,Z2713⟩,⟨Z3575,(R (R Z7443 u64 64) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4976 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),(R (R Z6126 u74 74) u92 92),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2875,Z6926,Z2875,Z2875⟩,⟨Z3793,Z7654,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4162 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,(R Z5283 u126 126),Z1121,Z1121⟩,⟨Z2237,Z6390,Z2237,Z2237⟩,⟨Z3084,(R (R (R Z7127 u64 64) u74 74) u92 92),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4484 u102 102) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1282 u91 91),(R (R Z5451 u91 91) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2605,Z6594,Z2605,Z2605⟩,⟨Z3373,Z7269,Z3373,Z3373⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4915 u15 15) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u1 Z1672 1),Z5854,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2736 53),Z6785,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3620,Z7476,Z3620,Z3620⟩⟩,⟨⟨Z914,(R (R Z5025 u15 15) u79 79),Z914,Z914⟩,⟨(R u103 Z2013 103),Z6174,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2905,Z6980,Z2905,Z2905⟩,⟨Z3837,(R Z7699 u92 92),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4224 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1151,(R Z5331 u26 26),Z1151,Z1151⟩,⟨(R u106 Z2272 106),(R Z6450 u92 92),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7162 u64 64) u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R Z4596 u112 112),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1367,(R Z5502 u91 91),Z1367,Z1367⟩,⟨Z2662,(R Z6652 u64 64),Z2662,Z2662⟩,⟨Z3422,Z7337,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4935 u15 15) u79 79) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1765,(R Z5986 u92 92),Z1765,Z1765⟩,⟨(R u53 Z2754 53),(R Z6833 u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3697,(R Z7525 u94 94),Z3697,Z3697⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5041 u15 15) u79 79) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2042,(R Z6232 u64 64),Z2042,Z2042⟩,⟨(R u121 Z2931 121),(R Z7040 u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3878,(R (R Z7753 u64 64) u94 94),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4296 u26 26),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1179,(R Z5384 u26 26),Z1179,Z1179⟩,⟨Z2407,(R Z6498 u92 92),Z2407,Z2407⟩,⟨Z3243,Z7196,Z3243,Z3243⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4642 u109 109) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1473,(R (R Z5681 u102 102) u109 109),Z1473,Z1473⟩,⟨Z2689,(R Z6708 u64 64),Z2689,Z2689⟩,⟨Z3491,(R Z7412 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R (R Z4957 u15 15) u79 79) u91 91),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u4 Z1834 4),Z6046,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2808 53),(R Z6889 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3738,(R (R Z7596 u64 64) u94 94),Z3738,Z3738⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5057 u26 26),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2105 u42 42),(R Z6292 u64 64),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z2948 57),(R Z7070 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R (R Z4064 u15 15) u79 79) u91 91),(R Z7822 u64 64),(R (R (R Z4064 u15 15) u79 79) u91 91),(R (R (R Z4064 u15 15) u79 79) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4118 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1087,(R Z5202 u26 26),Z1087,Z1087⟩,⟨Z2213,Z6344,Z2213,Z2213⟩,⟨(R u121 Z3027 121),(R (R Z7107 u74 74) u92 92),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z175,(R Z4396 u112 112),Z175,Z175⟩,⟨(R u96 Z1223 96),(R Z5407 u26 26),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6557 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3323,(R Z7237 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),Z4727,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z5821 u109 109) u112 112) u126 126),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2717,(R Z6753 u92 92),Z2717,Z2717⟩,⟨Z3585,(R Z7450 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R (R Z4994 u15 15) u79 79) u102 102) u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1928,(R Z6136 u74 74),Z1928,Z1928⟩,⟨(R Z2883 u64 64),Z6937,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3800,(R Z7666 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4171,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1126 u94 94),(R Z5297 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2241,Z6402,Z2241,Z2241⟩,⟨Z3092,(R (R Z7135 u74 74) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z225,(R Z4492 u102 102),Z225,Z225⟩,⟨(R (R Z1338 u74 74) u92 92),(R (R Z5479 u91 91) u126 126),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨Z2611,Z6602,Z2611,Z2611⟩,⟨Z3380,(R Z7282 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4919 u15 15) u79 79) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),(R Z5866 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2740 117),Z6800,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3637,(R Z7482 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z922,(R (R (R (R Z5029 u15 15) u79 79) u109 109) u112 112),Z922,Z922⟩,⟨(R u103 Z2020 103),(R Z6190 u92 92),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2909,(R Z6992 u94 94),Z2909,Z2909⟩,⟨Z3858,(R Z7706 u92 92),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4252,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,(R Z5336 u26 26),Z1160,Z1160⟩,⟨(R u106 Z2284 106),Z6462,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3180 u64 64),(R Z7170 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z334,Z4612,Z334,Z334⟩,⟨(R Z1418 u26 26),(R Z5557 u126 126),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2667,Z6664,Z2667,Z2667⟩,⟨Z3428,(R (R Z7352 u64 64) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z619,(R (R (R (R Z4940 u15 15) u26 26) u79 79) u102 102),Z619,Z619⟩,⟨(R u103 Z1796 103),Z5998,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2758 53),Z6850,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3718,(R Z7560 u64 64),Z3718,Z3718⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5045 u15 15) u79 79) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2047,(R Z6250 u92 92),Z2047,Z2047⟩,⟨(R u121 Z2935 121),(R Z7044 u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3882,(R Z7760 u94 94),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4307 u26 26) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1186,(R Z5389 u26 26),Z1186,Z1186⟩,⟨Z2459,(R Z6512 u92 92),Z2459,Z2459⟩,⟨Z3247,Z7212,Z3247,Z3247⟩⟩,⟨⟨(R u68 Z372 68),(R Z4652 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1496 u94 94),(R (R Z5687 u102 102) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2695,Z6719,Z2695,Z2695⟩,⟨Z3501,Z7421,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z4961 u15 15) u79 79) u91 91),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1848 68),(R Z6061 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),(R Z6893 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3758,(R Z7611 u64 64),Z3758,Z3758⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5081 u26 26) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6304,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u121 Z2976 121),(R Z7074 u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩,⟨(R (R Z4068 u15 15) u79 79),(R Z7836 u64 64),(R (R Z4068 u15 15) u79 79),(R (R Z4068 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4128 u26 26),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1098,(R (R Z5206 u26 26) u126 126),Z1098,Z1098⟩,⟨Z2224,Z6354,Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R Z7115 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z188 1),Z4411,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1235,(R Z5412 u26 26),Z1235,Z1235⟩,⟨Z2581,(R Z6562 u94 94),Z2581,Z2581⟩,⟨Z3341,(R Z7246 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4904 u15 15) u79 79),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1652 96),(R (R Z5835 u109 109) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u53 Z2724 53),(R Z6763 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3593,Z7461,Z3593,Z3593⟩⟩,⟨⟨Z897,(R (R (R Z4998 u15 15) u79 79) u102 102),Z897,Z897⟩,⟨(R Z1949 u46 46),(R Z6146 u74 74),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2895,Z6944,Z2895,Z2895⟩,⟨Z3808,Z7680,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4182 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1130,(R (R (R Z5315 u26 26) u91 91) u102 102),Z1130,Z1130⟩,⟨Z2249,Z6422,Z2249,Z2249⟩,⟨(R Z3101 u92 92),(R (R Z7144 u64 64) u74 74),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4500 u102 102),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1344,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1344,Z1344⟩,⟨Z2635,Z6622,Z2635,Z2635⟩,⟨Z3386,(R Z7292 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4923 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1724,Z5954,Z1724,Z1724⟩,⟨(R u117 Z2744 117),Z6816,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3647,(R Z7500 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z938,(R (R (R Z5033 u15 15) u79 79) u109 109),Z938,Z938⟩,⟨(R u103 Z2024 103),Z6206,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2917 57),(R Z7015 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3862,(R (R Z7722 u64 64) u92 92),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4268 u26 26) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1164,(R (R (R Z5356 u26 26) u102 102) u112 112),Z1164,Z1164⟩,⟨(R Z2316 u46 46),Z6474,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3211,Z7182,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z341 4),Z4620,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1450,(R Z5571 u112 112),Z1450,Z1450⟩,⟨Z2673,Z6678,Z2673,Z2673⟩,⟨Z3469,(R Z7387 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4946 u15 15) u26 26) u79 79),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1815,Z6010,Z1815,Z1815⟩,⟨(R u53 Z2762 53),Z6872,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3726,Z7575,Z3726,Z3726⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5049 u15 15) u79 79) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2055 u39 39),Z6262,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2939 121),(R Z7051 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z3914 u91 91),(R Z7775 u64 64),(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4324 u91 91) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1205,(R (R Z5393 u26 26) u109 109),Z1205,Z1205⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6530 u64 64) u92 92),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3259,Z7219,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z379 68),Z4674,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1509,(R (R Z5705 u102 102) u126 126),Z1509,Z1509⟩,⟨Z2701,(R Z6731 u74 74),Z2701,Z2701⟩,⟨Z3534,Z7428,Z3534,Z3534⟩⟩,⟨⟨Z811,(R (R (R Z4965 u15 15) u79 79) u91 91),Z811,Z811⟩,⟨(R u68 Z1857 68),Z6078,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2836 117),Z6902,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3763,(R Z7631 u64 64),Z3763,Z3763⟩⟩,⟨⟨(R u117 Z1053 117),(R Z5085 u26 26),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z6310 u94 94),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z2999,(R Z7080 u74 74),Z2999,Z2999⟩,⟨(R (R Z4088 u15 15) u79 79),(R Z7848 u64 64),(R (R Z4088 u15 15) u79 79),(R (R Z4088 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4154,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R Z5219 u91 91),Z1108,Z1108⟩,⟨Z2233,Z6366,Z2233,Z2233⟩,⟨(R Z3074 u64 64),(R (R Z7120 u74 74) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4417,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1270 121),(R (R Z5417 u26 26) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2598,Z6570,Z2598,Z2598⟩,⟨Z3355,(R (R Z7256 u64 64) u94 94),Z3355,Z3355⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4909 u15 15) u79 79) u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5839 u112 112),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u53 Z2729 53),(R Z6778 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3599,Z7468,Z3599,Z3599⟩⟩,⟨⟨Z905,(R (R (R Z5021 u15 15) u79 79) u109 109),Z905,Z905⟩,⟨(R u103 Z2008 103),(R Z6160 u74 74),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2901,(R Z6970 u64 64),Z2901,Z2901⟩,⟨Z3829,(R Z7687 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4191 u26 26),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1137,(R (R Z5323 u26 26) u91 91),Z1137,Z1137⟩,⟨(R Z2266 u42 42),Z6442,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3105,(R Z7150 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z281,(R (R Z4508 u102 102) u126 126),Z281,Z281⟩,⟨Z1353,(R Z5496 u91 91),Z1353,Z1353⟩,⟨Z2658,Z6634,Z2658,Z2658⟩,⟨Z3415,(R Z7319 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4930 u15 15) u79 79) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u106 Z1740 106),Z5972,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2749 117),Z6823,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3675,(R Z7511 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z950,(R (R (R Z5037 u15 15) u79 79) u112 112),Z950,Z950⟩,⟨(R u103 Z2028 103),Z6222,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2926 57),(R Z7030 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3874,(R (R Z7732 u64 64) u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4291 u26 26),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1174,(R (R (R Z5361 u26 26) u102 102) u126 126),Z1174,Z1174⟩,⟨Z2321,(R Z6490 u64 64),Z2321,Z2321⟩,⟨(R Z3233 u64 64),Z7190,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4632 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1469,(R Z5677 u102 102),Z1469,Z1469⟩,⟨Z2678,(R Z6688 u64 64),Z2678,Z2678⟩,⟨Z3479,Z7403,Z3479,Z3479⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R (R Z4950 u15 15) u26 26) u79 79) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1827 4),(R Z6026 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2786 117),(R Z6883 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3732,(R Z7582 u92 92),Z3732,Z3732⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5053 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2083,Z6276,Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R Z7062 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R (R (R Z4058 u15 15) u26 26) u79 79),(R Z7795 u64 64),(R (R (R Z4058 u15 15) u26 26) u79 79),(R (R (R Z4058 u15 15) u26 26) u79 79)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4350 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1212,(R (R Z5397 u26 26) u112 112),Z1212,Z1212⟩,⟨Z2507,(R Z6537 u94 94),Z2507,Z2507⟩,⟨Z3295,Z7224,Z3295,Z3295⟩⟩,⟨⟨(R u1 Z392 1),(R Z4688 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1564,(R (R Z5800 u112 112) u126 126),Z1564,Z1564⟩,⟨Z2706,(R (R Z6737 u74 74) u92 92),Z2706,Z2706⟩,⟨Z3546,(R Z7436 u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4972 u15 15) u79 79) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R Z6110 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6911,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,⟨Z3784,(R Z7640 u92 92),Z3784,Z3784⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5137 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2191,Z6322,Z2191,Z2191⟩,⟨(R u57 Z3003 57),(R Z7093 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4104 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4114 u15 15) u79 79) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,(R Z5194 u26 26),Z1070,Z1070⟩,⟨Z2207,Z6338,Z2207,Z2207⟩,⟨(R u57 Z3014 57),(R Z7101 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4376 u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1218,(R Z5404 u26 26),Z1218,Z1218⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6548 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3317,Z7233,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R Z4704 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1583 96),Z5815,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2714,Z6748,Z2714,Z2714⟩,⟨Z3581,(R Z7444 u94 94),Z3581,Z3581⟩⟩,⟨⟨Z859,(R (R (R Z4977 u15 15) u79 79) u126 126),Z859,Z859⟩,⟨(R u53 Z1888 53),(R (R Z6129 u74 74) u94 94),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2878,Z6933,Z2878,Z2878⟩,⟨Z3794,Z7657,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4164 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1123 u94 94),(R Z5287 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2238,Z6394,Z2238,Z2238⟩,⟨Z3086,(R (R Z7128 u74 74) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4486 u102 102) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R (R Z1335 u74 74) u92 92) u94 94),(R (R (R Z5452 u91 91) u102 102) u126 126),(R (R (R Z1335 u74 74) u92 92) u94 94),(R (R (R Z1335 u74 74) u92 92) u94 94)⟩,⟨Z2607,(R Z6597 u64 64),Z2607,Z2607⟩,⟨Z3375,Z7275,Z3375,Z3375⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4916 u15 15) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u1 Z1677 1),(R Z5855 u126 126),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u117 Z2737 117),Z6787,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3632,Z7477,Z3632,Z3632⟩⟩,⟨⟨Z915,(R (R Z5026 u15 15) u79 79),Z915,Z915⟩,⟨(R u103 Z2014 103),Z6176,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2906,(R Z6981 u64 64),Z2906,Z2906⟩,⟨Z3839,(R Z7702 u92 92),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z88,Z4244,Z88,Z88⟩,⟨Z1153,(R (R Z5332 u26 26) u109 109),Z1153,Z1153⟩,⟨Z2276,(R Z6453 u94 94),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7164 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u103 Z317 103),Z4600,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1403,(R (R Z5504 u91 91) u126 126),Z1403,Z1403⟩,⟨Z2663,Z6654,Z2663,Z2663⟩,⟨Z3424,Z7338,Z3424,Z3424⟩⟩,⟨⟨(R (R Z595 u74 74) u92 92),(R (R Z4936 u15 15) u79 79),(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨(R Z1787 u39 39),(R Z5989 u94 94),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2755 53),(R (R Z6838 u64 64) u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3703,(R (R Z7530 u64 64) u94 94),Z3703,Z3703⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5042 u15 15) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2044,Z6234,Z2044,Z2044⟩,⟨(R u121 Z2932 121),(R Z7041 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3879,(R Z7754 u94 94),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4303 u26 26),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1180,(R Z5386 u26 26),Z1180,Z1180⟩,⟨Z2413,(R Z6502 u92 92),Z2413,Z2413⟩,⟨Z3244,Z7197,Z3244,Z3244⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4643 u109 109) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1485,(R (R Z5683 u102 102) u109 109),Z1485,Z1485⟩,⟨Z2690,(R Z6710 u64 64),Z2690,Z2690⟩,⟨Z3493,Z7414,Z3493,Z3493⟩⟩,⟨⟨Z758,(R (R (R (R Z4958 u15 15) u79 79) u91 91) u109 109),Z758,Z758⟩,⟨(R u4 Z1836 4),Z6050,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2810 53),(R (R Z6890 u74 74) u92 92),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3739,Z7599,Z3739,Z3739⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5073 u26 26) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6294,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2951 57),(R (R Z7071 u74 74) u92 92),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R (R Z4065 u15 15) u79 79),(R Z7826 u64 64),(R (R Z4065 u15 15) u79 79),(R (R Z4065 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4120 u15 15) u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1088,(R Z5203 u26 26),Z1088,Z1088⟩,⟨Z2220,(R Z6346 u64 64),Z2220,Z2220⟩,⟨(R u121 Z3028 121),(R Z7110 u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4398,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),(R Z5408 u26 26),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2560,(R Z6558 u94 94),Z2560,Z2560⟩,⟨Z3327,(R (R Z7238 u92 92) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z431 65),Z4728,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1640 96),(R (R Z5826 u109 109) u126 126),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2718,Z6758,Z2718,Z2718⟩,⟨Z3586,(R (R Z7452 u64 64) u94 94),Z3586,Z3586⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R (R Z4995 u15 15) u79 79) u102 102) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1937,(R Z6137 u74 74),Z1937,Z1937⟩,⟨Z2891,Z6938,Z2891,Z2891⟩,⟨Z3803,(R Z7672 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4175,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1127 u94 94),(R Z5305 u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,(R Z6406 u92 92),Z2242,Z2242⟩,⟨Z3095,(R (R (R Z7136 u64 64) u74 74) u94 94),Z3095,Z3095⟩⟩,⟨⟨Z228,(R Z4494 u102 102),Z228,Z228⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5480 u91 91),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2613,Z6606,Z2613,Z2613⟩,⟨Z3382,(R Z7286 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4920 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1700 65),(R Z5872 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2741 117),Z6803,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3641,Z7486,Z3641,Z3641⟩⟩,⟨⟨Z928,(R (R (R Z5030 u15 15) u79 79) u109 109),Z928,Z928⟩,⟨(R u103 Z2021 103),(R Z6193 u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2910,(R (R Z7000 u64 64) u94 94),Z2910,Z2910⟩,⟨Z3859,(R (R Z7717 u64 64) u92 92),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4254 u26 26) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,(R Z5339 u26 26),Z1161,Z1161⟩,⟨(R Z2293 u112 112),Z6466,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7171 u64 64) u74 74),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4616 u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1419 u32 32),Z5558,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2668,Z6666,Z2668,Z2668⟩,⟨Z3430,(R (R Z7361 u64 64) u94 94),Z3430,Z3430⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z4943 u15 15) u26 26) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u103 Z1803 103),Z6002,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2759 53),Z6853,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3719,(R Z7566 u64 64),Z3719,Z3719⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5046 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2050,(R Z6253 u94 94),Z2050,Z2050⟩,⟨(R u121 Z2936 121),(R Z7046 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3883,(R (R Z7762 u64 64) u94 94),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4308 u26 26) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1189,(R (R (R Z5390 u26 26) u109 109) u112 112),Z1189,Z1189⟩,⟨Z2461,(R Z6514 u92 92),Z2461,Z2461⟩,⟨Z3256,(R Z7214 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z373 68),(R Z4656 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1497 u94 94),(R (R (R Z5691 u102 102) u112 112) u126 126),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2697,(R Z6720 u92 92),Z2697,Z2697⟩,⟨Z3503,(R Z7422 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4962 u15 15) u79 79) u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1851 68),(R Z6062 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2833 117),(R Z6895 u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3759,(R Z7617 u64 64),Z3759,Z3759⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5082 u26 26),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2164 106),(R Z6306 u92 92),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7076 u74 74),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R (R (R Z4076 u15 15) u79 79) u102 102),(R Z7841 u64 64),(R (R (R Z4076 u15 15) u79 79) u102 102),(R (R (R Z4076 u15 15) u79 79) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1100,(R Z5207 u26 26),Z1100,Z1100⟩,⟨Z2225,(R Z6358 u92 92),Z2225,Z2225⟩,⟨Z3052,(R Z7116 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z192 1),Z4412,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u57 Z1248 57),(R Z5414 u26 26),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2582,(R (R Z6565 u64 64) u94 94),Z2582,Z2582⟩,⟨Z3351,(R (R Z7247 u64 64) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z4905 u15 15) u26 26) u79 79),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5836 u109 109),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u53 Z2725 53),Z6766,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3594,Z7462,Z3594,Z3594⟩⟩,⟨⟨Z899,(R (R (R Z4999 u15 15) u79 79) u102 102),Z899,Z899⟩,⟨(R u103 Z2004 103),(R Z6148 u74 74),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2897,(R Z6945 u64 64),Z2897,Z2897⟩,⟨Z3823,(R Z7681 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1132,(R (R Z5318 u26 26) u91 91),Z1132,Z1132⟩,⟨Z2259,Z6426,Z2259,Z2259⟩,⟨(R Z3102 u92 92),(R Z7146 u74 74),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4504 u102 102),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1346,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1346,Z1346⟩,⟨Z2639,(R Z6626 u64 64),Z2639,Z2639⟩,⟨Z3390,Z7295,Z3390,Z3390⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4925 u15 15) u79 79) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1734 u42 42),(R Z5958 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2745 117),(R Z6817 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3649,(R Z7501 u92 92),Z3649,Z3649⟩⟩,⟨⟨Z940,(R (R (R (R Z5034 u15 15) u79 79) u109 109) u126 126),Z940,Z940⟩,⟨(R u103 Z2025 103),Z6210,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2918 57),(R Z7021 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3866,(R (R Z7726 u64 64) u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4284 u26 26) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1165,(R (R Z5357 u26 26) u102 102),Z1165,Z1165⟩,⟨(R Z2318 u46 46),Z6482,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3230,Z7186,Z3230,Z3230⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4624 u109 109) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1452,Z5583,Z1452,Z1452⟩,⟨Z2674,Z6680,Z2674,Z2674⟩,⟨Z3470,(R Z7396 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4947 u15 15) u26 26) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1818,Z6018,Z1818,Z1818⟩,⟨(R u53 Z2763 53),(R Z6873 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3727,Z7576,Z3727,Z3727⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5050 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2062 103),Z6270,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2940 121),(R (R Z7052 u64 64) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3970,(R Z7781 u64 64),Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4336 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1207 u32 32),(R (R Z5394 u26 26) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6532 u64 64) u92 92),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3260,Z7220,Z3260,Z3260⟩⟩,⟨⟨Z384,Z4676,Z384,Z384⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z5706 u102 102),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨Z2703,(R Z6733 u74 74),Z2703,Z2703⟩,⟨Z3538,Z7432,Z3538,Z3538⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4967 u15 15) u79 79) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z6094,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2843 117),Z6904,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3776,(R Z7632 u64 64),Z3776,Z3776⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5086 u26 26) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2176 106),Z6314,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3000 57),(R (R Z7081 u64 64) u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R (R (R Z4092 u15 15) u79 79) u109 109),(R Z7852 u64 64),(R (R (R Z4092 u15 15) u79 79) u109 109),(R (R (R Z4092 u15 15) u79 79) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4156,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5221 u91 91),Z1114,Z1114⟩,⟨Z2234,Z6370,Z2234,Z2234⟩,⟨(R Z3075 u64 64),(R (R Z7122 u74 74) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4419,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1271 121),(R (R Z5424 u91 91) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2599,Z6580,Z2599,Z2599⟩,⟨Z3357,Z7259,Z3357,Z3357⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4912 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z5843 u112 112),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u53 Z2731 53),Z6779,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3601,Z7472,Z3601,Z3601⟩⟩,⟨⟨Z908,(R (R (R Z5022 u15 15) u79 79) u112 112),Z908,Z908⟩,⟨(R u103 Z2009 103),(R Z6162 u74 74),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2902,(R Z6971 u92 92),Z2902,Z2902⟩,⟨Z3830,(R (R Z7688 u92 92) u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4192 u26 26),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1141,(R (R Z5324 u26 26) u91 91),Z1141,Z1141⟩,⟨(R Z2268 u42 42),(R Z6445 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7151 u64 64) u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4510 u102 102),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1358,(R (R Z5497 u91 91) u126 126),Z1358,Z1358⟩,⟨Z2659,Z6642,Z2659,Z2659⟩,⟨Z3417,Z7320,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4932 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u106 Z1746 106),Z5974,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2750 117),Z6826,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3689,(R Z7516 u92 92),Z3689,Z3689⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5038 u15 15) u79 79) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2029 103),Z6224,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2928 57),(R Z7035 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3875,(R Z7735 u94 94),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4292 u26 26),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1176,(R (R Z5362 u26 26) u102 102),Z1176,Z1176⟩,⟨Z2401,(R Z6492 u64 64),Z2401,Z2401⟩,⟨(R Z3234 u64 64),(R Z7191 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4636 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1470,(R (R Z5678 u102 102) u126 126),Z1470,Z1470⟩,⟨Z2679,Z6702,Z2679,Z2679⟩,⟨Z3481,Z7409,Z3481,Z3481⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R (R Z4951 u15 15) u26 26) u79 79),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u4 Z1828 4),(R Z6028 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z6884 u74 74),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3733,(R Z7586 u92 92),Z3733,Z3733⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5054 u15 15) u79 79) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2095 57),Z6284,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R Z7066 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R (R (R Z4060 u15 15) u26 26) u79 79),(R Z7796 u64 64),(R (R (R Z4060 u15 15) u26 26) u79 79),(R (R (R Z4060 u15 15) u26 26) u79 79)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4352 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1213 96),(R (R Z5399 u26 26) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6538 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u96 Z3297 96),Z7225,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u1 Z398 1),Z4692,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1566,(R Z5801 u112 112),Z1566,Z1566⟩,⟨Z2707,(R Z6740 u74 74),Z2707,Z2707⟩,⟨Z3547,(R Z7438 u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4973 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),(R Z6112 u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2847 117),Z6914,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3786,(R Z7641 u92 92),Z3786,Z3786⟩⟩,⟨⟨(R u117 Z1064 117),Z5183,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2194,Z6326,Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R (R Z7094 u64 64) u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4107 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4115 u15 15) u79 79) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R (R Z5196 u26 26) u102 102),Z1076,Z1076⟩,⟨Z2210,Z6340,Z2210,Z2210⟩,⟨(R u57 Z3015 57),(R Z7105 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z173 68),Z4388,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1219 96),(R Z5405 u26 26),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6549 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3319,Z7235,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),Z4708,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1588 96),(R Z5816 u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2715,Z6749,Z2715,Z2715⟩,⟨Z3582,(R Z7447 u94 94),Z3582,Z3582⟩⟩,⟨⟨Z864,(R (R Z4978 u15 15) u79 79),Z864,Z864⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z6130 u74 74) u94 94),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R Z2880 u64 64),Z6934,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3797,Z7661,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4167,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1124 u94 94),(R (R Z5290 u109 109) u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2239,(R Z6398 u64 64),Z2239,Z2239⟩,⟨Z3089,(R (R Z7131 u74 74) u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4488 u102 102) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5453 u91 91) u102 102),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2608,(R Z6598 u64 64),Z2608,Z2608⟩,⟨Z3376,(R Z7277 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4917 u15 15) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1689 65),(R Z5860 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2738 117),Z6791,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3633,(R Z7478 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z916,(R (R (R Z5027 u15 15) u79 79) u126 126),Z916,Z916⟩,⟨(R u103 Z2016 103),Z6182,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2907,(R Z6986 u92 92),Z2907,Z2907⟩,⟨Z3840,(R Z7703 u92 92),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4246 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,(R (R Z5333 u26 26) u112 112),Z1156,Z1156⟩,⟨Z2278,(R Z6454 u94 94),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7165 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u103 Z323 103),Z4604,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1404,(R (R Z5506 u91 91) u126 126),Z1404,Z1404⟩,⟨Z2665,Z6656,Z2665,Z2665⟩,⟨Z3425,(R Z7342 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z599,(R (R (R (R Z4937 u15 15) u26 26) u79 79) u91 91),Z599,Z599⟩,⟨(R Z1788 u39 39),(R Z5990 u94 94),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2756 53),(R Z6842 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3706,(R Z7538 u64 64),Z3706,Z3706⟩⟩,⟨⟨Z970,(R (R Z5043 u15 15) u79 79),Z970,Z970⟩,⟨Z2045,Z6236,Z2045,Z2045⟩,⟨(R u121 Z2933 121),(R (R Z7042 u74 74) u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3880,(R Z7756 u94 94),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4305 u26 26) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1181,(R Z5387 u26 26),Z1181,Z1181⟩,⟨(R u103 Z2444 103),(R Z6506 u92 92),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3245,Z7200,Z3245,Z3245⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4644 u109 109) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1487,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1487,Z1487⟩,⟨Z2693,(R Z6713 u74 74),Z2693,Z2693⟩,⟨Z3495,Z7417,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R (R Z4959 u15 15) u79 79) u91 91) u112 112),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1837 4),Z6054,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),(R (R Z6891 u74 74) u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3741,Z7603,Z3741,Z3741⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5076 u26 26) u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6298,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2974 121),(R (R Z7072 u74 74) u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨(R (R Z4066 u15 15) u79 79),(R Z7831 u64 64),(R (R Z4066 u15 15) u79 79),(R (R Z4066 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4126 u26 26),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1090,(R Z5204 u26 26),Z1090,Z1090⟩,⟨Z2221,(R Z6348 u64 64),Z2221,Z2221⟩,⟨(R u121 Z3036 121),(R Z7112 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4400,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1228 96),(R Z5409 u26 26),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2576,(R Z6560 u94 94),Z2576,Z2576⟩,⟨Z3331,(R Z7242 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R Z436 u74 74),(R Z4730 u126 126),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u96 Z1641 96),(R (R Z5830 u109 109) u126 126),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u53 Z2721 53),Z6761,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3589,Z7455,Z3589,Z3589⟩⟩,⟨⟨(R Z890 u26 26),(R (R (R Z4996 u15 15) u79 79) u102 102),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R Z1945 u46 46),(R Z6138 u74 74),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2892,Z6940,Z2892,Z2892⟩,⟨Z3805,Z7676,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4179,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u94 94),(R Z5310 u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2247,(R Z6409 u94 94),Z2247,Z2247⟩,⟨Z3099,(R Z7139 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R Z249 u14 14),(R Z4496 u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R (R Z5481 u91 91) u109 109) u112 112),(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R (R Z1340 u74 74) u92 92) u94 94)⟩,⟨Z2623,Z6610,Z2623,Z2623⟩,⟨Z3384,Z7290,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4921 u15 15) u26 26) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1706,(R Z5914 u94 94),Z1706,Z1706⟩,⟨(R u117 Z2742 117),(R Z6805 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3642,(R Z7487 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z932,(R (R (R Z5031 u15 15) u79 79) u109 109),Z932,Z932⟩,⟨(R u103 Z2022 103),Z6200,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2911,Z7003,Z2911,Z2911⟩,⟨Z3860,(R Z7720 u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4256 u26 26) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1162,(R (R Z5354 u26 26) u102 102),Z1162,Z1162⟩,⟨Z2308,Z6470,Z2308,Z2308⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7172 u64 64) u74 74),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4617,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5564 u109 109) u126 126),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2671,(R Z6670 u64 64),Z2671,Z2671⟩,⟨Z3441,Z7367,Z3441,Z3441⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R (R Z4944 u15 15) u26 26) u79 79) u109 109),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1805,Z6006,Z1805,Z1805⟩,⟨(R u53 Z2760 53),(R Z6855 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3722,(R Z7567 u92 92),Z3722,Z3722⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5047 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2052 u39 39),(R Z6254 u94 94),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2937 121),(R Z7047 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3884,(R (R Z7767 u64 64) u94 94),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4310 u26 26),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1192,(R (R Z5391 u26 26) u109 109),Z1192,Z1192⟩,⟨Z2463,(R Z6524 u92 92),Z2463,Z2463⟩,⟨Z3257,Z7215,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4668 u112 112) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1498 u94 94),(R (R Z5696 u102 102) u126 126),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2699,Z6725,Z2699,Z2699⟩,⟨Z3505,(R Z7423 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1853 68),Z6070,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2834 117),(R Z6899 u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3761,(R Z7622 u64 64),Z3761,Z3761⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5083 u26 26),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6308 u92 92),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 Z2981 121),(R Z7077 u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨(R (R Z4085 u15 15) u79 79),(R Z7842 u64 64),(R (R Z4085 u15 15) u79 79),(R (R Z4085 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4143 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R Z5213 u91 91),Z1103,Z1103⟩,⟨Z2228,(R Z6361 u94 94),Z2228,Z2228⟩,⟨Z3072,(R (R Z7117 u64 64) u74 74),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z193 1),(R Z4414 u126 126),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1250 57),(R (R Z5415 u26 26) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2584,(R (R Z6566 u64 64) u94 94),Z2584,Z2584⟩,⟨Z3352,(R Z7248 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z4906 u15 15) u79 79) u91 91),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5837 u109 109) u126 126),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u53 Z2726 53),Z6767,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3595,Z7466,Z3595,Z3595⟩⟩,⟨⟨Z901,(R (R (R (R Z5000 u15 15) u79 79) u102 102) u126 126),Z901,Z901⟩,⟨(R u103 Z2005 103),(R Z6149 u74 74),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2898,Z6953,Z2898,Z2898⟩,⟨Z3826,Z7685,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4187,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,(R (R (R Z5319 u26 26) u91 91) u109 109),Z1134,Z1134⟩,⟨Z2261,Z6438,Z2261,Z2261⟩,⟨(R Z3103 u92 92),(R Z7147 u74 74),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4505 u102 102) u126 126),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1347,(R (R Z5493 u91 91) u112 112),Z1347,Z1347⟩,⟨Z2646,(R Z6628 u64 64),Z2646,Z2646⟩,⟨Z3412,Z7301,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4928 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1736 u42 42),Z5962,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2747 117),(R Z6818 u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3651,Z7509,Z3651,Z3651⟩⟩,⟨⟨Z941,(R (R (R Z5035 u15 15) u79 79) u109 109),Z941,Z941⟩,⟨(R u103 Z2026 103),Z6212,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2921 57),Z7024,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3868,(R Z7730 u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4287 u26 26) u112 112),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1167,(R (R Z5358 u26 26) u102 102),Z1167,Z1167⟩,⟨(R Z2319 u46 46),Z6484,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3231,(R Z7187 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u4 Z346 4),(R Z4626 u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1455,(R Z5584 u126 126),Z1455,Z1455⟩,⟨Z2675,Z6682,Z2675,Z2675⟩,⟨Z3471,(R Z7397 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4948 u15 15) u26 26) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u4 Z1822 4),Z6020,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2780 117),(R Z6877 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3729,(R Z7577 u64 64),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5051 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2066 103),Z6272,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2941 121),(R Z7053 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R (R Z4052 u15 15) u79 79),(R Z7786 u64 64),(R (R Z4052 u15 15) u79 79),(R (R Z4052 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4340 u91 91) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z5395 u26 26) u109 109) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6534 u94 94),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3261,Z7221,Z3261,Z3261⟩⟩,⟨⟨Z387,Z4679,Z387,Z387⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R Z5794 u109 109) u126 126),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨Z2704,(R Z6734 u74 74),Z2704,Z2704⟩,⟨Z3539,(R Z7433 u64 64),Z3539,Z3539⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4970 u15 15) u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1860 68),(R Z6098 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6905,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨Z3778,(R Z7637 u92 92),Z3778,Z3778⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5087 u26 26),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6318,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z3001 57),(R (R Z7084 u74 74) u92 92),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R (R Z4096 u15 15) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4158 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R Z5228 u112 112),Z1115,Z1115⟩,⟨Z2235,Z6374,Z2235,Z2235⟩,⟨(R Z3077 u64 64),(R (R Z7123 u74 74) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4420,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),(R Z5430 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2601,Z6584,Z2601,Z2601⟩,⟨Z3359,Z7263,Z3359,Z3359⟩⟩,⟨⟨Z517,(R (R (R Z4913 u15 15) u79 79) u109 109),Z517,Z517⟩,⟨Z1659,(R (R Z5845 u112 112) u126 126),Z1659,Z1659⟩,⟨(R u53 Z2732 53),Z6781,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3603,(R Z7473 u64 64),Z3603,Z3603⟩⟩,⟨⟨Z911,(R (R Z5023 u15 15) u79 79),Z911,Z911⟩,⟨(R u103 Z2010 103),(R (R Z6166 u64 64) u74 74),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2903,Z6973,Z2903,Z2903⟩,⟨Z3833,(R (R Z7691 u92 92) u94 94),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4196 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1146,(R (R (R Z5325 u26 26) u91 91) u126 126),Z1146,Z1146⟩,⟨(R u106 Z2270 106),(R Z6446 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7160 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4512 u102 102),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1363,(R Z5500 u91 91),Z1363,Z1363⟩,⟨Z2660,Z6646,Z2660,Z2660⟩,⟨Z3418,(R Z7331 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4933 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u106 Z1752 106),Z5978,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2751 117),Z6827,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3691,(R Z7520 u92 92),Z3691,Z3691⟩⟩,⟨⟨Z966,(R (R (R Z5039 u15 15) u79 79) u112 112),Z966,Z966⟩,⟨Z2030,Z6226,Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R Z7036 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3876,(R Z7738 u94 94),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4294 u26 26),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1177,(R (R Z5382 u26 26) u109 109),Z1177,Z1177⟩,⟨Z2402,(R (R Z6493 u92 92) u94 94),Z2402,Z2402⟩,⟨(R Z3235 u64 64),Z7193,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4640 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1471,(R Z5679 u102 102),Z1471,Z1471⟩,⟨Z2683,Z6704,Z2683,Z2683⟩,⟨Z3488,(R Z7410 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u4 Z1831 4),Z6034,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,(R Z6885 u74 74),Z2806,Z2806⟩,⟨Z3735,(R (R Z7587 u64 64) u92 92),Z3735,Z3735⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5055 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2100 57),Z6286,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2945 121),(R (R Z7067 u64 64) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z7816 u64 64),(R (R (R Z4061 u15 15) u79 79) u91 91),(R (R (R Z4061 u15 15) u79 79) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4359 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1215,(R (R (R Z5401 u26 26) u112 112) u126 126),Z1215,Z1215⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6541 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u96 Z3299 96),(R Z7226 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u1 Z401 1),Z4699,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1568,Z5802,Z1568,Z1568⟩,⟨Z2709,(R Z6742 u74 74),Z2709,Z2709⟩,⟨Z3548,(R Z7439 u92 92),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4974 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z6114 u74 74),Z1871,Z1871⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6915,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,⟨Z3787,(R (R Z7642 u64 64) u92 92),Z3787,Z3787⟩⟩,⟨⟨(R u117 Z1065 117),Z5184,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2196,Z6328,Z2196,Z2196⟩,⟨(R u57 Z3011 57),(R Z7095 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4108 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4116 u15 15) u79 79) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1084,(R (R Z5201 u26 26) u112 112),Z1084,Z1084⟩,⟨Z2212,Z6342,Z2212,Z2212⟩,⟨(R u121 Z3026 121),(R (R Z7106 u64 64) u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4392 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1222 96),(R (R Z5406 u26 26) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6552 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3321,Z7236,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R Z4724 u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1594,(R (R Z5819 u109 109) u112 112),Z1594,Z1594⟩,⟨Z2716,Z6752,Z2716,Z2716⟩,⟨Z3583,(R Z7448 u94 94),Z3583,Z3583⟩⟩,⟨⟨Z871,(R (R (R Z4993 u15 15) u79 79) u102 102),Z871,Z871⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6134 u74 74),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2881 u64 64),(R Z6935 u92 92),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3799,Z7665,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4170,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,(R (R Z5296 u112 112) u126 126),Z1125,Z1125⟩,⟨Z2240,(R Z6400 u64 64),Z2240,Z2240⟩,⟨Z3090,(R (R Z7132 u74 74) u94 94),Z3090,Z3090⟩⟩,⟨⟨(R u65 Z219 65),(R Z4491 u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R Z5474 u91 91) u112 112),(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z1337 u74 74) u92 92) u94 94)⟩,⟨Z2610,(R Z6600 u64 64),Z2610,Z2610⟩,⟨Z3378,Z7280,Z3378,Z3378⟩⟩,⟨⟨Z546,(R (R Z4918 u15 15) u79 79),Z546,Z546⟩,⟨(R u65 Z1692 65),Z5861,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2739 117),(R Z6792 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3635,Z7481,Z3635,Z3635⟩⟩,⟨⟨Z917,(R (R Z5028 u15 15) u79 79),Z917,Z917⟩,⟨(R u103 Z2018 103),Z6186,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2908,(R (R Z6991 u64 64) u92 92),Z2908,Z2908⟩,⟨Z3854,(R (R Z7704 u64 64) u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4248 u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R Z5334 u26 26),Z1158,Z1158⟩,⟨(R u106 Z2282 106),Z6458,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7166 u64 64) u74 74),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z328 u79 79),Z4608,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5531 u102 102),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2666,Z6662,Z2666,Z2666⟩,⟨Z3427,(R Z7347 u92 92),Z3427,Z3427⟩⟩,⟨⟨Z618,(R (R (R Z4938 u15 15) u26 26) u79 79),Z618,Z618⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨(R u53 Z2757 53),(R (R Z6847 u64 64) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3716,(R Z7556 u64 64),Z3716,Z3716⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5044 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2046,Z6246,Z2046,Z2046⟩,⟨(R u121 Z2934 121),(R (R Z7043 u74 74) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3881,(R (R Z7758 u64 64) u94 94),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4306 u26 26) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1182,(R (R Z5388 u26 26) u126 126),Z1182,Z1182⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R Z6510 u92 92),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,⟨Z3246,(R Z7201 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z371 68),(R Z4648 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1495 u94 94),(R (R Z5686 u102 102) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2694,Z6716,Z2694,Z2694⟩,⟨Z3498,Z7418,Z3498,Z3498⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4960 u15 15) u79 79) u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1838 4),(R Z6058 u92 92),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),(R Z6892 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3756,(R Z7604 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z1023,(R (R Z5080 u26 26) u109 109),Z1023,Z1023⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6302,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7073 u74 74),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,⟨(R (R Z4067 u15 15) u79 79),(R Z7832 u64 64),(R (R Z4067 u15 15) u79 79),(R (R Z4067 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4127 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1093,(R Z5205 u26 26),Z1093,Z1093⟩,⟨Z2222,Z6350,Z2222,Z2222⟩,⟨(R u121 Z3037 121),(R Z7113 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4408,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1231,(R Z5411 u26 26),Z1231,Z1231⟩,⟨Z2580,(R Z6561 u94 94),Z2580,Z2580⟩,⟨Z3337,(R Z7243 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4732 u126 126),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u96 Z1642 96),(R (R Z5833 u109 109) u126 126),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u53 Z2722 53),Z6762,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3591,(R Z7460 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z895,(R (R (R Z4997 u15 15) u79 79) u102 102),Z895,Z895⟩,⟨(R Z1948 u46 46),(R Z6142 u74 74),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2894,Z6943,Z2894,Z2894⟩,⟨Z3806,(R Z7677 u64 64),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4180,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z5313 u26 26) u91 91),Z1129,Z1129⟩,⟨Z2248,Z6418,Z2248,Z2248⟩,⟨(R Z3100 u92 92),(R Z7143 u74 74),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4499 u102 102),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1343,(R (R Z5485 u91 91) u109 109),Z1343,Z1343⟩,⟨Z2634,Z6618,Z2634,Z2634⟩,⟨Z3385,(R Z7291 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1712,Z5947,Z1712,Z1712⟩,⟨(R u117 Z2743 117),Z6806,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3644,(R Z7488 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z935,(R (R (R Z5032 u15 15) u79 79) u109 109),Z935,Z935⟩,⟨(R u103 Z2023 103),Z6202,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2914 57),(R Z7008 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3861,(R Z7721 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4258 u26 26),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1163,(R (R (R Z5355 u26 26) u102 102) u109 109),Z1163,Z1163⟩,⟨Z2313,Z6472,Z2313,Z2313⟩,⟨(R Z3183 u46 46),Z7176,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z340 4),Z4619,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1447,(R (R Z5570 u112 112) u126 126),Z1447,Z1447⟩,⟨Z2672,(R Z6672 u64 64),Z2672,Z2672⟩,⟨Z3445,(R Z7369 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R (R Z4945 u15 15) u26 26) u79 79) u112 112),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u103 Z1808 103),Z6008,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2761 53),Z6857,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3725,Z7572,Z3725,Z3725⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5048 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2053 u39 39),Z6258,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2938 121),(R Z7048 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3885,(R (R Z7768 u64 64) u94 94),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4312 u26 26),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1203 u32 32),(R (R Z5392 u26 26) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2472,(R Z6526 u92 92),Z2472,Z2472⟩,⟨Z3258,(R Z7217 u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u68 Z378 68),(R Z4672 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1499,(R Z5697 u102 102),Z1499,Z1499⟩,⟨Z2700,(R Z6730 u64 64),Z2700,Z2700⟩,⟨Z3531,Z7426,Z3531,Z3531⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R (R (R Z4964 u15 15) u79 79) u91 91) u126 126),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1854 68),Z6074,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6900 u64 64) u74 74),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,⟨Z3762,(R Z7626 u64 64),Z3762,Z3762⟩⟩,⟨⟨(R u53 Z1039 53),(R Z5084 u26 26),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z6309 u94 94),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7079 u74 74),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R (R Z4087 u15 15) u79 79),(R Z7847 u64 64),(R (R Z4087 u15 15) u79 79),(R (R Z4087 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4144 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R (R Z5215 u91 91) u112 112),Z1105,Z1105⟩,⟨Z2230,(R Z6362 u94 94),Z2230,Z2230⟩,⟨(R Z3073 u64 64),(R (R Z7119 u74 74) u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4416 u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),(R Z5416 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2585,(R (R Z6568 u64 64) u94 94),Z2585,Z2585⟩,⟨Z3353,(R Z7254 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z493,(R (R Z4907 u15 15) u79 79),Z493,Z493⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z5838 u112 112),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u53 Z2728 53),(R Z6768 u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3596,(R Z7467 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z903,(R (R (R Z5001 u15 15) u79 79) u102 102),Z903,Z903⟩,⟨(R u103 Z2007 103),(R Z6150 u74 74),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2900,(R Z6958 u64 64),Z2900,Z2900⟩,⟨Z3827,(R Z7686 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4190 u26 26),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,(R (R (R Z5320 u26 26) u91 91) u112 112),Z1135,Z1135⟩,⟨(R Z2264 u42 42),Z6440,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3104 u92 92),(R Z7149 u74 74),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4506 u102 102) u126 126),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1349,(R Z5494 u91 91),Z1349,Z1349⟩,⟨Z2649,Z6630,Z2649,Z2649⟩,⟨Z3413,(R Z7306 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4929 u15 15) u79 79) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1738 u42 42),Z5970,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2748 117),Z6820,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3671,Z7510,Z3671,Z3671⟩⟩,⟨⟨Z942,(R (R (R Z5036 u15 15) u79 79) u112 112),Z942,Z942⟩,⟨(R u103 Z2027 103),Z6214,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2922 57),(R Z7026 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3873,(R (R Z7731 u64 64) u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4290 u26 26),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1172,(R (R Z5360 u26 26) u102 102),Z1172,Z1172⟩,⟨(R Z2320 u46 46),Z6486,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3232 u64 64),Z7189,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4628 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1459,Z5585,Z1459,Z1459⟩,⟨Z2677,(R Z6686 u64 64),Z2677,Z2677⟩,⟨Z3472,(R Z7400 u92 92),Z3472,Z3472⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z4949 u15 15) u26 26) u79 79),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u4 Z1825 4),Z6022,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2783 117),(R Z6882 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3730,(R (R Z7578 u92 92) u94 94),Z3730,Z3730⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5052 u15 15) u79 79) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6274,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u121 Z2942 121),(R Z7056 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R Z4056 u15 15) u79 79),(R Z7790 u64 64),(R (R Z4056 u15 15) u79 79),(R (R Z4056 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4344 u91 91) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1210 96),(R (R Z5396 u26 26) u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2479 u64 64),(R Z6536 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3263,Z7222,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z389 1),Z4684,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z5795 u109 109),Z1553,Z1553⟩,⟨Z2705,(R Z6736 u74 74),Z2705,Z2705⟩,⟨Z3540,(R Z7435 u92 92),Z3540,Z3540⟩⟩,⟨⟨Z833,(R (R (R Z4971 u15 15) u79 79) u109 109),Z833,Z833⟩,⟨(R u68 Z1862 68),(R Z6100 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2845 117),Z6910,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3780,(R Z7638 u92 92),Z3780,Z3780⟩⟩,⟨⟨(R u117 Z1059 117),(R (R Z5130 u102 102) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2189,Z6320,Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R Z7087 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4100 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4160 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1118,(R Z5277 u109 109),Z1118,Z1118⟩,⟨Z2236,Z6378,Z2236,Z2236⟩,⟨Z3083,(R (R Z7126 u74 74) u92 92),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4482 u102 102) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5447 u91 91) u102 102) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2602,Z6592,Z2602,Z2602⟩,⟨Z3372,(R Z7264 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4914 u15 15) u79 79) u112 112),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u1 Z1663 1),(R (R Z5848 u112 112) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),(R Z6782 u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3613,Z7474,Z3613,Z3613⟩⟩,⟨⟨Z913,(R (R Z5024 u15 15) u79 79),Z913,Z913⟩,⟨(R u103 Z2012 103),(R (R Z6168 u64 64) u74 74),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2904,Z6976,Z2904,Z2904⟩,⟨Z3835,(R (R (R Z7696 u64 64) u92 92) u94 94),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4220,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1148,(R (R Z5326 u26 26) u91 91),Z1148,Z1148⟩,⟨(R u106 Z2271 106),(R Z6448 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7161 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4592 u109 109),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1364,(R (R Z5501 u91 91) u126 126),Z1364,Z1364⟩,⟨Z2661,(R Z6650 u64 64),Z2661,Z2661⟩,⟨Z3420,(R Z7332 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4934 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1761 u102 102),Z5982,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2752 117),(R Z6828 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3692,(R (R Z7521 u64 64) u92 92),Z3692,Z3692⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R (R Z5040 u15 15) u79 79) u112 112) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2041,(R Z6230 u64 64),Z2041,Z2041⟩,⟨(R u121 Z2930 121),(R Z7038 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3877,(R (R Z7747 u64 64) u94 94),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4295 u26 26),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1178,(R (R Z5383 u26 26) u112 112),Z1178,Z1178⟩,⟨Z2404,(R (R Z6494 u92 92) u94 94),Z2404,Z2404⟩,⟨Z3237,Z7194,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4641 u109 109) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1472,(R (R (R Z5680 u102 102) u109 109) u112 112),Z1472,Z1472⟩,⟨Z2684,(R Z6706 u64 64),Z2684,Z2684⟩,⟨Z3489,Z7411,Z3489,Z3489⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R (R Z4954 u15 15) u79 79) u91 91) u102 102),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u4 Z1833 4),Z6042,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),(R Z6886 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3737,(R Z7588 u94 94),Z3737,Z3737⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5056 u15 15) u79 79) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2102 57),(R Z6290 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),(R Z7069 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z7817 u64 64),(R (R (R Z4063 u15 15) u79 79) u91 91),(R (R (R Z4063 u15 15) u79 79) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4360 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1216 96),(R (R Z5402 u26 26) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6545 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u96 Z3308 96),(R Z7227 u92 92),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u1 Z404 1),Z4700,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1571,(R Z5809 u126 126),Z1571,Z1571⟩,⟨Z2710,(R Z6746 u74 74),Z2710,Z2710⟩,⟨Z3550,(R Z7442 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4975 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1877 53),(R Z6122 u74 74),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2859,(R Z6916 u64 64),Z2859,Z2859⟩,⟨Z3789,(R (R Z7651 u64 64) u94 94),Z3789,Z3789⟩⟩,⟨⟨(R u117 Z1067 117),Z5191,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2198,Z6330,Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R (R Z7096 u74 74) u92 92),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4112 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26990 ok26990)
