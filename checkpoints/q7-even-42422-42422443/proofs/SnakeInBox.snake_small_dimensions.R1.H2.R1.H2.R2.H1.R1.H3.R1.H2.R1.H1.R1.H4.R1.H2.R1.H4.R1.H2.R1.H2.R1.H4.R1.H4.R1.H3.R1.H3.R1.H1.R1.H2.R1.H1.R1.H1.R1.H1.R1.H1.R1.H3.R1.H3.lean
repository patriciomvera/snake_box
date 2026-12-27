import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s25703 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 15570108478) (lf 90117)) (node (lf 8486285992611741450374) (lf 1135030259721961500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609573945543) (lf 138552290541646) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718439) (lf 101164599672846) (lf 17114718439) (lf 17114718439))) (node (node (lf 1646737) (lf 123151745122309) (lf 1646737) (lf 1646737)) (node (lf 1071953480082833550) (lf 11677319212) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1098999269451923604) (lf 1022401787874983958) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986798679) (lf 693636810148102166) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 1035930177937129530) (lf 1812127763) (lf 1812127763)) (node (lf 33539064504365) (lf 9371783754641110941742) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699514015) (lf 16845865020) (lf 140202699514015) (lf 140202699514015)) (node (lf 3293449) (lf 14765211674) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 1144001175226662940) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 1144052852273938484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282128667113555558440) (lf 90169349013516) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260741) (lf 828753595062485030) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335431) (lf 1089543) (lf 14765719640) (lf 1335431)) (node (lf 11879653543) (lf 1144001175226777630) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 139653278580836) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857454665904) (lf 82473304375316) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 13624369291) (lf 11678031918) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 139646432886828) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 15234973722) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456441) (lf 96767089967126) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 83572884127876) (lf 1117005966212005966) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216705583) (lf 9371954891426951331886) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714764496) (lf 1044959922616074328) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227927) (lf 972878680487821344) (lf 3227927) (lf 3227927))) (node (node (lf 34636831121431) (lf 1008901980485435420) (lf 34636831121431) (lf 34636831121431)) (node (lf 14027399365) (lf 1035945568885194806) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 120955674804236) (lf 893027) (lf 893027)) (node (lf 3457359) (lf 101166881374256) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1613957) (lf 1105948) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 1026907583170379806) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556881) (lf 124803965255692) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056439) (lf 6125057704176870785044) (lf 2056439) (lf 2056439))) (node (node (lf 96216999387275) (lf 1089588) (lf 96216999387275) (lf 96216999387275)) (node (lf 34638307581975) (lf 1135024762163740716) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900403601495359512) (lf 1022420480512458788) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056379) (lf 122060555862038) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 16912449541) (lf 2214797335) (lf 2214797335)) (node (lf 13624713411) (lf 12482723892) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 78074720927756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 13288128544) (lf 3309863) (lf 3309863))) (node (node (lf 18144022470673) (lf 123151745204252) (lf 18144022470673) (lf 18144022470673)) (node (lf 44535388921925) (lf 117660227125306) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958091) (lf 81373390077966) (lf 1958091) (lf 1958091)) (node (lf 3490145) (lf 936849882932035640) (lf 3490145) (lf 3490145)))) (node (node (node (lf 335889) (lf 10604306462) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 117658348077086) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832787605) (lf 124804099473422) (lf 14832787605) (lf 14832787605)) (node (lf 8389566517) (lf 972858889278570516) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731789) (lf 113254932594695) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 11677368366) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 15235153968) (lf 16711884953) (lf 16711884953)) (node (lf 1720444884832141374) (lf 91269800181786) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1269787) (lf 1144039658604183652) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 1144027563506122804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288199) (lf 693631312589963276) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473719) (lf 828752495550857252) (lf 3473719) (lf 3473719))) (node (node (lf 55528894275619) (lf 13825064988) (lf 55528894275619) (lf 55528894275619)) (node (lf 130306155323533) (lf 126457528238156) (lf 130306155323533) (lf 130306155323533)) (node (lf 2072813) (lf 747675606019473422) (lf 2072813) (lf 2072813)) (node (lf 3457387) (lf 990910677894496316) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 8560226106682844512324) (lf 155659)) (node (lf 1384489) (lf 1144040757645852700) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 126458199326806) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718383) (lf 1044913185855356942) (lf 17114718383) (lf 17114718383))) (node (node (lf 7379454317793767374980) (lf 126452897726508) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1369121227842846736) (lf 3624304684) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12618104419557713690646) (lf 1022420479572934678) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130791) (lf 828744798566613014) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 13690830853) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860077) (lf 9371864819434403758126) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621381278) (lf 16845930564) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260685) (lf 792723697592205344) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477269) (lf 102258474057756) (lf 33537319477269) (lf 33537319477269)) (node (lf 5973286983) (lf 1008908577555300406) (lf 5973286983) (lf 5973286983)) (node (lf 136904835916005) (lf 792710504392294412) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211591) (lf 8560118003799113007142) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 9060057116) (lf 15571058792) (lf 1335443)) (node (lf 12416524453) (lf 7600842271570151194654) (lf 12416524453) (lf 12416524453)) (node (lf 101553310987325458780586000) (lf 138555109113976) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958515) (lf 693635710636474388) (lf 958515) (lf 958515))) (node (node (lf 80999653353768227677749252) (lf 1144009971790233646) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638464533) (lf 1008908577555300396) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 124806918242336) (lf 135804653068439) (lf 135804653068439)) (node (lf 136904835801273) (lf 846759197478977558) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84023517438318590189256710) (lf 1026938371845161046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216672799) (lf 9372080992216517935150) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958062288) (lf 2056412) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162395) (lf 120958896013344) (lf 3162395) (lf 3162395))) (node (node (lf 34636696870927) (lf 3624304668) (lf 34636696870927) (lf 34636696870927)) (node (lf 15638077641) (lf 16912449590) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 107761535320076) (lf 909387) (lf 909387)) (node (lf 3260753) (lf 122057602351152) (lf 3260753) (lf 3260753)))) (node (node (node (lf 581639) (lf 125351036682245) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 963857187447685150) (lf 24741897609229) (lf 24741897609229)) (node (lf 8265082710607389065360) (lf 1022420478901846028) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056419) (lf 747678906165018644) (lf 2056419) (lf 2056419))) (node (node (lf 96217938911371) (lf 125351036878853) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 16643981356) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1044959919126413348) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756220) (lf 747682203089240090) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3825410069) (lf 17046683653) (lf 3825410069) (lf 3825410069)) (node (lf 8338874188302428700867) (lf 1144016568389681204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 6124985642184786214924) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506477) (lf 14496235552) (lf 3506477) (lf 3506477))) (node (node (lf 10625473221738958618640) (lf 139646432886812) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12248998395249496195084) (lf 126456320278586) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056395) (lf 6936651389728249266190) (lf 2056395) (lf 2056395)) (node (lf 3424613) (lf 114361557975096) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605869320014184452) (lf 95666437472300) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 126454441230366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832836757) (lf 15234875406) (lf 14832836757) (lf 14832836757)) (node (lf 2040053) (lf 9932619796) (lf 2040053) (lf 2040053))) (node (node (lf 5436088337) (lf 1105974) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550600218) (lf 918829986595913774) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305037) (lf 1022435875017654328) (lf 15101305037) (lf 15101305037)) (node (lf 140204511772894) (lf 101165404979226) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 10404098780955983101962) (lf 1144040758115811430) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 98531217785703672605851654) (lf 15301640244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 747674506507845644) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 846766894060372004) (lf 3359035) (lf 3359035))) (node (node (lf 92370051022980) (lf 14362001436) (lf 92370051022980) (lf 92370051022980)) (node (lf 8117504253868195217548) (lf 9298185946023162839116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 972855590743441422) (lf 16980484301) (lf 16980484301)) (node (lf 3482023) (lf 127555966140476) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 118760544075846) (lf 548883)) (node (lf 7046766631) (lf 86864908615710) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125297862) (lf 9298194958719975735382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040730801) (lf 114358739402766) (lf 16040730801) (lf 16040730801))) (node (node (lf 9597722763) (lf 95661001654277) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 426028) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 124809469149206) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 120956345647126) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 1035940073407561804) (lf 12013756563) (lf 12013756563)) (node (lf 68723570810909) (lf 9371873826633658515502) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287299617) (lf 15235334214) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 828753594659684384) (lf 3260687) (lf 3260687))) (node (node (lf 10478020867438799962124) (lf 360476) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7047028805) (lf 13690830902) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 828739301411323916) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375437) (lf 882796790993633318) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 102263507337244) (lf 1089541) (lf 1089541)) (node (lf 15637881001) (lf 8486285987109820284958) (lf 15637881001) (lf 15637881001)) (node (lf 123709085573325) (lf 9371981942711529554020) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 747678904554356756) (lf 811059) (lf 811059))) (node (node (lf 112159649513604) (lf 102263507337268) (lf 112159649513604) (lf 112159649513604)) (node (lf 93091568025198314593337364) (lf 13690830892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 124807857881120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531562716496056) (lf 122055857520662) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 118208171532435) (lf 15033475168) (lf 118208171532435) (lf 118208171532435)) (node (lf 12617973936) (lf 442420) (lf 12617973936) (lf 12617973936)) (node (lf 811075) (lf 15571116136) (lf 811075) (lf 811075)) (node (lf 3490077) (lf 118753161887776) (lf 3490077) (lf 3490077))) (node (node (lf 122606218076303) (lf 125351036878876) (lf 122606218076303) (lf 122606218076303)) (node (lf 5302231115) (lf 1144050653250650166) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 999913475881435148) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178841) (lf 108863462883376) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 136348368306204) (lf 1630343) (lf 1630343)) (node (lf 59926672416781) (lf 1134993975837900830) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761491) (lf 1022431474018287628) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 96766955749396) (lf 1859763) (lf 1859763))) (node (node (lf 7600842263877932630150) (lf 126452897726516) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279119913) (lf 1135033558256893996) (lf 66524279119913) (lf 66524279119913)) (node (lf 136904298930391) (lf 1022420480646676518) (lf 136904298930391) (lf 136904298930391)) (node (lf 1139548161054703836) (lf 972862187813208090) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5973155865) (lf 1026943869403299936) (lf 5973155865) (lf 5973155865)) (node (lf 11953940559313576148996) (lf 1026932871938015284) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003056068993060733092) (lf 990873291277369356) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522863) (lf 15570108448) (lf 3522863) (lf 3522863))) (node (node (lf 2617548835) (lf 1026922976333217820) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301387) (lf 9298167921729048674362) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941613) (lf 999881590177972238) (lf 1941613) (lf 1941613)) (node (lf 3424615) (lf 14899675192) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1384583) (lf 3624239109) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 9371954882630858309662) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443482309) (lf 1022418280415428628) (lf 16443482309) (lf 16443482309)) (node (lf 2023543) (lf 108861583835156) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 126452897726518) (lf 14026940559) (lf 14026940559)) (node (lf 103916399583387) (lf 1116988373153005614) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025162959) (lf 1022424880169648188) (lf 123710025162959) (lf 123710025162959)) (node (lf 3416479) (lf 882790193923866650) (lf 3416479) (lf 3416479))) (node (node (lf 837756402512576650) (lf 783713199668314140) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 127007486189767) (lf 17046683700) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 936825693675978764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 122056797044772) (lf 3506491) (lf 3506491))) (node (node (lf 125355601207428) (lf 1135024762163740700) (lf 125355601207428) (lf 125355601207428)) (node (lf 8707854109071898083468) (lf 8412679181188222074958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 738668408375377934) (lf 7449927727) (lf 7449927727)) (node (lf 3252619) (lf 122059749982270) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 118761215164496) (lf 1335429)) (node (lf 3825606697) (lf 963857187447603230) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092566125265038) (lf 139653010145376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130857723298000) (lf 127552879132686) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10403045515) (lf 95666571755566) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 102258474139692) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 1022420479841370138) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 7674593214670058078230) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83417800140907063963435012) (lf 13825515598) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638576148527) (lf 126455514972206) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212121) (lf 1044959922079203408) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293461) (lf 96761184387104) (lf 3293461) (lf 3293461))) (node (node (lf 18144022454295) (lf 139646432804892) (lf 18144022454295) (lf 18144022454295)) (node (lf 13490512069) (lf 1117005965339246646) (lf 13490512069) (lf 13490512069)) (node (lf 16712016073) (lf 103363488743436) (lf 16712016073) (lf 16712016073)) (node (lf 3490125) (lf 11140579366) (lf 3490125) (lf 3490125)))) (node (node (node (lf 565253) (lf 117656804573212) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 86865042898974) (lf 3959808043) (lf 3959808043)) (node (lf 14027448465) (lf 1022395190134030348) (lf 14027448465) (lf 14027448465)) (node (lf 2056437) (lf 936830091722489876) (lf 2056437) (lf 2056437))) (node (node (lf 43433863667727) (lf 113258623778868) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638441930803) (lf 963883575726948396) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777753) (lf 127558583386144) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 108861718052886) (lf 1040507) (lf 1040507))) (node (node (lf 963857191877664902) (lf 15435874309) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12617973936) (lf 139646432886836) (lf 12617973936) (lf 12617973936)) (node (lf 1859747) (lf 6493893502061884063756) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 507936) (lf 3244321) (lf 3244321))) (node (node (lf 122056462254230) (lf 102258474139676) (lf 122056462254230) (lf 122056462254230)) (node (lf 13893198019) (lf 7896134307331279798330) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 122060555780108) (lf 1941707) (lf 1941707)) (node (lf 3318163) (lf 14899609648) (lf 3318163) (lf 3318163)))) (node (node (node (lf 139269) (lf 139646903238684) (lf 139269) (lf 139269)) (node (lf 90673421238059478307651596) (lf 7600977379558972555294) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134419) (lf 15234859020) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 990895282047123476) (lf 8389599349) (lf 8389599349))) (node (node (lf 1140973581) (lf 139646432870405) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289616048152) (lf 95661135921198) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272265) (lf 1044959919260631078) (lf 15101272265) (lf 15101272265)) (node (lf 9335178535360133824700) (lf 738675005445144602) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416393365) (lf 1035953267547095140) (lf 12416393365) (lf 12416393365)) (node (lf 13758931139) (lf 963883575726948404) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 82472767504396) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 8560036937906308562980) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 13690830876) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301381) (lf 7896134317226884448332) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501005) (lf 7969687072256372719630) (lf 8389501005) (lf 8389501005)) (node (lf 3309929) (lf 12616974396) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1384581) (lf 113258623778860) (lf 1384581) (lf 1384581)) (node (lf 792729753094504590) (lf 9372080983420424912926) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1098999269854691524) (lf 1022431474555158548) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121147447) (lf 122060555845652) (lf 8121147447) (lf 8121147447))) (node (node (lf 936845489248256140) (lf 12483338298) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1126003273486385306) (lf 102266258800686) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123710025097375) (lf 1022435875286089788) (lf 123710025097375) (lf 123710025097375)) (node (lf 3178761) (lf 1044919782925123610) (lf 3178761) (lf 3178761))) (node (node (lf 102264984453258) (lf 963857187447488540) (lf 102264984453258) (lf 102264984453258)) (node (lf 7896134315035445444742) (lf 1135032458745249844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 6789140486433576091660) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 1044956070835716132) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 16643981340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920481182758551566) (lf 123159127523406) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958119) (lf 7969741115451901263886) (lf 1958119) (lf 1958119)) (node (lf 3449251) (lf 14899970110) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 7674737355146901635140) (lf 155653)) (node (lf 1035920284480454790) (lf 1035953265466703900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858267791) (lf 139651802185806) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 103363622961166) (lf 16040911055) (lf 16040911055))) (node (node (lf 1384601) (lf 125351036813317) (lf 1384601) (lf 1384601)) (node (lf 1071952929991475342) (lf 1035923578652311596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854576788) (lf 124804636344342) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986798647) (lf 990876590483390486) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504349) (lf 112161863598126) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144037465621446862) (lf 16846143550) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326217) (lf 14899429402) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025429) (lf 95660598984732) (lf 33537051025429) (lf 33537051025429)) (node (lf 1646665) (lf 927843783054671926) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 747674508118507532) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293509) (lf 7231952430489609371686) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204363) (lf 138547391594503) (lf 14899937368) (lf 1204363)) (node (lf 12416524455) (lf 783713200071098398) (lf 12416524455) (lf 12416524455)) (node (lf 44535523155985) (lf 136354877866086) (lf 44535523155985) (lf 44535523155985)) (node (lf 129757943038128) (lf 693635708623208468) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 7453250302387237781643) (lf 11677319175) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102266595197074) (lf 927843783054671916) (lf 102266595197074) (lf 102266595197074)) (node (lf 118211661586583) (lf 124805575901216) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 7674674279463350894614) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 1135020364721520718) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 9371972905825460846638) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714764496) (lf 15235481688) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277079) (lf 1044936275599491104) (lf 3277079) (lf 3277079))) (node (node (lf 34636831121423) (lf 1026916379263352860) (lf 34636831121423) (lf 34636831121423)) (node (lf 14564270277) (lf 1117010363385823286) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 122055186432012) (lf 893003) (lf 893003)) (node (lf 3490127) (lf 103365904662576) (lf 3490127) (lf 3490127)))) (node (node (node (lf 122887) (lf 123151744991237) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 1116979577059967006) (lf 12550758539) (lf 12550758539)) (node (lf 14027432081) (lf 1022407284762116108) (lf 14027432081) (lf 14027432081)) (node (lf 2023651) (lf 738671706910261268) (lf 2023651) (lf 2023651))) (node (node (lf 96217938927759) (lf 425991) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855654) (lf 15033172012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297584074776) (lf 1022424878559035428) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 14765178902) (lf 2072701) (lf 2072701))) (node (node (lf 3825410071) (lf 16912523388) (lf 3825410071) (lf 3825410071)) (node (lf 13624729795) (lf 1008908577555300404) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 5682263784414951669772) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 972891874627551264) (lf 3375405) (lf 3375405))) (node (node (lf 53328528793629) (lf 126450682740764) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535388921869) (lf 8412679170193105797178) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958059) (lf 5682272792713718054926) (lf 1958059) (lf 1958059)) (node (lf 3514795) (lf 122058139222072) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598033) (lf 1026907583170199557) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 9150548917749667250206) (lf 26941189316623) (lf 26941189316623)) (node (lf 14161584277) (lf 1022420479036063758) (lf 14161584277) (lf 14161584277)) (node (lf 7852564533) (lf 120956211675156) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288473613) (lf 117653515976709) (lf 3288473613) (lf 3288473613)) (node (lf 34638710399003) (lf 1008901980485484590) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930377) (lf 16845766704) (lf 136904298930377) (lf 136904298930377)) (node (lf 14093884496544902529086) (lf 792718200973688858) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 32437673631771) (lf 1144039658738401380) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630279) (lf 14362001460) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 7674539165976971395084) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178809) (lf 7674674287159932289060) (lf 3178809) (lf 3178809))) (node (node (lf 55528357437477) (lf 1035941170838618140) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793800333) (lf 136353133035596) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 792711602964267022) (lf 1941709) (lf 1941709)) (node (lf 3506539) (lf 118759872987196) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 286731) (lf 3473789) (lf 8560262135479863541828) (lf 286731)) (node (lf 2751782949) (lf 1135043453861691420) (lf 2751782949) (lf 2751782949)) (node (lf 122609439694991) (lf 136353804124246) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040714415) (lf 9529966606) (lf 16040714415) (lf 16040714415))) (node (node (lf 1006739467) (lf 138547391594540) (lf 1006739467) (lf 1006739467)) (node (lf 1369121227708629008) (lf 112155286732844) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12618104419007622332438) (lf 1130506870629826582) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130775) (lf 846759197344530454) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 13691297868) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860061) (lf 7896134300734210031662) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918370892693662) (lf 1022435875957178438) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326221) (lf 90164114522144) (lf 3326221) (lf 3326221))) (node (node (lf 33537319477261) (lf 112155286667292) (lf 33537319477261) (lf 33537319477261)) (node (lf 7047028807) (lf 1026922976333217846) (lf 7047028807) (lf 7047028807)) (node (lf 16712016103) (lf 7674638245168773726220) (lf 16712016103) (lf 16712016103)) (node (lf 3227975) (lf 101166210285606) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 8925904924) (lf 15571075176) (lf 1597587)) (node (lf 15637749925) (lf 7895990176750040891422) (lf 15637749925) (lf 15637749925)) (node (lf 12396576851988690042896) (lf 139654620758136) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 7674539170375017906196) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 3624304645) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538661720085) (lf 1026922976333217836) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 124807186710560) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521933528) (lf 103364159832086) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84023517546408279848181766) (lf 1035945571099918422) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216607263) (lf 102258474139700) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709823844560) (lf 127558584352872) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195163) (lf 12616957984) (lf 3195163) (lf 3195163))) (node (node (lf 34636696838159) (lf 112155286732828) (lf 34636696838159) (lf 34636696838159)) (node (lf 15638143177) (lf 17046683702) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 7969885229540465754124) (lf 909355) (lf 909355)) (node (lf 3342673) (lf 1044931877553029168) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1171591) (lf 125353251864604) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 10603642910) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 1130506869958737932) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7231871355800711905300) (lf 2056403) (lf 2056403))) (node (node (lf 113811198828687) (lf 125353251864628) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772813353) (lf 16912449580) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885015) (lf 15235055652) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065690684) (lf 846761396367786010) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5972893717) (lf 17046741118) (lf 5972893717) (lf 5972893717)) (node (lf 1613893) (lf 927853678659469364) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 6936642381429482881036) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522861) (lf 14899970080) (lf 3522861) (lf 3522861))) (node (node (lf 87046200935750735069642768) (lf 927843783054671900) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12249124497688531386380) (lf 136351925076026) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056363) (lf 675618013592076302) (lf 2056363) (lf 2056363)) (node (lf 3457381) (lf 118759604551736) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1106053) (lf 3490021381) (lf 1106053) (lf 1106053)) (node (lf 91277957943849737030778894) (lf 136350046027806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443449541) (lf 16845488142) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 7305793440084505690132) (lf 16980549861) (lf 16980549861))) (node (node (lf 5436219409) (lf 123151745204229) (lf 5436219409) (lf 5436219409)) (node (lf 94905178115550791936065562) (lf 927837185984872494) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980386013) (lf 1044959920468590648) (lf 16980386013) (lf 16980386013)) (node (lf 140204511707358) (lf 846761396502233114) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10404224882845061103626) (lf 1144040758250029158) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 98531217821732469624815622) (lf 15435874356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 792710503452639244) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 103365099356196) (lf 3391803) (lf 3391803))) (node (node (lf 1026913085091496068) (lf 1026938369496236060) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707800064226900869260) (lf 9298194953222417596492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 120955808776206) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 122058944577598) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 122060556255302) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 86865042833438) (lf 3288670245) (lf 3288670245)) (node (lf 8191291231262545068174) (lf 126458870415456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906709681) (lf 118756785979406) (lf 15906709681) (lf 15906709681))) (node (node (lf 10403029131) (lf 95666437521454) (lf 10403029131) (lf 10403029131)) (node (lf 1450153) (lf 123151745187884) (lf 1450153) (lf 1450153)) (node (lf 122610110881991) (lf 1044959918186889238) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050661371723990) (lf 122055857274902) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14161240211) (lf 1144026464464650316) (lf 14161240211) (lf 14161240211)) (node (lf 68723570745373) (lf 117659421818926) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556769360) (lf 16845946950) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326223) (lf 91263626166304) (lf 3326223) (lf 3326223))) (node (node (lf 10478020865789331144716) (lf 123151745122332) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5973352521) (lf 1144026463994478646) (lf 5973352521) (lf 5973352521)) (node (lf 16712016101) (lf 7969822179145682452492) (lf 16712016101) (lf 16712016101)) (node (lf 3391821) (lf 936839987327385638) (lf 3391821) (lf 3391821)))) (node (node (node (lf 106501) (lf 102263641554972) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 9150368773764572102686) (lf 1400875) (lf 1400875)) (node (lf 14027448525) (lf 9372063007504822370404) (lf 14027448525) (lf 14027448525)) (node (lf 679987) (lf 828743699054985236) (lf 679987) (lf 679987))) (node (node (lf 112159850864772) (lf 112159112134708) (lf 112159850864772) (lf 112159850864772)) (node (lf 93091568007182266614972436) (lf 1117004865827602476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076770979996205891734) (lf 124808529051680) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121530463204868280) (lf 10066837526) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 711652314142883974) (lf 15301640197) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1540280) (lf 123151745204276) (lf 1540280) (lf 1540280)) (node (lf 1876195) (lf 16846225512) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 14764458016) (lf 3522845) (lf 3522845))) (node (node (lf 122606218043535) (lf 126450682724380) (lf 122606218043535) (lf 122606218043535)) (node (lf 13893214411) (lf 1144052852273938486) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 114358605185036) (lf 1958125) (lf 1958125)) (node (lf 3211609) (lf 114361021104176) (lf 3211609) (lf 3211609)))) (node (node (node (lf 204807) (lf 136348502523932) (lf 204807) (lf 204807)) (node (lf 33538124849165) (lf 102265185058846) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728707) (lf 1022435872064864268) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 828743699457835028) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581174406) (lf 136348368306228) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 66524279119897) (lf 1144040757645852716) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509721) (lf 1022425978204897318) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139548161054703804) (lf 120956614082586) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893333) (lf 1035951068658057312) (lf 10268893333) (lf 10268893333)) (node (lf 11953940561512800755716) (lf 1035940071326974004) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074083391570215076) (lf 81373255860236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 6789149506826970382372) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 1135009369000722460) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 9371954898024021098554) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 82472901722126) (lf 8389501029) (lf 8389501029)) (node (lf 3457383) (lf 936852081955291196) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646727) (lf 8925921324) (lf 1646727) (lf 1646727)) (node (lf 131403519221927) (lf 8486529181489698734110) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832672917) (lf 1022420479438716948) (lf 14832672917) (lf 14832672917)) (node (lf 8523817079) (lf 999913476418306068) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 138547391594550) (lf 11879456909) (lf 11879456909)) (node (lf 102816351084699) (lf 1135002771930923054) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862871) (lf 1022425979681292348) (lf 140202833862871) (lf 140202833862871)) (node (lf 3514795) (lf 972862187813453850) (lf 3514795) (lf 3514795))) (node (node (lf 86871821664394) (lf 86864908501020) (lf 86871821664394) (lf 86871821664394)) (node (lf 127008023060679) (lf 1026943867054456884) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 120955674558476) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 1044925280483262500) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 15033171996) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8486466157483194499150) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 90169483231246) (lf 8523735119) (lf 8523735119)) (node (lf 3375481) (lf 13959299134) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 14765654096) (lf 1597573)) (node (lf 7046832169) (lf 10603560990) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092016033906830) (lf 126459138850916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130857723297968) (lf 675621310113693716) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 11476787339) (lf 837765192095219717) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 117653515976748) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1130506870898262042) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 990883187553255446) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182728842672787832836) (lf 1008919575289135182) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576148511) (lf 136351119769646) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025212113) (lf 15235416144) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326229) (lf 936845484885409824) (lf 3326229) (lf 3326229))) (node (node (lf 18144022454287) (lf 95661001654300) (lf 18144022454287) (lf 18144022454287)) (node (lf 14027399367) (lf 14362001462) (lf 14027399367) (lf 14027399367)) (node (lf 16712016041) (lf 882782497342472204) (lf 16712016041) (lf 16712016041)) (node (lf 3359055) (lf 114360350015526) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155205) (lf 229381) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 837756396002246686) (lf 11745452195) (lf 11745452195)) (node (lf 123709085556937) (lf 1022398488668962828) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007267) (lf 972858889278324756) (lf 2007267) (lf 2007267))) (node (node (lf 81604190059559036492267526) (lf 113254932578311) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34638441930791) (lf 13825065004) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 1859616) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 7969930271034297679894) (lf 1007675) (lf 1007675))) (node (node (lf 963857191810515078) (lf 15436128358) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 918836583665713204) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 639588117061419020) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 13153894432) (lf 3277089) (lf 3277089))) (node (node (lf 122056462254222) (lf 113254932594716) (lf 122056462254222) (lf 122056462254222)) (node (lf 13893197963) (lf 113262180548666) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 14765096972) (lf 1941675) (lf 1941675)) (node (lf 3375457) (lf 127555160834096) (lf 3375457) (lf 3375457)))) (node (node (node (lf 204805) (lf 139646432673799) (lf 204805) (lf 204805)) (node (lf 90673421238057828838834188) (lf 112160789856286) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832836819) (lf 16845471756) (lf 14832836819) (lf 14832836819)) (node (lf 8121131109) (lf 103364025614356) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214731791) (lf 139646903238708) (lf 2214731791) (lf 2214731791)) (node (lf 16711622825) (lf 837765192095268910) (lf 16711622825) (lf 16711622825)) (node (lf 16711950553) (lf 15235072038) (lf 16711950553) (lf 16711950553)) (node (lf 2089087) (lf 90170288537626) (lf 2089087) (lf 2089087))) (node (node (lf 14563877013) (lf 1117018060839911524) (lf 14563877013) (lf 14563877013)) (node (lf 15369543875) (lf 13825065012) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 693631310576697356) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 91270471270436) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 1008918473160097820) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 113263388508236) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 990876589946519566) (lf 8389500973) (lf 8389500973)) (node (lf 3342697) (lf 107764756545596) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1646725) (lf 360453) (lf 1646725) (lf 1646725)) (node (lf 1071953480082866342) (lf 95661135872044) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 990910679371776148) (lf 1022435872601735188) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8523800679) (lf 14765162516) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 12483354682) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 8264979110216524578862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862815) (lf 1130522266342981692) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211529) (lf 10335272986) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 10603446300) (lf 18143888236565) (lf 18143888236565)) (node (lf 8486430125394151096454) (lf 1144040757645852724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 6936714439023520940044) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178821) (lf 14899511332) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120682653817520134) (lf 16912449564) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920480632667160590) (lf 125358150811726) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2089199) (lf 91268994875406) (lf 2089199) (lf 2089199)) (node (lf 3473785) (lf 1802302) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 7969885260326791331908) (lf 90119)) (node (lf 1035923583082487942) (lf 1117018059967332380) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 122609573945487) (lf 123159664394326) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911023) (lf 972855590743687182) (lf 16040911023) (lf 16040911023))) (node (node (lf 1646745) (lf 125353251864620) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 1135002771930857516) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1022408384944848918) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 999883789738131478) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 1144016568389681157) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 8412634127599762243630) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008928926440472734) (lf 1859646) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195149) (lf 127553684439066) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025421) (lf 3490021404) (lf 33537051025421) (lf 33537051025421)) (node (lf 4899528773) (lf 963872580610506806) (lf 4899528773) (lf 4899528773)) (node (lf 13282196222757233557544) (lf 990883186882166796) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3342661) (lf 7674674288259443916838) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 86870478536732) (lf 127557845188696) (lf 1335435)) (node (lf 15637749927) (lf 783713200205316126) (lf 15637749927) (lf 15637749927)) (node (lf 53331750395977) (lf 138553901154406) (lf 53331750395977) (lf 53331750395977)) (node (lf 974965) (lf 6125012668180596998164) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 1026916379263352837) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 963872580610506796) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068487) (lf 124805710135328) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641238713) (lf 990893083158052886) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 47832447049751) (lf 14362001413) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307647519) (lf 9298194936729743179822) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709958095064) (lf 16846094424) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293463) (lf 12348489760) (lf 3293463) (lf 3293463))) (node (node (lf 17044242358287) (lf 1035923578652311580) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638012101) (lf 15033172022) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 1044912086343729164) (lf 892971) (lf 892971)) (node (lf 3178833) (lf 882802288551772208) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 123151744991239) (lf 188423) (lf 188423)) (node (lf 837765199679471754) (lf 1134993975837884446) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15101206729) (lf 1022408384273760268) (lf 15101206729) (lf 15101206729)) (node (lf 2023635) (lf 90169885884436) (lf 2023635) (lf 2023635))) (node (node (lf 113810124972175) (lf 1105972) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104703966975552176150) (lf 15301640236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691900407449987383320) (lf 1022431475628900388) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1711436586065756268) (lf 14899396630) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893719) (lf 16912449543) (lf 5972893719) (lf 5972893719)) (node (lf 14161600707) (lf 1026922976333217844) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 666609712812425228) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440941) (lf 122059749982240) (lf 3440941) (lf 3440941))) (node (node (lf 53328528777241) (lf 136347495350300) (lf 53328528777241) (lf 53328528777241)) (node (lf 42336231399437) (lf 123157785346106) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859787) (lf 675618011578810382) (lf 1859787) (lf 1859787)) (node (lf 3375461) (lf 1044936275599540280) (lf 3375461) (lf 3375461)))) (node (node (node (lf 335897) (lf 1035914784640122910) (lf 335897) (lf 335897)) (node (lf 34637904994319) (lf 123155906297886) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832836805) (lf 1022425976594284558) (lf 14832836805) (lf 14832836805)) (node (lf 16980582645) (lf 122055723302932) (lf 16980582645) (lf 16980582645))) (node (node (lf 5435957261) (lf 442373) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 1144009971319865390) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930329) (lf 1022424879901212728) (lf 136904298930329) (lf 136904298930329)) (node (lf 1148555360443678942) (lf 96767358402586) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 32437539397651) (lf 1135033558861054054) (lf 32437539397651) (lf 32437539397651)) (node (lf 56630687948871) (lf 1035945568885194804) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 990876589812301836) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277113) (lf 990893084097576996) (lf 3277113) (lf 3277113))) (node (node (lf 55528894308389) (lf 1117005965339246620) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306960629901) (lf 138552156323916) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484325) (lf 78069486583822) (lf 16980484325) (lf 16980484325)) (node (lf 3539307) (lf 14765490236) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 114362497499206) (lf 548875)) (node (lf 3288670247) (lf 1144052852273938460) (lf 3288670247) (lf 3288670247)) (node (lf 122609439662223) (lf 138552827412566) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040927441) (lf 107761669537806) (lf 16040927441) (lf 16040927441))) (node (node (lf 1812045835) (lf 139646903238700) (lf 1812045835) (lf 1812045835)) (node (lf 11879702697) (lf 113254932578348) (lf 11879702697) (lf 11879702697)) (node (lf 122610110882003) (lf 1022425977131155478) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 82467533094934) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 13690830855) (lf 12013723795) (lf 12013723795)) (node (lf 33538661785629) (lf 113261375242286) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144036915261587614) (lf 124809469542470) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3162383) (lf 11006148640) (lf 3162383) (lf 3162383))) (node (node (lf 33537050976269) (lf 113254932512796) (lf 33537050976269) (lf 33537050976269)) (node (lf 5436416069) (lf 1116994970222805046) (lf 5436416069) (lf 5436416069)) (node (lf 15638257865) (lf 990888684440387596) (lf 15638257865) (lf 15638257865)) (node (lf 3260743) (lf 846767993571999782) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 9060122652) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 95668115193886) (lf 12416589993) (lf 12416589993)) (node (lf 12396644407632502259728) (lf 139654889193596) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974899) (lf 990876590349172756) (lf 974899) (lf 974899))) (node (node (lf 79174300680324) (lf 8925921332) (lf 79174300680324) (lf 79174300680324)) (node (lf 93089501971846011145191444) (lf 1135009369000722476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571270) (lf 138001326243872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521933496) (lf 936831191234363414) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 87421443301523) (lf 1117010364392734806) (lf 87421443301523) (lf 87421443301523)) (node (lf 11732412989545260630046) (lf 112155286749236) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 827491) (lf 1859806) (lf 827491) (lf 827491)) (node (lf 3440925) (lf 107756703432736) (lf 3440925) (lf 3440925))) (node (node (lf 87421577519247) (lf 426012) (lf 87421577519247) (lf 87421577519247)) (node (lf 8560262142083443769540) (lf 1144037459110920246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811051) (lf 108861046964236) (lf 811051) (lf 811051)) (node (lf 3424599) (lf 11811668016) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 125353386082332) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1008893184392478750) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 124803965501452) (lf 5839151171) (lf 5839151171)) (node (lf 2056371) (lf 91269397528596) (lf 2056371) (lf 2056371))) (node (node (lf 6420178585566483398790) (lf 125351036878855) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772813337) (lf 17046683692) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384921) (lf 16845668388) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347516) (lf 84666556350490) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825475609) (lf 17046757502) (lf 3825475609) (lf 3825475609)) (node (lf 11953832472922519257092) (lf 963882476215304244) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041039229092) (lf 666609714825691148) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440943) (lf 1802272) (lf 3440943) (lf 3440943))) (node (node (lf 10625756950164884619280) (lf 12482723868) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12249124496039062568972) (lf 138550948364346) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1663147) (lf 7305586271203111387150) (lf 1663147) (lf 1663147)) (node (lf 3359079) (lf 1044956072177893432) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1187975) (lf 8925904940) (lf 1187975) (lf 1187975)) (node (lf 97318524510375) (lf 138549069316126) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564237461) (lf 1022401787740766228) (lf 14564237461) (lf 14564237461)) (node (lf 2072821) (lf 8560172037099036901396) (lf 2072821) (lf 2072821))) (node (node (lf 9731956877) (lf 123154362794038) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648939) (lf 11677384750) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353229) (lf 15235219512) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 990895282449776666) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 102815008776339) (lf 1135043454465704056) (lf 102815008776339) (lf 102815008776339)) (node (lf 118210990497987) (lf 16643981364) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870068535266394278) (lf 846753699786391564) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 882795691482005540) (lf 3440955) (lf 3440955))) (node (node (lf 1026913085091496068) (lf 1035945568885194780) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854109071898132620) (lf 9371981929517390020684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 122055320403982) (lf 8523735143) (lf 8523735143)) (node (lf 3424627) (lf 972886377069330494) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 14765572166) (lf 1138821)) (node (lf 3825541157) (lf 837756396002181150) (lf 3825541157) (lf 3825541157)) (node (lf 8781587041621250719886) (lf 136354475212896) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906513073) (lf 14765113358) (lf 15906513073) (lf 15906513073))) (node (node (lf 11476770955) (lf 95666571739182) (lf 11476770955) (lf 11476770955)) (node (lf 1450129) (lf 125351036878892) (lf 1450129) (lf 1450129)) (node (lf 135804653084887) (lf 16845553686) (lf 135804653084887) (lf 135804653084887)) (node (lf 2039929) (lf 10066591766) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 963883579015348302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 123156980039726) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769312) (lf 1022435876628267088) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195157) (lf 1044926379994693664) (lf 3195157) (lf 3195157))) (node (node (lf 10478020867438799912972) (lf 126450682658844) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7047094345) (lf 963883575726948406) (lf 7047094345) (lf 7047094345)) (node (lf 15638241481) (lf 101164465455116) (lf 15638241481) (lf 15638241481)) (node (lf 3440973) (lf 122056931262502) (lf 3440973) (lf 3440973)))) (node (node (node (lf 172037) (lf 112159246352412) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 9297942726354516951070) (lf 3154485291) (lf 3154485291)) (node (lf 14027448521) (lf 9372081021903331885156) (lf 14027448521) (lf 14027448521)) (node (lf 111830139851395718072385586) (lf 846758097832902676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1171471) (lf 112159246352436) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 1135019264605519916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 124809065988128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 107762206408726) (lf 2056315) (lf 2056315))) (node (node (lf 7895918115861830975622) (lf 15301910628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1540272) (lf 126450682740788) (lf 1540272) (lf 1540272)) (node (lf 1892579) (lf 639588115048153100) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 14898675744) (lf 3178785) (lf 3178785))) (node (node (lf 87421510402190) (lf 136347495333916) (lf 87421510402190) (lf 87421510402190)) (node (lf 13758980291) (lf 112162668904506) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 999917873928011788) (lf 1941731) (lf 1941731)) (node (lf 3227993) (lf 118759067680816) (lf 3227993) (lf 3227993)))) (node (node (node (lf 335879) (lf 138547391594524) (lf 335879) (lf 335879)) (node (lf 90671650296583557193433100) (lf 8264979101420431556638) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728659) (lf 124809469067276) (lf 1728659) (lf 1728659)) (node (lf 9224480056518695862450) (lf 7969822183543728963604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7600842271574514024582) (lf 136347495333895) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11511025036863824265240) (lf 1144050653250650156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136903762043081) (lf 1022431475763118118) (lf 136903762043081) (lf 136903762043081)) (node (lf 1139548161054572732) (lf 122056125710362) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12416393367) (lf 1135030260460388448) (lf 12416393367) (lf 12416393367)) (node (lf 112713432342723) (lf 1117004865827602484) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 675616914080448524) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 747687702258040868) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 1144016568389681180) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849541) (lf 9372062984415078187066) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693645) (lf 6125012664882062114830) (lf 7315693645) (lf 7315693645)) (node (lf 3228009) (lf 972880879511126076) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1187973) (lf 102263507337260) (lf 1187973) (lf 1187973)) (node (lf 131403519221903) (lf 9150611968144450551838) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482261) (lf 1130506870495608852) (lf 16443482261) (lf 16443482261)) (node (lf 8121147495) (lf 114359142055956) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 918836587491065914) (lf 14026940557) (lf 14026940557)) (node (lf 1126003273486450858) (lf 7600896323561772761134) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025162911) (lf 1022431477239513148) (lf 123710025162911) (lf 123710025162911)) (node (lf 3547567) (lf 120956614328346) (lf 3547567) (lf 3547567))) (node (node (lf 102265185853586) (lf 86865042718748) (lf 102265185853586) (lf 102265185853586)) (node (lf 118211393151171) (lf 1135030259721961524) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 9395503116) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244351) (lf 11006361636) (lf 3244351) (lf 3244351))) (node (node (lf 56628540203047) (lf 15301640220) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523106831) (lf 9150548944137946316878) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 747675607630135310) (lf 8523735087) (lf 8523735087)) (node (lf 3408249) (lf 122060286918718) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 14899871824) (lf 1138823)) (node (lf 7046897705) (lf 1116979577059901470) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 136354743648356) (lf 1712209) (lf 1712209)) (node (lf 1071986469257216176) (lf 6789077440436839301140) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 13624270987) (lf 963865986829303854) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 442412) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 137999044558874) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466033208) (lf 8560036930209727168534) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10182836931263069331460) (lf 1026933973664432206) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 69823216705591) (lf 138550143057966) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179345) (lf 16846028880) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162391) (lf 11811553312) (lf 3162391) (lf 3162391))) (node (node (lf 34636831121435) (lf 95661135872028) (lf 34636831121435) (lf 34636831121435)) (node (lf 14564270279) (lf 1008923970718318646) (lf 14564270279) (lf 14564270279)) (node (lf 9150634525732254580904) (lf 936825693676224524) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408207) (lf 118758396592166) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1220741) (lf 1089564) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 10603626526) (lf 12550791339) (lf 12550791339)) (node (lf 14027432137) (lf 1022399588180606988) (lf 14027432137) (lf 14027432137)) (node (lf 2007251) (lf 120956211429396) (lf 2007251) (lf 2007251))) (node (node (lf 81605370651179753903570950) (lf 117653515960325) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34638441930775) (lf 14362001452) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769417) (lf 2056224) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 114359276273686) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 16643981317) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 927843783054671924) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 7674485122781442850828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 936857579513495584) (lf 3227943) (lf 3227943))) (node (node (lf 122056462221454) (lf 117653515976732) (lf 122056462221454) (lf 122056462221454)) (node (lf 927853687049044106) (lf 8412643141396086767674) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958115) (lf 14899314700) (lf 1958115) (lf 1958115)) (node (lf 3408225) (lf 103366441533496) (lf 3408225) (lf 3408225)))) (node (node (node (lf 335877) (lf 10603446277) (lf 335877) (lf 335877)) (node (lf 90673421238059478307602444) (lf 9150503881753393463326) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564352197) (lf 1022399588314824718) (lf 14564352197) (lf 14564352197)) (node (lf 8121131061) (lf 882786895388983316) (lf 8121131061) (lf 8121131061))) (node (node (lf 3288473615) (lf 112155286749189) (lf 3288473615) (lf 3288473615)) (node (lf 16711622809) (lf 918829986595897390) (lf 16711622809) (lf 16711622809)) (node (lf 15101272217) (lf 16845684774) (lf 15101272217) (lf 15101272217)) (node (lf 1720444884832141422) (lf 6789149501329412243482) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14564139161) (lf 1117018059967332359) (lf 14564139161) (lf 14564139161)) (node (lf 13758963909) (lf 1035941170838618164) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 6125012663782550487052) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522869) (lf 792723698531827748) (lf 3522869) (lf 3522869))) (node (node (lf 8338730055520019054755) (lf 1026932871938015260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306960662733) (lf 117661435084876) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315497005) (lf 999883789201260558) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 108864268189756) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1253521) (lf 1089580) (lf 1253521) (lf 1253521)) (node (lf 8781442908838841073806) (lf 837765192095219756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854691476) (lf 15234924564) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8523800663) (lf 14899380244) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 1543675923) (lf 1543675923)) (node (lf 1126002723126591642) (lf 8412553062806469427246) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122609976598687) (lf 1044959920737026108) (lf 122609976598687) (lf 122609976598687)) (node (lf 3227913) (lf 114359544709146) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 1116979577059786780) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466154191170060422) (lf 1135043453861691444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 738667308863750156) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195205) (lf 792724798043455526) (lf 3195205) (lf 3195205))) (node (node (lf 127005338427555) (lf 17046683676) (lf 127005338427555) (lf 127005338427555)) (node (lf 122609573945547) (lf 126457662455886) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958095) (lf 7674638246268285353998) (lf 1958095) (lf 1958095)) (node (lf 3506553) (lf 127558247841854) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 7969930296323065118788) (lf 548871)) (node (lf 1035923583015338118) (lf 1135032458745249820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609439695047) (lf 125358687682646) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718415) (lf 122055320649742) (lf 17114718415) (lf 17114718415))) (node (node (lf 1646761) (lf 126452763508780) (lf 1646761) (lf 1646761)) (node (lf 26941189365777) (lf 1144009971319816236) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106488855) (lf 1022418280549646358) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 84672461881366) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013707411) (lf 1144016568860000314) (lf 12013707411) (lf 12013707411)) (node (lf 33539064438813) (lf 9298077843139431333934) (lf 33539064438813) (lf 33539064438813)) (node (lf 1144037465621446814) (lf 15235317828) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3244301) (lf 747687700647411744) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 3624239132) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436416071) (lf 12482723894) (lf 5436416071) (lf 5436416071)) (node (lf 15638257893) (lf 91268860657676) (lf 15638257893) (lf 15638257893)) (node (lf 3162439) (lf 990893084231794726) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 2953019397) (lf 1818844) (lf 1597579)) (node (lf 11879653541) (lf 6862972508620426952734) (lf 11879653541) (lf 11879653541)) (node (lf 53331750395921) (lf 139653412798566) (lf 53331750395921) (lf 53331750395921)) (node (lf 958563) (lf 6936669407425293664276) (lf 958563) (lf 958563))) (node (node (lf 42334217805837) (lf 1026916381478387758) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538930286613) (lf 12482723884) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 124806381305888) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641107641) (lf 101165136543766) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84022336846697872777953286) (lf 14362386518) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216672815) (lf 9372062977818008420398) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709958095056) (lf 1859804) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326231) (lf 103358254252064) (lf 3326231) (lf 3326231))) (node (node (lf 34636696870935) (lf 1144009971319816220) (lf 34636696870935) (lf 34636696870935)) (node (lf 14564335817) (lf 16643981366) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 9395748876) (lf 909411) (lf 909411)) (node (lf 3244369) (lf 120958090723376) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 123154362794012) (lf 319495) (lf 319495)) (node (lf 33538393350187) (lf 927828389891850270) (lf 33538393350187) (lf 33538393350187)) (node (lf 15101206673) (lf 1022418279878557708) (lf 15101206673) (lf 15101206673)) (node (lf 2023603) (lf 6789149498030877360148) (lf 2023603) (lf 2023603))) (node (node (lf 113811198713999) (lf 123151745187845) (lf 113811198713999) (lf 113811198713999)) (node (lf 93696104730988573316399126) (lf 15435874348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272279) (lf 1022435873675477028) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347516) (lf 127553416003606) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797333) (lf 16912539772) (lf 2214797333) (lf 2214797333)) (node (lf 14161633475) (lf 1135009369000722484) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644005) (lf 6051198665889813790732) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457325) (lf 13959299104) (lf 3457325) (lf 3457325))) (node (node (lf 53328528777233) (lf 138546787041308) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535388872717) (lf 125356808634426) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 6124994650483552600078) (lf 1859755) (lf 1859755)) (node (lf 3391845) (lf 12348538936) (lf 3391845) (lf 3391845)))) (node (node (node (lf 598057) (lf 1134993975837704197) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 125354929586206) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443482329) (lf 1044959917650018318) (lf 16443482329) (lf 16443482329)) (node (lf 16712114405) (lf 1044916484390240276) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288604689) (lf 1089590) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665754) (lf 837765192095285294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843141784) (lf 1022431476971077688) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 140204511772910) (lf 828746997992718362) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 32437539397643) (lf 1135033558995271782) (lf 32437539397643) (lf 32437539397643)) (node (lf 98530627489893313900199942) (lf 1135024762163740724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 84671790792716) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309881) (lf 101166076067876) (lf 3309881) (lf 3309881))) (node (node (lf 55528894341157) (lf 1144027563506122780) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898132676) (lf 139651667968076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 936826793187606542) (lf 15906676941) (lf 15906676941)) (node (lf 3285391) (lf 14899707964) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 8560262136579375169606) (lf 286739)) (node (lf 3825541159) (lf 783713199668428830) (lf 3825541159) (lf 3825541159)) (node (lf 131406606491791) (lf 139652339056726) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040927409) (lf 108861181181966) (lf 16040927409) (lf 16040927409))) (node (node (lf 1812062219) (lf 139646432804871) (lf 1812062219) (lf 1812062219)) (node (lf 1450159) (lf 117653515960364) (lf 1450159) (lf 1450159)) (node (lf 119311441748167) (lf 1022435872735952918) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 972859988789952534) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161207443) (lf 1008918473160097797) (lf 14161207443) (lf 14161207443)) (node (lf 68723570810925) (lf 9150512897748741242926) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 1044959921408114758) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 792724797103849504) (lf 3244303) (lf 3244303))) (node (node (lf 10478020867438799962132) (lf 117653515894812) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5973286981) (lf 1135009369000722486) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 96766418878476) (lf 15638257833) (lf 15638257833)) (node (lf 3342663) (lf 103365233573926) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 3624108037) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 8264925058224903012382) (lf 15637815465) (lf 15637815465)) (node (lf 12396644407632368042000) (lf 9298194966416557129828) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811091) (lf 84672327663636) (lf 811091) (lf 811091))) (node (node (lf 918813498284261508) (lf 9060139060) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 1144016568389681196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 15234220064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521802424) (lf 120956345892886) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118208171548823) (lf 15033171973) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685090993) (lf 117653515976756) (lf 12685090993) (lf 12685090993)) (node (lf 843875) (lf 2056414) (lf 843875) (lf 843875)) (node (lf 3473693) (lf 114354578505760) (lf 3473693) (lf 3473693))) (node (node (lf 122606218076311) (lf 123151745187868) (lf 122606218076311) (lf 122606218076311)) (node (lf 1663051) (lf 1144039658134208566) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 7969930265536739541004) (lf 614443) (lf 614443)) (node (lf 3473751) (lf 107763951239216) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1368199) (lf 126452897726492) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 1116979577059983390) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839151123) (lf 1022425976460066828) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 792714902438805524) (lf 1859795) (lf 1859795))) (node (node (lf 7600770206283894702214) (lf 126452763508788) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524279136309) (lf 1135030259721961516) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509769) (lf 1022418281623388198) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104127525053) (lf 936833390257373210) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5972959257) (lf 1026943869269082208) (lf 5972959257) (lf 5972959257)) (node (lf 97926681079912863791333380) (lf 13690830900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8707908163813707907236) (lf 7674512144379207122956) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 1818656) (lf 3457327) (lf 3457327))) (node (node (lf 10625756950164750401552) (lf 1008908577555300380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12249124497688531337228) (lf 139650460008506) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9224444023323630321834) (lf 990874390923231246) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408231) (lf 14765457464) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1253511) (lf 9060122668) (lf 1253511) (lf 1253511)) (node (lf 97318524510351) (lf 139648580960286) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443449493) (lf 124804502126612) (lf 16443449493) (lf 16443449493)) (node (lf 2007269) (lf 107762072190996) (lf 2007269) (lf 2007269))) (node (node (lf 11879456911) (lf 125353251864630) (lf 11879456911) (lf 11879456911)) (node (lf 103916399648923) (lf 1008901980485500974) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553499295948) (lf 16845832248) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195139) (lf 103364428267546) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776331) (lf 1144052852743716988) (lf 102815008776331) (lf 102815008776331)) (node (lf 118211393167559) (lf 16912449588) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076843046387410583718) (lf 76969974956044) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 936838887815757860) (lf 3473723) (lf 3473723))) (node (node (lf 125355399856260) (lf 1117010363385823260) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854107422429315212) (lf 117661569302606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 9529720846) (lf 7449927759) (lf 7449927759)) (node (lf 3539315) (lf 122059078811710) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 8560262142076933308496) (lf 1204357)) (node (lf 7046766629) (lf 927828389891768350) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125297806) (lf 138553498501216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15638077617) (lf 14899331086) (lf 15638077617) (lf 15638077617))) (node (node (lf 13624254603) (lf 95666437537838) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 139646432870444) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 124804904779802) (lf 122610110881943) (lf 122610110881943)) (node (lf 66527500640313) (lf 738672806421889046) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220629) (lf 13825064965) (lf 1220629) (lf 1220629)) (node (lf 16912982202) (lf 125356003328046) (lf 16912982202) (lf 16912982202)) (node (lf 193520556703776) (lf 124809469624400) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277077) (lf 11140382752) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 136347495268380) (lf 1302559) (lf 1302559)) (node (lf 7047159881) (lf 13825065014) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899593) (lf 990895281510252556) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457357) (lf 1044926379994890278) (lf 3457357) (lf 3457357)))) (node (node (node (lf 303109) (lf 113258757996572) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 9371729702649489375262) (lf 3959791659) (lf 3959791659)) (node (lf 15101206735) (lf 9372081032898448162936) (lf 15101206735) (lf 15101206735)) (node (lf 2023669) (lf 81368021467156) (lf 2023669) (lf 2023669))) (node (node (lf 43432789811215) (lf 113254932578309) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593222676) (lf 1144026463994478636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798001593970114710) (lf 16846143520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 7969885235038023893014) (lf 1024123) (lf 1024123))) (node (node (lf 963853893275631750) (lf 15301927012) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1507504) (lf 138546787041332) (lf 1507504) (lf 1507504)) (node (lf 1859779) (lf 6124958620587021942796) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 127550328651808) (lf 3211553) (lf 3211553))) (node (node (lf 999886538786652302) (lf 139646432870428) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13758980235) (lf 9371864826031473524794) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 118756651761676) (lf 2056429) (lf 2056429)) (node (lf 3277145) (lf 14765391920) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598023) (lf 138547525812252) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651620) (lf 9297996769550045495326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 1044959917515800588) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 101165002326036) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 138547391594548) (lf 1187857) (lf 1187857)) (node (lf 11511308765289750265880) (lf 1144052852273938476) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043033) (lf 1022435873809694758) (lf 136903762043033) (lf 136903762043033)) (node (lf 1139548160517701820) (lf 10335027226) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14563877015) (lf 1144037459715145824) (lf 14563877015) (lf 14563877015)) (node (lf 13490495683) (lf 1144026463994478644) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 999881590043754508) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 7674593222366639472676) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 963882476215304220) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 9372080998813587701818) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 693632412101591054) (lf 7315693613) (lf 7315693613)) (node (lf 3260777) (lf 1044938474622795836) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1253509) (lf 112159112134700) (lf 1253509) (lf 1253509)) (node (lf 131403384938639) (lf 9298194927933650157598) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443285653) (lf 1022425976996937748) (lf 16443285653) (lf 16443285653)) (node (lf 8121147479) (lf 118757188632596) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 12482723845) (lf 14027202705) (lf 14027202705)) (node (lf 1126003273486450842) (lf 7896044228741662457902) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862863) (lf 1130517868296405052) (lf 140202833862863) (lf 140202833862863)) (node (lf 3383707) (lf 122056125956122) (lf 3383707) (lf 3383707))) (node (node (lf 102265185853578) (lf 837756396002066460) (lf 102265185853578) (lf 102265185853578)) (node (lf 127008023109831) (lf 1144037459110920244) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498697) (lf 6125057699778824273932) (lf 57731273498697) (lf 57731273498697)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))) (node (node (lf 88858040197222780681601030) (lf 15435874332) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920481182758551622) (lf 9298122896727891165262) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449731119) (lf 7305658328797149446158) (lf 7449731119) (lf 7449731119)) (node (lf 3424633) (lf 14496235582) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204359) (lf 9060122629) (lf 122060556402776) (lf 1204359)) (node (lf 11342766245) (lf 1134993975837818910) (lf 11342766245) (lf 11342766245)) (node (lf 44535523156041) (lf 138553766936676) (lf 44535523156041) (lf 44535523156041)) (node (lf 130857723101360) (lf 7969669061156398088212) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 11476885643) (lf 11677319173) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 138546787041324) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 138003608715290) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456473) (lf 91269531746326) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10268876947) (lf 1035941172919189582) (lf 10268876947) (lf 10268876947)) (node (lf 34638576082975) (lf 139649654702126) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709890961617) (lf 124809469689944) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 101159230963744) (lf 3211543) (lf 3211543))) (node (node (lf 18144022421519) (lf 11677319196) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638012103) (lf 1026938369496236086) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 972854491232059404) (lf 909421) (lf 909421)) (node (lf 3440975) (lf 122060555993126) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1351813) (lf 229383) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 1008893184392462366) (lf 11745452171) (lf 11745452171)) (node (lf 15101206733) (lf 1022401787203895308) (lf 15101206733) (lf 15101206733)) (node (lf 2007219) (lf 9932374036) (lf 2007219) (lf 2007219))) (node (node (lf 87420906365067) (lf 425989) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339772698647) (lf 1008923970718318636) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438467608) (lf 1022408385884373028) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089211) (lf 118757322850326) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 16644087928) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 963872580610506804) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 7969633027961332547596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260711) (lf 972886377069330464) (lf 3260711) (lf 3260711))) (node (node (lf 18144022470681) (lf 442396) (lf 18144022470681) (lf 18144022470681)) (node (lf 1679437) (lf 9150512904345811009594) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 7969660050658608447502) (lf 2056431) (lf 2056431)) (node (lf 3440993) (lf 882806686598283320) (lf 3440993) (lf 3440993)))) (node (node (node (lf 598021) (lf 10604290078) (lf 598021) (lf 598021)) (node (lf 1433647) (lf 113260301500446) (lf 1433647) (lf 1433647)) (node (lf 14832787653) (lf 1022401787338113038) (lf 14832787653) (lf 14832787653)) (node (lf 8389566565) (lf 936830091722735636) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957263) (lf 113258623778870) (lf 5435957263) (lf 5435957263)) (node (lf 136351858360472) (lf 963865983540690990) (lf 136351858360472) (lf 136351858360472)) (node (lf 16711885001) (lf 1022420481317765168) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 747682204699901978) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 972878684850667668) (lf 1135032459349426276) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 15369609413) (lf 1117005965339246644) (lf 15369609413) (lf 15369609413)) (node (lf 131407277777063) (lf 6936669403027247153164) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424567) (lf 96768029491236) (lf 3424567) (lf 3424567))) (node (node (lf 1351717) (lf 963883575726948380) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 125358016593996) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941733) (lf 84671925010446) (lf 1941733) (lf 1941733)) (node (lf 3391851) (lf 114361826410556) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1384593) (lf 1105964) (lf 1384593) (lf 1384593)) (node (lf 1071953480082866318) (lf 963865983540641836) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1098997070428668052) (lf 16845537300) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523800631) (lf 6936669408524805292054) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 1035930177802911802) (lf 1812111379) (lf 1812111379)) (node (lf 1548349) (lf 9150422825756193669166) (lf 1548349) (lf 1548349)) (node (lf 140202699579551) (lf 15235252284) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260681) (lf 118757591285786) (lf 3260681) (lf 3260681))) (node (node (lf 33537319477275) (lf 1134993975837704220) (lf 33537319477275) (lf 33537319477275)) (node (lf 8486466157489772093574) (lf 1144050653250650164) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738601) (lf 7231862344203410636812) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227973) (lf 96768163708966) (lf 3227973) (lf 3227973))) (node (node (lf 783718705347707014) (lf 1026943867054456860) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912858300559) (lf 136353267253326) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958063) (lf 96766553096206) (lf 1958063) (lf 1958063)) (node (lf 3187075) (lf 1818686) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p25703 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e444c86af0c2e2274830496b92d61c8244ecd2519c6192c32085cb0b7e0134025804f00a232546358cdd04fa344c2598263090e2272897d12b02361ece3d9871590021c52694c447088634a2554c305155144b654b8305155d44ae1c784c49a5313bc694512991e21bea893c7b50fe2449639c81ce91332264223843909961afc4a848998d52185c2cd84e1011216fc02585cb009e09f40268cef19c632546358cdd057e098c44c512381fa04a2846c15702651c168468704a243139488fc447011134ce3fc875e8fdb1fe43f686348eaf201c3ab4d2f8fe21ed25bcc7350e1b1ffc3864b458f6a25ae3f8873892cf19ec2f6841506c61b8c85a855892030c645d948f190021c12468c31d06422bca010ca951556192432085bf0c72186c30c86ad1a5e08b407b802111a2022484080510ada2de44b340218042234601f80411a66333429e8d0891130c24182886c804303dc31c86410d5a08b469786bf0c9216fc360808921020084028856d065e2d145bc890112d62344478888903ce0c1418e8f6896f334cc66e85571a252a5655586490c8216fc31c9121152a164c30d86190a961ab42a6822d01ee01040448021168b08b40f44aab8c8216fc31c85990c320e9c3554a95a23e1b0460f8d01152a2aac5a24a95860a2a545bc5121a23e190436086391a5e164c68082dd0d5e33bc0ad8c7f054e2de45a28a9586122a52697c6410c721aac0ae86ac95570c3c55549518a0634ba49bc937126a02224a7c94f12a2022288fc6c1062d447626286ff80d21bfc3db5119a2321bf288dc393029e1444262842f0f6a44663f887a6a22f0cbc30d496392c2258c044511581e20222889c15d011105de147833682eb05dc0118174a2230a541498088890717fc13f447b88f618f424145178386145a887c345067e11e2832c6bf20c9443635f868d0c021b9a342c6bb063a1f02163c685058d426635e9098a1bb437437347ad8ff21eb2885c7c30f4544260ae822d220f03dc04451058ef21dca881c76122031fa43e950ff89f640da84dc6bb063a426a87ec6bb053a0c6c17246df86ee15aa316c6b90dbe18b417250fba0ba200a87cc793100e1ef23cdc8130f354276297909ca1ef19ec2f686dca1eb03bc06742c7824a0b1a879c3650ab143c60d8809902e51b4e2f086d2a1df17740539058a1db10cc20a50eb874a0222874c41d0ae61862394c7ff0e51439e39d90e58dfe01a2871c8150db91d9e3dc8766a1c315942ce46f78dee1d0a86fc5e30c31437632382f4a1b717fc30f47e18fc216c2402c5ff04f51b9634786e48de31bc440250d9847a173a86bc35f07cd43562fe86188db31b0436c46eb8bf61baa3e0c67f0dc11bce37987c0a1a7042c0b950d1821604ea867c4ef204d42a62ed90a8896b114c22a802e85fb1b0417e44af896a191425743bb8bea1ae433f83270dbd0ee61dd83b9005d433635c86c521971d44864c6b90cf617b436f50c78a5e1572862c225043e1532861c5350a7208023eec6f70fba16c2860c4f50a5142fe36690bd8b62200c40987dca1770a3c19a50b9876e0ed401750b7805605ca1a3c0a1068e044c01750b5a13e205a859c5370a7200ba858c67d0db91e5e3f48796a15f19fc36e48118dee204436f50ad843a085c7b050ab8d721b7a854c6cb1006429e37b88110db9429679c90a39cd2061c6d350a18196425e11e827e8ea3425c40846f58dea1d423a6c74d213f1fe43e8509d86ca157284dc29d05c91b7635c86dca13313ac33686d0a12f204c401474f8fd21d3a84ac74f0fd22062849c0d501a6008c03e8134a12307fc30282028ecb0b5c03487650dff1f9c37f455f867e0dea139c04f0abe09cc10041eb807e087c0f5508f8e2a42364008736a11703840e441098212041c32a40ad8bfe02cc05685e3012e08fc2e74f3f891a125432a4f3d9e7a3cfc1c38f429e7b0e241c98f3ca11300f40ac808883d7074c0f5508780a20d0c1d98378880f101c1a18378a05f40bc843837f06fa100419f83e6a10f0e641cd83e6a05f101c81750858c060ecc2e75083841a084c783507b809e41ea840c04f0446022283fc105024141f60828159024141ee101802d06f941e6252849f0ca941de028839f011141d629a86bf0d1a1952839c03b015941be027906ea0e3087c02781d3040541be1018019011141b60278221040941ae0068005000201a41b386f90f0f1ffc3c350698d7e1a1c832443b88760222833c6f710061b32832c6090dcd418e35e85e50cd61b4a830c2db05ba022282dc6b90cfe0ca437147eb875202222d0c5a10d9a200c37b87690fd60b942d686348b4316842d2863505ca1fb43fc876ca09b1ae4191905b20991e563a2879520bf41042d783cca0bb204c3b4505ba0861b7a82cc42107620f2a82bc4210a2d41062ee9040a07714b433185d72075415636083150da616ec17a50538a66152a36cc2f705f218fc2dd86d8a0a31c843f8870ea09f077c1428256a09b1ae41918163060e08dc174504b87461aaa824d0350f751b5635e86d4a08f14cc1af8552a08b19842ed830f0d8d410e40a876b900e1daa820c0a704b540fe14d82e4a07b1af4369503b83ce150a81cc4210a251e9638687ff0f491f7e2d88815100e1f7a81bc6bf0dd540d64098810a0671bcc40d5031814e0642817c343070140b61d8836507ed) (q (ReplayFast.packedGroup 6 0x802101c04f0405081e027820686fb01441be438180a20e021bdc05106f50de6028837886ff01441bf46e98d7e1ba2373c6bf0dcd1bb635f86ec840b013c10240b1807602c20eec53903b90d2629b8348824300f409040d18096034206ac04b01a915c629a8570826b013409a4137809a04da09dc04d027504e6026813881a7012c06940cd80960332067c04b019d02be01d80ae816700ec0594133809a04ca2a6c5330a99154629985508adf14d42b7456b8a6a15aa0f4c03f03d107c601f81f083db00fc0f641ef807e07ba1b0c04106c10bd636082f485ef1b0417b42f98d820be217dc6c105f53df635b90448a9f14cc2a745538a66154a36bc6bd0dad1b4635e86d087ff012c1ff4c118d6e3042272c5df09c9093e02790c28497093c1258d809e0f033404d8e91813a173a73cc37d0a6e0d1432a4db98caa04546dc445988ae11640174e419e563f7c2888fe29b73171c6dc4deb829600e48974db98b8a028c85947a387fa146c224455b8bda156a371c6b90be60fe437190330f450ffe07883ff1b710d0e1a1837a9b7302740674d778096013c13e4d298bea02e482d909504d5349633385930d55095e2eb81e704ad304635c8c2c8dbf1a2c2fe85350b161b7a555c051095d2a5633d867d1821258670582631f31152e333904b0a95241e772817d1b1d23be345866909961aba453c5f50bda2c9244bc45108fd1ace3348a948d631ac431b86b29113368473181871e65138e2718d28910f05ec0c38d6490eb055c0aa86ae90e719a422f865490db17f41d9841690d339e40c38db890b33b4c74881a51bd5204600e801f02e51da62fe84330c3d1d7e33484df0d551d562fe84390c3d1bde2fe8599086a1862035c07b00f201d403b894300d61ad42c587550dee01ec03c807500ee01ac35a858b0eaa41a44a1804109ca1d7c3b488fd11de25644b08237063a426c3e5c7730ef21f2a3b4c5db20d21da411b894b1022426c47348118cbe1f4e35b8d248ed301ec03c807500ee1d5483486b711fe241c33d85ed21511d7e02084e5110e21d4442888d10e6197c18e90cb0082139489888848eab0a3c2ff823d20de09ea3a6c52f0be21a0c3a6406b804201ac4a1474d83ea156a37bc88911620c3c43a46cd807a010483343638dee1da2035c06b00f200640ff8edd007e00ec02084e522321d7c1b186cd061e224c46d88cf064e07d47aa82531b051b3601e803f10d222344368887064e07d47aa82ab1c910d8e0358079003207fc01d803f00820d8c3e9867f0d9a224c46588cf0bea08d4193852d03ea3e447aa8d830a7a09342ad874d04d11b360358079003207fc01e803b007e1b344538959064e07d47aa8f8d1b06392412682a91efa0cbc7c046cd8bb6079c14c866100d601e400c81ff007e1d5436682af05763d6a366c6b70eba1de440786cc8fa700f401d803f1152236c4b0896903ce07d47208d7710b2061c78343638d6e00fc434888d10da221444385f5064e19fc33085d303ea0d8c7aa475f91de22b444b88730ba6079c11a830f0ebe095c44b806b00f200640ff803f0eaa09847ad475f8d6e1d2c3bc880f20891d5601f8f748d8f17d433f88111005157629687c50eaa1504157857305921ab21b1c6c7053214b440588090fd21fe43e9875f0aba156c16183630ae614f41548aaaa267197c898c5d322531adc3634edd8a6a3b7288cc68718b51d1e3f48746a0cf136c23d503f8076010421f83f09d93060464b46c98d6e1b22718c239207d35a67648d69030238c27dfce3f030235d276ec58b0d1215b2723cedd1c8e05ec7884f899c7e35d40c08ed69f0717f421b861e9ea7162c736c5f90c351e863f487a09cd7399c6d281871e6d392e72e8f2d030e366a6b6cd5f1ada06047654d5f82f6061c6af4d25a0ce1da2247c48f0ca9347615186549a271aec11c831905c91f2e40e90c88eb70abc3e587e90eb534262e1861e99bb1d3c3b74ccd9cba0aa47df4cbd8416336264ad12900d131fe2fe84370c31316e2fd86e6955700f40208e4b1cd6155c7364951807e01047a98f890a7a3e0a2b6c5f90ad91f4601e804108fe12e428946b58bfe0a3c30d44e58a6613922e4c7d10ff21e7a272c6670b26152a010c4e50042172430b86b49223132c25646b590fa00ec01f86b490ef1fa43e546b599c633341268c5a8b93139401d80410042162c35f86b50b921b041f5894312a2244c48888f510ee19ec2f688892151254601d804112a12a5626d847e92a3347468483c718b510b6216889d839a1ea43f3873a8dfb1fc437e80689133446403444e589ca2aac010859b0b7e226430f8a95113a162c29d864d0c92172c34a8d1d197a03a44a886a9052a022426b815702b631fc01a8cdd1a260e1c14781f1192a41b40ee4cef8f921fe44044cdd98fe00d4074837d005a0cfc684838d051e325664a804519de05341008cdd057e083c3b249519a3a32f407486951a4a0e4c0a785110f6b10b43d387f10f6a1312320c155011113961f98021113222742df861f15561afc3208639052a444483086af09ae13944a847ff8f621c763ff871c9a531394044489d8b7e17240258051082a22743548d292262347468983f518d544c6325804d00a2190425989151a4a121c6894d29809a325244ec04d11d2325444e82bf19dd22760278cdc913300845558d290c82) (ReplayFast.packedGroup 6 0x1c9a209c4130831408e28890228e170d343bb870aa40b020c273520380fa139a007c127001e07da900c6370c8a11f28ffc5b30b820fb238dc7770e354236085908ca3fb0f4c1f085ce88d7139c33486890ca9117622e846b0ca915162a28360a3f7044432a51f981fa046a8fbc21f03fd47d624d8136a3e71aa416f51f181fe060408d51ef8802129c1bc51ed812602ba8f5c09f02e507ee15f81d103f547a604880ed019d18b681a905d0c59479e315863123cb42ac82182e4844f089c0f651e3833e05048ee81010e1e1c8409450eb808243aa8f0c5f5162914fe677853ea3bf037406d8f1aa3bb023c05e51db81d2037c6f1477d8df61df42c249678732259a8ecc02720e51fc60fa87f0a3af176c365471f8e2a1c7a8eac09302e5474e07680b2a3a317d48554de5834a37928e7c7590561473617e82a10275472e10b90e4a39308f4832864705f9471e32c86c885f30bdc17c86470b861b9a384c7090e2d471611e82fca38343948e051c38ce61b828e0c7b7098146fe2ec86caa37b042c09a51bb8b860bf28dcc673235146de05383cc8c07180c34883770ad546d60f386630a811f0619487c0a3670cac3705191860a1f6a8c7c315231e464481e51b183ce0aba8d7c687235b136c35551ab85de195237ac3b90b9d16c605c83b104d61bd42d851a98d8a1d4437050a9899619a4228868b11de12c432a82dd215115be333856ea34f176c36251a1a342416a8b0c66122c146962f9905aa347054c09951a1a16a1d32881c68303ea1d3488182c2a33f0a7c0ff4d5f8bee357a8cec24305f1466e18886610d91466609d9067021a0bda873d0e70391465e32c9134a32b055c09c5193844608128c8c5b30b761f9a8c7c6370c7e1b9c2e182f4a31b182411e87e6a31719bc1b0518988a211f2809c48720250b9e0b182e6a30f08dc17451858bda0c4c3fc5183872a087444cc8990855460637886c4a2ff174c32f86c4a2fb026c06a517b848245e612184b4a2ef0254839456f8d1215ba8bac80d03231cc40c847bd8d1a180437647bb8f7a1eec8b8c6f1206a1b142cf86dca0ff0094151456f8b1215ac2b785b30c0a41fc8b881fea2e71d4489441d783ae07a28b8c1d30a9945be19f8378a2db44d421090f3101945ae0cc8eb2818308fc060827ea2d33d1c7a083f51bdd459e0ed9165844a07fa8b1c159205545861889128a2bf0d343bb8068a2bb179433586d0a2b7200420a47cd8f9a1fca8acc7c90ae61a628abcf491e82121c74a454b8b2e152a89dc5e52275455604c80cca2a71bc43fa50bf876242fa8a8c10b229f0554099514d80560dea8a5c65b0aea1a6a8a4c27f050208ec101514782b204828a2c23d05e9450e04c80d4a057042409047539ea23d2434b8f2485131bec3a982889a5334a4815514189d214aa89fc21d041e156a89ec66f20a544ee3359052a1af179c86b51398132033a89bc609206d40c60e19030a26b176436251318bce19bc1af9052a25f1a3c83247e388421f8a891c31520c5448607880d2a23717a481e51198976408a87ac5e909da1b42879c6f30a2542fe35b8239061642fa86ecf0303323b12868cdef0342374a865c22703e1431633286aca1530434099428b8df61d4c145509389761a62817c22703d140b60cf8f4e9e0f1a1c30386ec9c6303bc0694d5f846a1f62209c5c1082534a67e886972045259e19f837c902705343b2455d8cc61572403c6b912cd1b1e19286c68b431adc2d0480180963c1a3fcc6b721511fde2229120815b00ec05647f1864a34a22a5c5330a951fbe074911a8fd31a0487947e78d7e43723f2c051205d1f8e2f7902c8f470f443d1455b8a5e156a3f0c1891abd1f6e35d8e308faf011489147d5809a424a3e0c6b90f810ba635d82e88a7f14b429f4119806a04622acc52f0ab10d3e01c834e869b00e41a6435180720d42054c033015102ae01980aa82530114094412b808a04aa093c045024d02ee02180ba817b010c05e41f9808e07e20fdc04703f507de02381f6823b00d408e435380720d4a08dc03502350da6024836886d701241b5436780920d9a370c6b90dc11e4e40387928f8f201c3e347cd90261f323c0c7e70f011cfe3f3873e8e131f9c38447c38fce1f5a388c7e70e211ea63f387a88f1b1f9c3c6478b8fe21f523bfc7f10efd1cf63f8873c8e431fc439047798fe21e2a3aec7790eb91d2e3bc874a8e671de439947998f861e62398c7c30e611f663f487e08f931fe43fb47598ff21d623c2c7f90f911dde3bb87848f731ddc3ed47ab8eee1eaa3c7c7770f1d1df63dc87d88ea71ee43a947418f721d02009c80100251cae400877c8e07200439546358fde18d22d8c7e50b611c063f185b080d31c0c03446fb8e0201a237cc6fb00d11bbe37c806880271bbc00947738ee61de440e90aa85cb1aec17242e78d760b9a175c6bb05d51b1635b86c48d971adc36545418a5a15022a1c52d0a850d0e0288342a11b013484650c38d7e446262dc6bf18b5428602590f48adb14d42b6486d886621b23b4c5e30ed140fe2f1903e80431af401046eb8d7e1baa369c6bd0da51b9635f86e484e708841395091809e424284ac0f320e541fe29990c48abf01442af507d8c164282833c04d21a1412e2f990b0880f01442035045807a41f2819c03d20fd3e06049907283ff013c0ff4201809e))) (q (q (ReplayFast.packedGroup 6 0x4aa60a092a89c2706cc70952db8736100c1bc47b382361ecc260526b81ea49aa96cc40501e2033a96bc08d25854b5620c836aa0a3414409352d3804641ca968d255097d47ce0ae91f2a59f159410152cd92d60732965c39f06f9339e67381c8a593423c0e452c787b61122962c609221a384413d52c381ca0f1c05552c1811a02aa95fc23101114af63b38724a577022c06c80bca573164c95bc5df0c354ad61ce8378a567042c09b52b1820647d2957c607206d4ab600b801f01114aae00a801d011146f60d791bc8e331c6408e52a9808a06648734109824219a408452a780920cf48af52a584621672032c14700c94a8e04a80970b9d46f624b91bca54315241b0525184ce02ea10fc21f24a14a7e1fa80bca53b06948ee5275806a49d294dc03502960e4c93a5299867a155c1b4529789d61b528dec15723794a5622884b68f130e1419e8367069a1cac3c442758bbe31fa137c26f04ea173a949c1af237909762438128823303fc154811884ab09542d2825c968b072c5a284be8a8f151c0f5529182ae125c09a528f8df61d9c16a528d805a07b2945c037028a01141cb91caa513046c3d984bea50f103489c528588a2132c334847e98d7039c63552838892178c1f75281813609bc068527f8396423c08d527d873210348b747eb81ee1faa93dc27104020094068527980720e3c8724d43811e02ea3f0c7e11a8605fc6a55277930225dc1908970a4e349c40c5817f187d324e2438c92a4d3026485951e381b6478a664c13f01fa049a65ed269197a332293ad0e50e2e046a939c0ed01220332938cc9902fa3122113c5330a72089a937c4ed06c149b6078809124d70f7c0575269842e084465f5267807200dc6614c7398e606240bf8c6c98e731cc0bd8c98a4cb03840748c50a4c7007403680aea4c302440684e0f873a383a92fc17b01fe37aa92ec7310ee11ffe09487ff097d101e0a984068e0b1c140e54ce78e6a1c7409348d58a6614e446a4ce599ce33941e38c46a4b7008c0575259828204a2646c049008a323292bc0e70515494e0118120a41f190c32785350a6e12cc258840106f547be6988d230d2e33b2062c0c5082d4386299853920f708ac0f64e13880a47a2707c5350a6e124c1be482d905620b40444e019a46346c2888cba9be70f6468fc3a106c115a601e85689923080c13d4c6b8dfa47ba4aec0f50891235611481ec919b198c29e82ae8dff32a465182a918dd160e6868d1f090e32422b4c105012642ca255c39f21c1014e02280531ba5015e37f84be80ab16cc2dd827e80a731ac6348049008e383c6fd84ab0aca15a446680530d561ab424d920e80a731a463580471bf6012470784ab0ad22334086805323ea384a029c8d50a76011c6fd92071c0231a463580491c1e12ac2b488cd021a159470c855500ae015434b85830f861edc92b8053026d23560238dfb240e38046348c6b0092383c2558569119a04342b28e1903d637cc4ae8e130d2e235492982a9024237024aec0471bf631a463580491c1e12ac2b488cd021a47d2466c0491c1e011c6fd84ab0aca38642b48c6b18d218fc334866f240e07ac7008df312ba384c22e846f1c1a23346e044ab808e37ec0248e0f18d631a492c82030052076c92d84ab20f604da92dc0491c1e011c6fd9259040600a48fa8e1320e237cc334866f240e38044ae8e19073e16724aec66f0cd2257434b8e0d11aa11dc1548dc0a3eb055c8fa5259808e37ec8388df30092383c043808324b2384c24d837d005604da92cc0471bf6088c70082251c32020c25c86970d6223541548dc1080f040c090405380a6015c0ab8def1c26101c26252578092383c0298057090a126c2608e12a1c30894870495d8d2e14f44ae52558f021eda466c2a90a7a2332255c4a3095619528f7c739039941ee042808320f5384611182028acf040c0a98136880f011c6fd80491c1e31ac634850f0a22384470b839b080247bc253840706fe00ac01685650ace04dc041807d03fe11242f1861b04da491a929c15302aa37041548e00a4a3074c0f450f58cda43d2927c29f04820bd28b2c57122ca15aa926c5530456414a925c15b2065492634386e686ab178c21e835507d5491e30a86110b9d491633f90aaa14f429c3f95243845207c2920c5f90b16186291fc47f07c611f291ed1730db9188e88886218c4616cc310523b8bc610fc30c47e98a5e1fa291cc6650da5454e8a98698a46f0494749523582aa04e2919c07d0265449637e9124a46319b481e46d789da1b5a842c535210948be1b28eb8a45b19a487a522b900640d487b50478cde411a914d2170d311f3634c87cd0ab1489e85585ab05c948962c385f90c31488e26985288dcb17ec3724f0789ee3c1a910c22b03e1487e1d28360a43b08dc172521b846e260a90cc35f09c91b5633686d4a41713e429351798ca6482c8bc82faa42f1f1c3fa52158cc20c14894521386be1202908c26703ed483e0aa86a70d46043e09b810d821e043432a520d812203b4839478f802200241fa80bd06ce1c4e3c7871283fb07f4302827a87e316cc2e083ea87d30fc42dc83e887af0f941eb85cea4170a7c12082fa8e331d9c38c52098aae07e2903c15504460b7a893c029004a05e2032c0ff02f6046a030c06700ca018489384be8a8b0e942f185448e4f177c2ce44198f1e) (ReplayFast.packedGroup 6 0x16a43cb91b6a7fb2a449509105103a1a129fdc377096d4f4e2fe93d2a7f3178435a53f7a5422b2a9fad1f3066d4fa62f990aaa7cf0a7418e859f22524f9c9f44771a7e60ce20c8c1910ee14fce03f807d05bd4fc62f193b0a7df06146ba53ed887e1882911c4f5244614a4267911086e7163434885f906e615aa9f5c30715954f7e40a876b15964f7c4fd53e98b3e45ca9f3c8030b56417484d53e58b3e45cc2d587d2a7c717f497d47d38fa60b9287dc30921f54ea62fc93a8a78b0c9429793c4a33306bc8cc5089845a42229f0c04d009606d28e7d1cf10114cae3e4932aa7bf0c1c95053dd8c6e316a9edc2370ee50b0e0fa876d1a660b0a9ecc5730d694f5e2f0828f0bfe186c30f93d527960ea40658448a7ab01fc0619148a7a710cc86f53d1821a04ea3d7d3370f5d4f3e89a875120954f3635a93cb84f208948a447f1846a1fc29e4c155026d4ea62ef93a8a78f0ea422453c583ea16c29e1c6bb046e4d3e1d8934ea783089410253bf8bae1c029dec28f0ed14eee9858178a7730a6c15a53b7850a4ed61648336a7670c0c1838a92a7630a3c86d53afa72236da9d6c29b0ce647929d5c17b1ced479619085f5047247920b8d30b02e11f1682e87c4a753161c30d53a78dce1ba43038504a74b25ac09553a38bb617d48f353a18bb6479a9cfc8150de23df29cec5750ab54d662979358a73715d48da53998bda431a9cbc32123a149ee110927aa6774cec7308088a72b3f8c7f486971f794e4e335854ca7234c749a4861ea71f178436850fb846e43ea9c6c2450b9d43f60a990fca71717d48b95389819609e230ec5fd086618722d3c6b90b4d18d67a48ebf03323bfa2d6c76d0b59169e2d386350fda44142d6c817244d169e2d685a6a70f06f40dc809901a143662ff90d888af12c4257845706f54bee97d8768a70b3d3473d81871b754e0e27f86e8a7030bc42e7537f8b0e18729bec5e308664d529bdc34506f14de6219937787660faa6adc18d1ab54dd6300856a8ddb1a3c30484ff0dd93986020803f0aa5367e6cf8f31030e3982827d04f0a994dce2b9861c8ebb1d744075371a54602c29b7c39709854db62d6863105c94dae0b189fca6d3199c99c5367872a1bf29b2c6890ad542fe1d887d88e7f17642fb90be83ef07dc39f8722a6c744e413f4705811a03840be8704a6c301f492d4d1d805600b468e535f8ff644043f4535d8cea15629adc52f0bde1f629acc5ef0fb94d5e0b189faa6ab0ecc1f65353814e177412c535187620f32057c0f3015d396672c8d97030e3ca29a7c5dd0fb14d360c68f2886830d041de534ba54602ba9a4c0f301654d1e2e083e6a16f009c85b5345a54642529a1c0f51f014d0613d82790c1644e28adc5c30b8e17348ad533f809a012c0de50a184f64284141533d853e485417e533ba672021c1d281e90a994ce62a9924d03d14cde88090c68127024c058533584720a74999c1f5058609a4998c74f0ec14cbe7ba82531b4d04d60aa8134a65b15cc995c2c90d3543f608181348a83174c32f85408877110421d50fba25243ec87e53278bc2316c31b903c8bab175429681e7046a0c343ee874320814c962ba874ca42b009401481729af7029c1868d7a8e971d2c4075173a2e642aa88fc445223d464690a90fb23214c7e14d830305cd487614d830124394b9e16786790d3516c62fb85b088d714d423548078a5e201a968c6b926494b3e1c792d0a4ff051c93f47b382961eca953c385254d39e60288e788d8f1ae436347738cfe1dca92ac38924a941460d29050a3cf19cc973478f81be1e3a8d1c1032345169e2d391e6a5430a74993411d8292047208cc14902314a7e06f929ea5330e4494c425d828a097293dc0ef24f548261089208a44713d4911514b8cea452a943c157263d47ce11891f2a5030e9495043b5844a4b3a1aac3b506a949860d892868fd317bc3f452258bbe48928efc0df23bd476e07591daa27f19ec89f455b8cf6156a3ebc13f0fad1b5e077928080a7010c02940ed81da49822f4c5e90dad45be1cc916e804316dc010455f8732157a994c60b01960a0a3b9c31d0ee6426a993c237063a0b92992c52f0fbe4322944c14b2511167e2cf85a523c94c8e1ef861ea643196434d5113845a444a92ac145067a121c1a8925509814c7e24e8136a63b03d405945518cde154223bc39b08020dfa231c46308ee195298dc087010a07fc0148136a633199c2a6531781de03449408e9084ef08fc13b8e90a62b03c42029313836244e2988c60b08291dfe0a886fc800f00e43bf86fd000e0d32987c0f31f011e96077915488531e94214411d85520472986c0f507be47b26a1c19b1a851fae11787eaa617028404f85cea613098c4c15307892614128fbc1d323ed4c16202930381e21122980c5fd07664bfe2f185cea5a34b441a652fd8d1e316a97dc5e3076621b497cc26f25ef03bc40052f58c7a1914357529d87360dea901c5e12131414694e810120a10a06040920284f30a042e18278a5e7162c35852f1a16619a419f8655053e00ba977c80b10ee150a976c28f09054bae2438fdca5d3178c117861721d60f9a973c65924794b962fc856aa5c7191431e86aaa3f304fc8fc44c3a1ca1edc26152e18bbe15328fdc11323f5411e2f39046a5bf00e41c690e48e0b1c1405552dd8a22073294fc08f253d)) (q (ReplayFast.packedGroup 6 0x14e42998b230b6a16f430d829303da1944a4f85c705ea18ec3699494997313d48d14cb1997232c26f9c5330a6e37ca65ccca50aae32e2a47d48f1a614bbe2e9865f25de45faa53c5350a723842a47ccdb0aae344292fcd311a0e14f4665525b82da05bc85950e1a28e13a492d4baf98fa497c6504b23964614d429c8231040616f42e38b7b851e09ea591d0e116f6438429a85390462080c2998baf19b6332c0fa94a716452ebe2998baf21c22ce466581e715412dee299853518622deca478ad2a92b33fca4a8ccaa94f2b940f38a86a25b529c8968ad6a94f529c5eb831313a9529e184830714191f168da87c5243952961d594a09d933b24636c18702fa31b2a51c23129195286117946c9987331462183c71985527e2de85b5222d5256a4f94951701527e896830f06122d22a4ec023228d526e2de85b50c3d33c66248cf1078e33d2640c2631949317e6408c5f033e325a764cec918dd080629a853905260a3c10054998c8618ec357549789d20d82a4acc3503ce2b5aa49cccb19da0aa463e5491844a093aa2ec5350a6e5172a47c1e7199549a60859268a91b0ea4a36548b81c2051c0c381c8a22b0e9c88a4f7b9ef63ee41268dbca91343dc85a9398a90f3c346ba824d1e39406e7a690210a22406aa42c03d007600fc7228d81030e3c32a41c855061a235aa40c0d1036951fe07893caa8fb132c35550f38fc617243f4459b8b32166c04450ed8bfa014402583b321d91ff687987fca85717cca1543fd8bfa16e41fe8618a8f70e741d38410a8f313dc89b53658b164d923aec31123361d7415a44b7809a014425b5477a34612c28c3c4fd03712bc65788329064e28ca578caf10656293a0c8c307014e06448c35331858e4cc41355187860e461aa3ac15525254a5e18a929699bb17c466e52d18bda08dc2ee92d0a8e7176c1899128a8e308d4820546f8336381a9dfc799277d427618b90ba8c631a0484e42c38d060b0a317d21d20864fa22d1c8030d95168631786270c5618c42d043cfa20a203c36543c9879e168c1e4546d8a6a14cc2ce5451a8a2200a950c3092541489e33f9226a77f14b435d8237277d337618c8d1303ea3374134546b84620b7aa34c29f04820bf2a33cd9102fa3c7a8bad1751ef95196755819f1c0542762f7909ca09f19bc82754638bb24582a30c1b9013206f2a04c3b32811437e2fd90dea8bf15d43f447cd8cee0d942f787cca12719dc84951658bf24592a2ec39f06f55136296944ca647058c175453f8ba614fc8bf40958b86178c04a90952645516e30c861b01ee1122a2ccfaf0a7a3d7aa2bcb09064a2e4a574c32915d151561588b94a73b202c40491010f924e7415d914aa8a72e5c1588bba8f9b15d43e65451a06a0eea44ec89d085d513e5e682b1175110b60a780e90859416e82d91b315e551362eb8d5ea8970cac1938974938f0ac44e347df8fbe46caa24c67d13dd2bfe578831d15fd09262d78248a88f03cc8f6544586262b223d7c7af0915510e18e8ba6a88319fc5d353e78cfe4f9aa1fc6130b9d50f627d86e8a877136c33486aea873200c81a91b2a867199ca1954378b261882124c249079950d614c8759056950ce2fd86870a9550c60d18e14a2130e741be454b8bbe164c95c8d250a96186488486aca85f049476152bf87524afaa16ce17033e3b1287fc5fb21fd50ae33986dc8a9b19bc2a65429886e14a28ffd1ff08ca0fc2390c451099612c2136c411082a032c28341d98442076413681fe87f71e841fd400f8e421cf40075427827204cc345810ca84b1994368542385420bf23cac0a70bba1e521f3c3b308660f9aa10c0b10126090c17d541f804601f4090541d897645b2842c23d2109506e2a08cef22fd413e2ef93a90b0e413aa05c5e328155066323856ca737175c9cd50d98d8243629a6c18726994cf6120933c8f1f0e1c3c7537f8bbe4dfa9f4c67d27d14e6633d9398a6f3178c9bc51b58bae46d28d7c669235d505e83b80890096104a978c05125e11d6e2eb91b503ce1d6aa0ac5d70aea46d490b914aa827051c93a4f4ba70e03bc0de486990d23d2a161c29d0586344a982c3a92609504631b86e8a81f0e9c224521b8472486a9bac68d26e950363b48504a81710fc30f54098866104287dc5db21f5501e0ec8206a80b182487f5403984249769128c268bcb179473050f9a1f2144a2a7c5870a9d0b9e0b182e724ba40c2a00c07d08910b9e14e831b05cd43a68748512a7071a3c9c14d13853a344a372c4f30dc94fee11c82e4a7bf1a449fd444b867e0d82158c68508960ac49ef53ff8bfa10529fec3a7050211229fbc0e121cd4dfe2fc937e93bb17642e989dc8deb17f437a47ff828a1ffa9f8c6930ca942fe2ec90be8897112c18589910612112a973c65d25cd0ac61588772a41710dc90543a3874612029a3c5e3087e0eac1d1934724754e4e9d49070a36f0134097911e960b0d2c2404521898e13c429047738cda1b4a158c2ff08960ac43b9868493470e5c37e4773902a1dac17f93f68b5b10fc9f845a788a2131c25784b10c6e1a442af847e889719e432c93e685630bfc158865d27f90ac617f831d053a19e42d687c90eb2169c225866d27fa0b3c97382b1055e1a742b9811703be12e423e847f0d9e13b41a5939327f20a7418e859f23ca2a0411b92a103ce1dcc3b78b051346) (ReplayFast.packedGroup 6 0x181612386cd09d645fc4a1401b9042239c4988041007a006c40d86f322fe250c3e8847b0972144c20e860490bf05f40bd8d528fa3091c03b8017008200f494281371c6a1b6c41e89270fa2141c42f81c3246d1f46302824721ea19a420e87d10c8a116c355858b27ad18162f093b080371a143028247008200f4942801b00f64d942c5828f0d6a0de4310840300a920864738803206a2084342c07700ea01e403d906f1c6a19fc36e90f70d0a17cc48f46859c6a1a143e090f710ca23fc11e93289043239c03d801b0082091c01e92850bfe4d941bc8e35100640d434288f9051e1f0483e885e8afb19a48d6424790fa091c2be941b0cde22e44af81e7110a21540538077007600fc03c82df18a635e22bec8c10afa21f412388b9062e2214337803b007e24d46bd883c8afb08f449f82470cde195c31f888510fa177443c850f228a0bf417f91291016203443b87470e6205840188017002a2084460893502e620f48da81e7032e029c8ba857d0afe064c12a814718d5091e45c894310fa24fc32c82471efa2302123c2471c6a24fc33988090f92315434d424790f22334442887d0bba38d449f86730d7200fc02085730aa2237c32c8935124e0a3c296862128b210dc48c85f3209648f440c8247269d237e45c8942919b00f40208451098e11fa45cd20310f1221643c890b09d240fa43cc885121641242b993f924ca24fc82485750ae621e445c888509dd22e603b803d008201ec23d84e70c0624ea445c2cf05320aba43cd265127e4124498888500ea01ec2248e3500ee00fc03c88b910f2222c49181e708420b7c6298f6290f338d48cb880b1012200c43b8759206a50ac43c830f2076237c4908299119922e645c88d728561d448cb5049927e499443e88e7118246d490b92e6a07340e4824942aa83719b446b52d59b3614f46d2529d851e41f2941c8cd207549be0f38d80a4cb483c49a4885910a15cc93252698be648f2932c5e30d69221671a893f007e411c87a803b00824de49328935007e411c44286590d8a506c4019035285621e40f388b8a4cb257c44589232856206443b91b511ad483e01f80410cde494a71ace35129535ee0f38d7a9c4f01dc01e804100f618dc7134e359c6a483c3228c5aa4a7177c2a9520fa7ba41a403b803d008201ec23f92fd09cd38d601e804120ca44dc31b86451a97352c28c847e9c4f191434784e708fd37960d28e929a9700f402086370c8a1202682c63f08fd339e7668de51d1931e66a58e3502fa389a62bc14d1ca9240e47e85e5120522162e985db1109315647388c1059e24fa490c8df12420b3c45c4c5391e6235c167896c8fa7176c3e947dd8a5a1f743a182568bcb19ac2f24c4d8f964872225c3990895311e0b682a12389311603f808324a641ca505c1990282339a4b5c96b0391271e4e38a0a988710046834c3d8a7e0d2c327863b08fd1476321864f0a3a12ca61cc5bd0b6a166c30d4b3580c632ea28ec39b241d018e03180d70a7e038406d8c791a0a499461c8617292a315c622926f189e0cf42ab8c4d187a4b5461f810103322cd428e836b0832496228ed26f189e14fc1a585c5090e315462984050a3a0e9c2349282966b34140708c4d187a018c93280db187231e4a4a8c450c2e315c9378c4f0aae4b5461f8199253a14fc19e804b01ae14d461d9269090e314c1d39113044e311c62182a9057e2cd296ad31518a949a696a87d6989b03846828c7924ca185c62b80db18725254622926f189e155c94e804b24d2313294ec53f0a6614d401f89590a7a310a626c0e11a0a30fc63c82271a0a038463c80db187252546228c430a7e499430b8c570a7a49bc62785570a6614d4626819d14e606cc62a4d0581b63414634526f8806341e29a8537253934166828c7898f70cf41b341f783ee049a63cc0e719c114fe683853f08ca349a628c0e7039d1c2607080650e124b023f7c38721c914fe65d8d070a6614dc6938df329820e941b08473077e0f8c63c822f0a7e31443f78c7b030e314a29fcd071a4e37cca6083a50a66380429b926f292e15cc29f4c799a0e349c6f9949a8a7f27fc29f8a0098a331440c38c78a98b065c8a754c3832e48d2989c0ef26254b060be92c0a4eb05ec07f9274a983341c6938df3296952fe11890ea8fdf51b434a87eea53f066c94f54bd833252ea647c14f0282323a690c48700ad334e024804719a533a60a68ce8849f08241278cbc992734846498d0ea97704043ff54b98dce141aa4bc5330a6e0e94a4b4d199a320fd468754b7a91e24aa3bfc3890efd52d62de85b50c3152ce10a80569a2f16f42da94a10c3d343668b83f51a1914fe32f853ea963190c327804d00a212caa56c5b5295952be0d984b2a95b18ec36854ab81ea0f7c05954a9809652b2a4ac22104e2093aa48c08d01c602a2a46c24d1309047639b871502393416048909496f716f42da820116f6524430d4b7b96f616d435a93b1044a52325bdc6430c76529c5bd4c5da95e06640cd8c5c96f752a435641ed83da33b45d58d05057614d429c9495295634c42de85c729522deaa57cc83034a3182a56c03d0a7214dc04c8105005d4dae9b58a6ea95716d49ec47d3846e1f4aa54c5350a72527e1128202941b1cd40e449d593aa0c441818bd693ab283418289d4a92b081c66d4b238d0617c418c933483db)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd249dc015236d24de00a92228877005421d4935802a447a498c0152225249e00a92f08fd700543f54923802a45ea490c01522f1116600a8458923f00546dc4347802a0d1a271c01509c51fde00a87f6923b005488843b9802a0ee248cc015217112d600a84b4922700548594911802a4202485c01520ed00be00a802e8113005404449038d8205d247fc1451a41239e0fa88e691fb36641268f6a91f32bfc193832117190ef605083bc91eb193c582853e91e7174c32d917f273a4332473c631216a4fa2325c20523260894358463d8c9e1914325863d27a1237e00a83a7220d236e86881ab03463a5246bc31122e910b61c9842c8fdf01243f7477f8202282a2d2c0490efd09262d282488f9b196c3e642e78b960b9a00bc319002d0b0e18c82c2904703c441148d3870a31ea03dc39d00f51d6e343943c8cc7036c6a142e78b76456a055c30705cd010635b90be801b198c3ad400780724a9a002c3c7000e1c1c0558005001a0102467c10521e11fbe07487ee919b0f1c3ec48cb9e9e3ffc0d18e1691830c4c18789b69173514489a48b39d8638540cf8f4c9163066c6e748ad83323b0a3eec45109961f72454c5b30b721052450c6370c7a12ca1fcc14f029a1a7205bc3b1084602dc1fc4893834606846e8488d9c2e40b47624885874a0d7c2ce487da7a610cc1d985fd0a6e14d429f92cb06961054906937890f300549e98769045e10cc2fe83b310da104497d80ef073e41dc31d864f0c8651b426b887509612156085923322a9103e207840b0b9d214624b9194909705540998139095204320ecce31081e4bda03bc5e310ca3b7429a80211ea6490403b81d9210e491a41ec58f1cd920c600a90608f1b0ffc06980cf0892026c2ff92fe8e23005495f411d8292061c08e908a86cf1c443c680bd001a0d9a1a8c33d070a0d42415c38d007203a40a686f89047100c0674821881a47a22e4c4510d1624421fbc5590b920fda3eec66908f91f6607092c08fa300d40198d448e970b5c95e812a8e8b11540b946b98d1619a4a3e464185320b3c01f462d9cb6061c6cc45e5804e00ac0bc434d871e0d322aeca71149a0c7452a4551806e472a035c17d00d5153e11e827a879f177c2c99318854f0054026864080f7126c8fa802b06f901e615e8cc880ef178c2fc843d0b1a186203ad349066901ae01980e12551010601c83c7071a457a01ec74710161b2a01dc235060e4d4c1b18d12803717341f540198632464200bc6832669005601e803b00d6178c2d9804109ca005c00a801b00ee01d400c807900f607fc76e9249115225bc446896312260f3c4b4403d807a010415386eb18b618dc3228d4b1c4d0f163a59040802f01e403b801511b6153c16f88d3115a006c00c81ff1126005c1e2910d25fa233c09b81f50aa2232c2ef8e608aa301e403d853b0aea167474e8951057a3e5a2a7c0152186236a1e7c6b7046a17c43ec43c58c6e005462d88da85573e8c6c782531ebd091e11c8cdc807f198c8d8403b918243d441e85e5126a00ec01f887d1216079c12342a7802a252a152c1f50c6109a62f085fb0c35094619087da848b393c6c481871e3100c61548d90802b208443e801511ae00c40f3920f12bd00c600a8821290a215200ac03110fa21e4410803b048a00541268d99062a09440f389030642369a128c8790bea1f44458401590fa00c41228879046a00ec01f8d811ed6094418a801511620c847ba4015807e3dac18a85e510f217d400a884b106209a4190829b0c5a0ebc33286710ab9005618a803b007e360401e8e45002e00540c081791db509a643c8831275a2142122c03b007e092a018c03104d20bfc122923900ee01e415282df05550a9601e803f054a0a9c72242ab807a00fc7b382ab1cad09a6018887910fa00ec01f88ad064e4cba122c8210062520c43e403190f221f411a8821048a00c41e7895f0a9e09a44b243af85364792134c82112da19cc46b85f511e6314c1938299266500c6410824511ae208c43c887d046a00f401d8031007e079c12b87450f0a40ec8da839104d23d7c7228d81065e3d9c7ba94851e1a052410e832b27ed09a601f8f6a848b1dcc43c85f510fa08d42f28821062a091446589030642487414d876f23ca1d3c339867b04d2256c2a88958848b1ae443c85f510fa08d418a803b007e01042eb824511420ebc0f387dd1b020f147bb43af90f208d42fa882b116222149a942458036006400a887d0d7221e42fa82350bc20c5412286bd1182175c01d803f0082079c3ee8f5f19960ebc92383ea914321e411a85f5116623d412b8885864218b43a14879803622823ecc30f0bb214b40f3888520763df4405874710f21f62442c78510123df243cc3c504b521962fc936490432084473454f8bbe00fc020854e9043006c45088c1077620543788f7d10f91f469ed88ac8d0b1784a1246059efa33bc81d4247814e360200dc07700ea01e403d801b11ce091c2f289368aa307cc76e43cf80821542123c041048e006c1e7855189ca257a1e7c87d003638d42ed87d1102a15449508309079d154671a88210be617ac0208247007e181434288650b121542432c247123a0a3c9b2858b04fe100c3104821a15e38d23e8c24700821bc47be84e5119518161238019008216ec11e936911f9006e410860500351b36344858b0d55) (ReplayFast.packedGroup 6 0x20ec34a9239052e000417f877d152e2b4c4478a870d0617c40fa82c3048e1d3413590c705960b34145477da20a20742f088810b261ad441d82970efa4324541477d8efa0032145c0dd07160a2a3e5c8810b26430c2f086b5001a20ec91c82ff052e216c4c38983133226543e58d1290b7178444085930d6a48e4006921b10760bfc42d82e5243a0a744d4485b8d2a0a5c91c82ff0002003444085e10b261ad4861876f2202216c882881d1076224444190c91385224686489a491071a5414b923905fe000400688810bc2164c35a90c30ede440442d877d8cfe441440e9396850f07d416182470e9a4e6489f82cd050e1df242dc9c91412216c4d389b70d0617c40fa82c3048e0a1c3a690c705960b343bec38b0ef9220644090c31841220614b8c1b107600345628c4d16d121f643e853d199921f673382a91f8921ee29e83910ef921e6310861b0bfa503a438cf551e263e5c7c88e491bea085c29e8391028e010c3be4849850a50da006c00d0b26430c1e7821f227648e418a8297179220ec34285e124061ae423289670d620cbc30d85fd0a063ff47ca85571fdd003691c831521862f3c0069239062a0a5c5e485e10d6a20ec17f90f5219220643a38b41139a2be45538bc7176a079ca38455b96820a645c3400d801a48e418a884905322d02006c57324720c5414b8bc910760bfc332887110f2156c35782c910f621f48818b2b001a2e2a43ecadb001a2bf243dca99220629f22adc29710f215cc91c8315179220ec3438bcf2192206443b91010ab621ec43e91b515321d3453e487d95b607d4595487b97161d3457e48798bc24ec414785ff0b320a5c9e5804b01e2210a438c87b051e48e418a88fb0ae60a5c5e4883b0bc2132c27088790b361d54864881910ee440443887e9154a2f0c8da8b3e90f748e418a88fb0b32138448e9239062a23ec270859b099615cc14b8bc91076178443c90c90eaa206443b910110e21fa45c2874d15ed21e691c83150d3e316c5e7487195462cf48da8bbc909348e418a8b869077212441d486b95420c64543485d86420c7453d484990ba21ac190831d06460a5c4748aed1092292a435c85d24720c5414b88fb170e0ca41938a5310922be242ed0c324720c545e790f52406430c14b8c1917ce27f44a68bab01560c645378b1f109317fc9fc828f0b324f54421c831066d20ee8618acd24720c54553831d153920be21f9140904f21e443e93e2903f206c37990568f870c0c1d74799888e111441886b10f2b185c19b42e984720c8417444798caa11e41a5853e8eff0a840b682f68ec70b3c33c869c8ebb1d740ff435786ae137c23f475d84460894356475b862a1dca148d0a101320a0a063c4390522031c454861e87470e8c23e474981c205f43bf47438bc217ec30c470b8066038c872459785421bd21fcc0e90d3a1a641fc91828b2327441848a0683ef4b0c1e3870a801f0b2401f400b841a003c38780bb0012002c0fb45638342156615e812a88070e6c2019302856b20c419942ad8d1216443af4297a4721784344858b1ea60cbc86241958bfa178430c416b8d7a17e42f085ce818b178430f405d8872031202dc66d08fd01662b19070807b17743a38797014e417a001c02903d1000649c8059055a0bfc01e8941006e00d44ad80010bb6209c435866110e20a643ae400185c200dc01c8035052e156400088c71102210c48786610f2a50d44754001806e00d42cb8661000244a44048759105e0a6415a40018cc2000c000805b00ba00cc01b803522c2202440687590e620ad415b819503260a6416b81c302d5165e40f89430b26177c46c86b511562244a2886ca8ab3486414b416b8ec61ca40b54297806600dc01a8883109223247be86611016202440687470eb21cc412d82b5032608d44528161052e471201ec03d1271150e330875c807b0ab417f894110f600f42d58237046a226c83489050cf61fe201ec5db006600dc01e43c98cc2257a156c315245a1a1417f86cf11ee20ec45f887b006e00e4156879512110ab611b829b006600dc01c80350f0a1d6481d82ad059224bc484893311de410449287430e921e6c3cc87e30792245c20e859321a9131601b80390ba6150a22bc66909b61a1c357405f9ab236dc2438dac80b3480c4a0893d12c6016402f875b1291017e02f91af1291017e49989490b2e199c49c80390a7e3c1c22b89170d0e41a4333857309b61abc42e82c9113e13143f487cf11ca1d5c02f44c591c60c9447188bd0532440a22bc6871e0e1afc26884f308ae21d4a13405980b2245c49e8963056624ca02fc037006a0b2402f88be8567164c13a405992c624cc49c85ed0cf624f4019803912ca0d9482588190f2e44042ac857300b244c446e85d926a1016649c893d12ca0d942f6867b209620648808559102e1eb4a44896300b1017e33082b280b3143c02c805b00be01742c2878b0f861ce43db84c5024a0b040e68f38898b016c02f84c50911239e19388e692cb2494268868b1a49258e901896312810ace14c82b288770b7416d843b0a55258e01b803925dd257e01b8035060a4ee24adc5d3226633bc01b80390a87197c2a1403d807a096a4acc0e3041a3254a484015802a30e24a8c0152229252e00a925a8b3700542cd4943802a50ca2a5c0150a95188e00a8622927f0054a0b46f5802a)) (q (ReplayFast.packedGroup 6 0x6646e5400b84c6002a0fbc1f7110206646e841f79daa22046f6401184ca0b0400540099bd6002400881f6919337fc1fa8fb0918f35041fa8dac855737041fa8e70800b0e34002424b8556092c47e486b9cae37047178e211c9a050c43548c586b200ba163c1f506ca0b1a45ec4ef1fc904de09b81b4906720cc18f831b133920ce4b8831912e9207e419830910ad1fde27b92ae8ccf207ca15454b8cce152a3ccc799088a111c3fb883105260cda3b0d05d206a0a7418e92268b5f1144264847e87f704148ea42c7817217dc16393310ec216bc1fd48b580962542457c1d503d122ae1c994ba914b052c0a781511c65226e2e285bd0829027e04c809f04fd15262a4928d25010f6e1ed931c912b0f8c8f6489181ea0e84963488f829e2d12215c395085504d608581349107144c1fc85149103066c6f2426d8c1609b243fce291d9a061c6b043c39e66398c0bd8ef4854700941514297852e0f0a43ec1db0405048e09188590332067c6ed477d9cf21df41be470182f639f235dc52f0bee08dc35d85dd07624f0c380876f2216487468987e3165d21e697a847e8cf719fc33d867d17411f6e2888efc8ab70c741908aec80771f6c01d855a90eb0c641908b9287870f0c5574871830205f471b486f90ba3c0a077c0ef011121ae15f9050801b141c006850490bb299442dcbc502c627ca424cf251f9614447e4472189961144345840702121c8425984fd28b920ee1a5921f0a7e34720c8c16303860642416c0ef066d0a8e01182a2903b39f40bd8f4e85b707c491082db0d611f6e14d855a8f9747ec32a907f02f11f165ed8bfb16b635ec55d462f93fa27a44d6899113c218bc4e6476da04640722bbc327133d15762ae83230aed1d3e4fe89cd063a26fa129c2530a7a2b12141c20305051a1634587208ccb032c02a4577975a0c6c5e943c7878e2b641958a38878f0c9c1948a22878729f41938a98852f2174435428b807200dc0198d7e84d709ac5e98bad06322c82135c26b15f60c9c5c4426b86420c7457740d79602289c1948ae6802f087c0f8828d04f5003630392488003003400b8001107648e414b90c316e22dac17f90c9102a1dac14540179522000691c82ff107600341358001002e178414b887f01ae1ae4477859905920cbc418874f0bfe51fc9d840d781ae20ec90190c30a063ffa06bc26b0002003491c82ff1076005c43f80d685cb1bdc17240d78bc21bdc91c80d705cb0cbc3aa883081af430c06b80010d6215cc91c82ff107600341358017052e2b1c54e90c9103244043a681771501035e91c82ff107600341358001002e2b3201dc29d1661005e14d87c5243a15cc3b7876d0d6221dc3ac82c92505000600b869f0b320a5c91c85e10d0a20ec135922d000200ec3328337051e0a5406b82e5267e4e1c43a891c85cb1a1401d90c30a32132c281411d82ae06d206bc685218600ec06b85190a11035e9169239052e1784342883b04d6000419b9349002e185c29d922108ca11a47b88fc31e6a39946d18feb1fe20aa40c383c71355005e342883b04d614ec23280d7052607c400b851905c9005e2f08685245a00ec06b8295078618642f5826b0a760a4c0f882970d6a48e49a4828510760004862868b21861194234800d1eea21f43ed881d25aa005c0cb850b05c9005e0c3811d136626a400b899a8787147ca0740d7852e48e42f08685107609ac9168337000314ec23284690d2a000416d91f3065e07c435a862123264c7428f887901ae03c443883c30fb620742bb87cb0a7a3e946cd818729191f2e6d28fab049a1f2a40ecf370a7a3cb23edce670a7a39722bbc1e703ca011c0a387cb0a7a3e946cd9257030e15dc4ca47cb9b4a3eac704818726110f0e0238f731e16390c7ae8f6d1be20e4410d814704c60a2201dc5e1247217f401d91f3222d00ee2f09239245a17f49c8868504d614ec232846910761a5414b800107861ad430d90c520da0a4c34581f10076065443e8f731eaa3d847218f6d1afa0e4410e8047029a00c4070881321ce0afc0cb91951d2d00c60c380311af9065678f8f0b055238da01dc5fd0bc20f0c30d8293032a10e437b87db078617f42f0861b032a10e435a86f7001a13841498285123a20b443788af007622521e1c3c308721f2c27088c50b351f2e2b9826b001a20ec3e287ca8fb748b445a84e101111f2e270887f0b350f0e13585e1247248b42fe93910d0a11a4006883b052e4ec430f828521863ce429d92210ae60bfc3e58e6907863dbc7e08d9d0552061c4cd89b3048e26a21e1c53b24423dd47e38da70552061c1e18985136e4b444d947cba14626ac3e2898a8efb00ac01682a28e9f2b1c54082c315391a0e95592ad02f10b967f58ffd0a7a3dc2145c237243a426c59842878be642ac9f490c90cfe2e82135c00d10761a5491c82970002178444085930d6a430c3e5826b0b2644ec1a583cf03be1a1491c82ff050e2cc490e876f007a13b45c84287846e164c89d834b079e077c342923905fe1a5414e82e50ede440401e828715c22dac5a7824707b22122143c28721ea2c0a143d0f517ce24341438be084d7003441d923905fe0a2c5488a9d04d61f6a145c8810bc2164c35a8a8084d7003444085932186178435a883b220a207413585ab04724914543426b8ede44043a788810b26430c2f086b5001a) (ReplayFast.packedGroup 6 0x2f602986fd20d61bbc3878787017a234c7064d039b52061c7374cef8282072265bc10112d604a264fcc9f196d29e651a8a790642295a673d1a3270931e608591d481cb478c70c400581ca0012216c5110859193631f864c978705b45e14c5789f6315a4e1c147138501762fe805c86af114c1ab40c78bfe031a2b1c1410ac526ae083914683f7082c0fd496d935631e22a4c14712d908ae115854882d714d40b54cdd8bfa5022666c22903d121560d6885487ef17bc1fb49278d82249a64fcd03033a327a06bc32b0646035a664cc7702e932569f98f80992306f499f810b005d2a8e87a80b2931312545514987932e26241588986990306d424b81ba98f73eb475082bd1f4131e62e285bd082d127624a849d037931de36091aa98e31b04177894b0ca92f563eb871d0e6a261215dc2bd05763a6a5d8c2631b051936326865115452c9e337921291f323e45938bd506322ec2593c8f9164d31b620381b88b6716cc2dd827a98d7051c08d4c67937e0ac44e64c61a2ee0bf2497d30f125d287e18b9469143d317e86e8f4e98bb3d346dd817d1e010fbe1f785cd03ba246262ac4e90a4d1ba662a86e88c5b18b47954b799f12217c5bc8e2e98af50f462ad0370c8e46ea629cd59030e38824d2c215041e3d6a240c48113492a960c581891aa507de0fb8f0291ef2a9471588f71d9d2a9655288f702fa353a552caa51c71313600084ee987f08b44714c3ba8ca3caa61cc2811f0130c675081a11f592a1654f8a8503ea2b4260dc1871b1d002e78e8def057e3a540058f16978705bc14f802e977b4c3c19b42c7864a0b1a56ccad91e5d2e867a38db3030e39d215fcf251d2a0afc78b4a09a21a28225c9c17b03123bba522ca4514220c2451d4b8d87664c424d3c9a71f75247e31d86510c9e247a5c5cc5d18bd2e166408c608903039c24041818302060c6cc4b79830e359a4d3cf7f0aae3ec24ccc9a713312d1616082bf1f8d2cf67598e9f05763a9a580cf4d1fca05fc78041a796023b5c74a81a71e712c162378aa296032c0477d81a11d0d2c060ce916a95ef01cc03784e692ff139c0ae833692ef066c70549758432439a4b9d4591f7525c617e831683af08ac0eb48ad9e9a22b4780401992e225dc4ba897f003225ca458cf471cea05ec77e485988b63c72091caf7024622c442c4887910e3d3247ace7b1e9a05ec780445b9ca205ec77243e987d2119c22d8465127219521f4c8f507d12bfe8bb83d695b336740c38e5e803716ec00d4aaf955e2b646cb817d1dd92b660bf8ad895fb2ba44714a7d94fa033a47bc17b030e358a1a4c919118a0d22414d24f0efe23da40fc81f105119e633b86790cea2e8257dc2bf0015260e022898295ef048c7414887910e38b40be8d5091c7057416f48dd9a32319a3f0c7e111ba238c6ad8e22941b28341bc4ae9810e4812573c53f18ee31c40a6800695b73b246208c6d187605ec61f4ad983163592557cf291ae6061476949ab9c1e226a497c9ab125e38f24d5ce59031606246a8492fa69a35ca22ec9ab125d0dfe1ce837e87d311741f4406582f60192552c1811ae12a8e0ad902a9543027406a4a838a5a14bc61841d583aa07ba1dcc3b9082929f6012809b1921287e150802e896b28541828a1e869300bc25a834880cb2614847806494f7055c9594a71828e49d24dbc049008e010c6fb40eb936e03aa4c1c049130524be4978e1b028638ca4dbc0e7136d03ae4db80eb01c635c2513c035006e00cc6a349c7938e085410e8f7891eb18ec47a4a2394463f0475682bf1f25288e5118ea305763a62511c2bd05823e12440c2bd05823e1a0d2c8810349283629b8d1c9417069c76549d1808a27424d3c0e7134d28263049148933326644d349ab828e26aa503c141274a07224ccc0eb1331274e04c882293a3011c0218dc6938f3d9410b8fcc8443013c110808891b7236c7058f39033e3aca47ec8fd0965270e4528c56925f05240a3813f1d112496497892491b3338c670865481df012c07748cd9dca363c4668fae9103220446c81a30342370a4dbc9b701c203a46c549b79ad6039478d49a5934a378c06c8d6a936726cc4db80e501be34d24dbcd7101b2379a4d9c0e101d2036c69e486b855621aa0d2ced71bde069474a49ab829a050470e49a7a3be476c6fe49a581c2036c69c499b8756139a2c4c67b21550e961d2833f089616241bd42d984320b624becefd1e8e066475e4719828e25f216cc1490e320b6213ec23f1d2209f24ccc0dd1bcd26560288399011126160a381c89307010c6e6448181ba038c69a4345868a120247fc04511fd25f60a5813f1d1d25be05e870d141925b60a0814f1c3d20ae38a882a92d3129c09d43e78bc60f9a4b2c6b5051e01524b1c14702f601940cc92c88e3f1f5c38f91f892bf0e7424d895182ae139a4a4c03922bd24f6a298bfe927316d42e283ea8e271c4c4694933808e010c6f0492f8422087478849259e2a083c79140bb83922de405d471b8e360d4248bc1052775243e9a490730bce4a8a486c4a10c7924264e389d2920b08749b348fd835e12b247dc22103fd0b5609f82bd00f24af416a48f7a33a00ba475c32b15d123a64be80a714391f8646e818b0fc1239634884b291c7060c0c28d4491bb35b463c48d99d023b340cf8dd6910322040d4819d034e3712440cce70336))) (q (q (ReplayFast.packedGroup 6 0x19842d0455b962218a42ad8ae116064fa43a8946296232f6c2ec8b0d064246445ad4b0f966e0ac45be483da8561d448e3473f8112247441e4629861619f419093e9075e20543b58d1327f64db4314873f16592bae5888b0f05622baa2d0c30b0b41091e12393b705852fe64738b1c972b302c58ac2b117352b0e9f38b948ec30c2c401905d0b47344c58f459f8ec2167c2d14a93862e0cca3f6c30b16811d365ad8c0317760c446fa467993e6179e56185e7231e19e234fcc13174a1d3458a4679958614045e28ac30bce44348618c150cf2178462d863727664e3c1d4869f18090ea662d86430c6e1bac2fd86bf0d6a4ec414783a927aa1e8c22485cf07b20cdc11d8d4f2549179e60b8a931586140456187ed0d0e305432c85e70d92202c8808c0518262e945fc863103e607d458a469f98262e945fc869f162a0d942f781f5266e1dba280c5010dd51fb662d8ac28bcf443456145318bce3812226c531089a1fb234fc69f16292b0e56189f285d30c841744e0d8c8e1aba561cac3183138262f186c10bfa43b41d987690dee2f5c2e7829505e20ad2462c6c108661da498090950482231400d43719dba21942c592f3009e0dc416e88310872188a571c31505ee18fc3694acf8b260f3c66686b095872b8c3ad8c0515c62b0c567823d0bfe3644147907d04f648342818e07843e3dea702c35f17a12b3e5618acf23c219f436e8815182e1bc48eb4dfda93e1aaa5e8c66f267110a606f842923b92b8e5e28c1917a200045714dfb8ae64f4a6fbd02f25c1199606586651a8907ce14786310fd207cc2b985b30d6911e6321847895c72f145718c1696e7077c9704ae398322b8c2ff828f16e64ae45e84b7386162dcc9f38ba497a32f4460a4b9da26644a42ed8ac495c70c2c5ce826b15c60a6c14e8b3295c747949f2866115c537d633093e696e7198432f8b729be3449c2f2866d271e13b42f085fb0d7e1bac62d897f0a02190c14783bd26164e326f5d159102d35be87a93488b43168439f497f874e25fa42fc85f1f7d35360ad84e6960b3e0440e41db89be114c0ed487fa68a1da234fcd1317490d16010866909be13842fe887f263a4e4490686230b6a22a434f858b160a0d12639cc73195521ae72d8f2b02f63bba005c86b0015241e4838f1c90ff43b4931487190fe21c46b7817b1a99207640e8f029bcf36c473981871e890ba68e8904305d136963ae8f1c88d736947f241db8cd213840108edd0d12076c2354de588d23f926f1cf8f23ee3daa6e8c3170fc12ec66a88187176117063298dd08183424406045b98bfa34842dc947b0c4516e62dc85c10c31377602a90da87fb0ff49ff4ddb95fe02ca1a2d10912ce0d126ecc0d920a11d2675f8f491dfe3fdc7e582bd0e9137562a487191c7524e629f834b1271374649182fc8147090c05144798c76194432784789b9f2db425d8b628fb71f6c76b4db39aea14446d9476d8eda3d3a6e1cdc31e62370c76881a91bd13506046808f1a8129161ff86150c224be225ac4b51489373621985fd256e347a411c823004e4b6a6e5cdcb033a51ba6e5cef7034637726e3c28f0f491a9635286a10ca902be0578025205d371676b8def03523ce26b8c6111ae11d2675f87491b6d370e6e18ef3033638126e1c19d0346376252bcfff03423b1225ac4b506020c3c52b4bd39c0e3ac40cf8f34959f27cc5678a9386220c4c5494bd185622e925bac3ad106110b67938fd5085a3f4a2aec55d17a629541948b88959f2b3c500830d16e92aa66e18bd1061e2aa26e1cb7516860c245494bd1959e0c045e84dc1828a37026dcc0f51b7137060a88e889b734c748bb91fc9b5b40847618487202935c630a8d709b53112c9bf89669b4b3d340c48e7a9303267ca258980969319f433f89bc93ab27545a4830b17013676082815e9b3719ec36e496f81b625ba4e4cec105823e7a4c0c981064a27226c8c23d25d9362e93b832b133d362621c843510621ac430b83389aff19746bf4d838cb246e26bfc673214e1a6a5cec67d0cfe2e726bec59b0d5535e6221843d011135ce042940090f7085c43d4d7181ea4d2a6b6cded03563a4a6b5c0f1281d34e62dc85c10c3d2f5e2e3865112960bf2480cb2912022f5a20bc5fd086634e43b44097a41a02c498e8097082d359655380a71769358e22180f89ab713bc23293789ab32ed41588b909a6f17f40624bb78436084c1068f5897632ec413082651a6d2ec65d88d3a96132c2413082651ba92c266eb82631dbd21d65848875176d35466e082631c99353e2f393389a9716f42da8d170c311e36078878c9a8f112c9bf855e9a8b17fc9e6456b8bf2163c2b54d439852513c61643a787560e9c3104d0f8a7e0e441c28d0e9a7b0b3c1614c538bc6314a412c01f003a012c026817315b62e2c41240bd870a0fd405e4d39a5f2105269ac81103493486025805108250bb615082ed0de90fc61f886189a3b0ec42ea461d8bc6187202ec05d0b721d52629c3f10c3d306e6298e94918f231c7a74afb89de31721dbc3b701a1279e26484cd25551c063808f88918f39f40c38dbc85570aac0c388c681cb3b1c7a880e51e0925864b0826104ca37ea4e5c9e713ca272c15889ba8e031c04781436b867a0e141b5475d983639420edc1db0eb921ae435817b1d0e3ba46ef8afb1dc134663eb83670e45) (ReplayFast.packedGroup 6 0x17d436e881710361f24379888284db197425d867d233620243e48dfb0d31095e25d867d026e143c277824106e22c746d083271751090632e919b0f76202c40488030a2a144c3a387c9206a071c0e286990d3a1b741ca82d10b5617d45408b03113e228c1449352847721b42878ac9061a090418b86f7019622f41d9828f090610cc30e9389047609b429884aa84832b24186929d0cfa2b246148b95163507a60f490f516e221b412a81e904822e042b9861d050a23045668c2d179e2fec11b880b0e8e44c412b8c20848321b412a81e90d8223040f6930127a609042b98ad50cba424c3fd87f510ee1bc43648ad7236a14c461a4ad5986e2b547be880b10ee46d42988c3283d309544368d1303d22dc2154c41d1a6d07a649f87730a1e3474336828101662ba43ad938f08d2354c5bc912703d236041548d95065e25fa68ecc2b097624fc6db8093128e3bfc9d58f489a2721b4287813709de24fc6dd4cdd8bc24eba60bc65d097619f48cd87bb1012144c3e4841d26e6424a5c0c9d5182e2e045bf91c70cee12ec32c9152982f275461586770976197434c87f50de21b24616462997822c4c3148c0a98271f0c58146f78cfa0ad65e587c31635095612a8c130bc643b400083170ed21bdc14a82b498271b042f190ed0bfa0ecc5eb87691c12173c14a824320e64de49be847316f12e562fa87f8958320543788aad97f62dba12ac86d04aa000428784ef157a2f740538dbb01260d164a388f484ab000443682550a1e13bc1a2831715822ab44a3846a9583143c27783c51fc90d1628784ef026e0d14556cdbb0b732d3c0538a90868b04dc94e850f09de0d1428784ef1b760dc65f280a7159504de0498136868b19f48cd8803206a43dc36e85f515022c645818371014e0d146dd42cb85962b021e7c3c527d62d1a1e2c30d06060c44556425590da143c0f68001004209541d990ed0866178c3b493010dee490414a891d106216e48bb937926fa259c6ad93ff08e606cc0af425591822dc412a8bcf185a2b345f38237083e0f3c1e24255985a107c4058747159a2f9c49f83cf2082095411a828520fa2c7a1e7c1df03ce0f3c610493f927e2b32460cc1311820c4454b45a3979e168c5d54b67963e309c0fa8baa929b0fd421449478162507c059486d8cf2188c94b805c812f17f4906886d012d24fe0538be68c4719e4311803e9203136c294462389f24cfc21b85290187136406145d58cfa24fa1c0d10f070100fe33c90ff007d16b69f983368877177c30f44238416447220fcf7d28c62ada165c31106262a3a064cb0b15722e549d18bf4807f017433c803f059616b45658be5014e2dbc11e894717ae17fc1478d9104f64834064821f24de307c33785df083e494a165cc0d0846251c165442398022f941d88b1d16de30b42f98c1117520c9c47393e9184a20643a38acb061a175411a85dd209e307a1f6c43f0bc60fb220fc34121b10f3682582cda856302a165c4e9087e20bc9a380c389ba188c48e93f4807f030c33c805d181e2eac01f82cd059616b458f42cda3362dc2165cc0f175600fc5b886611806202c40491010f920a94613894d16e210ec6158763097220ba01fcb710622300c35b8be717f617641d88acd1016202405387970eb20f2c20e82cb163e00fc9d886410bbe3082165cacd18060ec42fb823512024d6c92e40c3982e2d9a01fc03f17c62c6c56485d90762518c053828f101621dc3cb9101079607cc20e8c230c4248942b991b5183900fe01f823d051e17fc0bb8d911aee0b74061879919b900fe54088a3113e2bb458185db1efa0a641d880a7101620243cb87470eb20f341e5834b083e108c2728b1703ce00fc12a82cd05960a2221dc68909d2136c21d943a982f305c5b18abd0bb619845d185f3173619fc91e4c17a09620543788bfb9746466c8eb8a9096cf19e45ad8c17161a16b45b38bfa99bb166c3104bfb9576176c8b08803206a202c3a38bdb161a2fbc33e8661247a43dc2d58bfd20820a3c0f393a917f5305e2fa8abb0bb62fbc5ad866116ce305c1938b969567475c8e391bf156531568e3919b16d9305e33e917298272e041868ad697ef2b2c1868b6e97470c4c1888a9096cf30041898aba826f02c4059920d004601f409b4ac196ce0c345604b9597ee0c4c55c4b7d8cb22dfc3308c3696234e149258c5c80bb19e4901805c927f19cc33f8ba2927b00045b6490198062dc45668d1d184109465ed904b102a1dac5818251169d23467958d9902fa3bba3f4c8d11201043e2b3810f0edf191423f45b999ba21b49808967241a006a2c7c2851f050c8632c869880bb0c8433c920b086e13e429485fd1a421dbc26c84dd08d2025c48e85b900ba34e449f84110b1e0df42f28b788edf10c462a476190124cac19b46298ce61f0a190c67921fe427419045a1a8aa2fd2190c321179a0c846168c0d0b422c722adc5730b0e156a2d0d3eb0cfa4e5c40a876b0472426c5d4455b8fd23092190c3210ab62f3c5dd8bcb107a0c4c553455b8ab630ac18591c70ec22eaa2adc93d172a0c2c2ad883d1635156e33e830b272e20543b58d13107a2e9a190c67906422f3c1908bc106422eec5c38af911ce2f242c586890af90c861908c0f18060c2c5d58b1f1a2619a426d876f0d9a44041528c268643136c417855b17de2c4c1908bdd16c6)) (q (ReplayFast.packedGroup 6 0x3e0098b6300262dbc009800f03d200fc064910d21862db45b58dcf0cb21f348b68b69169e44c42b9935f212503260f48b5b0027004c606800f0026032418886611816471c62d8809221a18dc5cd87590f92302414c82cf25ce452c157857316e6301a064d0c3001d004e00781e90026032401f90c31852197425d910d184a1f3460f8ba90ec60dc43fd8be52202156c89840c983d2003c009803f2336202440686f30f92202c88086612186443462d8671019212ec190916d0a261d8c2b9841d21be2e42064cc23174e07cc1528b1a802707a4600800f03d2198401f919b10121f248618bff09761d8c5cb400f801e2d8c0078b6f001e07a401f80130192059c560904a82cf003c5b840c9877e2d8445b88bb0cfa03245af865909761eec289851507f21fd48b887f2819301dc546918516b9004e0f4803f001e03240b381db2096206440a881b0f2e1bc4379801316aa1964a398a8a83b72d5c5bf81c58cb250720b3c6b716c222dc45d8b4b16be19f42ec91970cb212ec6c1880910061eec28985150f5a1f2481a8427084a0714849869d21ee087494786ef05720af43c3844d06d21222064c03f16b603248258819102a206c3cb86f10de645fc0098b510bbe13942c9916f165a1ad44328add11ce2d4a009c5d9002503265ab8b5b007e2a5c460824123ad004e82c91bf0316415a007c013181a07a400780130192303c8cd8803206a0f342d08bb88193466c4019035181e03241e690f7122a2fd45f98bd70ce61b742fa85e31616436411e8c47051e07f448c40c9981e466c4019035059a303c8cd8803206a43dc40587470f2e0c445fa8bd917e619cc2ec86dd157203242d585a9014e0a3c82083cb03ce10749bf8bf0802707a401f81670026003c6008c290cba412c40b87c909761d8c5d44167802630b20b2c42121f243ba009c00f03d200fc35b86610622076c33e87bb2336202440187590f9240d482e904b21ee1b7437085ab0bea08ec12a84bb21261a743b185150a260b4416981c7072a2e0c14d83c905d611340b2816702f6150c47080690df21ee400981e10b0109565df93e7173108ee330919b10121f244058877032e0b845ff84bb21261a743b185150a260b44169832d038e0e543ba878b0b02131447086fc83b707a401f800f0cc2466c40487c9185612ec3b18baa801f003c606800f04aa076c0f483112336200c81a823b0be61b74338867f1b363b742c588650bf2013c8b7854b062e087c7ed8f6b1fd214f45cf423b862219845618bb8801f09540ed81e90cfa095c6008bcd0f8608ec00785e3163a0a3c35a93b108860ab4025804f04f10ab62cc8842801f00fc33e87c306060a6c12b82ad17d62c1c0f9828f0bfe1f3c95c8317156a1d5c5f4800f06610ab62f983b1055a0a3c2ff92b906e20c3456893bf185d0ab659287e30f4220643f490c884af466c401903520961d345cb4255981e30b40f4803f03b6275411d8c03179e095490c8c27184244cc4058803220241740f985a28477219401082ad26f608ea12ac29b0cc2107c40587970f42440412a8bed156e1f4c0f98874847719a43448865055a28320edc1e903b6095c60681e903b6095c01f850f0a0600fc8cd8803206a43dc604850f0475095e15a825705d2412c40c9101184a2ea40f98bf886e31f8c3cf879d213e1e4c31881f321de2a12186cad121de2faa174cc01056b466c401903521ee412c5fe8257807e143c281823a83b7303c0ed81e9185a466c405910118062eac61382a503e62c7a12ac7e321de2b4a120c80b0f2e43ba11dc077219d076e0f4803f0a1e19a40ed828f0b16364436680770475076e334850f10ca1b340ed92b4847735ac31041f186fe0e020f4c50103d104b632e8762822b1da414a829327a643b43608bd72602090c8bb937926fa43ac462892308e605b4150812d022907a612a81e903e21d6c6058c0f162a2f020f8c1e904aa303c1658abd181619cc11d8433181a07c43fc80cb051e2e342f6861d271230242c384aa847721b41658c0f157a302c339850f04760c5c45e423ba53a07c66068b95162507a611d81e905fe1dca0f4c1f110da09540f4823b0cfa17f42878dcf21ea17842dc93911b6e36646dd8469062a217c5a082e912fe0a3c57041f190da09540f4823b0cfa143c12084bb0cba1d6c2fe826d21ea17849c8825703e20ad466e8d65014e304a15ad15d0cd61784234846516f2449c99c426d8bc212ec9fc93b10ae610743fe909283e3095c13687c316062c5c05381f084db35945e381f19b6e079c57481f11b01095e55387c31501090633e824104ae4ef415a42578bc217f49c88ac917962f8c05394431b4d09068918315249e07bc2f48137159230746bd8be2847708ec1208ba316dd090611d825503d221b45b68241062e095c5878b4684af12ec33e850f07e619648e388c3117e1eec40488bd0a2a144c3e483bf07f109060f4823b253a2dbc33e8a91172a2b8211dc23b06220c34565423b84ae0c5c12a81e9047621b41f985fd04820efc2f18d430cba12ec33e919b0f76305c40488030a2a144c14787c9206a071c0e286990d3a1b7421585f50f4e227c4518904848312ec28784ef1fc20a040598d9706e217f425d867d0482032c1478055182d095e12a81e90476197443684bb0cfa0fcc94e8257077e09b44a08945163a) (ReplayFast.packedGroup 6 0x406c7a681cd0e6a1c747fd8ec30ac63f3a033c00f013a11440d7924b11ca40cc09e806f022e0ccc19b831705e20bbc0b7816d05fe0a3c5de81b109ea05842428197077e0d240ee90cb0a7644c41af85730c2e26cc12d82b7031e064c0e680330e6a1cdc39c873b0e3a1cac697812b00ce22741a984bf200d04ae4e882b505a2288c12a812b1d750ade1cb872e84b7027419b8333062e0bbc178903300de05b40b7834903ba432c1af8bbd001e23bc0d7924b2262185c0d889b303be04f408b82ff02c221240078485032e0adc0c78193006602f41078f9d0a223e6a05ec84913a202f412d87250e461d9c87282eb05ae0b4451140bd9d723ad46e980bd1d790bae87284bd05a2406212dc563025609465a28f9882d7178435e9033020a492c2288085095e12c42f281790c861a4498585fd06f5045626394290b4d028e2339384813b0cdc051804b0526003c04e84f5126e24ec0dc409d814648345bc800f27060cdc14782950146483408a800115c643d42f08293090a101c8c3866d0dae03443688025004602744f38473024205ac99c80851ae61674128874904b609ac47c87db1b6605f43a9425b9e723acc77d8ff30a2252f208ac00f066e028c199920d062e2bec0258bd70d82483414785e3022a4c5c36b85f90c2247fc17e825b0c8e194c17543cf855a23421d6c04d127624da1d4c12f20da0dcc11040a3866e028c9a483a903690d563b984ee814743d49f083370526003c0da812f1af20a5404481bb094e101c0988c8106660c5ca348bd712320eb41aa80a2875b1b042f193450c1e0eb41f188f487574ec41d543cd8cda4e3a1e4c5e10c42186c2fe940f08920e8402d43c58b7634221dbc00105c10eae30f86210bf24f021d4c40716f10e5e880869e8017266422e8859001622c21c0d0f5128d0dfe334923e86e3326c6458cfb115633da1b4c07d25a50aee44082bb1d490d0e266815e85d31a5c174433188a212ca196cc3d08fe18e4951432182b251aa15cc21905710ade39687330eb2203c5568c551852197415b82cf17510c36360938085ab320c6378ca9195e1bfc16a40078a7e2b9c0038187189d095e2a482568477420c787820b1e1106560fe826b0329059e4c181490a22059c11d830d070e0e54807430d8dde226438e83f51fda158c75b42cd859a35a2181c36f095d0baea5784ac85d30af43a542e1982a07f41678ba485a7126424742578e3237540a28e1a84a3095c12890170722401a168d2df0fde0e4c80242cd859a35240be8e24859b061c0bd8d5c8573083472342b59a5e1bf425f8047008637e212bc39304ad05264e188a50291096e2af825b07d602041a142af989632b40c38c74855b0f3c1e287ec854b053c6e0426d810a048212dd377076e0faa0a4cf210292053471d423b9a7e08ec6f44257871a0e54805425587120e3c8014251871e0e5c804424789ae13540444241808a010c6e4423b830e36fa0fecc1516ee2ccc1588b4283e749c465541e980e201bc16f40a3814600ba0f0c5111155076e26584510d1623f40b7892682cf3c8472a81871b2505961c98056826f493c89340c981e62bfa056c1e70bae096a009c5031fcd003e00780132406179a009c00f015a143c2f0801303d200048868c5b264e18dc17f938f0752302c8c790f501922d645a68b3f151e2b7c597816716c903265e08b13173634f460440ad8026003c0f4850f0a0643d43ad80010d7a2d8c5f78bdd181e03242108dbd1a5a407431480f5015904b645880931741032655e80a717b9004e00980c9127a003a009c00f0bc20324000886d0a1e004c0f4866d0eb643d4918938f05fe04b488683a9026e108459d8add16a6091c5964137801e19b487a81e910da004c00080c90bc21d6c918938f025a316c32186bd0bf64dc4375910d097604dc0b284770b722dac1b28daa825b0bfc287850322320a04096940f08424ec45ab8251167504b614084690166503c6f340c9801e0004436850f002607a4064918f221a04b462d85e1264e18dc17f938f075243d45e58c2317c62b245d38b1b02cf0c6435d41658bf6178435e80c5268a0592096c86d0a1e03240f4800f002644342f0800118b618dc9c783a90c864c9c2fd918f0d7a43d4096841d08421d0c0628293262e0cbc0b38849059e2e420b3c4650756266c2ce81572672449c0da412d90da04b400941658bf617848c786bd1b5e3d0c0c3817d1cee245c77f4137801e17ec62d86430bc21af49b88637271e463c000886d0a1e07a41408469281e37c447b412d8976144c3df87c9025a2e440b28a9c8193003c3ad800f10da004c0f480010a1e43d40b380c9026e30ac2f98be317960ec45648c1d277e43ba09bd0f502ce14d42f086bd0bf24dc42878503000212ec32e81372072108449f8db527fa36c20b3c5e121ea00040b38c2b0cfa2f8c61181db0f862f2a0edd0f327b22c6a0b3c4bb0cba04dc81c8acd21de1e443cd87e3184d04de87a8be70bc248c417f90f504da09445da40c98bf217842c392250cd6516c1d09052807f12ec3b1401383d22d6c00780130cda000443681e917fe003c886918f0002143c0f48bfd17760c0c2f0938f172e0ea416782c31619004e0f48b5b001e004c43681e9007e19dc32e8c0317761f0c1368b0c807f00045ff4013801e07a48918315249e17a40f781370f89))))) (q (q (q (ReplayFast.packedGroup 6 0x3e040ed93f281f3003c07c868b017a001c8228001062e0ab419a930f125e0abc942846508e2114461e87ca81f3003c07c84c9091a02f4003904509ea07a49f991f312620cd418b90f5079103e600393f301f20c5c2f0800f09fe13d427e80bd036232541979045224e3334228805b21ea0b446a38ddd075642946d28961025a0a5c0e682ab290d03e600380bd192a02fe822818c817b02f40078007056e0ba436082eb09ea0c0c360868b05ba000419793e1110e2b6c94284ef0d720f644398359297e03e405f8a1e8607003c00382b705d21b0417580bd0fc10bae0ac87210d710ba617482b7017a00046e842e9801e0adc00381590d721c8435e8317055a340215bc0bd056e2de2168c45121ea4f1c1e442b7801e13f40038407228e008c15b8c4727e6520215bc00f000e05648a38023056e0b4405e84fd080e06d462e86cf27e60c8435a80d085a30b7c1168334856f02f418b83ce817b02f4000800f017a0b4415b42d782ba0b7c03f8aa2817b02f400393f315450b569f980b2817b0b44906800f000e0b549f980b3036a320425080bc85ab0b4418b817885a3003c0038485032e101c8a3815907023114011907301ea0b7c26586b90e421b0418b82ad1c820dc20edc16d03b64a1206ec45106fd004606e8010856f13d45bc88f508a219a426582b5a47e13ba151c4510c6e1a44900847f09de0d741af83d9254a1882145cd031e75096e1608f8a84ab09549f78ed684ab05fc0c58d6683ff3c940ff8ee88443147470041ff82fa36520fec23d09050656986818c83072e4c0c18ed6831b05ac3164179855a21aa0b5caa51aea063471f41679ed6087c7c741499b6605f43ed412f82fe38ba077c35f0cde11fa05ecc610c7e48fa04ece7b1e02060c7f24067970a329a018c6bd08de11a4a568988800f003c04e8007017a01340978407066e0ccc149828f052a24740b380ef0062128c24d81948063027405e8333001e4e0c0038bbd066e0a4c1478295009a04bc48e816701de0c542f08383075206b42038131224e17940bc902f006226dc00790f513ce052403340ef801e0ea40d68407025e0c5c0b782ef05e203bc485899506da32440ee90cb0bbe44f20b3c293075903be22884c911fa18dc90085af06ba13ba05ec0bd001e0274003833705260a541478f4b06660c540b583430d06059c18140bd813a003c05e924b01de01441ce833706862472077c337001e027405e924b0686132414980ef000e127494a41cd95d62bd20e3c9611f5a3dfc1338dfe817b001c04e800f095e02f40af8051066e0a3c7a5836f123902f62578051020a0cdc19981bd28c211441478f4b295212c418b85fd27be10241ba864705e20c34836802f0bbe432c0ee4007813a003c0d7833706660a4c14a8007062a02f492581678686132434140bd813a0cdc0078333000e0c54893902f052a0a4c5de81af09ea4e0c05e815f0062059c24f8195932a016a018c333062a000419b828f03fa09ac1db81950062394a0b3c09d035e06c419b828f001e0a4c14a8333000e0c5405e815f0d060dcc893820713a20e0c039845d02ce40bc2f285e1177a4e0c033c00f08a219b402d933b1a3e21248528067052e029c6d98db6817b059c04e8337001e0ccc0038315224e40bc00085e10d7a0a3c1498bbd036206bc27e84f5270612140cb9033020a19b4042813d1ae605e436889b31a964c2c151847303fe41e4307828b017a063e13583b71f8d02f642489a5017a3ce43a988f882cf43d400340679366289c5d089a511320aac8b44007813a0cdc14a828f05260ccc0d7800f09fa13d42428197062e001c5bd91f720da07fc34883730bf200b4110813d02ce13bc1de830d0c264b94249806682cf027419b8007052a003c147906d06e608840d78343013a0ccc19b8317001e0a3c003906d0d22013c2288c7108ea47dc82388ef035e492c47284ab052a0dcc110813d090a065c033cffb138e3b0c7e7902105d240a2003c00f013a2ef427a8067000e04ae2779384800f019c04e8333066e0c5c178816f02da1b0417f829505262ef40d881af001e13f427a93830256001c0e3849d0996059c60a81cd1226063a0e6c955123620f44ab41c7801e02740d78bbd066e0a4c14a812b09ea4e0c0af8255182a114447288fd0c6e11fc1ae835f123a253c4aa88ed12ae23cc4a9412b8bc60144249815f132a242c6bc83f0800f019c04e8333066e0c5c1778bbd036206bc007812b093a059c30b825b038e0efc22e800f06660c5c36083372262432c0e68cbd000d096e04e8337001e2ef4199831700ce06c424e81670c2e0bbc0d78925001e0ccc18b86c1066e065c89890cb05aa07360518f3e82cf0bbc36083e88257019c04e8333066e0c5c178800f0d820a4c5de81af04aa04ac0e6800f035e09541df81b1090a114447288fd0c6e11fc1af88852196289c42481c7174226940b342558d164bd4259412b80ce02740d78333066e0c5c17886c105262ef4007812b039b14740c7d24707a24e12095c7d1035e11740d889d1090a065c4d988491e723cf422888e511fa18dc23f8885124a439474a87230ab1019e04e8333066e0c5c177816f02da1b045de800f206601bc489812b0bc6019c252907908c619bc23a90cb07dd04ae04e9033027a003c9258bbd036206bc27e84f5090a065c2778d731366) (q (ReplayFast.packedGroup 6 0x96a152c5fb08750a0e14682828257177c2f185451a3e188205fc84b066d02560829384803f025405f85c70ca2007c09582fc812b007c05f82a505c2025436c82e90c7e446c16842e98d82508417d85c322ee03243b842e1812a0c5400f42d181664d243b840c59b8a068c0ce8dde812b0b4417080bf012a0b4400f86c105c202fc1eb800701890b8627782d08017069400542d1803e0b4405f86c105ae17ec2f18db9268a187a16bc0b3269216b2169c6470c990b46003801f0d8202fc15283450a12178c2fe887e855f2ef48a888da854b02fc095cc95177902fe09580be84a3316465d817d194107fe9f9882c81ab173c2078aa0817f001c00f86c1054a02fc8e48c5b0c8e0bf42dd824301aa1a3417c868f0bf60abc20381a503fe0cbc190861a83ff101c05f801f28d2081c0038c5d03fe11a43a482d105a62cf415e825085a7293c25d8a4885a3293460a82cf147d035606a81d90eaa033215fc5df26710a9605f82a502950adea338ee6854b001c28480bf003e2de418a80f905490abe05f8b78854b02fc62e40a1814205ca151d3dd271d02fe05f812b8ca2171c00f82f5062a349c27789390b7a190c00383bf0dce14fc284850707e6100424287891a2102fe09580bf02560cca14bc31106262842145c3dd07a20c320c7c621046217ec886823b026104ae00f82f1062a1b04003812b080e0414822924b018a43c40b980a12616178c27788b314ca0cdc923901a8257001c00f82f1062a1b040f49301025505e60bc818f14163a2a12ac7db1dfd09067cc8b451d65028e8ab80a28307183c309930a825f21ac0c1812f1c7d08ee042808705bd088651a8a0f146e4e84519417b9e7239a40bd8efa837b351c42584b283772c246a8826104ca05ec6f0418f8342067473f41799e4e3aa40cc8eea82db0354a0f80d282930f7c4ae41318c421c9c30f40e5870a0e3c685405f86220c2c51d403190c6256c433401f800e05d400f8031065e052c00f8031045a0cbc079805f0d7e05b499380b322ee001c0ba82ad18e64c040f4405f803e03cc018832f000e05d4284907322ee02cc012801d0046451c58083e500be1af488d863b0de9017e003817502f100c6003817500622de400f82950166178c9069073000e03141478333062e1af49518643295a316ca558509031e25b47004031803e06f418b85e10d7a0a5400380c50376101c1478031221a316c97e906d0c6e190c282938f03b20fcc23481490262185c2008175034a07fc3a4805f0d2e039442e8f0480bf077402f8a6281cb1a5c25d80e48263001c0984149a6f20ecc4b38416826305d40d287490262217452a8a2f149a0c6477d4131854a05246d9823b0fb500c600f81bd062e178435e8295000e03140dd8407051e05d4284850707e61214018818f044207640988617086606940ff80e50e921a5c47c81dd1b4d04c60038407062e178435e850700621424228813120da001c28483f30a0e05d40ff82e10e9208840a482a51b661f6c0ec823b9bde0afc6ec8e9481f303e427741bd800e007c14a80c5047606ee2039073016648341c080250046178c18b82ad205e04841208085027a056c68092a30a7e2cd4a508cc108f2352c6f98cfd24ce47bc43d401f803e06ec00381bc8477001c0ba814b84aa234200fc3370376001c0ba814b018a4fcc00f40c58bf617f4284401fa28e007c0ac83170bc20314388861a82974fcc8a3801f02b2101c0038aaf08d211d423986d309de03e42f18c53087a1414284873f0d1e052a0f4c50525fa14220eec8e914b9076e50a8a2114260ac450e41cd8c6e1dba0dec17516f106ee19b93f3037602cc00392fd281906ee003850903760c5c69b8769263906ee003850902ea06ec58094ab1a6d06ee19c800702ea0ab44358159188a0b7a0b6c15905bd052e2288121229a12ca098c37711c903e69bc847326f902f601191470659016e34286b90b920e7c153400f905205bc017400780b602f4588800f017a03e4003405b801e02f4234800700b6231c07cc00105ad003e07c800f099602f207cc007017a003c61f84c70296101c0b680f9035a2de207cc16d017a03e4588814b066a02f4007849102624a1c0268467036f31c418b416d800e052c9f9840700b62c120a5c0bd029606ec588414b8296012c05e8469036e026419a80bd001e001c23384c902ba4fcc16f891104520c5c360816d12960bbc17884ef03ba0b4c1a441bba41a052a0dbc05b1039052e02d81bc81bb4a141d285c8817b001c02d80bd01ba04b682288c681bb02f45bc805b18d902f6906800f017a001c07c8f81012603749f940f980b606ea077c999126638dc7978f310476052c0b240bd80b6001c2039045241a06da051cf3d1c7e37bc74a91691a323d0202dc00f01f202f4003904503b604b405e80f9001e001c82281e908a2016c24a88e3045a0cd40518c7080b702f4003812d208a4e1409680bd0362001c0079045035e03e402d81cd065e114412b81e9129613d427780ef24860a5c23882a307ba0f446c8830d0bf218348c989d1144e12046d2828b12c22edc1448391071e4092151c00f000e02f482280f9025a07a40d7805b039a0cbc27a84ef052e11c4629429789ea11444a582a318ed016e22891230cda43d402d90550896191c25941cd800e02f405f812d817a03e40078007208a) (ReplayFast.packedGroup 6 0x324a027c04b00a2226c00480710a6614d4429884d109e019c41b401589d60024002807100a2013c02686430c9e14d400a84b700ba147c2c194b680cf15d446e405d8b7a001402585c500a2005420d864f0c8612dc287852908d213a463492631a1a20943118836802b146c004800500e6352a002cd2d017a046400a80052956089c02e40638012007a00ac11900c6002400f8005002a0cbc2348227001214fc1a5853323de497c50240158232089c0318009003e001429f8039017a310c00a8d0f02a20394197828f062a2dec127817505d6065c59a814321ce019a072c005017a310c6878119002a52ac11380630012007c29f80390c8619241978293051e2dec1278c3d11be04f40ab8b35123e019c20280e52241054605e94ab00c614fc1a586430c9e18ec1a984ef26f206dc0f440bda96a001608c80090b6a18ec002903d29420e7c30b94a5065a018c2e386511c0230f405e82fb155233d46798c9902a206140f24151a69248341df8c6310b62532002c1190012185c29994a500c614fc1a5801f044e38044ff80051ade13b44c989db1986079c4d740058232018c00494a5003e185c2998e01187a0cbc0a889ff05fe15cc142853f017a28042e99133101621dc3a385411326078c0e78259000a346a0e7c53313fe174c0048c150b5608d411b91e71342273c8e481ec817b018c2b480bc82330024174406380c6146c696406380c613ac08c852906ba30f208cc1f30232073c61e949b044e002402e8d17010a40ca0e7c303166a07cc08c832d0a1e14fc1a585330a720614a4d81fb04020be4a5a907b039e0db46728215198507ee0c285c70ca20bec287835f11aa017432185bd0dce07b459a850f001214fc1a585331a2e0e7c5bd8c8d039e261c1b68cc303c616420f9c5bd0b6a13a49c841cf83e6082c0e7873b0f5210bc18c41f38a7e00e403491250f5610bc6594119865a143c2948119187a526c113832f02a207ec08294a9136607cc0a99293090a129c00a853f0072348c66594b319d907ce32185bd0dce089c004864f0b6a14e410086191a960e7c25983b90a1a188c0f941fb8232526c1978201044e054412881f38a7e346c62c8359000904662de85b506920d4a05ec93909dd019e6878067028632a40fd8ca280cf019c10e8211199d019e675820f19b1017629f853319fe34c462c825319950026693800908d2190c31d806700ba02f4033833681cb065c873405d8232017407281f3000214fc1a585c50b6a4c3c1f584ee83e7136c00440e580ce039408cc5bd0b6a089c30f405d80ba019c00481f30a6a14dc2659109002a14fc65d8d1b199631f46508ced042a20ac08c41f380ce039602e86950c86193c328863b11b231f4676949305b1019e29a85370012132c88486a911aa017429f834b0a66529ca47925f1405018e28c8d2c80130024a4c4015868652546694009987a05648198d27187a056400494a719b6011c46a86430c761aac30b8ce103e601741a28371049a018c2da903d0b8e194417d853f0072207c00a8d89080e03c4683830317160394873806705110dc600083538b8e19444b8424d8a7e00e467c8c9906a631246608cdf19a20e3c126804712b10d16a4e926a801330f4822800883cb14fc1a585c50b6a0fac4ed8aa919e10026700853f069617142da834507d60cb461e88d5001201742998407135e276c4ff8845166a0c0c66181e506d90d1661e80091c02017431d8643068a05644238d7c80c7018c65380e318810026a4c800905ba107402e86430b6a14d431d86ab0ae6185c1188f83087e24d442794b1107220dc41a868106ca0ec41fb40e581ca14fa004c63b0c860024357436d8a7e00e437c912511e232cc64b92d718810d7e6558c991912066429f834b195633c4624870519310d7665c85668417328c1058ca486b3332c1058cda80130024196850f11aa1a5429f80390a6a14e42038b350606384417c8359196a328c2118ca486b3017434a853f0072073c89287391a5e44ac663820b19ad0d4e655814f19f10d162de85b501e6187a004c50f001216f42da834506934c3c30f43458d2a143c65d853f175e348a181cc8f060505460a88ce919690d0e024804318c90cb629f838d071e3452004c53f1a460e3c02e86950a7e348c68d8c7d0012316205ec6170d5901766968007017a017432185bd099652e205ec6430c761abc61e90452932171c32880bd030a00044b840bd8c9211e461e81590c8618ec355832d0a7e0d2c2de864f0b6a02f484a949a865b0f7c07a92630e2105460a8814f1951017602e8d2c860732d40a28c8285f3011c0228c8480bb017428c82f880bb190c31d86af06060564819805c863333541058cc4860714fc1a5864f0d6501762e3805d0ca20bf202ec6430c760174693851b0a321abc61e949b01e643820f9c213041a32fa02ec05d030a16d484c8316830b49c40f98c41030a325a02ec1750a1e13d402e42f98c92136c23c40c981e60324059407180e601c4a3641fb994a320c59a853f0072323437d8741196207ea0a1c2f91952050c64142f98282053464342eb835e05d2174c5bd0b6a186c19b94a30c3d015602a8d44826317ec09840d58bf6178c170917d01a90b8620585fd080a4be430f42d19fe614447fb41879e2e39340c38d86857b183ca1f42bb85763fea12dcb3d057a))) (q (q (ReplayFast.packedGroup 6 0x13944ee86690d9a27f40c98803206a1d3c0ec425389ca2774083850d02ea001433486cd00420ba418b80c70032069419a833305c2103414a861316e9041e00280210cd2041c345928522c623ba083c9fb09ca041c11382ff00cf1dfc19a8333001e0a548a380671061089e4ee86690d9a27f43658803206a43dc4fb41d9850e43244f14107800a14342fe84e513ba19a43668021049e0c0c4c0899f13fa17d42c488150de2064c17f89210d66041c35880bb067215cc30982fb03b2173440389f6832744cc8948661136103ae28780eb2182188a007d24f001d04262ec83291b0503ae07581090a5213c40c98227052e29b2113ca6f14da29ac0f3c83d14bd064e2948c1109e2079c0c98bf703e70c4ca22865915762ac4a1587512269064e0f98c290ce62f9460085f307622b2c2ee904d179a089c58e828f276216cc11e8621066e177c2559207032622848228896844f08d48d98819289a4d6c60f9225184907ce0f9883d1566200c81a87c1172d07ce5f181f3051e4ec431085df0ae62b2460e9133101621dc8da8b6c83e717645ff85f307622c6c564823503e651cc31286270fbd07ce40588031abe40d431591b283cf14a40eec8c1182213c46158c2d03af19646018be70bb20ec4894880b10ee2b340eb8b1f051e4ec431085df0ae60c420ebc235289a4d6ca014183907a360c50b85dd14b102fe00291d3269202fc0d24143902a1bc462a40eb81d605d41568317025e251c46840eb81d629b4084814303060f1431081938b820cdc0c982fc8307050c14782950a52089c06680230276073a0a1c0eb012629b40a18337208a30b485283291751050e6e38117a0ce236a075c109026a14a428680eb022e077417f8a6f0286060c084813501d6045c0ee85290a1a0a54147933d0b82432c47d81e7030a11d40eb85bb0c26506417e41d7800a1b0463f82ed03ae0bf20eec92104a60f14310833905f6064e1908d04822f03ac08481350a52143490a809303de29bc0a181f305fe045c0c1c6211f060cdc2b985d105920754405880910ee1f249908a1d14ea46d4521411785fe04d4360832f051e14a40b08a6f242a07bc85b850d20ce23ec0f3818318fe15b42e886370c8a075423f880d022e1cc40c981dd05b2360a0f9ca1b14ce296c6bd8a3c83cf079c52d4135826a48540f940eb8a5203ac08c4227844e0692129d3490295075e17385610ca904d600286c10a5214342fe85df04ea19bc926855303ae22bc18c85ce81d714a428685fd07e604242879215012607cc09a82ff05e2094c14793b104f6188404f80eb066e174490385730e8a0b24822847f04ae195c19691290686202419487c90baa1a6c5d343439c96367c1c78ad91b3e360c3da4253a0ce094c19b93f322aa236a196c6211f0615cc2e89129101621dc5668311984246d45b84183800a0a542c681830c261cfc6ce802e826b0ccc19a813504a7371c46d41f38bbe2f42084c02102121a2ca1d866903f64a12084c10902ea094c294850d07e619a4366852905d20ab418b80c702f229e4216410984a614a428683030cd21b341758311021207cc53643198b9a0bf2084c0050042170416e832f0d660424350862083e71ac42b98c2d114e07ca188c9210d66251c0a54107a28e041c17b43038bfa19a43669215216e0c0c82286b30c8a11541a3857d21e24b2c9ff43038d620054965810521e20ee217cc31306222a2a020c3b10bb21adc02093590a5a29ca175c28f047a17fc310827b28d2527a129c5290a1a094c0f142e9a1fa243435941e382ea19a436682ad062e031c1998335059248d4142817903c5031e010828f0c420ce42cc86a110621df406342538a5214342fe86690d9a1394105c24f05b62e8c32581e717ce296c5c88bdf16061b1c89941e79746079c33d8253100640d410582d923660ca457642d994960c9c5164253a8c644cc5b4420ba19216242fa8b1883cf176435b8a83184e30845b88acd163e2d9c0f38605226617c411a8f57078242f20e7c20b039d0946330865f16a1093e147823d0c4209ec99e949e849b05d408c4227a1fa0392100d1a304010466105811883ff419c46d81ff2271082e87e820191b6233c0d341fb800a458a0f9cba9184a468458e41ed89f614a20f2c9ad060a27320f1ca53145a292c5918a6883ab45848998a40839f073c87888da839f2de48e981a481af1b6c06b40c181664d2403f80c0836f01c43804185a6922de20abce851aae05f474941518ce65122060d1d3016202cc13c80250181050e339867d14c504f609e8dcb1daa06a46f6413d9b963cd208ccb7902f6474c06240e596f201ce8e98072817b0b5c5bc40bb8c7e3832038d1d300e207da039c1a500e304e49b0813a80b7016c477406f87fa104a036cdcd0c41019e334835680c7036c05d401783aa005a02ec6810f5d013e1c488fe803b24bc58040158cd221e2002c0051a4d002621b850d0a490016002806f00da00740398009002a01c4033805d08d2139c2769073104a018c27e940f009d0176002801500e2018c02e4067800a00540338071801201c4028804d0c86193c2998535096e2bdc2c1892d125224ac2ba8d2a80cf018c00280090a6614d442b8853109a213c02e865922fe19d42ba84b922a5018e00a806280bb52c4004807100a2013429985351072214c426884f0aea) (ReplayFast.packedGroup 6 0x17c005946913f6019c56782ff044d0106294800b13f6002c007847108be1b0402089fd00be1b3409a867b05d626048d486611359017e02f852880eb19cc33f89c480df1bc44fc919713b1017e007847108be002c02f84f909ea01bc002834b0d8201d41ad922517864fc203ac9fb132226b430289f480df00140b783410d82019c17782f100de0cbc352862080df001435882bd066d017e007847108be002c02f806f09e2046403a88db12f501d600286c102d501be238845f00dd017e007847108be02fa016c5bb0b861862005c00b03da002c016803d89e614a2017c13d18be04ec09c802300fa033a016c529001e002c01684f722de11c422f802f0d1a180483a857126ea41948b3402f82ea11cc0178b79030a05ec8e98859066e03048c981bb145900c62fd868d20ea15ac2b89065233d00b6016800f001613dc8b78473221a4cf405e9067023200c40ff820700be2e848528187183626cc16080a30556291a018d10d0c1208f41419096805b430c005c00b0a51009e22f847100821432005c031001e01d40138031007a003c239845f08e2032427881bd005a157c5bc818523a602c40598621004601f49f993c10266002a064c6c10a1a03245bc40278d8200c401e8027001e11cc22f847100821b3428680c905d605b43258a5114ee28d40fa82cc80eb11cc18b80750fc100c60028093007a42dc90a81751206003c238845f08e6009c287812b017e01bc24284f1005a0ef48a1855f136629bc0c6820705fe33244db84a904ae035c90f836103de00c411d82d91b3e2b6473590ad02c9035e00282f105fe177c18685eb0442035c002857304560af419b82c901ca2bc46bf83c681cb289c1228bb101dd035e6fb862080df42dc0c7850d028601ba05fd215120601043668acf0a1a259c037403d8a1e13d431140278a52003c01e819702ea11cc22f8471039e03940ee80270b6e16fc0834027817e009c09540bf832e02fc06b41cf801e00f40cb802f82ea00ba083d3b12722035a017c473005d035e0cb80d710e1032600285fd23a64e440648da9115103960cb80210082065c0f1850c804f009c0588b78807b003c22f8471007a041c07284f1185a065c0de81cf005b0dcc912869106c2112c0169164839f30045658b1d17521fc461240e588e2117c23981970a1a050c225806f01c9050e00286c10bbe489417089670d264ffc32a85cd053e165a083c03d001e11c422f86c1032e0d2c36680410a1a17f41598c2d152a065c12788a720b6206443b8acb16de40ec60f406fa16e487c3108dc700dd00f6007803d032e117c23886c1008213c408381bd03e6050a0dec0050d8217fc127828f0d2206f419b4143839e20f45cb81430f81073ea2081ce820f13c460888c103ae30aa01ec1970a1a003c238847302da00f40728473032e42dc09581070596302c339814323662c4a0e7cac916da2c6ca1c8f7c820f065c85b812b20ce041c0e7832906562bb20e7c1cf0286470a095c28f02564ec20e7c09315922e9c5f180a7024a355201ec1970a1a0d2c4608b7d17ce1764894893f159a2dc44058605007a1e5c3a38c210492177c2c78258831f0e641be9225089505b62fe86cd0566082a0b5c84b095231dc1994119a62616b489c410785fe05aca2387711129010600284f10d1623bc35c884b074a12ca017c19701c9003e01789fb005e003c29484fb12f600bc00790c3221a01044fc865900bb27344c890fb137d010629484f709f61b94020899f13ee27a44f089bf0be20d94163812503ea0172020c5fb049d00be017800f0a5213ec0208a6c81d74d5c5e6405d8c660172020c00f0a5213ec2fd86e70c6e1914100847e805f0104083800f0a5213ec372802f02ea046452d402f8a5213dc27d85fb0dca1afc373910d267a18dc322824f057e094417c847f02da296c00290fd034a42dc082802f26161744894880b22022f745ed8bdf17c2517c5f1405f800a17ec35f80c90166020403f81308083041c007852909f6073c0ba823304724434126805f01d60104516828f031d01062fb81d500810936372852909f6093211cc5fb0bbe0a9489e859527220a5419790890fc108ce0078107039e2a4a020c5d914d61964894880b0082200a0eac239046a28520e7c52909f617ec37286e7221a4cf431b86470c8a093c15f847f21fa08cc30c85bb0fce0bf417f8105039e176427d80eb03aa28b440588030bee010411a8a1a846713dc27d816d0dca43f42fd86e70c8e44342ec832106660cdc17f82930b3a021481982fd034a08cc07581d5145a202c40185f70081041e861800e81d713dc27d8a5e801f14a40758107001e13c412989fa85cf04d44fc86590d8a200c81a942b13950a1e0fa82350b61003e07589fb01d6041c00781d983b213e4129c9fd13f219644f0942b102a1bc489a89d883b327f40a8813503b20a3c310857313f219643b086c483b3362c0c9cd8313f104d62ed85d91315003e0758107026a13e44fe81510326076417f865921761dfc199800f133e451c22985f508fe1b74337881513ba46020c9c9f9107a278209ac0eb020e04d44ee819313fa0bfc0ec8d83066a0a3c4c041d9932e0c3c4da419393ba27f40c988090f9227e48f385f5133e0a3c3108573137e4b9c4d641078cd20084083868b250a07ec477410793f6041c12984f903ca)) (q (ReplayFast.packedGroup 6 0x8a411889731f5e01b47af803700fe021c04189111efe011c7dd820900a21da48f681ed23a63b946ff91dd0e1e1de43c586fd253216140a0814f1f621a54750895f1f6901b67dd8051072a0e441c58fb31f5e3ec4448833f00d901ee03d8fa0824f3c743ae9045120d01ee78e8d8f04523d7c01b807f010e020c4888f7f03a208c410481971f5a01ec6ff81271d4207ce0d98fb8824f065c104807f010e020c488823104523d7c7bf81d1006e3c746c78fad00f637fc0708fbb028207cc7da928b0e46049c0fccee503ef06c47dc41f382823eb46c780e104623eec03f8087010624447bf8229041207cc728875d03ca07220f9cf5f006e011c2368faf072243943918127208a3b9203dc0e11efe011c7dd808b04ce4944387873d242207e41608555134e3a8403d8fb5029e268a072c40501c907be7da84691ca101460288fb683db038406d81e71b1d01460f780511d42013425c803080a33edc0288fb30a363ee2028c1ed1f6a0e4c0f98dff1e3a06747db850f006201447d884870f1e1ffa0f6c1ed1f6d07ce7db804b03da00c20f7cfb503db14647dc41e7a3a637fa0f2c7370e2a47e20cec19d1861078e9068d8e833b0cdca62810b1dca06747d641dda41a37fa0ecc2311215075ea0886d2836f185c295400b836e1344000800b0f3206de26881b709ea2184026804b1a6907562f185fd01ba1da2005c00b0a55049e08082c1024d068e0d1826500c5073e00f8f02837b137426c891c837700c4292406f80de2f34565830116dd006628c8018836f0134555411982321a1c3458506832b13fc33c4193a70619e2064cd9127620ffc064418f8062148a0c3c29b046e4c8a0c1c3270cfe4e2a0bfc68b0cd2114402e4041808244344fb4041808215542f0918f000243d4918920302fe0bfc4e789c1182a26bc69e899e808315542f0918f0a1e43d4918817f05fe267c4e68041137e0b0c16789ac82ff178414793f9226e4ec4982805482f319847be830f239d05c627483b307da13a41d985e30bfa43b47c1923b01e64ba426e882e81bf037c1fa836682af133c269891c825b4dac5e741158a3200c2084c2232681030e018851f0185033e1d3813080e3136c018406f8d860ab40f2405b8bbe09d47c185951239010600089f8806313ac00c402f832a04ba00cc00b0a361bac00c89fb000e00644fd8019001600bc28d843108820f7c5368f4f1b7a05f4020402f80b600c40178019001610745368be518020ec461486731a862ea419486e3016a02e46c88b1c80b710dc0054031801601bc28d84e900b610e4018406f801600640178c0d14da146c5d48125065201bc274815680df04948338eb0805f30b400cc019001600bc03780710a36111c21f805b13b227e44df8659056222e44e68171133d01c64fe806f800e00be00c800b087e10dc223802f0a36016c129402f8032002c28d806f00e200bc21b881d1e9e3c0c203817f18be079a038c44700b629ac21b8bff087e2f8c5d3818716d901be21b8c03087e2f9c1d885d9083a2dc4a31880b0f2e24fc1e5402f887e10dc0179151208a045200cc18f001610fc21b850f0032188c4f489fd13c219f42f9806f21c500be0c98174803310fc00c89d913fa27e44df810912f500660179235087e10dc223851b02f204b400c807103ee2de4a4e80ce825b4c34096402f8f2a10fc28d802f02ea34a46058a6b174e04940ab402f8a3610dc21f8179032606dc17f8337005e0a3c53582d9030506de0c986c1067204cc0a54193a16e0cdc1de86110c2a05b4199418f8f32002a0c3d4630ea246920c2d151066d05ee19782f482f3303c5378bab024a055c9869067127e355a0abc071036e43f40ab405b8d7223bc118805a82e308f46238177051e17fc13d9147240e0452002c005051505be00282bc81ab001406a416d800a0c32087c005021d05ae002902a82cb00146ed4143800a1a9209ac005148904ce0028d70825700140b84119800a3322086c005121d041e002827c81df00149dd40e5800a1e3206ec0052689035e00286f48193001486c40c7800a4c2a060c00504ed02fe0029316817b001498040b7800a09ba059c00523f502c60029246814700140864067800a200202fc00520f10176002865480833c0c7a788c72272468ca16403d800a1b0485440318d0a1ae48d180dc801713a40054027860a26b200cca6b14be003e14b883c8017006401e80190016009c007852913f613ec4fc865900ba25ea007c0190d7e003c2388687235e009c22f89431075009e013800f08e2117c2398019001627ec29484f722de00c427d86b713c201044eb85d913da14bc4de89790bf6263c127899f064a0a1a020c52909ee27848b789d909f625ec4fc86590cee44d441f89bf13ee202c40481250bde0d943d091010f5a4d74808900d1ce202dc245857b089e4a6a013d0c30033002c0208019004e14a427889fd05ce27ea013c0190082002c29489fd03b2242200cc00f003214a427884f50042009a00cc00b13f614a4007800b08e201044fe86cd0cf6006427c862f213a15dc4d489b9133a0c141d740198a1a05d415989dd062e07940638019066648d40bc4041801e002c020852913f611c422f805f13fa13d427881bd026a26040c9405f93f627f40a889f90cb201bc3fa88150dba17d44cf828f0c424cb419b40418082) (ReplayFast.packedGroup 6 0x4941c180e508d225f41c98634828708541078ed9043e3b7a092c0450eca049426184690c69000e74080450d2a11d40ac846908c211cc0b5863502863bc40018ef9071e44ac76c85510f6d08a653289f3045221c48d18f39033205f46aa416b8c8e05aa115c125098508a6532920d045204f40d2822102720da409d4229a3460692113c9f3003e2994113813c83ff1b040ff422794ca089c4f9920d10e1089e8d18c5e844329944f98221003e00040d28497094219a415a87dc8447088c19483251641088e577832b175908865bc89f283ff216c64e41c5a4e62de20b4c01f13e502163c28809173900ae01582a30082182481b84eb003d00ae0428bcb179a05a45dd81c5178a44dc8868019005505a65e5816928f22f120b4c08502d214040ba83bf0a1e13bc25d848520423c048ca8f4d1d8606645294169810a12ec5e6865922da2eea042d12f178100ae5e483bf02d25014015906528f218dc0f88b8714a607fc5dd402ba1fa465409d81390c7a11f423d802b010a462a0b4c6ed08a2131c34784f328ee05a2105ca3b056228e2104c21714e10806061852a83ff0494917406780ce03440d9841083f3170c2dd80f100cd07de14a81dc837b1a2c33488ef03f61f72025c04b0379045602581148377012c0dd40d78096035a0c7c04b031d0066025801880b7012c02d41578096055a061c04b018500c6025803080e3012c03841f38096091a0f7c04b211107b60258d7c83d3012c6bc41e580960b920f1c04b11bd0786025871083bb012c2cd41d1809624d20cec04b0fd5062602590ea82e7012c22c416d8096138a044c04b0111031e0258830809b031c0b9404b80960134430402f805e11aa025c16d009505fe2f38a64809b001c420404b809601340d2416d832e20420b4d201231211ec256866f089505766d08d8d04c236120adca8906122cda0a9c60b212d04ae000801e824f0b4479c41199e7225dc77d411382da04aa06bc6bd0bc2035a088d18f003e05d4437408d803e1baa03dc17f0a0d00460d580108007451c114800280db1c6c08d40519e3a0464772808d1f6a01b4028908d1d4101460468fb51f6e11a472880511b1e038403d819d00f307944c24051a41a3edc6ff81191dca02347da806d19c64c347d98fb923aa044c08880790672014409386a30d4e0172028c06d00a20fcc98388c880f30464772806d00a23ee48ea811300f2049c1f981e8824f0464772930d1f6602347da8051033a3ee42328faf071a46f475084691ca2036c61c8485092634647d8407b82323b940468fb51f6e11a43ae807b1f71046609380e101b60462093cfb7011a3ed4234819d00ca394208cc1dd1b1d040e011826c811b02340ce806d12f502367dc84b900da01440468d8f120e049c0c58fa3003e02d697a8078811b3edc7dc807b1dca116ca558fb300da468c750920d1bfe3ee40ce80510a220e4c0f084850a0a0fcc21483bf128d01ee036805123aa0fec0898e5103123e8c00f80798cd20462036c0b51bfe07e405a8dff00f63ecc78e80791b1e038404688f100da3ed40818ea10282065c028810102fa1f641df84031f6202464b5825c80f701e404688f100da3ed40818ea1016a37fc78e819700f63b9446681e1090a121c7dc927d1f6101ee05a807a811b02d46ff808d01221cdc0368fb51e3a040c7508141032e3edc9358fb301d24b72046c7371e3a02d46ff8d8f01c202340fb8906811b3c740818ea10282065c0e4406d9e3a01b47d981031d42065c0a0808d0e6e03a40a9408d9f6e11a438181031d4202d46ff8fb903623b94080819710b201e46c7808d02d101e605a81dc80db3c740818ea1016a37fc0368197116a056c0ae8e511f423eb403c871d0e6a522c0f14103816a07cc6ff40b582063b9405a8f1d1f6e11a4728800701b6065c0e884851f7246f45ea8ea083a302d40818ee503a229ec75041d1816a3c747db84691ca203f400380db032e079c63540b5816a12140818ee51f7206bc7508f1d1f6a053c00380db032e0724503873518f61c7482287d71ca102d60818ee51e3a3edc0e88fb3261a363c0458fb5029e001c0cb896f1f723eb400380b500da01441f985031412267c8868267040a3dfa0e8cf1d1f6a001c06d819700a214441c9888f090a19e20a4c485196d040e0e8814902c202d46718fad036a099c7bf8337020626ac9e4817f240d079e38a87371309074678e8e5102c2216406d8197130a39440b0885901fe023c0cb87350e5205a20a9c0070391052678e86630e1a1cd406d8197000e05244c28e508293001c78e86630e1a1cd406d8f1d032e05246778ea082933c740cb81530ace05247d0814d0391052678e806d032e0b7c26581c9029e3ed20a3c007133d01b69da806c80f707dc6ff406d810601fc0438fa1122208a41188f7f1ebe3eec0e88f1d00f601b40a48fb303da3ec40a383bf1f6e0f8c7d78973067a0d3c3c1877b0e821e1c904929904be0fcc07688c8828f3ecc118806d04523d7c03f8087010624447bf8fb7041201fc8f68ee503ce053c0a381ee83cf03a401b80470dde1c3494f81e683db3e84118807b00da08a47af803700fe021c04189111efe011c78e81491f6603a410481ed032e001c87341ed8282053c0a38ea11f6a4ac4728414980f6021c02881ed02923eda0f6cfa100f60f6c0cb8f1d07e6)))) (q (q (q (ReplayFast.packedGroup 6 0xcc04e4045802200bc7f3931500523aac0088e5b01fa04fc7958c3b008a00e2021c0291d56004403c8e5a8073079c08d4011802237947f1401180223f6c2398fe4802719e4532401189723cac7f38045002200a47558141071e004c7d180f30072010c7de8159009207640f08fdd1c82121c19e94bd259e3bbc1df91ec80933fa410b821102cd011607480db1fbe380c2028048808700440798d01043a08541078fe91ed63e3c0e98273021a07aa009cf2b01ce00e410c80131f7900e625c801100ba3f9c05180291d563cac0a0804524f21edc39d838f0072013c0218fdd032e208461d40138436084c1068f6b1f1e01648a340119fce00a47558f2b028236640708fe508d211cc7f18fdb071e018472080111dde052c08081990026017c03280911fb90196028847700ca086c1068fe90aca3e3a032c02900d63aaa02fc0131fca11a40308e411fc611cc7ed838f1e563664070805d1fce00a47558141008a03dc02f84871fba10041cd861706f207bc2248fe906763ef41df821d1291017e0098011029627a2009cd9900223bbc79580291d5606640a580e102820522008cfe508d2018472084731fb63f8c23a8d9900ba3f9c0148eab1e5605046808105119e380c61d808b002600440368fd903463e8c07b861700d23f741cd805f0f4611242f1861101620bcc077401180523aac0a08010802700a4755840125d60192008c0291d56004c7ec8137221a11dc7ee80690c2e527c02880111f1d01b67f3805d208a23bc00f406587e6100495d87131fb9018602e8fe70052018446789f31876018e0038a6480c301740a589f280bb3f9c08a8fe480a703a40298fde80af038402e8d9880a7038406d80491b32380c21891d28093340407380e101b63e8c6cc8e0323a603b41e983e1016d00a60148fe6806752ac0c040299e56014c014803300ae3f8c720833328ea3bbc7ec94c30092530c0a78e03011e068c7d1822d01ee0a9c031825f04ce4c6c7c7405780ae06cc4284057a37a3bbc7958e03033646f47778f2b00e63f9403284691cb501260d9897a806700cc024819710a1012601991bd1dde012472d80ff1e5601cc029927e809300a42b3403380a602a2014cf2b00e6014c2428497094e3f8c7ee814f00920e242038e5b006a00a40368d990066018402b40339fc60e240248f2b029e39040578f2b1fc639047de8e5b029e014401982190e164c5438b91f11ddd02be7de8e5b006a3f8c30b8fe9272a08748e0406d80523ef42038e5b006a125c7f184a71fba0e240248f2b029e1214039805300da39047098fe51c064c3477780ff033625d47d18617272a1eca036ce5b1fc60e2479584852512223c07d80ff032e47547774029805201b40578c791ddd02be05784071cb6125c7f184a71fba0e24242805301fe4a22057c02902aa101c72d84971fc6129c7ee838900923cac03980531c8203d47f281e107be4c347f48eef01fe02bc028821b282502be0aa80f503c23fa472d80af04123daa036c029092e3f8c2538fdd07123cac0a7848500e6014c6808197035e06cc7778fd91c06223c7f2808f1c820f7c0d181331f4500a60aa84071cb6125c7f184a71fba0e240248f2b029e121403980530166065c0d781b31dde3f647018d41111e03fc0d18e411f4600a40ce8fdb1fd201b4538857f0f6502ce24b80531e5602cc72091511dde25ec0cd914f1c06008c96c40b380a6125c054cfe5006227ca051ce4129563f92039c0e901c2036c7ef8d991c26380a029c407025e06340d78c788067380c7958fbd00a201cc0cb819b18763f9c77780a31f1e098c08592911fc600cc02982191e56053407389691fba0e2414440a382164a447f18f2b00a2022c05280330432039c4b48fdd0b4a1c1c054824b272607aa039c08b014a01440a680e70392018c39b825f04c623c47c780a923ee092a034c145090e3f6c7f4838b006601140398fa301660d4492a877b0eee1e1c1b588d30aaa155c2bd83f31f1e028c03440b3808a3fa47ed8487028a0e2c01980b30f0e1ec4260857f0dde038479540b380e63e8c1c5803306d6234c2aa85570aea15e41f98f8f2382028e93d80d91c0501ce1c5803301c6086c37c86ef23821cac3c383510aea0daa02ec0e901b63f947ef926d1c0501667f4805903a6151c1128d0101f602cc0518eef1d56115402e887d23e60ed42aa8fe31fba01cc0cc8f2a8107259c96591d926f101f60e3899e80e7097420c848706d5010e25f81cb090a05fa014c22d074203dc153400d9e72000c8d1802914ca01cc0cf8043020a0034345924b02420cc403e926123aa34ea006ca65001a010a039c3fb1aa9010e5e9920d1b4500a68d180030d2a29944f98029008601cc2348f39006607040df8bd31fea41147e180b5010608641078fa91f2a09c43d240b587260e247f889d31fdd020e022822b102501ce7fc80438006468c5328043020a43c44594043820a47ac0ba846900860bd482280ba808711a482280b4805327cc746818b1d523abc8228469016a3ac2001c229044e1a5453281ff13e63b340e081bf0006468c7148871078600d49068dd7027a010c110885100e648d409c813b1b860f8c041807d0052008c7788165212a0e3c8488ee305724472001c9f314ca3b340df81c10d2a07fc62f81a51d0248346b0887100663bd400182b70286) (ReplayFast.packedGroup 6 0x462036d1a311e900ce0ba80331e0501ae033845680c708fc08380c104fd01360e380491449008e03f8108803b001400e80630096007a00ec293000a018c00f80230a5607440038615087e4c74308804d003a221c197890302be042c0508112809b0014031801f004614ac222829503de0ccc149800500c6007c011852b03a2047c90180070c2210fc98e8615062e1b040268c5c80c7409c011c0630046001403588c680c70014035930f103a008e011800708d200c4532800500d61db4002806b00c652ac6de8f0302fa3d3a031c063000e240a031c4690062008c031800500d611a43b686150c220414003804c8047008c0cb828f000a01ac3d288ca80470014035813d00da065c002806b051e0a540668e31004a008c04d80d709de327c05e406d809600c2035c115003d01a6002833680cf08042238445018d017e06185268043009c02f937d00ce27e401081d480cf009c4c8806705fe1b5403489fa80cf017c21980270766435c4fa865b00be10cc01383b321ae27d41f3834b132226b487a903b010a27ea02fc02700be0f344fd405f9322176c4f0805f13fa17cc01389ad061e3df44019035209627a403391e713f1019e33487dd0d1623bc01081fa80bf009c2fd805f13e610fca05804b0401017e97e89e9218627e44f085e30a1e12ec62d86eb221a19144fb87e50f9a0d944fa901122622c9c2ca8d4c804f13b427489f3004e27ec4fe899100be27e432c91a7101220343e486f30bc617ec03392fd13d1019e25d90e92125017e01390c313f9009e4df867f00be009c4e6899100ce1fe4034c30f1359019e36085f50bda17cc4cf89f713c2178c84240658cb227e202fc4ed13f5009e27689fb137e009c029c31d053a19fc2cf404f898e149201cc173096500b61df80390059011e80d852b14c900b662e86d5000e00b201cc093070223d201bc23700be0d8c056402d862a05d200dc193022100562ae800280230c5c01c400d818e0cda002d0c3000a000418b8052800b01a42f18047005a0a4c1478021001a014c00886110c2e07a42198005017e04743584011801a001c14a8293005a00dc4f9828f00d2178c0088077008e00840008015009e140c35883b3017a17f40ea80f903ee020c121815f00ce105200ac04f0ed900360328011052a0a4c01680370a0e011c147801508d21db453282230019005614a8293005a00dc008804700d2141c0108827051e034c03283330036008402780150d620f540b7401ba2ee006c178813d12f611cc3804065852a0a4c016861700c901a60238295052600b401b8c4c80cb013c35840618cba222a02fc301030d01762e581f880b313ec0ca40578a3e00c2029c02d0665011e14a8293008e013e26f84e10111011e01686b10c2e406c309860f052a0a4c01b801100420a3c06e89f30cf205fc111800d111100de0b68031036e1ac2016c295018e166401b802d065e011c17a86470ebd011e1978052806f0a54063859905ba0cbc008802105260a3c00081d103c610d430a8611074202fc01b86690ebe043c0e69045036a069428584b51fcd00de3af81cd0c8e411417b401185260a54000868b03e623bc19780c705ba16640f692e30c7e00dc1cd88a1002201bc17b88fd22a100de3458295052607cc47782dd03da18fc14780c706e641b42cc92e3065e349416d800b090a000401682f500ae00dc12a81271c8244b402782e3064e2be201bc69504d62aa47e98f271faa3da47c68fd7029e03a401b8217008e4dba02bc05722a212cc258836f0a11015e003806f1c8227ca029c0010071013e02986c3009e0c3c1828a9880a72a7c5c78301166d013e0ad8b2a8093096c1204045864a0c6c57c40439f8e3fdc34b9000807301bc0084035933e25ec4198325137100ce5358163179500be0758a6c8053483462e40118022015c7954011806a00447208042802300cc0148eab0022396c07e813f1e5630ec017803880673f9c021803500663f7472080351fc600a47558487262a3bbc0088e5b00523aac795802f009100ce02180350022396c0148eab006601147958e41262a3bbc024c1990e3d0116019840d0a1e00d47f180291d56004472d80fd027e121493e8fdb02361c5c3c08e4101e20e6c96d844906760efc1a64033806a00cc72040438022010c027804480674c540194045808a010c2428fe7002200a461d846b022a05fa022c043006a3f8c0148eab0022396c07e80450ffe016470181ab1fb1011601a8fe300220e4c0178fde808702a401ac0291d56004472d80fd006a143c7958053008649fc01a801108d604547f340439e5600a402e8eaa806b3f9c030805f008a3f7c0148eab0022396c07e813f006a3cac021819718761e948a1805900a2103408d8fdd0e2e1fbc10682131bc5010e0228fdf00c20044021862d241a380c024800702ea141c2828607274e1f9c343828122ed010e0228fdf1e5603a40214061808a3f7c0148eab0022396c7778f2b01d2258a02fc0451fbe00a475580111cb603f409f8f2b01d2258c777805f1c0630ec0248039000e05d48c6850680bf00a475580111cb63cac07480fd027e016401c805d83423f6202cc011009f4834316404980523aac0088e5b01fa04fc242849302523f74391838701bd011679580451dde3f94a558d990022396c38483bf06a900ce77780111cb6)) (q (ReplayFast.packedGroup 6 0x136c004400f94d6003c0128a5f086e298433b8a1b0186012c0238573147a12e426e803700b6299a012c00f007600bc535865914c200949e78a6e801f00ec1df800f086e00c4290400f801e25ea01dc02f14b600940b8803b14d629bc339843f0cb2297c061852b0972055c9f68deb285500ee21f804d007610fc2f1876927a608bc274935501e6062426e852a809b013427483e6809b10fc01dc50d00bd00d604c90d28067136c035402d8cc201da014c4db00cd004e0098c5a804b00a489b9405221a1fdc35f828f006a0154016803325b205dc2d980251c2100d601494050c1244343fb8081010e29f4504402d80521824924910d0c3e04c431082250b6500a687f86e50fee316c014806d0faa00ea014c6eb022a3fec62d86370dd6045437287f7221a07c400990c3005a0cdc8c98029038e013480a402d803a00d2014c029224200b4310406d832e01bc0098174809b28ac5188365145101268a89423229d010e7a694311ff5009e08b806e8027009c00987f70d1a010c304823d280a01fc99e80888087004c87f80130fee1a3c833914311b6004c343897b0086007419b4043a08a4fcc7c080c32709009e00987f70d1a1a1c32386bf238a315c17e86e9010a16ec2e19407022a01bc4bd806d18ba45dc06e93f30099004e343804300261a1c375801f137d004e01380130d1a1a1c34780490136027483390b7267a023c70889c91ff1023e15d8203010e2ba41be808e813b1ba404dc049004e004c343868f003e026ca17897a80931bac343801f0029009e01380070057005481340278c8e140434686870d1e009c00f80150056471417e899f0486501c04d8049065e4fcc06881c68137191431b856724020e8c4a8402b836206bc1788d91005501de89a8f7d004100ae323868d00560cdc83680488057464c0bd8076804f191c009868d0d0e1a3c17b919906662bf400f8015203611dc6d640138d1e00ac0098abf00261a3c32387f721fe2ae450c8a9b004e29fc05c83251c160216008914305f9009e009868f0c8e2a6c87f87f70d1a182411e9145238a44dc833807f022a485401382030575004e34686470026182411e91c5010a1fdc87f921500fe0226101829080ff01fc1469362810b004c015868702d244da009c02b0d0e004c021c1690dd5004e347801317ba021487f86bf0dd610fc06a81150a562144459401380561a3c02180130086021634790ff14c1010e015868f180a065c1df868d0d0e1a3c3fb82d70dd6045499e82071736021458986b70bba08d402189ed278a277a021c01d014e0572015c6470a1e1a34343868f0dd6007c01591c51b220a3c98a89bd135a27bc4f6898f054a0b3ca0a89ea80571a1c28786eb003e1a3c4c786870a1e1bac00f80890d1a1a3c33889ef0a1e267c4f689bd03ea00ac1928f9923264f041028ae9008500ae4d682cf05323df40bc88090e3e00aa044c50f0d0e1a3c375801f0111024e21b84f9031d024600280cb0cca162c4b2404b886e1884025852a8013002c0048200811f3b04809901e802308f48be400180020042046c0010969022e00089fa811300044f8408580023032041c00115e501f60008bb280c70004594403d84462992018c00109de131c018402f800229b2007ca5f0dca000400c800f02ea3c0c0178a5306160102007c019007a29ac0078a6e805344842954019800213c400c84f50052018c03e8ce7270a233c46d407da3d20aba031c00109ea00a448184f309e200645378a5f001e06f453540458cfe292a007c001001e29b2014c001090a018c00c80451d863c0408080291c2a143c7a680db24b2050496640638002011400c80290245014e78080291c2a06a47fd4045800213d400c806c808300045368a6f14a6014c5254001a4060002010c021131500ee8a181a6806f197491491b4806704d4890806325b100b611880ce804f0cbc962401b94ae3d3a00ac02700030004003802c80031d6c00a90f5000201f400d4015805a00cc3ad801b002a082c01b82cf0002007c00d83bf0db600040ed80a71fa20b546de40379496005600a803700360c8c01991c3102a1dac016931f166100de016875b002a2e24000801f03863d3a00ac75b00361b6c01b8175002900de3ad801b0f82206c379801b006600b40e18517003a199c1549452805b00cc00d875b18cd00ae69982c48037006c4fe802b0112020a015c02b00363062015c75b000e00042878175003604b40e7401b808200ec041875b00362e1c54e80a7060e001c59880371495006e041802d000213ac00d80450056020c89b87bd0066075c17f808e808b020c01684eb025500ae041802d09d6000400f808300761d6c553800100562be401987bd17924c943e787c727362d0201dc0410116020c3ad8001000e007c088913700762e1c5258aed153a0c7c0c8403b8116000400f91370f7a001c088808d20c60bfc00380830eb600cc01d808f16822f2457c8a53059e011488185730109023e003808f015628f45168d3d14d1023e5488ac71a7a2a02046c08b0002001c08880830eb62f1c53380ab1589022e0418041011313ac0164085803a09a2041c08300820004901808c810743d45f34033800227e43ad80012406007c003803280fb35645f140638bfe018a013c02709dd01e67fd82651c2901de13c807c80e70774310406f818a) (ReplayFast.packedGroup 5 0x6ec19b802311c500de08a8025009a002a01ac02500360022015c025047a004c00882fd0016483408a850d110e101416982008053182c34580050996054c04f801d081a00e2007c025047a004c008946905fa002c00f800f0a0e001431f86470c16132c2a786df1bf90096003800a8043002c003920d18f2005e00380090026054c0078046802b013c031832500f9002e0458017002a009436d800b0a0e00aa00bc001000a00540048021133e17fc0648d910a9e177c9068337002e00a44c8920700a23dec01a81a68043009400a800b135a001400485f506560cdc014815113224e7c8554015801627a400080050086009400a89f3004242c482585f5133e41f44d6803713ca26347be880913761f2401f40218086019440a86f1234e20543788020808726b43308043102a1bc403b4021a26a0082021c025008642c482585f5133e02444f04043801626b43308025169226f44c785db061e49a40c189df0122267a00ac991001600cc164802500820bfc021803702a2176c02b880910061f2481a89e913f2412c00a869c808700a4034401593c212e4049400b800226fc4d6804300160052021c9f913223df418788090eb21f24320806125ce27d40ef85730bbe153200ac6c1002a06f201ac115006a14ac8de8ec31e9a0504142850f18a21cdc38a91f900aa39ea01ac04300024c5401a828503fa051c08a80788087002498a8115008500d698a8115006a010c004403580b64c5408a850f00b200040028d91006a3e9a02dc007262a04549a193850012468c46d4057806e44a2027c32b0652020a022c1150023002409e80450022016c02b804e808b004402d84c7031d0046022801100b646540c740118002208c00891cd0089016e8138015008a468c004813d241a2de2008c5c30b9a004411e805d082101568228336809b002446d920d012a43c2025c197078e2ce41928ae4808f224c6b6404598be06e40044041800a0cd201dd1f30c4100be072810325b1003e28480190a190026004800f14de1b6c017808d008100be51e803b14be00bc3308a1b0bb60c3c0229268807700bc51e86db12f6466c401903514960eec01d8507012e001450d8a2d047a381c402403b805e28f44bd919b149620243e4880b10ee00ec50d8a690c060ddc2b991b525ce299c2b78a6a807700bc51e897b2456466a01bc6590cc22db2016c02d1539008e1168022806b27f42bb89be8067001419b4031a46a0cda016c329064a2a1a00ec1ad00690016018828f000a00744d6899f0bea01d436e88150de200b40454031803a00964fe800f80260002004c00f0d2a00cc0048057022a2404535400994d6))) (q (q (ReplayFast.packedGroup 3 0x2146b1800d00362232006c00b0032001400f8023087a003200ec0130032003c02080250016004400f8033003a0a8417e85bb03ca142200ec0090016451c8a781c50349006e8a88032803300640058007001200444658009003a006a00cc00f0016045400380190012009c02988550099005e4759456801f001400b802100260094284801700420094009800f0a0d008e03482dd00e5003e005801f004a4cf4014800e80430094004823d0066012400d4017804a00ac008801700e2008a00bc02b004a004400b801d0069005e0158025002200840058017234621a2015c00b003200940188017006e00aa011c025047a) (ReplayFast.packedGroup 2 0x1144568197234600341e1800a8007065c006800b0006070c79981970022002c002801f001a000c360800f00d200ec093400f832e004400594ab10e2468c01781a4801b004c0078041004a002400a802d0bb6012c0058019007a458440687310386001417f86c1003a058417782f111ae40c40528017017a)) (q (ReplayFast.packedGroup 1 0x440cb80130d820054001800500aa4834005800d2149005603d888c8023003c006800b003e3ffa007c00f001a3fea007c115001a3ffa001c1970006) (ReplayFast.packedGroup 0 0x16001c0048001000a0cd40028003032e061400182ef001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25703 : (runProg 6 (evenMask 217) (s25703,get4 s25703 0) p25703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h80 h86 h90 h91 h95 h96 h106 h109 h120 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25703 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u1 Z4 1)⟩,⟨Z966,(R Z4887 u78 78),Z966,Z966⟩,⟨Z2008,(R (R Z5730 u45 45) u109 109),Z2008,Z2008⟩,⟨(R u117 Z2843 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4161 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1180 u95 95),(R (R (R Z5065 u45 45) u86 86) u109 109),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2187 106),Z6170,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3013 57),(R Z7179 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4404,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1505,Z5234,Z1505,Z1505⟩,⟨Z2447,(R (R Z6568 u64 64) u128 128),Z2447,Z2447⟩,⟨Z3357,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z657,(R Z4750 u78 78),Z657,Z657⟩,⟨Z1817,(R Z5417 u90 90),Z1817,Z1817⟩,⟨(R Z2689 u56 56),(R (R Z6805 u64 64) u128 128),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3637,(R Z7579 u95 95),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3943 u45 45) u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z4920 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2032,(R (R Z5827 u45 45) u109 109),Z2032,Z2032⟩,⟨(R (R u120 Z2910 120) u128 128),(R (R Z7052 u64 64) u128 128),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4222 u45 45) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R (R Z5101 u86 86) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R (R Z6290 u64 64) u128 128),Z2228,Z2228⟩,⟨Z3087,(R (R Z7237 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4542,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1568,Z5297,Z1568,Z1568⟩,⟨(R Z2501 u128 128),Z6682,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3425,(R Z7439 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z711,(R Z4777 u78 78),Z711,Z711⟩,⟨(R u68 Z1857 68),(R Z5476 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),(R (R Z6852 u46 46) u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3684,(R (R Z7642 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4020 u45 45) u78 78) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4946 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2071,(R Z5970 u80 80),Z2071,Z2071⟩,⟨(R u121 Z2935 121),Z7082,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z310,(R (R (R Z4282 u45 45) u90 90) u109 109),Z310,Z310⟩,⟨Z1358,(R Z5163 u86 86),Z1358,Z1358⟩,⟨(R Z2266 u42 42),Z6362,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7287 u46 46) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4641 u45 45) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1692 65),(R (R (R Z5332 u45 45) u90 90) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R (R Z6730 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3505,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z760,(R (R Z4806 u78 78) u91 91),Z760,Z760⟩,⟨Z1925,(R (R Z5551 u45 45) u109 109),Z1925,Z1925⟩,⟨(R u117 Z2744 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3762,(R Z7699 u95 95),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4092 u45 45) u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,(R (R Z5021 u45 45) u109 109),Z1134,Z1134⟩,⟨(R u106 Z2169 106),(R Z6042 u80 80),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2953 57),(R Z7140 u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4327 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1447,(R (R (R Z5200 u45 45) u90 90) u109 109),Z1447,Z1447⟩,⟨(R u106 Z2284 106),(R (R Z6490 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7331 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z599,Z4690,Z599,Z599⟩,⟨Z1761,(R Z5372 u90 90),Z1761,Z1761⟩,⟨Z2647,(R Z6770 u95 95),Z2647,Z2647⟩,⟨Z3577,(R Z7513 u95 95),Z3577,Z3577⟩⟩,⟨⟨Z873,(R (R (R Z4851 u45 45) u78 78) u109 109),Z873,Z873⟩,⟨Z1966,(R (R Z5682 u45 45) u109 109),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6933 u80 80),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3806,(R Z7759 u46 46),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,Z7806,(R u1 Z12 1)⟩,⟨Z970,(R Z4897 u78 78),Z970,Z970⟩,⟨Z2016,(R (R Z5791 u45 45) u109 109),Z2016,Z2016⟩,⟨(R u117 Z2847 117),(R Z7007 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4172 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5073 u86 86) u90 90) u91 91),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2214 u47 47),Z6194,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3027 121),(R Z7191 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4481 u45 45) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1509,Z5257,Z1509,Z1509⟩,⟨(R Z2451 u109 109),(R (R Z6628 u64 64) u128 128),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3376,(R Z7399 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z664,(R (R Z4754 u78 78) u86 86),Z664,Z664⟩,⟨(R u4 Z1827 4),(R Z5424 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2694,(R Z6820 u95 95),Z2694,Z2694⟩,⟨Z3644,Z7586,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3980 u78 78) u86 86),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z4926,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2052,(R (R Z5835 u45 45) u109 109),Z2052,Z2052⟩,⟨(R u57 Z2918 57),(R Z7059 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z249,Z4250,Z249,Z249⟩,⟨Z1302,(R Z5108 u86 86),Z1302,Z1302⟩,⟨Z2234,(R Z6306 u80 80),Z2234,Z2234⟩,⟨Z3098,(R Z7248 u95 95),Z3098,Z3098⟩⟩,⟨⟨Z515,Z4600,Z515,Z515⟩,⟨Z1572,Z5312,Z1572,Z1572⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3441,(R (R Z7449 u46 46) u80 80),Z3441,Z3441⟩⟩,⟨⟨Z719,(R (R (R Z4784 u78 78) u90 90) u91 91),Z719,Z719⟩,⟨(R u68 Z1863 68),(R (R (R Z5486 u45 45) u91 91) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3692,(R (R Z7657 u47 47) u95 95),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4025 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R Z4957 u91 91),Z1082,Z1082⟩,⟨Z2078,Z5990,Z2078,Z2078⟩,⟨(R u121 Z2939 121),(R Z7098 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z321,(R Z4289 u90 90),Z321,Z321⟩,⟨Z1394,(R (R (R Z5169 u45 45) u86 86) u109 109),Z1394,Z1394⟩,⟨(R u106 Z2270 106),Z6394,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7294 u80 80),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4645 u45 45) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1706,(R Z5339 u90 90),Z1706,Z1706⟩,⟨Z2602,Z6735,Z2602,Z2602⟩,⟨Z3533,(R (R (R Z7482 u64 64) u80 80) u128 128),Z3533,Z3533⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4812 u78 78) u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1946 u46 46),(R (R Z5561 u45 45) u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2749 117),Z6907,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3778,(R (R Z7722 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4122 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,(R (R Z5031 u45 45) u109 109),Z1151,Z1151⟩,⟨(R u106 Z2175 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4340 u45 45) u91 91) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1471,(R Z5210 u91 91),Z1471,Z1471⟩,⟨(R u106 Z2385 106),Z6514,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7352 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z621 u45 45),Z4706,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1788,(R (R (R Z5391 u45 45) u90 90) u109 109),Z1788,Z1788⟩,⟨Z2659,(R Z6780 u80 80),Z2659,Z2659⟩,⟨Z3589,(R Z7522 u95 95),Z3589,Z3589⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R (R Z4868 u45 45) u78 78) u109 109),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1972,Z5696,Z1972,Z1972⟩,⟨(R u117 Z2787 117),(R Z6941 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3830,(R (R Z7768 u64 64) u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R (R Z7826 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R (R Z4905 u86 86) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2024,Z5809,Z2024,Z2024⟩,⟨(R u120 Z2895 120),(R (R Z7026 u64 64) u128 128),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4189 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 Z1218 120),(R (R (R (R Z5080 u45 45) u86 86) u90 90) u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2219,(R Z6222 u47 47),Z2219,Z2219⟩,⟨(R u121 Z3039 121),(R (R Z7198 u46 46) u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4494,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1519,Z5267,Z1519,Z1519⟩,⟨Z2472,(R (R Z6650 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3386,(R Z7412 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u4 Z1834 4),(R (R (R Z5446 u45 45) u91 91) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2700,(R Z6830 u95 95),Z2700,Z2700⟩,⟨Z3671,(R Z7597 u95 95),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,(R Z3994 u78 78),Z35,Z35⟩,⟨(R u68 Z1016 68),Z4932,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2058,Z5856,Z2058,Z2058⟩,⟨(R u57 Z2927 57),(R Z7069 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4258 u90 90),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1311,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1311,Z1311⟩,⟨Z2238,(R Z6322 u80 80),Z2238,Z2238⟩,⟨(R Z3103 u128 128),(R (R Z7262 u47 47) u95 95),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z532,(R (R Z4622 u45 45) u109 109),Z532,Z532⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R (R (R Z5319 u45 45) u90 90) u91 91) u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6710 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3456,(R (R Z7456 u80 80) u95 95),Z3456,Z3456⟩⟩,⟨⟨Z746,(R (R Z4793 u78 78) u90 90),Z746,Z746⟩,⟨(R u53 Z1874 53),(R Z5507 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),(R Z6871 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3725,(R (R Z7672 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4038 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1092,(R Z4964 u91 91),Z1092,Z1092⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6006,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2943 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z330,(R Z4296 u90 90),Z330,Z330⟩,⟨Z1409,(R Z5185 u86 86),Z1409,Z1409⟩,⟨Z2274,Z6410,Z2274,Z2274⟩,⟨(R Z3205 u128 128),(R Z7302 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4652,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1736 u42 42),(R Z5357 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2610,(R Z6744 u46 46),Z2610,Z2610⟩,⟨Z3543,(R (R (R Z7488 u64 64) u80 80) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u1 Z814 1),(R Z4820 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1952,Z5570,Z1952,Z1952⟩,⟨Z2753,(R Z6914 u47 47),Z2753,Z2753⟩,⟨Z3787,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4129 u86 86) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,Z5041,Z1161,Z1161⟩,⟨(R u106 Z2179 106),Z6126,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2999,(R (R Z7157 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z367 68),(R Z4352 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1481,(R Z5219 u91 91),Z1481,Z1481⟩,⟨Z2432,Z6538,Z2432,Z2432⟩,⟨Z3331,(R Z7362 u95 95),Z3331,Z3331⟩⟩,⟨⟨(R Z646 u78 78),(R Z4734 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1797,(R (R (R Z5396 u45 45) u90 90) u109 109),Z1797,Z1797⟩,⟨Z2665,(R Z6787 u80 80),Z2665,Z2665⟩,⟨Z3595,(R (R Z7536 u47 47) u95 95),Z3595,Z3595⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4874 u78 78),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1976,Z5719,Z1976,Z1976⟩,⟨(R u53 Z2819 53),(R Z6950 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3854,(R (R Z7784 u47 47) u95 95),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R (R Z7836 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z4912 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2028,(R (R Z5822 u45 45) u109 109),Z2028,Z2028⟩,⟨(R (R u120 Z2906 120) u128 128),(R (R Z7036 u64 64) u128 128),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4196 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R (R Z5088 u86 86) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z6254,Z2223,Z2223⟩,⟨(R Z3073 u64 64),Z7221,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z461,(R (R Z4522 u45 45) u109 109),Z461,Z461⟩,⟨Z1564,(R (R Z5287 u45 45) u109 109),Z1564,Z1564⟩,⟨Z2481,Z6666,Z2481,Z2481⟩,⟨Z3418,(R (R Z7425 u80 80) u95 95),Z3418,Z3418⟩⟩,⟨⟨Z706,(R (R Z4767 u78 78) u86 86),Z706,Z706⟩,⟨(R u68 Z1848 68),(R Z5461 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2709 120),(R (R Z6847 u64 64) u128 128),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3677,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4016 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4937 u90 90) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u120 Z2066 120),Z5954,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2931 121),(R Z7076 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z301,(R Z4270 u90 90),Z301,Z301⟩,⟨Z1342,(R Z5139 u86 86),Z1342,Z1342⟩,⟨Z2242,(R Z6342 u80 80),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7277 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4629 u45 45) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z5326 u90 90) u91 91),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6719,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R Z4799 u78 78) u91 91),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R u117 Z1909 117),Z5533,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3756,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4046 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1100,Z4991,Z1100,Z1100⟩,⟨(R u121 Z2125 121),(R (R Z6026 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),(R Z7133 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4309 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1420 u32 32),(R (R Z5193 u90 90) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2279 106),Z6442,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3209,(R Z7311 u95 95),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z586 68),Z4674,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u106 Z1743 106),(R Z5364 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,(R (R Z6763 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3566,Z7499,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4841 u45 45) u78 78) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1961,Z5654,Z1961,Z1961⟩,⟨(R u53 Z2761 53),Z6927,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3799,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4146 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1176 u95 95),Z5056,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2183 106),Z6146,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3003 57),(R (R Z7167 u46 46) u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4390 u45 45) u109 109),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1497 u95 95),(R (R Z5227 u45 45) u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2436,Z6550,Z2436,Z2436⟩,⟨Z3351,(R Z7368 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4742 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1813,(R Z5406 u90 90),Z1813,Z1813⟩,⟨Z2670,Z6795,Z2670,Z2670⟩,⟨Z3620,(R Z7562 u46 46),Z3620,Z3620⟩⟩,⟨⟨Z940,(R (R (R Z4880 u45 45) u78 78) u109 109),Z940,Z940⟩,⟨(R Z2001 u47 47),(R (R Z5725 u45 45) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6966,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3861,(R (R (R Z7791 u46 46) u47 47) u95 95),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,Z7797,(R u1 Z5 1)⟩,⟨(R Z967 u91 91),(R Z4889 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2010,(R (R Z5731 u45 45) u109 109),Z2010,Z2010⟩,⟨(R u117 Z2844 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4165 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1181 u95 95),(R Z5068 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2188 106),(R Z6174 u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3014 57),(R Z7184 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1506,(R (R Z5250 u45 45) u109 109),Z1506,Z1506⟩,⟨(R Z2448 u109 109),(R (R Z6592 u47 47) u95 95),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3359,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z658,(R (R Z4751 u78 78) u86 86),Z658,Z658⟩,⟨Z1818,(R Z5420 u91 91),Z1818,Z1818⟩,⟨Z2690,(R Z6809 u95 95),Z2690,Z2690⟩,⟨Z3639,Z7580,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3967,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z4921 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2034,(R (R Z5829 u45 45) u109 109),Z2034,Z2034⟩,⟨(R (R u120 Z2911 120) u128 128),(R Z7053 u80 80),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨Z225,(R (R Z4223 u45 45) u109 109),Z225,Z225⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5104 u86 86),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2230,(R Z6294 u80 80),Z2230,Z2230⟩,⟨Z3088,Z7242,Z3088,Z3088⟩⟩,⟨⟨Z493,Z4546,Z493,Z493⟩,⟨Z1569,Z5302,Z1569,Z1569⟩,⟨(R Z2502 u80 80),(R (R Z6686 u64 64) u128 128),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3427,(R Z7442 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z713,(R Z4778 u78 78),Z713,Z713⟩,⟨(R u68 Z1859 68),(R Z5478 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R (R Z6853 u47 47) u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3686,(R (R Z7651 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4021 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4949 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2072 120),Z5974,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2936 121),(R Z7086 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z315,(R (R (R Z4283 u45 45) u90 90) u109 109),Z315,Z315⟩,⟨Z1363,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1363,Z1363⟩,⟨Z2267,Z6370,Z2267,Z2267⟩,⟨Z3158,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4642 u45 45) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1698 65),(R Z5333 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z6732,Z2585,Z2585⟩,⟨Z3527,(R Z7474 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z762,(R (R Z4808 u78 78) u91 91),Z762,Z762⟩,⟨Z1928,Z5553,Z1928,Z1928⟩,⟨(R u117 Z2745 117),Z6901,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3763,(R (R Z7702 u47 47) u95 95),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4097,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,Z5026,Z1135,Z1135⟩,⟨(R u106 Z2171 106),Z6062,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2955 57),(R (R Z7141 u46 46) u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4333 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1450,(R Z5201 u90 90),Z1450,Z1450⟩,⟨Z2285,(R (R Z6492 u64 64) u128 128),Z2285,Z2285⟩,⟨(R Z3237 u47 47),(R Z7334 u95 95),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z602,Z4692,Z602,Z602⟩,⟨Z1765,(R (R (R Z5382 u45 45) u90 90) u109 109),Z1765,Z1765⟩,⟨Z2648,Z6773,Z2648,Z2648⟩,⟨Z3581,Z7516,Z3581,Z3581⟩⟩,⟨⟨Z877,(R Z4854 u78 78),Z877,Z877⟩,⟨Z1968,(R (R Z5684 u45 45) u109 109),Z1968,Z1968⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6934 u80 80),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3808,(R (R Z7762 u64 64) u128 128),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,Z7810,(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R Z4901 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2018,(R (R Z5793 u45 45) u109 109),Z2018,Z2018⟩,⟨(R u117 Z2848 117),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4182 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5076 u86 86) u90 90),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2215 u47 47),Z6196,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3028 121),(R Z7192 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4482 u45 45) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1510,Z5259,Z1510,Z1510⟩,⟨Z2452,Z6634,Z2452,Z2452⟩,⟨Z3380,(R (R Z7402 u80 80) u95 95),Z3380,Z3380⟩⟩,⟨⟨Z666,(R (R Z4756 u78 78) u86 86),Z666,Z666⟩,⟨(R u4 Z1828 4),(R Z5425 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2697 120),Z6823,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3645,(R (R Z7587 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3986 u78 78) u90 90),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z4928,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2053 u56 56),(R (R Z5836 u45 45) u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2920 57),Z7062,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z250,(R (R Z4253 u90 90) u91 91),Z250,Z250⟩,⟨Z1305,(R Z5109 u86 86),Z1305,Z1305⟩,⟨Z2235,(R Z6310 u80 80),Z2235,Z2235⟩,⟨(R Z3099 u128 128),(R (R Z7256 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z518,Z4604,Z518,Z518⟩,⟨Z1573,(R (R Z5313 u90 90) u91 91),Z1573,Z1573⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6702 u47 47),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3443,(R (R (R Z7452 u64 64) u80 80) u128 128),Z3443,Z3443⟩⟩,⟨⟨Z722,(R (R Z4787 u78 78) u90 90),Z722,Z722⟩,⟨(R u68 Z1864 68),(R (R (R Z5487 u45 45) u91 91) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z6864,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3696,(R Z7658 u95 95),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4026 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R (R (R Z4958 u45 45) u91 91) u109 109),Z1087,Z1087⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z7099,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z327,(R Z4290 u90 90),Z327,Z327⟩,⟨Z1396,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1396,Z1396⟩,⟨(R u106 Z2271 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7297 u80 80),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4646 u45 45) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1712,(R Z5352 u90 90),Z1712,Z1712⟩,⟨Z2607,Z6738,Z2607,Z2607⟩,⟨Z3534,(R (R (R Z7483 u46 46) u47 47) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z780,(R Z4815 u78 78),Z780,Z780⟩,⟨(R Z1948 u46 46),(R (R Z5563 u45 45) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2750 117),(R Z6908 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3780,(R (R Z7726 u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4125 u86 86) u90 90),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1155,(R (R Z5033 u45 45) u109 109),Z1155,Z1155⟩,⟨(R u106 Z2176 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2977 121),Z7145,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4341 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1472,(R Z5211 u91 91),Z1472,Z1472⟩,⟨(R u106 Z2386 106),Z6526,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7353 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R Z625 u45 45),Z4708,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1789,(R (R (R Z5392 u45 45) u90 90) u109 109),Z1789,Z1789⟩,⟨Z2660,(R Z6781 u80 80),Z2660,Z2660⟩,⟨Z3591,(R (R Z7530 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R Z913 u86 86),(R Z4870 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1973,Z5700,Z1973,Z1973⟩,⟨Z2806,(R (R Z6942 u46 46) u80 80),Z2806,Z2806⟩,⟨Z3833,(R (R Z7773 u47 47) u95 95),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R (R Z7827 u46 46) u47 47),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R Z4906 u86 86) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2025,(R (R Z5818 u45 45) u109 109),Z2025,Z2025⟩,⟨(R u120 Z2898 120),(R (R Z7030 u64 64) u128 128),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4190 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z5081 u86 86) u90 90),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2220,Z6226,Z2220,Z2220⟩,⟨(R Z3050 u91 91),(R (R Z7199 u47 47) u80 80),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z431 65),Z4510,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1520,(R (R Z5277 u45 45) u109 109),Z1520,Z1520⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6652 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3390,(R (R Z7414 u80 80) u95 95),Z3390,Z3390⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4761 u78 78) u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1836 4),(R Z5453 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2703 120),Z6834,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3672,(R Z7599 u95 95),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3996 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z4934,Z1023,Z1023⟩,⟨(R u120 Z2059 120),Z5861,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2928 57),(R Z7071 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4266 u90 90),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1312,(R Z5135 u86 86),Z1312,Z1312⟩,⟨Z2239,(R Z6326 u80 80),Z2239,Z2239⟩,⟨(R Z3104 u128 128),(R (R (R Z7264 u64 64) u95 95) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4625 u45 45) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z5320 u90 90) u91 91),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6712 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R (R (R Z7457 u46 46) u80 80) u95 95),Z3458,Z3458⟩⟩,⟨⟨Z749,(R (R Z4794 u78 78) u90 90),Z749,Z749⟩,⟨(R u117 Z1900 117),(R Z5508 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3726,(R (R Z7677 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4040 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1093,(R (R Z4971 u45 45) u109 109),Z1093,Z1093⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6010,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2944 121),(R Z7119 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z332,(R Z4302 u90 90),Z332,Z332⟩,⟨Z1410,(R Z5186 u86 86),Z1410,Z1410⟩,⟨Z2275,Z6422,Z2275,Z2275⟩,⟨(R Z3206 u128 128),(R (R Z7303 u46 46) u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4656,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1738 u42 42),(R Z5358 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2611,(R (R Z6747 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3550,Z7490,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R Z4824 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z5571,Z1954,Z1954⟩,⟨(R u53 Z2758 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3789,(R Z7735 u95 95),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4130 u86 86) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1162,Z5042,Z1162,Z1162⟩,⟨(R u106 Z2180 106),Z6130,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3000 57),(R Z7160 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4362 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1490,(R Z5220 u91 91),Z1490,Z1490⟩,⟨Z2433,Z6542,Z2433,Z2433⟩,⟨Z3337,(R Z7365 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4735 u78 78) u90 90),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1799,(R Z5397 u90 90),Z1799,Z1799⟩,⟨Z2666,(R (R Z6789 u46 46) u80 80),Z2666,Z2666⟩,⟨Z3596,(R Z7537 u95 95),Z3596,Z3596⟩⟩,⟨⟨Z917,(R (R (R Z4876 u45 45) u78 78) u109 109),Z917,Z917⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨(R u53 Z2820 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3858,(R (R (R Z7786 u64 64) u95 95) u128 128),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4913 u45 45) u86 86) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2029,(R (R Z5823 u45 45) u109 109),Z2029,Z2029⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z7038 u80 80),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z4197,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R (R Z5093 u86 86) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6256,Z2224,Z2224⟩,⟨(R Z3074 u64 64),(R Z7223 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4528,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1565,(R (R Z5289 u45 45) u109 109),Z1565,Z1565⟩,⟨Z2482,(R (R Z6670 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3420,(R Z7428 u80 80),Z3420,Z3420⟩⟩,⟨⟨Z707,(R (R Z4768 u78 78) u90 90),Z707,Z707⟩,⟨(R u68 Z1851 68),(R (R (R Z5473 u45 45) u91 91) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2710 120),(R Z6848 u95 95),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3680,(R (R Z7622 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4017 u45 45) u78 78) u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4938 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2067,Z5958,Z2067,Z2067⟩,⟨(R u121 Z2932 121),(R Z7077 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z302,(R Z4271 u90 90),Z302,Z302⟩,⟨Z1346,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1346,Z1346⟩,⟨Z2248,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7278,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4630 u45 45) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1659,(R Z5328 u90 90),Z1659,Z1659⟩,⟨Z2560,(R Z6722 u95 95),Z2560,Z2560⟩,⟨Z3472,(R (R (R Z7467 u64 64) u80 80) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R (R Z755 u80 80) u95 95),(R (R Z4802 u78 78) u91 91),(R (R Z755 u80 80) u95 95),(R (R Z755 u80 80) u95 95)⟩,⟨(R u117 Z1913 117),(R (R Z5534 u45 45) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3758,(R (R Z7687 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4047 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1101,(R (R Z4994 u45 45) u109 109),Z1101,Z1101⟩,⟨(R u106 Z2163 106),(R (R Z6028 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2948 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4310 u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1438 96),(R Z5194 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2280 106),(R (R Z6446 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3211,(R (R Z7319 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z587 68),Z4682,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u106 Z1746 106),(R (R (R Z5365 u45 45) u90 90) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,(R Z6764 u80 80),Z2635,Z2635⟩,⟨Z3568,(R (R Z7500 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),(R Z4842 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R (R Z5655 u45 45) u109 109),Z1963,Z1963⟩,⟨(R u53 Z2762 53),(R Z6928 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3800,(R (R Z7747 u64 64) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4157 u45 45) u86 86) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1177 u95 95),(R (R Z5058 u86 86) u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2184 106),Z6150,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3010 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z387,(R (R Z4392 u45 45) u109 109),Z387,Z387⟩,⟨Z1498,Z5228,Z1498,Z1498⟩,⟨Z2437,Z6552,Z2437,Z2437⟩,⟨Z3352,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z653,(R (R (R Z4743 u45 45) u78 78) u109 109),Z653,Z653⟩,⟨Z1814,(R Z5411 u90 90),Z1814,Z1814⟩,⟨Z2675,Z6796,Z2675,Z2675⟩,⟨Z3632,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨Z941,(R (R (R Z4881 u45 45) u78 78) u109 109),Z941,Z941⟩,⟨(R Z2003 u47 47),(R (R Z5726 u45 45) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z6970 u64 64) u128 128),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3862,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,Z7798,(R u1 Z8 1)⟩,⟨(R Z968 u91 91),(R Z4891 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2012,(R (R Z5789 u45 45) u109 109),Z2012,Z2012⟩,⟨(R u117 Z2845 117),(R Z7004 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4166 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,(R Z5071 u86 86),Z1182,Z1182⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u57 Z3015 57),(R Z7185 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4417,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1507,Z5252,Z1507,Z1507⟩,⟨(R Z2449 u109 109),(R (R (R Z6598 u64 64) u95 95) u128 128),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3373,(R (R Z7397 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z660,(R (R (R Z4752 u78 78) u86 86) u90 90),Z660,Z660⟩,⟨(R u4 Z1822 4),(R Z5422 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2692 u56 56),(R Z6814 u46 46),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3641,Z7582,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3976 u78 78),(R (R Z7848 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z4922 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2041,(R (R Z5830 u45 45) u109 109),Z2041,Z2041⟩,⟨(R u57 Z2914 57),Z7055,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z228,Z4229,Z228,Z228⟩,⟨Z1299,(R Z5106 u86 86),Z1299,Z1299⟩,⟨Z2232,(R Z6298 u80 80),Z2232,Z2232⟩,⟨Z3093,(R Z7244 u46 46),Z3093,Z3093⟩⟩,⟨⟨Z512,(R (R Z4589 u45 45) u109 109),Z512,Z512⟩,⟨Z1570,Z5305,Z1570,Z1570⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6688 u64 64) u128 128),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3428,(R (R (R Z7443 u64 64) u80 80) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z716,(R Z4779 u78 78),Z716,Z716⟩,⟨(R u68 Z1860 68),(R (R (R Z5481 u45 45) u91 91) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),(R Z6854 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3689,(R Z7652 u95 95),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4023 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4950 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u120 Z2073 120),Z5978,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2937 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z316,(R (R (R Z4284 u45 45) u90 90) u109 109),Z316,Z316⟩,⟨Z1365,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1365,Z1365⟩,⟨(R Z2268 u42 42),Z6378,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4643 u45 45) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1700 65),(R Z5334 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,(R Z6733 u80 80),Z2598,Z2598⟩,⟨Z3530,(R (R Z7476 u47 47) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z771,(R (R Z4810 u78 78) u91 91),Z771,Z771⟩,⟨Z1931,(R (R Z5559 u45 45) u109 109),Z1931,Z1931⟩,⟨(R u117 Z2747 117),(R Z6902 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3775,(R Z7703 u95 95),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4102,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1137,(R (R Z5029 u45 45) u109 109),Z1137,Z1137⟩,⟨(R u106 Z2173 106),Z6074,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2973 121),(R (R Z7142 u47 47) u95 95),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4337 u45 45) u91 91) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1469,(R Z5207 u90 90),Z1469,Z1469⟩,⟨Z2287,Z6502,Z2287,Z2287⟩,⟨(R Z3258 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z605,Z4702,Z605,Z605⟩,⟨Z1782,(R Z5385 u90 90),Z1782,Z1782⟩,⟨Z2649,(R Z6775 u46 46),Z2649,Z2649⟩,⟨Z3585,(R Z7518 u46 46),Z3585,Z3585⟩⟩,⟨⟨Z879,(R Z4856 u78 78),Z879,Z879⟩,⟨Z1970,(R (R Z5685 u45 45) u109 109),Z1970,Z1970⟩,⟨(R u117 Z2784 117),(R (R Z6937 u80 80) u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3809,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R (R Z7822 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z4903 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2021,(R (R Z5794 u45 45) u109 109),Z2021,Z2021⟩,⟨(R u120 Z2891 120),(R (R Z7015 u64 64) u128 128),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4186 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1213 96),(R (R Z5077 u86 86) u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2216,Z6206,Z2216,Z2216⟩,⟨(R u121 Z3036 121),(R (R Z7193 u80 80) u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4483 u45 45) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1517,(R (R Z5260 u45 45) u109 109),Z1517,Z1517⟩,⟨(R Z2453 u109 109),(R Z6642 u47 47),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3382,(R (R (R Z7410 u64 64) u80 80) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z669,(R (R Z4757 u78 78) u86 86),Z669,Z669⟩,⟨(R u4 Z1831 4),(R Z5428 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2698 120),(R Z6825 u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3647,(R Z7588 u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3988 u78 78) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R (R Z4929 u45 45) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2055 u56 56),(R (R Z5837 u45 45) u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2922 57),(R Z7064 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4254 u90 90) u91 91),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1309,(R Z5113 u86 86),Z1309,Z1309⟩,⟨Z2236,(R Z6312 u80 80),Z2236,Z2236⟩,⟨(R Z3100 u128 128),(R Z7259 u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z520,Z4612,Z520,Z520⟩,⟨(R Z1574 u32 32),(R (R Z5315 u90 90) u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3454,(R (R Z7453 u80 80) u95 95),Z3454,Z3454⟩⟩,⟨⟨Z742,(R (R (R (R Z4791 u45 45) u78 78) u90 90) u109 109),Z742,Z742⟩,⟨Z1865,(R Z5493 u91 91),Z1865,Z1865⟩,⟨(R u53 Z2732 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3719,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4028 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z4959 u91 91),Z1088,Z1088⟩,⟨(R u57 Z2097 57),(R Z5994 u95 95),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2941 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z328,(R Z4291 u90 90),Z328,Z328⟩,⟨Z1397,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1397,Z1397⟩,⟨(R u106 Z2272 106),(R (R Z6400 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3183 u46 46),(R (R Z7298 u80 80) u95 95),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4648 u45 45) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1734 u42 42),(R Z5354 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2608,(R Z6739 u95 95),Z2608,Z2608⟩,⟨Z3539,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4818 u45 45) u78 78) u109 109),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1949 u46 46),(R (R Z5564 u45 45) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2751 117),Z6910,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3784,(R Z7728 u46 46),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4126 u86 86) u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1156,(R (R Z5034 u45 45) u109 109),Z1156,Z1156⟩,⟨(R u106 Z2177 106),Z6106,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7150,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4344 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1478,(R (R (R Z5214 u45 45) u91 91) u109 109),Z1478,Z1478⟩,⟨(R u106 Z2391 106),(R (R Z6530 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3263 u95 95),(R Z7358 u46 46),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z637,Z4722,Z637,Z637⟩,⟨Z1793,(R (R (R Z5394 u45 45) u90 90) u109 109),Z1793,Z1793⟩,⟨Z2661,(R Z6783 u80 80),Z2661,Z2661⟩,⟨Z3593,(R Z7531 u95 95),Z3593,Z3593⟩⟩,⟨⟨(R Z914 u90 90),(R Z4871 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1974,Z5701,Z1974,Z1974⟩,⟨(R u53 Z2817 53),(R (R Z6943 u47 47) u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3837,(R Z7777 u95 95),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z4907 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2026,(R (R Z5820 u45 45) u109 109),Z2026,Z2026⟩,⟨(R u120 Z2901 120),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4192 u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5082 u86 86) u90 90),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2221,(R (R Z6232 u64 64) u128 128),Z2221,Z2221⟩,⟨Z3052,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z436,Z4520,Z436,Z436⟩,⟨(R u96 Z1530 96),(R (R Z5285 u45 45) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6654,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3413,(R Z7421 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4763 u78 78) u86 86),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u4 Z1837 4),(R Z5455 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2704 120),(R (R Z6838 u64 64) u128 128),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3674,(R (R Z7602 u47 47) u95 95),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4004 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),Z4935,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u120 Z2062 120),Z5862,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2929 57),(R Z7072 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z281,(R Z4268 u90 90),Z281,Z281⟩,⟨Z1313,(R Z5136 u86 86),Z1313,Z1313⟩,⟨Z2240,(R Z6330 u80 80),Z2240,Z2240⟩,⟨Z3105,(R (R Z7271 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z541,(R (R Z4626 u45 45) u109 109),Z541,Z541⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z5322 u90 90) u91 91),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6716 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R (R (R Z7458 u47 47) u80 80) u95 95),Z3469,Z3469⟩⟩,⟨⟨(R (R Z752 u80 80) u95 95),(R (R Z4796 u78 78) u90 90),(R (R Z752 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,⟨(R u117 Z1903 117),(R (R Z5524 u45 45) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),(R Z6875 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3727,(R (R Z7681 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4042 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1097,Z4972,Z1097,Z1097⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6018 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2945 121),Z7123,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z333,(R Z4303 u90 90),Z333,Z333⟩,⟨(R Z1415 u32 32),(R Z5191 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2276,Z6426,Z2276,Z2276⟩,⟨(R Z3207 u128 128),(R (R Z7304 u47 47) u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4668,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1739,(R Z5360 u90 90),Z1739,Z1739⟩,⟨Z2613,(R Z6755 u95 95),Z2613,Z2613⟩,⟨Z3563,(R Z7492 u95 95),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),(R Z4825 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1955,Z5585,Z1955,Z1955⟩,⟨(R u53 Z2759 53),Z6919,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3795,(R Z7736 u95 95),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4134 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1165,Z5044,Z1165,Z1165⟩,⟨(R u106 Z2181 106),Z6132,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3001 57),(R (R Z7162 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4374,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1495 u95 95),Z5224,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2434,Z6546,Z2434,Z2434⟩,⟨Z3339,(R (R Z7366 u46 46) u95 95),Z3339,Z3339⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4736 u78 78) u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1802,(R Z5401 u90 90),Z1802,Z1802⟩,⟨Z2668,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2668,Z2668⟩,⟨Z3609,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3609,Z3609⟩⟩,⟨⟨Z935,(R (R (R Z4877 u45 45) u78 78) u109 109),Z935,Z935⟩,⟨Z1984,Z5722,Z1984,Z1984⟩,⟨(R u53 Z2821 53),(R Z6962 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3859,(R (R Z7788 u47 47) u95 95),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z4918 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,(R (R Z5825 u45 45) u109 109),Z2030,Z2030⟩,⟨(R u120 Z2908 120),Z7042,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4220,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R Z6260 u95 95),Z2225,Z2225⟩,⟨(R Z3075 u64 64),Z7225,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z466 u42 42),Z4530,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1566,(R (R Z5290 u45 45) u109 109),Z1566,Z1566⟩,⟨Z2485,(R (R Z6672 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3422,(R (R (R Z7433 u64 64) u80 80) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z708,(R (R Z4769 u78 78) u91 91),Z708,Z708⟩,⟨(R u68 Z1853 68),(R Z5474 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2716,(R Z6850 u95 95),Z2716,Z2716⟩,⟨Z3682,(R (R Z7626 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4018 u45 45) u78 78) u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4944 u45 45) u90 90) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u120 Z2068 120),Z5962,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2933 121),(R (R Z7078 u46 46) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z303,(R Z4277 u90 90),Z303,Z303⟩,⟨Z1347,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1347,Z1347⟩,⟨Z2259,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2259,Z2259⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7282 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,(R (R Z4637 u45 45) u109 109),Z546,Z546⟩,⟨(R u1 Z1663 1),(R Z5329 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6725,Z2576,Z2576⟩,⟨Z3501,(R Z7468 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z756 u80 80) u95 95),(R (R Z4804 u78 78) u91 91),(R (R Z756 u80 80) u95 95),(R (R Z756 u80 80) u95 95)⟩,⟨(R Z1919 u109 109),Z5536,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2742 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3759,(R (R Z7696 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4089 u45 45) u109 109),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1102,Z4999,Z1102,Z1102⟩,⟨(R u106 Z2164 106),Z6034,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2950 57),(R Z7137 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4321 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1439 96),(R Z5196 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2281 106),(R (R Z6448 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7321,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4683,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u106 Z1749 106),(R Z5368 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2639,Z6766,Z2639,Z2639⟩,⟨Z3570,(R Z7503 u95 95),Z3570,Z3570⟩⟩,⟨⟨Z859,(R Z4843 u78 78),Z859,Z859⟩,⟨Z1964,(R (R Z5672 u45 45) u109 109),Z1964,Z1964⟩,⟨(R u53 Z2763 53),(R Z6929 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3801,(R (R Z7753 u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4158 u45 45) u86 86) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1178,(R Z5059 u86 86),Z1178,Z1178⟩,⟨(R u106 Z2185 106),(R (R Z6166 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3011 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4398,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1499 u95 95),Z5229,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2445,Z6562,Z2445,Z2445⟩,⟨Z3353,(R (R Z7387 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z4748 u78 78),Z654,Z654⟩,⟨Z1815,(R Z5415 u90 90),Z1815,Z1815⟩,⟨Z2680,(R Z6797 u95 95),Z2680,Z2680⟩,⟨Z3633,(R Z7569 u95 95),Z3633,Z3633⟩⟩,⟨⟨Z956,(R (R (R Z4882 u45 45) u78 78) u109 109),Z956,Z956⟩,⟨Z2005,(R (R Z5727 u45 45) u109 109),Z2005,Z2005⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6976,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3863,(R (R Z7794 u47 47) u95 95),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,Z7803,(R u1 Z11 1)⟩,⟨(R Z969 u91 91),(R Z4892 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2014,(R (R Z5790 u45 45) u109 109),Z2014,Z2014⟩,⟨(R u117 Z2846 117),(R (R Z7006 u47 47) u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4170 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1185,(R Z5072 u86 86),Z1185,Z1185⟩,⟨Z2198,Z6190,Z2198,Z2198⟩,⟨(R u121 Z3026 121),(R (R Z7187 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4418,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1508,Z5256,Z1508,Z1508⟩,⟨(R Z2450 u109 109),(R (R Z6626 u64 64) u128 128),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3375,(R Z7398 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z663,(R (R (R Z4753 u78 78) u86 86) u91 91),Z663,Z663⟩,⟨(R u4 Z1825 4),(R (R (R Z5423 u45 45) u91 91) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2693 120),(R (R Z6817 u64 64) u128 128),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3642,(R Z7584 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3977 u78 78) u86 86),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z4923,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2045,(R (R Z5831 u45 45) u109 109),Z2045,Z2045⟩,⟨(R u57 Z2916 57),Z7058,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z248,Z4230,Z248,Z248⟩,⟨Z1300,(R (R (R Z5107 u45 45) u86 86) u109 109),Z1300,Z1300⟩,⟨Z2233,(R Z6302 u80 80),Z2233,Z2233⟩,⟨Z3094,(R (R Z7247 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z514,(R (R Z4590 u45 45) u109 109),Z514,Z514⟩,⟨Z1571,Z5311,Z1571,Z1571⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3430,(R (R Z7444 u80 80) u95 95),Z3430,Z3430⟩⟩,⟨⟨Z717,(R Z4783 u78 78),Z717,Z717⟩,⟨(R u68 Z1862 68),(R (R (R Z5485 u45 45) u91 91) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3691,(R (R Z7656 u46 46) u95 95),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4024 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1078,(R Z4955 u91 91),Z1078,Z1078⟩,⟨(R u120 Z2076 120),Z5986,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2938 121),Z7096,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z317,(R Z4285 u90 90),Z317,Z317⟩,⟨Z1367,(R (R (R Z5167 u45 45) u86 86) u109 109),Z1367,Z1367⟩,⟨(R u106 Z2269 106),Z6382,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3180 u64 64),(R (R Z7292 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4644 u45 45) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1703 65),(R Z5338 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2601,Z6734,Z2601,Z2601⟩,⟨Z3531,(R (R (R Z7478 u64 64) u80 80) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z773,(R (R Z4811 u78 78) u91 91),Z773,Z773⟩,⟨Z1937,(R (R Z5560 u45 45) u109 109),Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z6904,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3776,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4113,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R (R Z5030 u45 45) u109 109),Z1146,Z1146⟩,⟨(R u106 Z2174 106),Z6094,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2974 121),(R Z7143 u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4338 u45 45) u91 91) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1470,(R Z5208 u91 91),Z1470,Z1470⟩,⟨Z2293,Z6510,Z2293,Z2293⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7344 u95 95),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z607,Z4704,Z607,Z607⟩,⟨Z1787,(R Z5388 u90 90),Z1787,Z1787⟩,⟨Z2658,(R (R Z6778 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3586,(R (R Z7521 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨Z882,(R Z4858 u78 78),Z882,Z882⟩,⟨Z1971,(R (R Z5686 u45 45) u109 109),Z1971,Z1971⟩,⟨(R u117 Z2785 117),(R Z6940 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3823,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,Z7825,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z4904 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2023,(R (R Z5795 u45 45) u109 109),Z2023,Z2023⟩,⟨(R u120 Z2892 120),(R (R Z7021 u64 64) u128 128),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4187 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5079 u86 86) u90 90),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2217,Z6214,Z2217,Z2217⟩,⟨(R u121 Z3037 121),(R Z7197 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4485,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1518,Z5265,Z1518,Z1518⟩,⟨Z2454,Z6646,Z2454,Z2454⟩,⟨Z3385,(R Z7411 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4759 u78 78) u86 86),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u4 Z1833 4),(R Z5429 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2699 120),(R (R Z6828 u64 64) u128 128),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3651,(R (R Z7596 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3989 u78 78) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z4930,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2056 u56 56),Z5855,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2926 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4256 u90 90) u91 91),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1310,(R Z5114 u86 86),Z1310,Z1310⟩,⟨Z2237,(R (R Z6314 u80 80) u95 95),Z2237,Z2237⟩,⟨(R Z3101 u128 128),(R (R Z7261 u46 46) u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z526,(R (R Z4621 u45 45) u109 109),Z526,Z526⟩,⟨(R u96 Z1643 96),(R (R Z5318 u90 90) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3455,(R (R Z7455 u80 80) u95 95),Z3455,Z3455⟩⟩,⟨⟨Z744,(R (R Z4792 u78 78) u90 90),Z744,Z744⟩,⟨Z1871,(R Z5498 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6869,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3721,(R (R Z7666 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R Z4963 u91 91),Z1090,Z1090⟩,⟨(R u57 Z2099 57),Z6002,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2942 121),(R Z7109 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z329,(R Z4294 u90 90),Z329,Z329⟩,⟨Z1398,(R Z5176 u86 86),Z1398,Z1398⟩,⟨Z2273,Z6406,Z2273,Z2273⟩,⟨Z3204,(R Z7301 u80 80),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z564 4),Z4650,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1735,(R (R (R Z5355 u45 45) u90 90) u109 109),Z1735,Z1735⟩,⟨Z2609,Z6742,Z2609,Z2609⟩,⟨Z3540,(R (R (R (R Z7487 u47 47) u64 64) u80 80) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R Z784 u32 32),(R Z4819 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1950 u46 46),(R (R Z5565 u45 45) u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2752 117),(R Z6913 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3786,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4128 u86 86) u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1158,(R (R Z5035 u45 45) u109 109),Z1158,Z1158⟩,⟨(R u106 Z2178 106),(R Z6110 u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7151 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4346 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1479,(R Z5215 u91 91),Z1479,Z1479⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6532 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3319,(R (R Z7361 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z639,Z4730,Z639,Z639⟩,⟨Z1796,(R (R (R Z5395 u45 45) u90 90) u109 109),Z1796,Z1796⟩,⟨Z2663,(R (R Z6784 u80 80) u95 95),Z2663,Z2663⟩,⟨Z3594,(R Z7533 u95 95),Z3594,Z3594⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4873 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1975,(R (R Z5717 u45 45) u109 109),Z1975,Z1975⟩,⟨(R u53 Z2818 53),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3841,(R (R Z7779 u47 47) u95 95),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,Z7835,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z4910 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2027,(R (R Z5821 u45 45) u109 109),Z2027,Z2027⟩,⟨(R u120 Z2904 120),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4194 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R (R Z5087 u86 86) u90 90),Z1235,Z1235⟩,⟨Z2222,(R Z6234 u80 80),Z2222,Z2222⟩,⟨Z3072,(R Z7206 u95 95),Z3072,Z3072⟩⟩,⟨⟨Z440,(R (R Z4521 u45 45) u109 109),Z440,Z440⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R Z5286 u45 45) u109 109),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6662 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3417,(R (R (R Z7422 u64 64) u80 80) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z705,(R (R Z4765 u78 78) u86 86),Z705,Z705⟩,⟨(R u4 Z1838 4),(R (R (R Z5456 u45 45) u91 91) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2706,(R Z6844 u46 46),Z2706,Z2706⟩,⟨Z3675,(R Z7603 u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4008 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),Z4936,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u120 Z2064 120),Z5872,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2930 121),(R (R Z7073 u80 80) u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z290,(R Z4269 u90 90),Z290,Z290⟩,⟨Z1314,(R Z5137 u86 86),Z1314,Z1314⟩,⟨Z2241,(R (R Z6340 u47 47) u80 80),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7273,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4628 u45 45) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z5325 u90 90) u91 91),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6718,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R (R Z7459 u80 80) u95 95),Z3470,Z3470⟩⟩,⟨⟨(R Z753 u80 80),(R (R Z4798 u78 78) u90 90),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u117 Z1907 117),Z5531,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3729,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4044 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1098,Z4977,Z1098,Z1098⟩,⟨(R u121 Z2123 121),Z6022,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,(R (R Z7127 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z334,(R Z4306 u90 90),Z334,Z334⟩,⟨(R Z1419 u32 32),(R Z5192 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2278,Z6430,Z2278,Z2278⟩,⟨(R Z3208 u128 128),(R (R (R Z7306 u64 64) u80 80) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4672,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u106 Z1740 106),(R Z5362 u90 90),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2623,(R Z6761 u47 47),Z2623,Z2623⟩,⟨Z3564,Z7495,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R Z4840 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z5586,Z1959,Z1959⟩,⟨(R u53 Z2760 53),(R Z6923 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3797,(R Z7739 u95 95),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4142 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1174,Z5049,Z1174,Z1174⟩,⟨(R u106 Z2182 106),Z6142,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3002 57),(R (R Z7166 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4389 u45 45) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1496 u95 95),Z5226,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2435,Z6548,Z2435,Z2435⟩,⟨Z3341,(R (R Z7367 u47 47) u95 95),Z3341,Z3341⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4737 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1808,(R Z5402 u90 90),Z1808,Z1808⟩,⟨Z2669,Z6793,Z2669,Z2669⟩,⟨Z3613,(R (R Z7545 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z938,(R (R (R Z4878 u45 45) u78 78) u109 109),Z938,Z938⟩,⟨(R Z1998 u47 47),Z5723,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2822 53),Z6964,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3860,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3910 u90 90),(R (R Z7843 u46 46) u47 47),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z4919 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2031,(R (R Z5826 u45 45) u109 109),Z2031,Z2031⟩,⟨(R (R u120 Z2909 120) u128 128),Z7048,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4221 u45 45) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R (R Z5100 u86 86) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,(R Z6284 u47 47),Z2226,Z2226⟩,⟨Z3086,(R (R Z7226 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u106 Z470 106),Z4534,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1567,(R (R Z5291 u45 45) u109 109),Z1567,Z1567⟩,⟨Z2491,(R Z6678 u47 47),Z2491,Z2491⟩,⟨Z3424,(R (R Z7435 u80 80) u95 95),Z3424,Z3424⟩⟩,⟨⟨Z710,(R (R (R Z4776 u45 45) u78 78) u109 109),Z710,Z710⟩,⟨(R u68 Z1854 68),(R Z5475 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),(R Z6851 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3683,(R (R Z7627 u46 46) u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4019 u45 45) u78 78) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4945 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u120 Z2070 120),Z5966,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2934 121),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z309,(R (R (R Z4281 u45 45) u90 90) u109 109),Z309,Z309⟩,⟨Z1349,(R Z5158 u86 86),Z1349,Z1349⟩,⟨(R Z2264 u42 42),Z6350,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7286 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4638 u45 45) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1689 65),(R Z5331 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z6726,Z2581,Z2581⟩,⟨Z3503,(R Z7469 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z759,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z759,Z759⟩,⟨Z1924,Z5539,Z1924,Z1924⟩,⟨(R u117 Z2743 117),Z6896,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3760,(R Z7697 u95 95),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4090 u45 45) u109 109),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1129,(R (R Z5004 u45 45) u109 109),Z1129,Z1129⟩,⟨(R u106 Z2167 106),Z6038,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2951 57),(R Z7139 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4326 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5199 u90 90),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u106 Z2282 106),Z6454,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3233 u64 64),(R Z7323 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z595 u80 80),Z4686,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u106 Z1755 106),(R Z5370 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2646,Z6769,Z2646,Z2646⟩,⟨Z3575,(R (R Z7511 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z864,(R Z4850 u78 78),Z864,Z864⟩,⟨Z1965,(R (R Z5681 u45 45) u109 109),Z1965,Z1965⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z6931 u64 64) u128 128),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3803,(R (R Z7758 u64 64) u128 128),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4160 u45 45) u86 86) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1179 u95 95),(R Z5064 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2186 106),(R (R Z6168 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3012 57),Z7178,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4402,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1500,Z5232,Z1500,Z1500⟩,⟨Z2446,(R (R Z6566 u64 64) u128 128),Z2446,Z2446⟩,⟨Z3355,(R (R Z7391 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z655,(R Z4749 u78 78),Z655,Z655⟩,⟨Z1816,(R Z5416 u90 90),Z1816,Z1816⟩,⟨Z2681,Z6798,Z2681,Z2681⟩,⟨Z3635,(R (R Z7577 u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨(R Z964 u91 91),(R Z4883 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2007,(R (R Z5729 u45 45) u109 109),Z2007,Z2007⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6981 u64 64) u128 128),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3866,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25703 ok25703)
