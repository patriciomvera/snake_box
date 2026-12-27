import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s36476 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 14899331086) (lf 90117)) (node (lf 11342766245) (lf 126452763508820) (lf 118759604551736) (lf 11342766245)) (node (lf 12249124497688531337228) (lf 8412679166894570913844) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136904835915977) (lf 15234940950) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 3359079) (lf 122060555845652) (lf 9597722763)) (node (lf 483379) (lf 1144039658738401380) (lf 483379) (lf 483379)) (node (lf 123709085573325) (lf 9150611983537613340730) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735087) (lf 1022431476971077688) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840614172431630340) (lf 117656804573212) (lf 6936804518712649908250) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 1135020364117164060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348821) (lf 1135030259721961556) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980582645) (lf 81373255860236) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214813711) (lf 1035926879268028468) (lf 6789194542823244169252) (lf 2214813711)) (node (lf 8338874188302428700867) (lf 13690830894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714698912) (lf 1022395190134030348) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14093884496544902529086) (lf 7674521152677973508110) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204363) (lf 3277117) (lf 6493974571253223391252) (lf 1204363)) (node (lf 12550758539) (lf 1026938369496236039) (lf 127555966140476) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 8855464075059188760628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 1022407286104293408) (lf 893003) (lf 893003))) (node (node (lf 13758505101) (lf 3457393) (lf 7969714098252183502870) (lf 13758505101)) (node (lf 93091568025198314593337380) (lf 1135043453861691399) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609906966672) (lf 126457528238156) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074449) (lf 15235317828) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117657878806662) (lf 138547525812252) (lf 104463939911706) (lf 117657878806662)) (node (lf 68723570860085) (lf 1135024762163740700) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904298930391) (lf 138552827412566) (lf 136904298930391) (lf 136904298930391)) (node (lf 974951) (lf 7969714092754625363980) (lf 974951) (lf 974951))) (node (node (lf 6509830173) (lf 12483338298) (lf 6789194543922755797030) (lf 6509830173)) (node (lf 98530627489893313900199942) (lf 15033172014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598382910851810972958756) (lf 15234859020) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178761) (lf 7010483402019495477262) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3440975) (lf 7010510426915794632724) (lf 188423)) (node (lf 1062952877965000868) (lf 15435874309) (lf 118760409858116) (lf 1062952877965000868)) (node (lf 114912858300559) (lf 8855355991966666555450) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859787) (lf 1022413883442593828) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 3187075) (lf 103364159832086) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 1026919677798285340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 13825114190) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974899) (lf 124809469689944) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 1089582) (lf 7674638256163890004000) (lf 10805780629)) (node (lf 8523341883) (lf 1144039658134208540) (lf 8523341883) (lf 8523341883)) (node (lf 138553499295948) (lf 138553766936676) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238745) (lf 7010609501709550452748) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013854883) (lf 13691314252) (lf 108862791794726) (lf 12013854883)) (node (lf 5973286983) (lf 1135033558256893998) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 1022401787740766228) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293461) (lf 8560036925811680657422) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3211609) (lf 990895282047123476) (lf 1384583)) (node (lf 1450033) (lf 1026943869403299936) (lf 127557308317776) (lf 1450033)) (node (lf 8781587041621250719886) (lf 117660227125306) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974509) (lf 1044959919260631078) (lf 1974509) (lf 1974509))) (node (node (lf 1812111379) (lf 139647037456389) (lf 127553416003606) (lf 1812111379)) (node (lf 8120639541) (lf 927853678659469340) (lf 8120639541) (lf 8120639541)) (node (lf 122610110881943) (lf 9372026966613175435342) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 6493893502061884063756) (lf 2056371) (lf 2056371))) (node (node (lf 102264984453258) (lf 837768495663366196) (lf 990899680899006496) (lf 102264984453258)) (node (lf 12685090993) (lf 1008905279020367918) (lf 12685090993) (lf 12685090993)) (node (lf 193520556769312) (lf 8855473106447699329120) (lf 193520556769312) (lf 193520556769312)) (node (lf 2072701) (lf 14899314700) (lf 2072701) (lf 2072701))) (node (node (lf 92370185240710) (lf 1026933973664432206) (lf 107763951239216) (lf 92370185240710)) (node (lf 15638077641) (lf 7896125296833490157620) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243913) (lf 9932922900) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309863) (lf 7969849201842958352398) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548875) (lf 3211577) (lf 990874391325884436) (lf 548875)) (node (lf 11879653541) (lf 136348368306260) (lf 127555697705016) (lf 11879653541)) (node (lf 112713566560397) (lf 9371909858729212428340) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899561) (lf 1022418280818081818) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403045515) (lf 3506535) (lf 127553281785876) (lf 10403045515)) (node (lf 12148170899) (lf 1117019160485757030) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573265) (lf 9298239979323086733370) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 1044959920468590648) (lf 16175194319) (lf 16175194319))) (node (node (lf 810731505810817156) (lf 1105948) (lf 7231970438291049119770) (lf 810731505810817156)) (node (lf 105016045559963) (lf 123151745450012) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332425) (lf 1080990361923141716) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549813) (lf 5903651734897633214476) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228128783) (lf 1116991671687872519) (lf 990893084097576996) (lf 4228128783)) (node (lf 97926090784102505085681668) (lf 13825065006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827491) (lf 1022405085738827788) (lf 827491) (lf 827491)) (node (lf 1148555360443678942) (lf 82472901722126) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597587) (lf 3178821) (lf 7674566191972782178324) (lf 1597587)) (node (lf 11476967565) (lf 1080981565829988357) (lf 999917877283455038) (lf 11476967565)) (node (lf 8707854107422429315212) (lf 8855473082258443518004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 1022420480244023328) (lf 811051) (lf 811051))) (node (node (lf 81605370723237347941498886) (lf 3391859) (lf 6125057705276382412822) (lf 81605370723237347941498886)) (node (lf 101716973740197) (lf 113254932529180) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 139651667968076) (lf 5704933395) (lf 5704933395)) (node (lf 132506789224625) (lf 124809469542470) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 98964972404782) (lf 999917874867535898) (lf 3825410071)) (node (lf 12685107381) (lf 15435874332) (lf 12685107381) (lf 12685107381)) (node (lf 136904298930377) (lf 9150621006130030886998) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130775) (lf 6936714439023520940044) (lf 16712130775) (lf 16712130775))) (node (node (lf 53328528777233) (lf 1026922978548154426) (lf 6936804525309719674918) (lf 53328528777233)) (node (lf 118211393151171) (lf 16643981358) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644037) (lf 1022405085873045518) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293449) (lf 999887087736193038) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3244369) (lf 91269397528596) (lf 1237127)) (node (lf 1062952877964951692) (lf 16107217008) (lf 7969930297422576746566) (lf 1062952877964951692)) (node (lf 131406606508239) (lf 8265069188806141919290) (lf 131406606508239) (lf 131406606508239)) (node (lf 1663147) (lf 1022435873675477028) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 3416479) (lf 104463671476246) (lf 9731956877)) (node (lf 4228325415) (lf 1135006070465789980) (lf 4228325415) (lf 4228325415)) (node (lf 48934106587207) (lf 117661569302606) (lf 48934106587207) (lf 48934106587207)) (node (lf 111830139851395718072385586) (lf 16846094424) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 125353251864622) (lf 999900283083882528) (lf 14563942553)) (node (lf 516143) (lf 1144040757645852700) (lf 516143) (lf 516143)) (node (lf 140202833862871) (lf 138553901154406) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531563521933528) (lf 103363488743436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10773348921001831055364) (lf 1117004866700378188) (lf 14765309990) (lf 10773348921001831055364)) (node (lf 7047028805) (lf 1144050653250650158) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 1022413882368851988) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522845) (lf 8560081961807954444302) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384581) (lf 3342681) (lf 990896381558767636) (lf 1384581)) (node (lf 11216124826914795094032) (lf 1035953267547095140) (lf 127557845188696) (lf 11216124826914795094032)) (node (lf 1712209) (lf 123157785346106) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 1022418282294476848) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161191059) (lf 98965106622492) (lf 7674566195271317061658) (lf 14161191059)) (node (lf 12416622761) (lf 1026932871938015260) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 1035945568885194836) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 78074720927756) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477275) (lf 927840488210939956) (lf 118757993938976) (lf 33537319477275)) (node (lf 104466222612656) (lf 1144013269854748718) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025212113) (lf 9371981942711529554020) (lf 123710025212113) (lf 123710025212113)) (node (lf 1711436586065690684) (lf 6936642382528994508814) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 126455045701766) (lf 1135020364117164037) (lf 990910677089189936) (lf 126455045701766)) (node (lf 13758980291) (lf 9298077846437966217268) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 1022408384944848918) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457327) (lf 104463134605326) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 6493947549655459119124) (lf 1138821)) (node (lf 15637815465) (lf 138547525812308) (lf 8560172059089269456956) (lf 15637815465)) (node (lf 114912724033677) (lf 131953475846196) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 1022431474957811738) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624369291) (lf 3359083) (lf 7674539171474529533974) (lf 13624369291)) (node (lf 1482805) (lf 1135039056419192944) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 9372080998813587701818) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341966) (lf 124809335242812) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 204823) (lf 125353386082332) (lf 8560136011600552755226) (lf 204823)) (node (lf 102816351084699) (lf 136347495596060) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865689) (lf 1144046255204073556) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523817079) (lf 7969687071156861091852) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228046863) (lf 1144013270325116980) (lf 990895283120865316) (lf 4228046863)) (node (lf 125907840344261) (lf 688174) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 1022420478901846028) (lf 1876195) (lf 1876195)) (node (lf 9408965512754617893054) (lf 7231817309306648477710) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 172037) (lf 3342661) (lf 8560009907512451268628) (lf 172037)) (node (lf 15906250917) (lf 1117010364392734806) (lf 14899724350) (lf 15906250917)) (node (lf 43435743043599) (lf 9150666023434607001652) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941731) (lf 1022435873407041568) (lf 1941731) (lf 1941731))) (node (node (lf 113259295359110) (lf 3539315) (lf 91269531746326) (lf 113259295359110)) (node (lf 101716973625493) (lf 138546786975772) (lf 101716973625493) (lf 101716973625493)) (node (lf 117661905731730) (lf 8486529206778466173004) (lf 117661905731730) (lf 117661905731730)) (node (lf 1085498367919390896) (lf 1022435876628267088) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972893717) (lf 113258623778862) (lf 1044957169676255258) (lf 5972893717)) (node (lf 139100906021045) (lf 17046683676) (lf 139100906021045) (lf 139100906021045)) (node (lf 1117015867454570648) (lf 126458870415456) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 990883186882166796) (lf 2039929) (lf 2039929))) (node (node (lf 123156108083344) (lf 1080966172666970119) (lf 7010609516003201613862) (lf 123156108083344)) (node (lf 7896134315035445444742) (lf 1144037459110920238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229124) (lf 1022435872199081998) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260685) (lf 8560027918612425900046) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335889) (lf 3424597) (lf 96766955749396) (lf 335889)) (node (lf 26941189316623) (lf 16912449541) (lf 118760544075846) (lf 26941189316623)) (node (lf 113813078204559) (lf 9298086856935755857978) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533805) (lf 1022418281623388198) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 3539325) (lf 990906277297782806) (lf 10805715085)) (node (lf 4228177943) (lf 102260219002908) (lf 4228177943) (lf 4228177943)) (node (lf 103367511405016791359471638) (lf 125358150811726) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007251) (lf 1859804) (lf 2007251) (lf 2007251))) (node (node (lf 3959660571) (lf 131948911902727) (lf 7674692299359418548256) (lf 3959660571)) (node (lf 17114325179) (lf 1135043453861691420) (lf 17114325179) (lf 17114325179)) (node (lf 123160269340878) (lf 139654083887216) (lf 123160269340878) (lf 123160269340878)) (node (lf 1121531562716496056) (lf 990899679556829196) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12148088997) (lf 113255335444485) (lf 8560118009296671146032) (lf 12148088997)) (node (lf 13490512069) (lf 837768492375031860) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 1022424877485293588) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211553) (lf 8560117990604973473806) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646737) (lf 3440993) (lf 7969876226739257507860) (lf 1646737)) (node (lf 1450129) (lf 1080989263955099748) (lf 1450129) (lf 1450129)) (node (lf 62127843434513) (lf 136351925076026) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211047) (lf 1022435874480783408) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 112159112134684) (lf 87971265249306) (lf 12013756563)) (node (lf 136901614280857) (lf 1135019264605519900) (lf 136901614280857) (lf 136901614280857)) (node (lf 135804653068439) (lf 15033172052) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131093) (lf 6789068428839538032652) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888187405) (lf 963869282075574277) (lf 1044957170078908448) (lf 18143888187405)) (node (lf 103366442483872) (lf 12482723886) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025113761) (lf 9372063007504822370404) (lf 123710025113761) (lf 123710025113761)) (node (lf 1139548161054703804) (lf 999880490666328078) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825541159) (lf 117656804573268) (lf 127555160834096) (lf 3825541159)) (node (lf 927853687049044106) (lf 9298086853637220974644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 108807456308923179341512744) (lf 1022425977131155478) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244337) (lf 108861181181966) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 7969687075554907602964) (lf 1138823)) (node (lf 1400995) (lf 14362001413) (lf 118759872987196) (lf 1400995)) (node (lf 130306960629957) (lf 8412724202890844700724) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052578913616040) (lf 1044959918455324698) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 84672461881366) (lf 9887580933094851559428)) (node (lf 33538930286629) (lf 1144046255673950320) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353681) (lf 1144026463994544204) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992432) (lf 15235268670) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83573018345606) (lf 136348368306204) (lf 7969849208440028119066) (lf 83573018345606)) (node (lf 9224218816401005428890) (lf 1026938369496236060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048106303450790821912) (lf 125358687682646) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800679) (lf 6493974566855176880140) (lf 8523800679) (lf 8523800679))) (node (node (lf 1288063580033433614) (lf 102263507550266) (lf 118758262374436) (lf 1288063580033433614)) (node (lf 1026932878448541828) (lf 139646433132590) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 124809334849548) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 999883789201260558) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1220741) (lf 3342663) (lf 990882087907393556) (lf 1220741)) (node (lf 12684927117) (lf 1144031961552699397) (lf 990906280384790596) (lf 12684927117)) (node (lf 12322920481182758518798) (lf 7600977394952135344186) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1958115) (lf 10738229280) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 3424633) (lf 101165136543766) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 98961684070428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 9372026965513663807564) (lf 48933972254741) (lf 48933972254741)) (node (lf 958547) (lf 13959454800) (lf 958547) (lf 958547))) (node (node (lf 10268893333) (lf 117653515911173) (lf 990882088712699936) (lf 10268893333)) (node (lf 2072765) (lf 1035953265466703900) (lf 2072765) (lf 2072765)) (node (lf 139103322218701) (lf 139653010145376) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872496543863466033208) (lf 990888684440387596) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11208532131) (lf 927853682350473292) (lf 7969849215037097885734) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1135032458745249838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 15234875406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178773) (lf 7231871352502177021966) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014184452) (lf 3424599) (lf 990893083023835156) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 17046683653) (lf 8560262142076933308496) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 1080966172667183162) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501005) (lf 936839988602601510) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 3441023) (lf 1044956069896192022) (lf 14027071633)) (node (lf 11437512784544570589206) (lf 1080966172666970140) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 119311441748167) (lf 138552290541646) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 2056414) (lf 2023635) (lf 2023635))) (node (node (lf 102264984453258) (lf 138547391594542) (lf 103364830920736) (lf 102264984453258)) (node (lf 12819341473) (lf 918833285130780718) (lf 12819341473) (lf 12819341473)) (node (lf 139652943757518) (lf 8486529217773582450784) (lf 139652943757518) (lf 139652943757518)) (node (lf 1007675) (lf 114358605185036) (lf 1007675) (lf 1007675))) (node (node (lf 1368103) (lf 13825515598) (lf 103365904662576) (lf 1368103)) (node (lf 14027399365) (lf 9150422829054728552500) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 1022435872601735188) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 990895281644470286) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7379454317793767374980) (lf 3391845) (lf 108861583835156) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 1135032459349426276) (lf 16174686353) (lf 16174686353)) (node (lf 101553310987325458780586000) (lf 8855446063959214129210) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735143) (lf 16845766704) (lf 8523735143) (lf 8523735143))) (node (node (lf 46731190509587) (lf 8926167068) (lf 91269800181786) (lf 46731190509587)) (node (lf 1531963) (lf 1008919572671741980) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 16643981396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 7674512144379207122956) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478020867438799962132) (lf 1008905279020367877) (lf 6936723459416915230756) (lf 10478020867438799962132)) (node (lf 13624713411) (lf 1116994970222805038) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 9372081023002843512934) (lf 123709622460577) (lf 123709622460577)) (node (lf 1720444884832141422) (lf 5903633721598635327502) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7046766629) (lf 125351037140997) (lf 104465953177656) (lf 7046766629)) (node (lf 44535388872717) (lf 1116991671688134708) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835916005) (lf 124809469149206) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424565) (lf 118756785979406) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 127552879132686) (lf 548869)) (node (lf 11879653543) (lf 126452897726548) (lf 122060556140600) (lf 11879653543)) (node (lf 114912724082885) (lf 8486466143189543338036) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835915945) (lf 16845553686) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403029131) (lf 3408231) (lf 1044956069761974292) (lf 10403029131)) (node (lf 417827) (lf 1080990363332509798) (lf 417827) (lf 417827)) (node (lf 132505178595533) (lf 9298185936127558189114) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449731119) (lf 1022435875017654328) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840616371656237060) (lf 229381) (lf 999900282681229338) (lf 83418980840616371656237060)) (node (lf 94905178115550791936065562) (lf 1144027563506122780) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882133) (lf 1080989262411497556) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114405) (lf 7969669056758351577100) (lf 16712114405) (lf 16712114405))) (node (node (lf 4228128795) (lf 1080962874132037637) (lf 8560081973902582349860) (lf 4228128795)) (node (lf 1613893) (lf 1026932871938015278) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 1022398488668962828) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 140204310388927) (lf 7969669057857863204878) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335435) (lf 3309885) (lf 6789122476433113088020) (lf 1335435)) (node (lf 11879669925) (lf 1026938371845161046) (lf 990906279982137406) (lf 11879669925)) (node (lf 8117504253868195217548) (lf 9150611980239078457396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 1022408385615937568) (lf 892971) (lf 892971))) (node (node (lf 918813498284261508) (lf 3482023) (lf 990879889018322966) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 1144050653720461432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906933904) (lf 131955086458956) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192074417) (lf 1022431477910601798) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 139646903238684) (lf 990906277566218266) (lf 1253401)) (node (lf 68723570860061) (lf 1144031961552699420) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622509721) (lf 139652339056726) (lf 123709622509721) (lf 123709622509721)) (node (lf 974935) (lf 990879888347234316) (lf 974935) (lf 974935))) (node (node (lf 6509830169) (lf 12483354682) (lf 990888686185218086) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 15301640238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 1022398488803180558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 7674566188674247294990) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3457359) (lf 7231871355800711905300) (lf 319495)) (node (lf 1062946280492531852) (lf 15436128358) (lf 14765555780) (lf 1062946280492531852)) (node (lf 122609573945543) (lf 9371864826031473524794) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859755) (lf 1022418281489170468) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 3219847) (lf 7969849206241004863510) (lf 3288604689)) (node (lf 9002857885867424645268) (lf 1035926877187244060) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308434414017740820) (lf 1035941170838667342) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 811091) (lf 1044959922616074328) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 1105966) (lf 990888685782564896) (lf 12416393365)) (node (lf 4228341807) (lf 1080990361923141660) (lf 4228341807) (lf 4228341807)) (node (lf 16913244364) (lf 139653278580836) (lf 16913244364) (lf 16913244364)) (node (lf 136905641238713) (lf 7674692288364302270476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 1026932874152804428) (lf 114360350015526) (lf 1351717)) (node (lf 7047028807) (lf 1144040757645852718) (lf 7047028807) (lf 7047028807)) (node (lf 108203214755541699262988326) (lf 1022405086275698708) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326229) (lf 91268994875406) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646727) (lf 3227993) (lf 999902481301864468) (lf 1646727)) (node (lf 62125695688745) (lf 1035951068658057312) (lf 1044956074325377112) (lf 62125695688745)) (node (lf 8781650092566125297806) (lf 8855401027962940342330) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484325) (lf 11140882470) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 8925855772) (lf 6493974574551758274586) (lf 10134659219)) (node (lf 8120639529) (lf 112155823800348) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 9298276019115222040654) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 7010402336126691033100) (lf 1859795) (lf 1859795))) (node (node (lf 102264984453258) (lf 918833285130780677) (lf 990906277968871456) (lf 102264984453258)) (node (lf 12685090977) (lf 1080962874132037678) (lf 12685090977) (lf 12685090977)) (node (lf 193520556703776) (lf 9298240000213807661152) (lf 193520556703776) (lf 193520556703776)) (node (lf 1711436586065756268) (lf 127552744914956) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1035920284480454790) (lf 1035941172919189582) (lf 108863462883376) (lf 1035920284480454790)) (node (lf 15638143177) (lf 112162266251316) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755017) (lf 15234924564) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359023) (lf 990896381156114446) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548883) (lf 3227961) (lf 999881590580625428) (lf 548883)) (node (lf 12416524453) (lf 136347495596039) (lf 990896384243122236) (lf 12416524453)) (node (lf 121509793849485) (lf 123157382692916) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803273) (lf 1022420479841370138) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476787339) (lf 3539303) (lf 5903651740395191353366) (lf 11476787339)) (node (lf 12550824099) (lf 1135033558861054054) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595473) (lf 9372026955618059157562) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718439) (lf 12348842040) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966046916740) (lf 123151744991237) (lf 7674692296060883664922) (lf 98966046916740)) (node (lf 103916399648923) (lf 125351037141020) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769429) (lf 1135033558256894036) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443547829) (lf 6789095450437302304780) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127759) (lf 1135006070465789957) (lf 8560118002699601379364) (lf 1812127759)) (node (lf 97926681079912863791333380) (lf 1035941170838618158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 1022407284762116108) (lf 843875) (lf 843875)) (node (lf 1148555360443678910) (lf 5903651735997144842254) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597603) (lf 3195205) (lf 7969714097152671875092) (lf 1597603)) (node (lf 12684976269) (lf 1080981567239487574) (lf 118760007204926) (lf 12684976269)) (node (lf 8707854109071898083468) (lf 9150620987438333214772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 1022424878290599968) (lf 614443) (lf 614443))) (node (node (lf 79174434898054) (lf 3424627) (lf 90170020102166) (lf 79174434898054)) (node (lf 103915996995749) (lf 5637521436) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839151171) (lf 8412724216084984234060) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919587536) (lf 1044959921408114758) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5972893719) (lf 102263507337262) (lf 118757591285786) (lf 5972893719)) (node (lf 1548475) (lf 16107044892) (lf 1548475) (lf 1548475)) (node (lf 136904298930329) (lf 9372026971011221946454) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783975) (lf 990882087370522636) (lf 17114783975) (lf 17114783975))) (node (node (lf 10625756950164750401552) (lf 1035930177802911802) (lf 990893084231794726) (lf 10625756950164750401552)) (node (lf 127007486173379) (lf 16912449582) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705812644005) (lf 1022413881966198798) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 87970459942926) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3342673) (lf 7010555462912068419604) (lf 1368199)) (node (lf 26941189349415) (lf 16107044871) (lf 8560226107782356140102) (lf 26941189349415)) (node (lf 122609573945487) (lf 8412643141396086767674) (lf 122609573945487) (lf 122609573945487)) (node (lf 9224444023323630321834) (lf 1044959919126413348) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 3441021) (lf 107762206408726) (lf 10805715087)) (node (lf 4228325399) (lf 1144013269854748700) (lf 4228325399) (lf 4228325399)) (node (lf 48934106488855) (lf 8265105228598277226574) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 15235530972) (lf 2023669) (lf 2023669))) (node (node (lf 14564139161) (lf 126452763508782) (lf 8560118000500578123808) (lf 14564139161)) (node (lf 8523341871) (lf 1117024657037197340) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862863) (lf 139653412798566) (lf 140202833862863) (lf 140202833862863)) (node (lf 1121531563521933496) (lf 990896381021896716) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10773348927599102173188) (lf 1135019264605519877) (lf 14899527718) (lf 10773348927599102173188)) (node (lf 5973352521) (lf 1144052852273938478) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 1022418280415428628) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408159) (lf 96766553096206) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646725) (lf 3318163) (lf 999903580813508628) (lf 1646725)) (node (lf 1369155862660448272) (lf 1035953267681312868) (lf 1818844) (lf 1369155862660448272)) (node (lf 53331750412365) (lf 125356808634426) (lf 53331750412365) (lf 53331750412365)) (node (lf 2072813) (lf 1022424879364341808) (lf 2072813) (lf 2072813))) (node (node (lf 10403111059) (lf 102258473926661) (lf 7969714100451206758426) (lf 10403111059)) (node (lf 12416622745) (lf 1035940071326973980) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 1080981565829988436) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 5682263784414951669772) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 98961684070405) (lf 122060555943968) (lf 15944730714125)) (node (lf 104466222612640) (lf 927843783054671918) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025212065) (lf 9298240002412830916708) (lf 123710025212065) (lf 123710025212065)) (node (lf 14020088513050675347516) (lf 7010429358823966933006) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1384489) (lf 1135020364721520718) (lf 118759067680816) (lf 1384489)) (node (lf 13758980235) (lf 9371864822732938641460) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 1022413882503069718) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506479) (lf 8560172033800502018062) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 6789095454835348815892) (lf 1204357)) (node (lf 15637881001) (lf 139646433132549) (lf 107764756545596) (lf 15637881001)) (node (lf 130306960662733) (lf 136351522422836) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855486620552901755048) (lf 972862188551864346) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 7969687076654419230742) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 1135039055815114759) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556881) (lf 9298086866831360507980) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 1044959920737026108) (lf 1974385) (lf 1974385))) (node (node (lf 188435) (lf 126452763508764) (lf 103364428267546) (lf 188435)) (node (lf 9224227824150620029098) (lf 138546787287068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769417) (lf 1144050653250650196) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147495) (lf 990876589812301836) (lf 8121147495) (lf 8121147495))) (node (node (lf 1288063580436119574) (lf 1144013269854748679) (lf 103365099356196) (lf 1288063580436119574)) (node (lf 918844288368394372) (lf 125351037141038) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 1022425976460066828) (lf 1892579) (lf 1892579)) (node (lf 3162371) (lf 7674539167076483022862) (lf 3162371) (lf 3162371)))) (node (node (node (lf 303109) (lf 3162439) (lf 87970862596116) (lf 303109)) (node (lf 12685025421) (lf 1135024762163740677) (lf 127556100358206) (lf 12685025421)) (node (lf 12322920481182758551622) (lf 9298239976024551850036) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056429) (lf 124809335013408) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 3252619) (lf 96767089967126) (lf 1187857)) (node (lf 134702591025317) (lf 139646432821276) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369477) (lf 9371972922318135263308) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085498367650955440) (lf 124809335406672) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825475609) (lf 5637521413) (lf 14899429402) (lf 3825475609)) (node (lf 16980091067) (lf 1026943867054456860) (lf 16980091067) (lf 16980091067)) (node (lf 1117012018962432152) (lf 131956428636256) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66527500640313) (lf 91268860657676) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1335331) (lf 1116994971095728186) (lf 990895283255083046) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1035953265466703918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 124809334865934) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293453) (lf 90169483231246) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598033) (lf 3490133) (lf 6936804515414115024916) (lf 598033)) (node (lf 34637904994319) (lf 16912523388) (lf 14765572166) (lf 34637904994319)) (node (lf 122609439694991) (lf 12482936890) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194637) (lf 1022420480646676518) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 3359103) (lf 114359276273686) (lf 11879456909)) (node (lf 7986274327) (lf 963872580610506780) (lf 7986274327) (lf 7986274327)) (node (lf 12618104419557713690646) (lf 126457662455886) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2007219) (lf 2056412) (lf 2007219) (lf 2007219))) (node (node (lf 32437539397643) (lf 136348368306222) (lf 990895282852429856) (lf 32437539397643)) (node (lf 17047216314) (lf 1144050653250650140) (lf 17047216314) (lf 17047216314)) (node (lf 139653010940118) (lf 138555109113976) (lf 139653010940118) (lf 139653010940118)) (node (lf 1121530463204868280) (lf 8560172032700990390284) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15369314469) (lf 113258623828046) (lf 101166881374256) (lf 15369314469)) (node (lf 14027399367) (lf 102266661453876) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 1130511268542185492) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244321) (lf 101164599672846) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384601) (lf 3490145) (lf 990899680093700116) (lf 1384601)) (node (lf 1974449) (lf 1117018060839911524) (lf 1974449) (lf 1974449)) (node (lf 62128917192781) (lf 138550948364346) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523751535) (lf 124809335144496) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 112159246352412) (lf 90170288537626) (lf 14161240211)) (node (lf 16711622825) (lf 1144026463994478620) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 15301640276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131061) (lf 6936642381429482881036) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477269) (lf 963869285229969460) (lf 14899478560) (lf 33537319477269)) (node (lf 1597507) (lf 1008908577555300398) (lf 1597507) (lf 1597507)) (node (lf 123709890961617) (lf 9372081021903331885156) (lf 123709890961617) (lf 123709890961617)) (node (lf 1139548160517701820) (lf 8559955861018387841038) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7046766631) (lf 688133) (lf 7010609525898806263864) (lf 7046766631)) (node (lf 1679437) (lf 9371873829932193398836) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 1022431474689376278) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309873) (lf 990906276760911886) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 990876590349172756) (lf 1204359)) (node (lf 1532075) (lf 14362386518) (lf 1044956072446328892) (lf 1532075)) (node (lf 121509793800333) (lf 8855446060660679245876) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 10335576090) (lf 909421) (lf 909421))) (node (node (lf 81000833945388945089052676) (lf 3375473) (lf 6936696430122569564182) (lf 81000833945388945089052676)) (node (lf 33538930286613) (lf 1144046255808168048) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906966728) (lf 117661435084876) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 111225344864161882050265136) (lf 16845881406) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 963853893275631750) (lf 136347495137287) (lf 990896381961420826) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 1035945568885194780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297584074776) (lf 126458199326806) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800663) (lf 6936696424625011425292) (lf 8523800663) (lf 8523800663))) (node (node (lf 1318945) (lf 963872580610506757) (lf 14765293604) (lf 1318945)) (node (lf 1026932878649892996) (lf 14362001454) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 138003474382860) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 84671925010446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3457357) (lf 8560027921910960783380) (lf 1351813)) (node (lf 15906152589) (lf 15301640197) (lf 8560226106682844512324) (lf 15906152589)) (node (lf 12322920480632667160590) (lf 112162668904506) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056431) (lf 15235022880) (lf 2056431) (lf 2056431))) (node (node (lf 5435957263) (lf 3449251) (lf 7010609507207108591638) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 963869282075574300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308436063486623812) (lf 9298276018015710412876) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958515) (lf 15235416144) (lf 958515) (lf 958515))) (node (node (lf 10805780631) (lf 117656670355502) (lf 90170691190816) (lf 10805780631)) (node (lf 1564735) (lf 1080989262411497500) (lf 1564735) (lf 1564735)) (node (lf 138553499295948) (lf 126459138850916) (lf 138553499295948) (lf 138553499295948)) (node (lf 113643491687329514818043960) (lf 96766418878476) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11476967587) (lf 112159112200268) (lf 990896382766727206) (lf 11476967587)) (node (lf 1646665) (lf 1144039658134208558) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 16845488142) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 7305658328797149446158) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1106053) (lf 3473751) (lf 101165002326036) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 17046741118) (lf 122060556337232) (lf 91277957943850287122169870)) (node (lf 131406606491791) (lf 1116994970223018042) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175177957) (lf 1022431475763118118) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 3473791) (lf 14765178902) (lf 14027202705)) (node (lf 11437512784544167936022) (lf 1116994970222805020) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 119311441748119) (lf 139651802185806) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 15571116136) (lf 2023603) (lf 2023603))) (node (node (lf 10403070090) (lf 138547525812270) (lf 990896382364074016) (lf 10403070090)) (node (lf 12819308721) (lf 98961684070446) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 8855464099248444571744) (lf 1843297) (lf 1843297)) (node (lf 2072827) (lf 122060555780108) (lf 2072827) (lf 2072827))) (node (node (lf 3154436131) (lf 13825531982) (lf 990896383437815856) (lf 3154436131)) (node (lf 14564270277) (lf 9297996781644673400884) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 124809334915092) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260709) (lf 999902480899211278) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1138699) (lf 3424613) (lf 114359142055956) (lf 1138699)) (node (lf 1466419) (lf 1144039658134208517) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 9298167921729048674362) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927759) (lf 1022420481854636088) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801187861) (lf 5637373959) (lf 7010555466210603302938) (lf 46732801187861)) (node (lf 34638710399003) (lf 1035941170838618140) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 16912449620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564565) (lf 7969660049559096819724) (lf 7852564565) (lf 7852564565))) (node (node (lf 10478020867438799962124) (lf 1026919677798285317) (lf 7674593222366639472676) (lf 10478020867438799962124)) (node (lf 14161584323) (lf 1135009369000722478) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764496) (lf 9298276037806919712880) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884496544902529086) (lf 6124994650483552600078) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825606697) (lf 125353251864660) (lf 107764488110136) (lf 3825606697)) (node (lf 12249124497688531386436) (lf 1135006070466052148) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 128108608659657) (lf 138003608682518) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473717) (lf 122060555796494) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 90119) (lf 3473719) (lf 5903633724897170210836) (lf 90119)) (node (lf 12416524455) (lf 131950321729620) (lf 14765457464) (lf 12416524455)) (node (lf 121510062301387) (lf 8855401024664405458996) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803301) (lf 1022405086678351898) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3424615) (lf 14765162516) (lf 11476770955)) (node (lf 12550840499) (lf 1080990363466727526) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595529) (lf 9371972912422530613306) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 124809469427768) (lf 16175194343) (lf 16175194343))) (node (node (lf 810731505810817156) (lf 1089564) (lf 101165404979226) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 117653516222492) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348809) (lf 1135032458745249876) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114357) (lf 990874390789013516) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214780943) (lf 1080962875541815348) (lf 96768029491236) (lf 2214780943)) (node (lf 55531042054213) (lf 1135019264605519918) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013430876934635680) (lf 1022399588180606988) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 140204310257855) (lf 990874390923231246) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597579) (lf 3350935) (lf 6936696429023057936404) (lf 1597579)) (node (lf 11879669901) (lf 1035945570965700694) (lf 114361960628286) (lf 11879669901)) (node (lf 8707800064226900869260) (lf 9298185932829023305780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 1022413883174158368) (lf 909411) (lf 909411))) (node (node (lf 1171471) (lf 3539313) (lf 999887088273063958) (lf 1171471)) (node (lf 93091568007182266614972436) (lf 1144052852273938437) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8855446076609772716176) (lf 136353133035596) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507191877809) (lf 1022435875957178438) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 139647037456412) (lf 999913476820959258) (lf 1677910037)) (node (lf 68723570810909) (lf 15033171996) (lf 68723570810909) (lf 68723570810909)) (node (lf 136903762043081) (lf 8486529212276024311894) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114800375) (lf 999887087601975308) (lf 17114800375) (lf 17114800375))) (node (node (lf 6509830161) (lf 1008908577555300357) (lf 8560081975002093977638) (lf 6509830161)) (node (lf 98531217821735768226848774) (lf 15435874350) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307766132933) (lf 1022399588314824718) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227913) (lf 7969714093854136991758) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3490127) (lf 7305658332095684329492) (lf 581639)) (node (lf 1062952877965000844) (lf 15436144742) (lf 14899773508) (lf 1062952877965000844)) (node (lf 131405666967751) (lf 927843783457488954) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056395) (lf 1022420480512458788) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 3375485) (lf 990896381692985366) (lf 5436088337)) (node (lf 3825623079) (lf 1080962874132037660) (lf 3825623079) (lf 3825623079)) (node (lf 12544308436063486509076) (lf 1135020364117213262) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 811059) (lf 14496325720) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 123154228576302) (lf 96767761055776) (lf 14563877013)) (node (lf 69823216705583) (lf 1117019159478976540) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295948) (lf 131956831289446) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641107641) (lf 990895281510252556) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 55528894308389) (lf 1035940073407561804) (lf 118758396592166) (lf 55528894308389)) (node (lf 5436416069) (lf 1135039055815114798) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 1022407285298987028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375389) (lf 7674638246268285353998) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1187973) (lf 3277145) (lf 8560136008302017871892) (lf 1187973)) (node (lf 62125695688721) (lf 1135030259721961477) (lf 14765719640) (lf 62125695688721)) (node (lf 8781650092566125265038) (lf 9150548933142830039098) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 15235072038) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 9060073500) (lf 6936696432321592819738) (lf 10403094675)) (node (lf 8120639513) (lf 13690830876) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 14362001492) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 7674485122781442850828) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 918833288956182580) (lf 114359947362336) (lf 18143888236565)) (node (lf 12685025441) (lf 1116991671687872558) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401054597152) (lf 9150621013826612281444) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 14020088513050675347516) (lf 5903624714399380570126) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1035920284480454790) (lf 1080977167783411717) (lf 990906279042613296) (lf 1035920284480454790)) (node (lf 5302231115) (lf 8265060178308352278580) (lf 5302231115) (lf 5302231115)) (node (lf 66527500754985) (lf 1022401787874983958) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408175) (lf 999903580410855438) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548899) (lf 3277113) (lf 82473304375316) (lf 548899)) (node (lf 15637749925) (lf 138546787287045) (lf 999903583497863228) (lf 15637749925)) (node (lf 121510062301381) (lf 125356405981236) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803241) (lf 1022425977399590938) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624270987) (lf 3178857) (lf 6936669408524805292054) (lf 13624270987)) (node (lf 12550824083) (lf 1135033558995271782) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 9298276008120105762874) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911055) (lf 15235219512) (lf 16040911055) (lf 16040911055))) (node (node (lf 98966248267908) (lf 125351036682245) (lf 990895282449776666) (lf 98966248267908)) (node (lf 105015911276699) (lf 126450682986524) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332377) (lf 1117024657037197396) (lf 53332287332377) (lf 53332287332377)) (node (lf 1135043461982748852) (lf 6936669403027247153164) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 4228079639) (lf 1135006071070359604) (lf 101166076067876) (lf 4228079639)) (node (lf 97926681115941660810297348) (lf 1080977167783411758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811075) (lf 1022408384273760268) (lf 811075) (lf 811075)) (node (lf 1148555360443547838) (lf 6125012664882062114830) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 990879888884105236) (lf 7158066364012550996100)) (node (lf 12685025445) (lf 1080981567373705302) (lf 122060556189758) (lf 12685025445)) (node (lf 1695823) (lf 9298194940028278063156) (lf 1695823) (lf 1695823)) (node (lf 109412288176133264657432618) (lf 1022425977802244128) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927820697673220230) (lf 3473779) (lf 6936723451720333836310) (lf 927820697673220230)) (node (lf 103916265447589) (lf 376860) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 9298167931624653324364) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 15235334214) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797333) (lf 102263641554990) (lf 122060555894810) (lf 2214797333)) (node (lf 16980091067) (lf 16643981340) (lf 16980091067) (lf 16980091067)) (node (lf 1117015867454570696) (lf 9372081014206750490710) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114783959) (lf 90169349013516) (lf 17114783959) (lf 17114783959))) (node (node (lf 15100813465) (lf 1080966172666970117) (lf 8560118003799113007142) (lf 15100813465)) (node (lf 127008023044291) (lf 17046683694) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474179749) (lf 936826794463068174) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195149) (lf 6125057700878335901710) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3375445) (lf 990888684977258516) (lf 1630343)) (node (lf 26941189349391) (lf 16643981317) (lf 114362497499206) (lf 26941189349391)) (node (lf 131405666967695) (lf 8855364999165921312826) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 15235055652) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 3473789) (lf 8560181045397803286550) (lf 11879456911)) (node (lf 3825524759) (lf 918836583665713180) (lf 3825524759) (lf 3825524759)) (node (lf 12618104419557713788998) (lf 9298122896727891165262) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056437) (lf 127558584336488) (lf 2056437) (lf 2056437))) (node (node (lf 7969822190145161576596) (lf 131948911902725) (lf 101165807632416) (lf 7969822190145161576596)) (node (lf 1040447) (lf 1135039055815114780) (lf 1040447) (lf 1040447)) (node (lf 140202699579599) (lf 136355548954736) (lf 140202699579599) (lf 140202699579599)) (node (lf 1121531563521802424) (lf 999903580276637708) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12148056227) (lf 1135019265209892940) (lf 127554489745446) (lf 12148056227)) (node (lf 7047094345) (lf 7527109350565335220276) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 1022420479438716948) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490079) (lf 990893082621181966) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1253521) (lf 3375457) (lf 104463537258516) (lf 1253521)) (node (lf 1450153) (lf 1080989263820882020) (lf 15571058792) (lf 1450153)) (node (lf 62127843434573) (lf 126456320278586) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941709) (lf 1022425978875985968) (lf 1941709) (lf 1941709))) (node (node (lf 12013723795) (lf 102263641554972) (lf 990879889286758426) (lf 12013723795)) (node (lf 16711622837) (lf 1080976068271767580) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 1117010363385823316) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389599349) (lf 5903624713299868942348) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025429) (lf 98964972666932) (lf 1044956070567280672) (lf 33537051025429)) (node (lf 104466222547104) (lf 102260219002926) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025179345) (lf 9372026978707803340900) (lf 123710025179345) (lf 123710025179345)) (node (lf 139104664527069) (lf 7969660050658608447502) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2751782949) (lf 1135020364117164039) (lf 14765391920) (lf 2751782949)) (node (lf 13893198019) (lf 113261777895476) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738601) (lf 1022418280549646358) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522863) (lf 107761669537806) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 6936669407425293664276) (lf 1335429)) (node (lf 1400875) (lf 139646903238740) (lf 108864268189756) (lf 1400875)) (node (lf 121510062301325) (lf 138550545711156) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150634525732254580904) (lf 1022435873004388378) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 3457387) (lf 990876590483390486) (lf 1155085)) (node (lf 31339638579221) (lf 1135039056553410672) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178579089) (lf 13690896460) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 15235252284) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 712727) (lf 126452897726492) (lf 7305766421785276301338) (lf 712727)) (node (lf 9224227824150620029082) (lf 139646433132572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769369) (lf 1144052852273938516) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147479) (lf 999883789067042828) (lf 8121147479) (lf 8121147479))) (node (node (lf 1288063580436119566) (lf 918836583665713157) (lf 104464611000356) (lf 1288063580436119566)) (node (lf 8412634141899923931268) (lf 131948912214062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 1022431474018287628) (lf 1859779) (lf 1859779)) (node (lf 3260675) (lf 7969687072256372719630) (lf 3260675) (lf 3260675)))) (node (node (node (lf 565253) (lf 3211591) (lf 7010501419716539875348) (lf 565253)) (node (lf 15906349233) (lf 1135024762768031830) (lf 108864805060676) (lf 15906349233)) (node (lf 100949364581849158054887438) (lf 9372026952319524274228) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941707) (lf 124809469231136) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 3375481) (lf 6936804516513626652694) (lf 1140973581)) (node (lf 134702591025301) (lf 837768490630152220) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369429) (lf 9298194953222417596492) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085497268139327664) (lf 124809469624400) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972959257) (lf 8926167086) (lf 127553684439066) (lf 5972959257)) (node (lf 1548469) (lf 1080987063388209180) (lf 1548469) (lf 1548469)) (node (lf 9150593986187843141784) (lf 136354475212896) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466164312) (lf 7010555458514021908492) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2617548835) (lf 1135009369605242938) (lf 999902482509824038) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 1080989262411497518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 124809469083662) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326221) (lf 6789149494732342476814) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335897) (lf 3359063) (lf 7010591491709087449108) (lf 335897)) (node (lf 25841409253391) (lf 16912449543) (lf 14899789894) (lf 25841409253391)) (node (lf 131406606491847) (lf 1008908577555513402) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389501029) (lf 1022424878693253158) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3383707) (lf 118757322850326) (lf 14026940557)) (node (lf 11437512784544570687526) (lf 12482723868) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 12618104419007622332438) (lf 131955220676686) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056439) (lf 127558584352872) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 136348502523950) (lf 999902482107170848) (lf 3959644179)) (node (lf 12819341497) (lf 1144052852273938460) (lf 12819341497) (lf 12819341497)) (node (lf 139653010940110) (lf 139654620758136) (lf 139653010940110) (lf 139653010940110)) (node (lf 1024123) (lf 990900779068473356) (lf 1024123) (lf 1024123))) (node (node (lf 15369412773) (lf 113258758045774) (lf 990895283926171696) (lf 15369412773)) (node (lf 14564270279) (lf 8264979113515059462196) (lf 14564270279) (lf 14564270279)) (node (lf 9076843046387410583718) (lf 1022425976996937748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277089) (lf 7010609502809062080526) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646745) (lf 3514795) (lf 8560172037099036901396) (lf 1646745)) (node (lf 16174686353) (lf 1117018059967332359) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418129) (lf 139650460008506) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211023) (lf 1044959919931719728) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 113254932381701) (lf 7010510430214329516058) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 113255335444508) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 15435874388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566565) (lf 7010429357724455305228) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477261) (lf 12080021509) (lf 127554087092256) (lf 33537319477261)) (node (lf 4765294659) (lf 1026922976333217838) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 9298240003512342544486) (lf 123709890961569) (lf 123709890961569)) (node (lf 9335178535360133824700) (lf 81373390077966) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3288670245) (lf 1089620) (lf 990895284463042616) (lf 3288670245)) (node (lf 44535388921925) (lf 12080283700) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205353373736) (lf 1022435872735952918) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375413) (lf 114358739402766) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3195197) (lf 999883789603913748) (lf 1335431)) (node (lf 1400971) (lf 1008923973335646294) (lf 14765490236) (lf 1400971)) (node (lf 130305886822541) (lf 9298167918430513791028) (lf 130305886822541) (lf 130305886822541)) (node (lf 893027) (lf 15234973722) (lf 893027) (lf 893027))) (node (node (lf 9887797112474236461060) (lf 3408241) (lf 7010483406417541988374) (lf 9887797112474236461060)) (node (lf 31339638464533) (lf 1135043453861691397) (lf 31339638464533) (lf 31339638464533)) (node (lf 8265082710607389065360) (lf 8486466156383682871372) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510795824) (lf 1044942873944719428) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963853893275631750) (lf 136348502523932) (lf 999903581216161818) (lf 963853893275631750)) (node (lf 1548349) (lf 1080981565829988380) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297449857048) (lf 131955757547606) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1040503) (lf 7010483400919983849484) (lf 1040503) (lf 1040503))) (node (node (lf 2214830105) (lf 963872583764852794) (lf 14899511332) (lf 2214830105)) (node (lf 1630279) (lf 1080981565829988398) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 124809469067276) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 6125039686479826386958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3490125) (lf 90169885884436) (lf 1613957)) (node (lf 15906349197) (lf 15301910628) (lf 114362363281476) (lf 15906349197)) (node (lf 114912858300615) (lf 8265060181606887161914) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958091) (lf 16845635616) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 3473785) (lf 7674692293861860409366) (lf 2214731789)) (node (lf 9002857885867424759956) (lf 12080021532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544182333624451366932) (lf 9372062994310682837068) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974947) (lf 120960775381080) (lf 974947) (lf 974947))) (node (node (lf 12416393367) (lf 117656804573230) (lf 91270202834976) (lf 12416393367)) (node (lf 4228341807) (lf 1117018059967332380) (lf 4228341807) (lf 4228341807)) (node (lf 15034196172) (lf 131956697071716) (lf 15034196172) (lf 15034196172)) (node (lf 13872496542763149099064) (lf 6936804511016068513804) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013838499) (lf 963882479369502796) (lf 104464745218086) (lf 12013838499)) (node (lf 4899528773) (lf 1080990361923141678) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 675621314609987604) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227925) (lf 7674593210272011567118) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3490135) (lf 7010609506107596963860) (lf 1187975)) (node (lf 91277957943850287122137102) (lf 17046683655) (lf 14765654096) (lf 91277957943850287122137102)) (node (lf 8781650092566125297862) (lf 1135009369000935482) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517101) (lf 1022435873809694758) (lf 16980517101) (lf 16980517101))) (node (node (lf 1204243) (lf 3506559) (lf 1044957169407819798) (lf 1204243)) (node (lf 1515577) (lf 1135009369000722460) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 9298185947122674466894) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 5903597691702104670220) (lf 2056419) (lf 2056419))) (node (node (lf 12483518610) (lf 139646903238702) (lf 999903581618815008) (lf 12483518610)) (node (lf 12819308705) (lf 963869282075574318) (lf 12819308705) (lf 12819308705)) (node (lf 53332287299617) (lf 9298185957018279116896) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089211) (lf 1044956069225103372) (lf 2089211) (lf 2089211))) (node (node (lf 6912598055) (lf 1008919575154917454) (lf 104465416306736) (lf 6912598055)) (node (lf 15638012101) (lf 9371783757939645825076) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 124809469132820) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309861) (lf 8560136005003482988558) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006739467) (lf 3457381) (lf 8560262109091584475156) (lf 1006739467)) (node (lf 434227) (lf 1144039658604183652) (lf 434227) (lf 434227)) (node (lf 101553901350691461298454544) (lf 9371954898024021098554) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927727) (lf 1022421581366280248) (lf 7449927727) (lf 7449927727))) (node (node (lf 83417800140907063963435012) (lf 9060384796) (lf 999895884634652698) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665770) (lf 1080977167783411740) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 17046683732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 990873291277369356) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478020865789331144716) (lf 1026919680013271092) (lf 8560036937906308562980) (lf 10478020865789331144716)) (node (lf 13624729795) (lf 1144016568389681198) (lf 13624729795) (lf 13624729795)) (node (lf 8302034753247350751392) (lf 9372081028500401651824) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1720444884832141374) (lf 7010438366023221690382) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 7046832169) (lf 125351037140999) (lf 108863999754296) (lf 7046832169)) (node (lf 12248998395249496195084) (lf 1144013269855010868) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136905372803303) (lf 1044959918186889238) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506485) (lf 14765113358) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155659) (lf 3522871) (lf 7969669061156398088212) (lf 155659)) (node (lf 15637749927) (lf 131950455947348) (lf 14899675192) (lf 15637749927)) (node (lf 114912724082829) (lf 9298122882434240004148) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 1022413882771505178) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 3457383) (lf 14899380244) (lf 13624254603)) (node (lf 12148170915) (lf 1117019160351539302) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353743) (lf 9298194943326812946490) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 138003608961080) (lf 17114734831) (lf 17114734831))) (node (node (lf 83572884127876) (lf 229383) (lf 7010609509406131847194) (lf 83572884127876)) (node (lf 105016045559979) (lf 688156) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769431) (lf 1144039658134208596) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 82472767504396) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228128791) (lf 1116991672560844852) (lf 7010591500505180471332) (lf 4228128791)) (node (lf 55531042086981) (lf 1144026463994478638) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1022401787203895308) (lf 1859683) (lf 1859683)) (node (lf 140203773386943) (lf 999881590177972238) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7010483405318030360596) (lf 1335443)) (node (lf 12684976293) (lf 1035945571099918422) (lf 990910678028714046) (lf 12684976293)) (node (lf 8707854109071898132620) (lf 9371972909123995729972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909355) (lf 1022418281220735008) (lf 909355) (lf 909355))) (node (node (lf 5301985295) (lf 3359091) (lf 87970996813846) (lf 5301985295)) (node (lf 93091568025196665124454420) (lf 1144052852743716988) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 138552156323916) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 124809335324742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214797335) (lf 98959536537605) (lf 114359544709146) (lf 2214797335)) (node (lf 1423171021246464028) (lf 15301640220) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 136903762043033) (lf 9150611998930776129622) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 87970325725196) (lf 16712130791) (lf 16712130791))) (node (node (lf 53328528777241) (lf 1026922976333217797) (lf 96768163708966) (lf 53328528777241)) (node (lf 118211393167559) (lf 16107044910) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307766132901) (lf 1022401787338113038) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260681) (lf 990879888481452046) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1171591) (lf 3211601) (lf 990883187419037716) (lf 1171591)) (node (lf 1062952877562298508) (lf 16107044869) (lf 127556503011396) (lf 1062952877562298508)) (node (lf 114912858267791) (lf 113262180548666) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056363) (lf 1022431475628900388) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 3391869) (lf 999903580947726358) (lf 5436219409)) (node (lf 3825623063) (lf 1116991671687872540) (lf 3825623063) (lf 3825623063)) (node (lf 1761367) (lf 1144027563506171982) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 15235481688) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 125351036829701) (lf 7969822190140798730272) (lf 12416458905)) (node (lf 8523341883) (lf 1135033558256893980) (lf 8523341883) (lf 8523341883)) (node (lf 123710025162959) (lf 136354877866086) (lf 123710025162959) (lf 123710025162959)) (node (lf 136904835801273) (lf 999902480764993548) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10773132748219717271556) (lf 1080976069681348684) (lf 122060555993126) (lf 10773132748219717271556)) (node (lf 5973286981) (lf 1135043453861691438) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 1022408384810631188) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490077) (lf 990888684574605326) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253509) (lf 3293529) (lf 103364025614356) (lf 1253509)) (node (lf 1369121227842846736) (lf 1144037459580928096) (lf 14899937368) (lf 1369121227842846736)) (node (lf 8781650092016033906830) (lf 9298122885732774887482) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941733) (lf 16845684774) (lf 1941733) (lf 1941733))) (node (node (lf 12013707411) (lf 98959536390149) (lf 7010483408616565243930) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 1008918473160097820) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804250415255) (lf 1026938369496236116) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 7969633027961332547596) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 927840484519739397) (lf 990910676015448096) (lf 18143888236557)) (node (lf 12416589985) (lf 1135006070465789998) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212121) (lf 9298194966416557129828) (lf 123710025212121) (lf 123710025212121)) (node (lf 1711436586065756220) (lf 6124985643284297842702) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 126455112851590) (lf 1080977169192976462) (lf 114361021104176) (lf 126455112851590)) (node (lf 13893214411) (lf 8412634130898297126964) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 1022405086409916438) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440943) (lf 8560145012202737745934) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 5903651739295679725588) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 138547391594580) (lf 104466221613116) (lf 12416589993)) (node (lf 130306155323589) (lf 126455917625396) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 936833391532834842) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 3309929) (lf 7010456384819777716246) (lf 11476885643)) (node (lf 837768498751226002) (lf 1135039055815114757) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178579145) (lf 9372062984415078187066) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 16845832248) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237015) (lf 125353251864604) (lf 999902481704517658) (lf 1237015)) (node (lf 105015911211163) (lf 131948912214044) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 1135039055815114836) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023543) (lf 7674539165976971395084) (lf 2023543) (lf 2023543))) (node (node (lf 4228079631) (lf 1144013269854748677) (lf 7010609514903689986084) (lf 4228079631)) (node (lf 125907840311491) (lf 1144027563506122798) (lf 125907840311491) (lf 125907840311491)) (node (lf 811043) (lf 1022418279878557708) (lf 811043) (lf 811043)) (node (lf 1148555359906676926) (lf 7010456380421731205134) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 106501) (lf 3293509) (lf 999887088138846228) (lf 106501)) (node (lf 11879620749) (lf 1117010363385823237) (lf 14765506622) (lf 11879620749)) (node (lf 44535523106831) (lf 9371981916323250487348) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 1022431475360464928) (lf 1958125) (lf 1958125))) (node (node (lf 113259362508934) (lf 3506547) (lf 7305658333195195957270) (lf 113259362508934)) (node (lf 103916265447573) (lf 136347495284764) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 16845946950) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 112159112134702) (lf 14765211674) (lf 3825410069)) (node (lf 12685107381) (lf 16912449564) (lf 12685107381) (lf 12685107381)) (node (lf 1008925627905540248) (lf 125359358771296) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781975) (lf 7010510422517748121612) (lf 16577781975) (lf 16577781975))) (node (node (lf 15100813457) (lf 1080966174076698682) (lf 101166210285606) (lf 15100813457)) (node (lf 127008023109831) (lf 1080987063388209198) (lf 127008023109831) (lf 127008023109831)) (node (lf 134705543946405) (lf 1022431474152505358) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244301) (lf 7674584203072756809742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204817) (lf 3391829) (lf 8560081965106489327636) (lf 204817)) (node (lf 34637904994343) (lf 16644087928) (lf 8560262136579375169606) (lf 34637904994343)) (node (lf 122609439695047) (lf 9150512904345811009594) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194661) (lf 1022413883576811558) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940559) (lf 3506557) (lf 108861718052886) (lf 14026940559)) (node (lf 3422871575) (lf 927843783054671900) (lf 3422871575) (lf 3422871575)) (node (lf 12618104419557713788950) (lf 123159127523406) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007267) (lf 1802339) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 131950321729582) (lf 7010609512704666730528) (lf 1269787)) (node (lf 8523341871) (lf 1144046255204073500) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621446862) (lf 138554572243056) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 9187586568371679461560) (lf 104463000387596) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15369281699) (lf 1144026464464650316) (lf 990893084902883376) (lf 15369281699)) (node (lf 7047159881) (lf 7600896326860307644468) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 855765299705135124) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522847) (lf 999900281875922958) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1384593) (lf 3408225) (lf 7305793440084505690132) (lf 1384593)) (node (lf 16174686377) (lf 1080989262411497479) (lf 15571075176) (lf 16174686377)) (node (lf 62128917192783) (lf 131953878499386) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 1022431476434206768) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 112155286536197) (lf 999887088541499418) (lf 14161207443)) (node (lf 136901614280873) (lf 1117004865827602460) (lf 136901614280873) (lf 136901614280873)) (node (lf 122609976533143) (lf 1135024762163740756) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 6051198665889813790732) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025421) (lf 98965106884660) (lf 14765260832) (lf 33537051025421)) (node (lf 104465954111648) (lf 963872580610506798) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025179297) (lf 9298276031209849946212) (lf 123710025179297) (lf 123710025179297)) (node (lf 1139548161054703836) (lf 990873291411587086) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3288670247) (lf 117656670355540) (lf 14899609648) (lf 3288670247)) (node (lf 13893197963) (lf 8486430114392524308532) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642313) (lf 855766399216762902) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211569) (lf 8560181040999756775438) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 7674539170375017906196) (lf 1597573)) (node (lf 3959808043) (lf 139647037456468) (lf 114361826410556) (lf 3959808043)) (node (lf 130306155323533) (lf 139650057355316) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579047833768) (lf 124809334964250) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42333143965709) (lf 3506539) (lf 999883789738131478) (lf 42333143965709)) (node (lf 33538661834773) (lf 1144046255204073477) (lf 33538661834773) (lf 33538661834773)) (node (lf 132506252353737) (lf 1135019264605585484) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 16845865020) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118207768879251) (lf 131950321729564) (lf 7674701303260138422298) (lf 118207768879251)) (node (lf 9224227824150619963546) (lf 14362001436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103971162662587912732344344) (lf 123159664394326) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 991351) (lf 84671790792716) (lf 991351) (lf 991351))) (node (node (lf 1288063580436086798) (lf 927843786745823290) (lf 8560172045895129923620) (lf 1288063580436086798)) (node (lf 1026930679425286276) (lf 138546787287086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 1022435872064864268) (lf 1859747) (lf 1859747)) (node (lf 3416479) (lf 990876589946519566) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 3260743) (lf 7231862348601457147924) (lf 1155205)) (node (lf 15906250893) (lf 1135024762163740679) (lf 7969930296323065118788) (lf 15906250893)) (node (lf 12322920481182758551566) (lf 9372080995515052818484) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941675) (lf 1044959918857977888) (lf 1941675) (lf 1941675))) (node (node (lf 2214731791) (lf 3408249) (lf 999900282412793878) (lf 2214731791)) (node (lf 134702322458773) (lf 918833285130780700) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 9371981929517390020684) (lf 46734814781461) (lf 46734814781461)) (node (lf 974965) (lf 1044959922079203408) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 9060384814) (lf 6125057710773940551712) (lf 5973155865)) (node (lf 16980091061) (lf 1135030259721961500) (lf 16980091061) (lf 16980091061)) (node (lf 1117015867454455960) (lf 138553498501216) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543863466164280) (lf 7674638245168773726220) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422855203) (lf 1144016568860000314) (lf 103365233573926) (lf 3422855203)) (node (lf 8486466157489772093574) (lf 1117018059967332398) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003056068993060733092) (lf 1044959917650018318) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162383) (lf 6936723447322287325198) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598057) (lf 3408215) (lf 7969822183543728963604) (lf 598057)) (node (lf 34637770711055) (lf 16912539772) (lf 127556637229126) (lf 34637770711055)) (node (lf 122609439662223) (lf 1026922976333430842) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 1022425978204897318) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 3408255) (lf 122060555862038) (lf 11879587985)) (node (lf 11437512784544570687510) (lf 1026922976333217820) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 122610110882003) (lf 136353267253326) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 1859806) (lf 2023651) (lf 2023651))) (node (node (lf 3959644171) (lf 138546786975749) (lf 8560136014899087638560) (lf 3959644171)) (node (lf 12819341489) (lf 837768490630152238) (lf 12819341489) (lf 12819341489)) (node (lf 1144037465621446862) (lf 139654889193596) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1040507) (lf 108861046964236) (lf 1040507) (lf 1040507))) (node (node (lf 8412526037914533249156) (lf 13825064965) (lf 999902483180912688) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 8855274923874838855732) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 1022431474555158548) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 7674692289463813898254) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646761) (lf 3375461) (lf 107762072190996) (lf 1646761)) (node (lf 16174686377) (lf 1135032458745249797) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192721) (lf 8412724206189379584058) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 15235153968) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 113258757996572) (lf 999890387076431898) (lf 1220629)) (node (lf 1116994424494424216) (lf 13825064988) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076798002144061571222) (lf 16107044948) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566549) (lf 7231790286609372577804) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537050976269) (lf 12080685108) (lf 6789149506826970382372) (lf 33537050976269)) (node (lf 13356277955) (lf 1080966172666970158) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 9298276032309361573990) (lf 123709890896033) (lf 123709890896033)) (node (lf 2089087) (lf 5682272792713718054926) (lf 2089087) (lf 2089087))) (node (node (lf 3825541157) (lf 1106004) (lf 103366441533496) (lf 3825541157)) (node (lf 44535388921869) (lf 1080962874132299828) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404901) (lf 124809334931478) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391797) (lf 990910674807488526) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3244349) (lf 84672327663636) (lf 1597575)) (node (lf 12550758563) (lf 1026938369496236037) (lf 14899707964) (lf 12550758563)) (node (lf 130306960629901) (lf 8486529193584326639668) (lf 130306960629901) (lf 130306960629901)) (node (lf 1007725) (lf 16845586458) (lf 1007725) (lf 1007725))) (node (node (lf 13758472331) (lf 3441009) (lf 7674566193072293806102) (lf 13758472331)) (node (lf 33538661720085) (lf 1135043454465704056) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855378520966094717072) (lf 125358016593996) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488242360368) (lf 13154148420) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117657945956486) (lf 138547391594524) (lf 8560145018799807512602) (lf 117657945956486)) (node (lf 33539064504349) (lf 1117010363385823260) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709622509769) (lf 136353804124246) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798679) (lf 7674566187574735667212) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830097) (lf 12482723845) (lf 127554355527716) (lf 2214830097)) (node (lf 56630687948871) (lf 1144031961552699438) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 1044959917515800588) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 6493974567954688507918) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122887) (lf 3408207) (lf 6936723450620822208532) (lf 122887)) (node (lf 846773498378748044) (lf 15301927012) (lf 8560262135479863541828) (lf 846773498378748044)) (node (lf 122609573945547) (lf 8412634134196832010298) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958059) (lf 1022408385884373028) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 3539321) (lf 990895282181341206) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 1008905279020367900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623764) (lf 9372081008709192351820) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974931) (lf 124809335472216) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 376837) (lf 6936768493214165762080) (lf 14563877015)) (node (lf 516155) (lf 1135032458745249820) (lf 516155) (lf 516155)) (node (lf 16913268957) (lf 136354743648356) (lf 16913268957) (lf 16913268957)) (node (lf 136905775456473) (lf 101164465455116) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11476983971) (lf 13691297868) (lf 8560172046994641551398) (lf 11476983971)) (node (lf 5436416071) (lf 1117019159478976558) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 1022399588717477908) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277077) (lf 990883187016384526) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3178841) (lf 7674692292762348781588) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 17046757502) (lf 14899871824) (lf 91277957943849737030778894)) (node (lf 8191291231262545068174) (lf 1144016568389894202) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177933) (lf 138003608813606) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 3539327) (lf 14899396630) (lf 1543675923)) (node (lf 3825639465) (lf 1144016568389681180) (lf 3825639465) (lf 3825639465)) (node (lf 135804653084887) (lf 9298239990318203011150) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 6124958620587021942796) (lf 2056403) (lf 2056403))) (node (node (lf 12483518602) (lf 837768490630152197) (lf 104464342564896) (lf 12483518602)) (node (lf 12819243169) (lf 12080021550) (lf 12819243169) (lf 12819243169)) (node (lf 193520556769360) (lf 9371972933313251541088) (lf 193520556769360) (lf 193520556769360)) (node (lf 2056379) (lf 14765096972) (lf 2056379) (lf 2056379))) (node (node (lf 88859811084653856798556166) (lf 1026933971449659397) (lf 990899681972748336) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 918833285667848244) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 1044959918052671508) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 103363622961166) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1812045835) (lf 3506533) (lf 118757188632596) (lf 1812045835)) (node (lf 3959857203) (lf 1144039658134208519) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461164236816) (lf 8855464078357723643962) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735119) (lf 1022425979412856888) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980732527781374738436) (lf 117656670355484) (lf 96767358402586) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 1117005965339246620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 1080987063388209236) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 999880490532110348) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214813719) (lf 1026919677798285319) (lf 91270471270436) (lf 2214813719)) (node (lf 14161600707) (lf 112155823800366) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 9372081032898448162936) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1720444884832075838) (lf 7305586271203111387150) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 7046897705) (lf 125353386082388) (lf 114361557975096) (lf 7046897705)) (node (lf 12249124496039062568972) (lf 117659824472116) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789404841) (lf 10067140630) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522869) (lf 1044957168870948878) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p36476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22cc3d2805888fb11f4424c84900b1153e31d854f274b09cc358539980b24e640e34ec990f622ec4654eaf827a01e2733d3b30a3524f69d6893d0e9937ee2958078927b051c9d548a9919222a4364454fa7524e946fd86d50d9a153c3a686a925763b2473c86df0daa0124023804b009a380c6dd8e671d5e13e412884cb1279147628e80ff278721843ddc8c30f754f063f7826a8a3b0f1c28e539d80b20264743c7ad0f45218e43188b31cbf1f4c0d5454f8a9e37ee24c84952739153e3a3860d0a9e15b49de80491bf6397c1668e869cbf012c72f454fa73a120c2a7804b00923a3c70182cd1ccd153e3ae80790a4e153a9dfc13f02314ef629593bb893201e29dcc2d711b24ede45d8802a76b1bf4455c8bb11561b223fbc8c90fed1ede46087b6a767218c45987d2a7634e1440b53af8e3e133498785be908f211c3d6c8c30f594eb60a493ab81ae01e29d4c63b274f09cc35653a58daa18ec366860b0d564e8e1ef8748a743036403c539f84e60dc29cec53b1da5153e2a78ed8a737213425f53998fae1e8a9cbd28510014e5628e87a780b21e9c432484990921e929c9c47f2723218c424c8b310911f6645987d8950329f4540807882bf052c03c415d82be00840ae538f84f209dc03c538d8eba1cac345878aa51b1d641a0928ca6ef1c8c9bb5367a6ce1e2a42cc8bb10b1211643a8844a717052c10780db00f14e26413881aa70f20149c2c8a3110d4c363ac834126194e0e3ac8281067e0bf29c0c8d310221dee3ab877b0d820bf29bfd2a911894a963af92a490df232443753118b164c429bec757069a4a329bdc7190cf21de29bcc0cd01594dde08a82daa6eb0e7c2df53738112056a952d2a506251dc632e8770a6e3120c230536f87ce10829b6c3dd00f14dae23485d90d55224e3d38058901722cc405483f814e4002316c62d086e224c464883e901f21ac40753698cbe1aaa9b3c6db06254d963398778912b225431653638d0e1e229b0c11521bd4d7e396878897f31bdc5fc47978f2e231a9a5d34b10b14d760d091728eff1d5c3bf535b80e201d40d853598d0e1e3a439c0a71fc91e6e3cd8872a5fb016497e82e6a6af03ac09053558ce64ae29a9c54124d514c628084ce8a5b14b403a8530a6a31d7c39683510f1913ee1a5934689eb13ec36c84f4a69f1a043ab871d06961dea9a6c1dd23754d2e45d88d8a6930fbc1f6802ca68f1d5c3b187ed268b1d5c38c86790ef54d0e2c585c4a683164c34683af0e5e175a99fc3e726493d367a681772419224610382010b65078e2c9859703c51e7e3cf88910c594cf633092e703c54cee1f583e900594ce6014815aa66f0ccc3358240a66b176c2e05333a6322362998c5950b2e00b2997c71b0ef120ee451883aa65b14e43348772a65723143cf88d325714ca634c9327918e232444e53258cda4b8a991c67326431d5c3bd531fa2be41b40b88f4e838307040f448138b22199c97147eda60a234a3ccc63f0c761fb2218c58b1026205c3cb87990fca220c44a825f086217123f6c32b062510c6218862c8f3b1e743f6531d8b824c6e3f393199176221298bc21704b14c5631f863b065a0c4a989c33925794c461cf85c4a61f221c451885a8f031e049808258a61b0a0417e530b84be18ac21b5309842e0a041825307894e13323bcc7570ef14c1646a88c4a607228c3f453018fd2228c46d411b816202bc010806d02354bfe02581e0820b00dc0748104a5fb20343d3c8990f4d4bee1bb83b2a5f3012c2e481e2858700ec10081b903ad0ae615c86d305854bde025820303c103a607480e70dd14bd61428312a5e700e4382810ca5e31b6c37384f2a5df15c435852ed89ae137c37452eb8072050c03c52d98b960f5c96c52e9809a0df41f383b0a5cf080c1008240a5cb113c1be83b0a5c71d7c10d864aa5c31a3496fc3e70c954b6602592d8a5bb039408252db81ca050c08252d983ca00ac1da44e989da13a437452d787a6110c25152d5809a0f5c03c52d3a2ea1a548b252cf806e4b3a968c35b22894b3e07282b102094b3605192cb8cda0902964c35d06ce47723ebc8c30fad4b1e100804b03720792002c04b0406079a000c009000a000402c83a10f4220ce4608832a58b123403c52c3860a06643e5c81311921f2a3b5c79f118a1daa960c343014e065295fc21b048e090418c808301a6028a95ec75b0cc61c1c3b852bb85e60bd403c52b98eae1c741a68780a56f0f8403c52b5a5661dac462879f1022229c17e86290d914ace30e86230d920bf4958c8ab11762052957c0e302154ab6036852e912f20f4316879b112d4aae27f8560a553235440852a78eae0a0438e8305250e1dea250d2950abd126e24d807109414a963698770a5471d7c10d832b062d4a86335833904894a7e334853ca53b0a14160529b8b2216c294cc2ed05794a5e1ed8748a52b184443652938e024a463ad9290832704540c952918cd61dc2947c757251b1c743be528b8eae4a2a941c75725054a2e3be877f0d6e186c3b252898eae0544941d2830f3e23143b386b70d761df417f928791ae4a164648812a5071d5c40888d305fe1b043be528184fe0bf293fc75b0ee149f6235855ea4f71d6c3358774a4f30f7430b527784820d6c15d52758bb21cda939c281060549c61bb83d10e060e5a308c8d511a5183e30780770c21) (ReplayFast.packedGroup 6 0x1eae45686c88f53229c36440598f5601623d1c7a900b11e863d180588f2b1e8402c400f8f2a003a40dc81b104e237c99053358ce2162c99a42fd8eb20bf2182c75906090bfe3ac82fe86071d6418147638eaa1d8a3b4c7550ed1167e2c4859e8b4316242d045a38b12168aa05c04d28154fde33093f6a77f01249df53f98eba4fe2837c75d20dd4de60239378a753164c9d450438906410a443c65f110d4fce32f93f28a9f1d6c2a753598eba4d623b8c75b0ee14d8e3ae9362a6bf1d749af41c180960702a16c20325f150ae10092fe9123164444852fb809a4bea99bc21b266d4d5e0249356a65b1d6c99654298cfe4cba97ac75f25e94b9602692e4a5b700e496d52d9840e4b6296ec03925b94b3e0a192ce83cb012c0f241e9809607a21dac04d07690ee602683b8876701341d943b1809a0ec21dbc04d076d1e363ae878c8f171d743c5478f8eba1e3a3c4c75d0f111e463ae879083cf012c0f3431b8ebe0c6a051c03701450e062ca8380821700e408541078072041a058c0470161175e2c985d6a55f00e4957411d80920472090c0490241047e024811e815f011c05740ab808e02aa056c0470159042601c81088233012408c410d807204322d9c5910b6516de2c885b68bab164c2ea45d38b26174a2e8c5930ba1075e01d81d6872b00f41ca4393807a0e4a1ccc03d07310e5e01e8396873700f41cd43138ebe0c4a18ac75f06290c5e3af831686331d7c18c45b58b2216d22dcc5910b711dd63ad87748ee71d6c3b9476f8eb61dbaa03c755280d500e3aa9402935700ec4d548858cb622120f1c04b03c549c601e9270a84f195437a9346a84b0d440ae47f1863a0dc23c9c793001d1e9602c87a511661fc41355423866a0dc2a10c0ab01160234325541fa1f244f40c08fc2a83b4734a0dc6952385506680181812269505e28390d486ff0ed42ca837f0dd150563218221043e1ba4a09c4ad095e00b2a08d159242e157490c451d826200d428e540f887e15a424e540d8cf21702a05c43d06fa0ecaa04c6cf0dae1d22a03c75918e54c0634080a725724c0412f54058e0618143a454038eae355aa00c04d09e94ffe2cb864303ae090a9fec5890b16359a9fbc27510dd4a5e7f48251237916c638192970b6144e639484f70da21d325e0c6810cf22f023a9d1610b3644e23a8c7510d961d4a9f6cdfb0b093d2e7a5906902e2456a6fdc5291bf53c4e0b281711e254f7609f813d0e994f5e29384f8a0871a241f384629eb742040b88f5a9357018400e81d692d343b4851818b1f4d231e00c801b02b5221e34484830d6121be344848b0d61200e17682b88ed7206c41393d68ecb1d543b545c58c2221da02dc03900764f5402d41e18b1619f439093dc80b7153c5298765007a22149ef85c527f2016c494897d12c2264432a86f5042e078202dc54f0b8a294c9ef805a83c30d14821405ba7f21d943aa803d110a016c4a489a914fa09cc9e283450d024f8c2ec928114d2205c2c587191146221c9ee405b8df24fe43b2803700b6005401d80690caa07848548803125625744a5827304860d0433c82151f59200e3b28803067a0d2c4db480380b601a400a81e121521d9401b803b100520462b287e990de231a2e2ca530eca4f7c3aa803d110a016c00a80690676078485485c5125225f44b089810b12195410b828105fa0774390867d102e10c445187e912d1171652993df0b891fa63f488870d1209649fb85c08b8b016c034801503c242a419d87650eaa00f444285c5129226a4534928104e6162c0ee87210cfa205c9e288a30bb2221c2e045c584fa1be419d87650eaa00dc01d86550b8a24ac1398243042a2042401c80304e6090c10a86810caa1be47d689aaa7bb07742e049aba68e26aa2e2c05b00d200540f090a90eca019400880ab0b8942be0ee90ae8b8b195437c833b0eaa4f74009806700b6046432a86f906761d5401d89ab03ba1c8433e85c4a7bf00dc01d831d270309cc12450438d023eb63aa938089b71b4426d874c91a723544699344900700f444293df14f91d9601d803727f517167d6876504fa162446688cb114622ec44388030b8a170416a839d0bb2166c14e9042a2f31bd432a91378eaa1d92854c59327d93eb68bc90a91f5a0d640c29136a7f709cc10d8242a7f31c9483753f78bb2098435653f5a326419c14e91f6a7e700dc01e849108554fc616a93b711954fbe0b58e048ecf1d543b35281842e4a02857c115073e42ba9f6c5fd0e4e4ea29f5c1d927d3098412c53e7a0663c9c0b590f0a7cb1a2424386b0a7c717f49f0c6850d594e063b29305a60a4e02421c8a310853c6e7868f1b02d64392786c16502e23c329efc6550df21d544db895d27bb085c13f881185fa1dae3b588108a3b12e428e44d989b21ba29edc28f0dd14f663ac8217067a0bf29ebc8df26894f5617693d3866a0ae29e8c63f0d614f3e9818816a5634ac436453cd8a8e160a98ec67d0e42077498e825c8fc723543f153cb83da3982743c0591d0e02729e4c03d248d4f1e34484870d5541be343878aa08700e401e904320de16f483a53c5806e00ec356863f04854e9e34393a6a7531a142e953a58e5214843a448858b224e92420c885117621029d2c7030c0a16c22a7c54f006e00ec9d48647274a1aa4121487d914621f29d2c63b27494ece33c85bea757)) (q (ReplayFast.packedGroup 6 0x553646c92b8aa97551c1768d450ea219e42ec92b911b64e140f08ba6a96b1c0ca5a55498d022ef2aa3c7272a615516a9592b8aa8354dc29f85670a8e35446a78cd52a76235c3cb92852a822caaa62d523115635142c494c51a795506aa2862319ee5504637832327055516a4c8c112a8635343768762aa871ca4a9854998df25262aa0c6f72a7f1d9c3b19519063a193432a8c111a7a0a1410d870b24ef075493b8312aa7719fc95c54c58e065312a9bc53f0a92152c6a78d1d19aa0454a9b953aaa7b1c94a98553b98de0a0419f8b2b0646054417f88190f9a06640538ba6aa6f1c8c08a8cd506a24e346a2867b073e54dc9a1888910ba1354a9cc4a719ed54de1a8938d1a8a07745d35535822a54ce28184ceaa0f0a04a8355318e0a0bb43a6552f822a0e7c26a552d83aa16caa95d33303c154a639785d2aa4f1c84a92c1dd03c24e1e9c382d4aa47162c39088aaaa430a1418a551f867e322aa8ec221062d546e2ec85d2aa330c9437c8766aa2f029c341825aaa2b207c3de80fcaa2704849ab80ed062954463d488c4aa1f0a049bb550d80ee01cc29b550b83ba46f2a54d4a9099d542608a87230a63129c298550784fa2f5a94cc705253154163248244aa0704fc08f5501aa0230cc18f8c88aa030c941918bd6a9ff0f9c2a854fd840a079aa7dc06f00e606c2a7cc62f0c6e2322a7bc6cb0da61e2ca7ac63f062553ce0a381b100de0bdaa78c06d094953be0a882fea9db0a1415e54eb86120572a74c13b0231539e3dd87a0a9cb0754a71c6670b7153860368536a9bf0d44a6754dd8cca0e5a461c3471185536e10d8312a9b30a1437454d790a221ec45584bf052a1ce2424c3cd03fe11ee424847aa9ab235c3cb8762a9a7195437a8762a9a3022c05854cf8436531aa66c1cd048152ce39394b2a9971f1c0bd54c9865a4a42a63c32925e953162fc8748a9870dec1c954c18e561a2c3c454bf85da1d2a9a5d34b099d52f61ce84cca97717641ce85d0a96717e4448c5d10baa18bc44894b2a973176427f8734a96f1fb489b54b58e4e17e43a4874b09fe0bcc266839d0ba2175431794b3a5fe06e42d954b186ee0ec2a21d443119d52be89b937f05fd52b60a8944ea957029c7e954a990ba229aa32c53928c9529e345872b07aa0f8c2e854a58d161cac2eb85d1040e1862a51c5290c021d22a50c17f2191527e10392fea93b12e4843549b864a03ec8315499864a44daa4bc6f728ad52561c4882500b1524e33187070edd52461ea83d70e91523e9688460a91b215445a45b18c0e16c2a45c66507224a6aa44c2dd057551a63319468a90f022405554858f2e22daa41c44724a95206075947f827a0462a3ec029076551ee1098612a8f31bbc2ee8736a8ef19aca2c54758fe61e8aa39c143021151c60118158a8df0224058546d81d20422134c7a30fe609a2a35c5dd27ff195c9ff533d83aa0aea937d33d24dd51a6383929aa8cf1ca403985270ea250343a654658cd21dba9bcc08926f1518e04480aca8c312041f3845ca8bf1c943c4545d89fe1d42a2dc4bb10a621faa2cc33924fd515e32c8762a89f085ca275455865a4af2a29c60f0bba49baa28c50324cd513e191913726fe0c02a26c0cf015d512e334927ea8931a3c9af544781b206c2a22c4dd0a69510e3cd855ea8831a3c2a58788a87f44cc0bf90dea87b029c7fe543b9f56061c7c4543983360dbaa1bc2110c254d9e1389366a86b0ecca19c029023150c60758118a85f1bc42858734a84313d427984af0231503e108940d8e06184a9ffc3870b394fee2838734a7af085c18253bd8422185a9d9c18522e54ebe39293818d1e1e229bac0cd015d117e31e845ea6cf09b403c51c5a38a16f4928533da40e1ccc933531d86ee0ed2984c5dd0e694c06281873488631a0c2184e87805e3a1a3c0c7570f014afe3af92bea5871d6496152b58eaa4ad2968c04728414b362c893fea567162c9d752a7892e4ef2944c04b267904160a08104a50300dc966461f8c3e4aca939c349260116c62c885b09e1b162c98e48d58e3e4dd2464c75d26cd230e191928891830d0495348bb880a503a45cc58b2819136e36c84da916705cc78648b18eb24a02457c58b276522b63309380914719849fd48a18e524f5a08dc0490235226619e930891030d7496845c38b16170a180c759060116762c4859c81fb00c407e45bf8b1616fa0e4c0330391071e01981c6871700d41c54389806a0e221c6c035071902660178098813700bc04d409d805e0272080c031020102a601f80a883bf010c0ef41038062040a0e5c033039503fe01880fe90f31d6493943a3808a0e8a1d0c04507410e9602283a48efb1d5c3be45c18b161702427c8c9109d21d646488788f5323543d4485591aa220241bc8d510a9003e44c800e8fb722643ed47b191321ec2416c899106d209e459882c8f7b22cc3de4807904e201a3ffc8270ffd1f3e41387ce8f93209c3e4485d90ea2172429c87510a520f643a883c8f9b21d43e647c790ea1f1a44ac8a31129223e45188a090f722ec45c47f991761fe2428c8bb10a120c645d887a904b20944184869904a21a2425c825109520e6412883890d721ac447482390d6208a3f9c86b0fe51f8643587e08fbb21ac3ee482b918620aa40ec8c310391e4e46087928fbf23043ef46c991621b22453c8af0d91) (q (ReplayFast.packedGroup 6 0x22dab4ac3390cd61dcab49d3210c4e0bf225ac7f910f622ac15184b50e715a4639b968f90f6227ab46c5f70d0a1aaab45c68726bd5a2639984baad0f1524a605685ab764c82b41c54b29815a062a593aeacff16741fd967d907a21fa14ac2950f5159ee1ee839aacf317e43a75677873e4acab3ac6692ad959ce120824704e2028ab38c48126dd59be1068612acdb0d340c9548991b6236443e887b0b3e1cdc0e19488acd71b6c15d56618ca21da2b2fd65f11b54cf6142929d0576050c083527783aa199c1204aaf8ca24cf455796610ed21d8c18e86eb0dda1bd45b28b79176e0a1410d866724ed59a643a889cabab575446c56678bce167cb318736accb179c2ce4b658dda1be45b24aafa67a19443b186ed155d598e43a88b6ab0321f4ac0533da67a1944b268b6d2cc22aaa0e6c249048a073410e802cacc30c8c3b4565f911e1a6299ec6512c9a1da43b186eb0dea1be45c98b5b050a0c74176933cacbb19443b1565b8df20c8489b5659a52a1de2b2bc6512cab1be43b156538cda1082b28c5bd24d9593e239855eaa5b199ca9654158ebe5052b26c6f70ec5592e0f081dd100f222c40382daac934efc07680ef2825591e06c85790361504e3a0873f0dd1045e0138021022e504ab22c0e92c65590e14e81c6aa6f0ed41d892e92a6d590608e963f81de03b4374563d81020324055563b8972037c080442b8c5e18f42124423885618d4211441f883e102c32556398516087c18c5637901e1f02b1ac3bd06ea03fcb0b8388ac67050408356318b7a077ab17c6670b6558b609e820505ed4b7e1cb83930cca4b7a2d2c5a5081e0e52b15c6370c92109aa38c02728e158a60b880fe90c7015c02a805110c6145a232c4b906ea0e2222fc45f08c9589e3458790ac4b157493347b5871220943da562380e614d2934c0db094947168e29268ac431054252561f81aa128ab0ec4070949586e1eb83b6ac3318bc31e8426ac2f20943e1561580ee01bc25156138bb60e2ab08c7470c2d583e07593bea6531944994560d87864eaab05c6350c92090220bc7090ee9101e20384170c9558260fb8033008204a4449560784260f8c3a38618ac0b007c03c56038822035401280a2ac034e143d555ff8b5a0e5aafec0f10dd157ee06f80feabf306f40eb42b7841a009c07482b72bef16ac0eb55f58b5a1862af9c0fd000e0262af8c0e5020d57be3a382f6abdb148408e55eb81c205ac07f55e9888613bc1d855e78106028aaf2c08f02b5578e3ee87c0815301f405455e181020324056477b8c224aa43bd55df912a205c46d877a8d7b1af436295dda642576e94382fcabb3021406a80a2abaf08240eb5329a6521d8a9a4d3492a6d4db601e936c9ba700c401a8dd2abab21ec39b55d3894e33eaae8c61b26414ac695888b0ab9f1d5c6aa55cd8f5222d2ae5c28125695726764859cab8f1b0417e55c5817202dc8a055c3818a02ec7cf55c187963adaadfd4850ecd504ea0984f6ab7b1b6c37384f6a89f1954a27531d87a24c72addc87b11b156e60da81c6ab6f1c74aaf55b5828a0432ad9c21b062d56c60a4852f00e206c2ad7c32d28ee086cad6c6d3063156ae1468318ab5304ec08f55a7a41e0d748fb559f819602baa9bc68d0c954836041815a99474834ad395371aa256a467b8d1d094e1c6c19692bd1a7a1d5c651957b174d328e29c8ca319ee0e1c32b86fb0b12236c46c887d10a222ac2d184c304f609f40e180f71822567c16055a9a41a569c29c8cf72a6e35442a38cd50cfe56a446d92b8ab53328c19692bd1a7a0e1c32b86fb10fa168c0e1959f28ed569e90695371aa22cac69981a1065a1c74ad38d4d174e55ec46e879b0ac2142c67b55a78e02569694f927ea41b48346a755a38d024c82a9bd4f92a6d3e860c58fa0ab431fe4151558981f60a8a675cb1d19d603ec60245318a025624298559f94921b4c3b692beab3b1bb43b3559b894e54d2accc315062e1b6c31f878aab2f195cab255958f621efaac9c0fb0985563e449958eab231c443be44b181e612c4012815aab1f219428c558d8e021d22ac5c0eb023956262b0883710d9561e13e82d6988331342358c40ab0b18fc18d55838e22557a3c0c6810f0156060e1859eaaff1a3439783af0ba155f607d8b4eaaf70d3c3be5579864222c2abbc32b29b555d637b8766aae71c2493f54f986a20cb4a7b94f924fd55c638988aaaadf035c0d8556d8e120cdc93f556b8c460c0aab4c32306422b12ab3c623226d55961c385a2aac707541605415850a505497a430b86161ba2ab0c1dd26ed55569a4864a8d93201c36454c58e164cf2906d4c516564834aaa8d50aabf1d8c3f6877caaab0d3438e8b2b19ee150c37b877d11ae1e5ca8c87630ece30443268655063a555469e555b848e106c2dc520d86a2556c906955d86922e9a906c35106564832aadc325299e3042aacd4150631555e2909542a9eb1e343c786db29e9555638581d50b72086c20d8246aaa71994385929aa9671c0ca5955518bb20782427c84f10ad1e661a8878d0f1e1b6c3cc554b8e4a1e32aa0c081005954e60538f0caa6716b430954c59a9e5504a9b94030a7e159c6a88d1d069a1c7408a94c51a9a1df446c885919ee129ca9954c59656552c608827d0df25544a9c871d2a9e53143938d44aaa3232c46c94990c364ae2aa7c6792a46) (ReplayFast.packedGroup 6 0x32405157a1841a4b52bcfc68f0f1d5e761ef85790a695e6e0419280aeeb0394bba560d808a5832bccc013003601e2bcbc1bd051d5e56008801900f10ace074810685530acc15486e8abe71eb4af95637ac6e040a1cac3df01b212721bcc37907295e4e454888326855e4608492f301d15e3e394872707695e3615481d6af17084c30a57898d1a174a043c2af28e5021604280870c955e1e270958aaec70f7c09f84e10a5d57fe1ee95fe95af00c4bb14ac195ae2b041908b3e84eb198413a558b827e562a226c03701a201e2220c441089a192abc2c3bd06ea0e841c4882b10695e0e3478790a8931bb489b53c78a9a512222cc65b278d114622884590c955e0603980750b96185aafac3dd2be95dfe2b581b0aefb16ac161577b827e138408e577980e201bc1cb802b03ad5dde07f93c30a2d5dd60a28106a55b01c4956482d88ae518a001c82d1126000c1d052b787a2115ca584eeb81b64ada15ac2b52e1122ce4598eeb02d23bcabb9c7090e0e075aa2cc66b0d9e51626c8cd9102ea05a46c34dfd899637f2bb8c87511055dbe0449330aedb38542ae8e10aed3190cbb44e7b8aba3a0a6e6cdcd1c8639ec14f8dcaaed702dc6d75769848e5d7412257679b8604c4718409d87f2030404e5753853604bc07e53cb82960f7c29b4c238b22164c60f8c230bbe3082725d7532796392abb2c135025a3762bb1c8930f7e03fa705c0810155364670581671b215d8601d8037048d20364498733101a0b9abafc07f01315d762c885972bad5d6e0a28536aeb3031c05c8dae986304e40718106985730c46154dcdaeb2373414c8dc4aeb30a6c14e8e44aeaf033c0409755882a028aba9c1f903e638faba8c1b527315d3eba7817302d23702ba7cdcd02ca382aba6c0bd018a3652ba5d3ab0f421ebcaf9c7bb2be533b620d839899cf339c6764dd1806200d46e8573dae7a36440b88dccae7b05ccb9e5749834e33a2ba3c01900ba028aba2c2412e870ac4b9457419d6e1574761573fa5ce0792b9ec1751b0539d6b4786989c9f393c73a81ef1cc1393e0fe81f31c9d5c561ea9714ae7738d4760ceb50aba3b02b9ccdd90aba375ab9bc14b07aa14da6dfcdd5099636fab9ac16501c21472b99cedb168716442c98b42ae630504086572f85fe5cb60bc87c710312d2e072810a96872d2c5a1972b8bbe179c59c4c318bb630c2b94c5910b2e5bfa6b0cd5b1ab2179c6b04d5b8bba177c6ad5727a5521fd2b92c021014538ae2cd8e2a9be301140208df099d3030c3d24ce78b22164c67485dd19cd5c8e36b86e30b26165427c84f708860ecab90cedb1d8e1ccc7464b438b22164c5a185dd16755c7e2c885972e3b08340eb571b9d4212e476357198896578213ac2750d615c5e2c88595072d5c562c9859509ba0ed2b89c25104d15c467638ebb0aba38eab87c40d07b20e52b86c26f04261ab2b85c2cd1bcd5bee01c96fa969716442c98b3d967a2d2c2ed8b44ae13050c086570791ae4a1417f476b868a1dac45857059b3205c46ed562181aa5882b81d47504cd5c0606a849ca7471b5c36783e12745524636b86cf29215bfe10581d69bf33aa476084cb1bf15bee0728083266154b62c8859324e301d4039861294eb36840b88de294170f8435489fd81b6128a4c4c6730e224c824bfc70b2a59139602084e51f111e9e3d385168b9f0f041ba84b90746146441688648b9b199c94d45af86ee0e5a272c0451fe25bec2728075023d13962e78ff9008a3fc40218fc325b2400c09084e5008a3fc4014802701c60ed47ba85cd0b5e1c2c1cb8fed0972282c4fe87330b363f4c1598fb28b5f13940218fc32c5a3f4c3998a0b131212e414e8fed1f6616bc1cb45cd808a3fc40218fc30b9a1b2c38292710e065bc47f68fb30972166c4fe45cf808a3fc40218fc325b2400c272813f07aa047429980e30e0a49c43a287031eea3fb47e982c31f660a742cd897e89cb010c7e180451fe236ec6dc8a75027e13941ea811d005258fc2e783b4adfb58fc08c4a7594ea01147f896fb89de4002b7cc7d10f7603f253ac0431f8601147f88a750b9e36e46dd96f7ac7e048253acff900863f0c0228ff1263a3fb4b7b92c725b23ecc2db90030b3627f4510850314e95bde96c96f7027a1d42b7bc11d25b2009c3a896f5840a0792b79c0e302720472b78c1d7058608342e956ef8516087c18956ed8bae527c2e856eb8b72083494d56e98cda091ab73c14525b959963779664adcb1c94b5356e381b2036c1b656e181a6036c21256598a161c44b2c8560adbf032ca4356dd8d4e1a9432556db86a24d62b6cc6b306ce1d42b6bd2bb00f218343a856d58a861602b69c11909e95b463979414ad9f1a142fe86aaad9b09cc9f156cb8d0e5a9ab64c65d2ae70cc4ab956c7a96e1de2952c21b25491ad69c786b38d6a18bc35956c58cbe124435548d58b162352b61c35120de5b0636d9576ad7f1d8cb5ed4850e695aee396878cad730ebcabf96ad09fa175c9df82072d6f009c97f56b5827a047ab59c85511895ac60368118ad5f0d44aa556ad875e1cbc2794e5fa756397ab55c66704895aa6a6a9428a93b179c39a52e18b264b82922d245293a499ab53c3510f155a9646c887b0e695a8e19a82baad43598c2cf569f8f5e0262b4ec0bf04ce02643d687eead37598c39a5699851203a416056978fee)))) (q (q (ReplayFast.packedGroup 6 0x58e0148162a29357f40b150fb8e16558a825c72f27510ffe1f283fe9e6b412c87d816b1e693d168308f4502e2454a85bc17722a53f3e8a48fcf216d635e0a195f0b1ab086c14298d3865e0c62c55c1dd315563462ef86989af7177c7864d759af635ac2ee8d74883b179c6bb44098812107432558cf81061092b33c64f2ccd633604280a2b19759cc0418246b1931ea443b58c78c5e18f421058c587b60e5ac61c7270ba542fe7ec9153030a42fa99cc0252671630602c884b08f162fe38185f9296616cc2db83d106ee19941c958bd96a62c8cc5dc7150a061ce2c5cc145021162de02683ad0059498e281926290ab215444d548f8c7e190c324948eb16b57f40ad58b3adda18f41c0557daafa30d2c58d2f1277e13f2c57c28b31060c6ac56c3932dd75bac30b929ab1571c4c33885df0b82523439b51e9a70a4d0a8efd1e9209a12e48ef58a98e1251daac0c5e70dde193cb2f898904c2236cac08240b14f09ccc52c6610d61628e10b828103ba0b5412c93eba6062012357c6850d5e4fac9d4566b8d9659aaa66c21929996286a3780b101160c62c4fc1811fbd04e6b5a811f02720af2c4ec6550dea167ac4dc02d009a614a962c4932589626689b937f2705625e330989584360902c49d8832c716246aea8988b11f197483786cb24fd62361098618acbf19cc32789890bce597ac45c7250f154e1e0ee9387311317740f058878fda4df2c42c6fd0bce61a20cac681014e065499055d78cda5ba4aeb8244b107008c013815ab1031dcc93d987f8c5e61f6365878ab0f751dc365866b0d0e4d8c13985690d615a46b488698b0f3008c10c9672a54b19ac95258778bce61d61a5986930e756ec4c454b7a96e4c829ddc497277561c614c9136b0df596c9bf9578b0db176c0f0586b84fe0c7ca77586985c2619e38b8736af27162cbc9561d81aa58729a4c593269155663af9558b0cb1944c2858638ca2613aaadc6652ab561863699576ac0b00f4b0253c382624f0a001c045000554d63919534aa9f1d5caa7437f809a0dfa986c71d2619592e03695f08b9f04c42e7411780ce045a35ec7212c95189631286bcab371c8cacd546780ea519a966c6312599614e3459852b0bf19cc3bf53a180924e82c03c20f300d4be610392f8ae1b1984b865629825a58a2b23c1412c8d11961e08464ac7704acb1d563183e658c2b21c1f72c8558461099610a9471c9ca5154798e2651e2c2ec3db0a655f4610697d0b0b7112ca26582f841a60ba2d2c3e10b4911161eb8444b03f0f84c0f55f7841a57dabcec1492f395e36105978caec715b4bb155f5841a57d2af7c2132bdd5f2610397c8872b15e41ca55b983da56e2b32c64f2cc95da6318976891ab19ec46a585981da4efab46c65b2d1957a61e995e8815302d405455c581765712ae1c0c72b8522e638c88b8915f1c6445748998eb22262c2bc1412be1139601f84e48b5f0f442d7585587b65c5ab13c72b2c4d539638594e4a9630f44a58540b87a6502a2a7c6330a9d4bee1e892faa61b0d0440d930cb0a71cacb764fcf830a3f3ac28d4d50efd6076144981cb09f52dc3bf577782625ddac26d38911a21d9ac25c72526c56126bdb85d091930d4446458478c36188caee5845814e1a0c1a7932111b64c0c421825f0c5610eac21c3e30a6d057e107815eb0830f84354983f84221862c1ec8a910020b5215ac143056960ee1ef8532b0730f4c22183b6afa30f74be842b5856a0acac1bc04102564eaac1ac1f30b3606d40e458338e0616cac18c0cf0896518ac17c5ad03ad581624884992c0a0e4ac16c137275560ae066948688cf18fc3248466b0531eb4bf8582781aa1054af35825803e0e5ac11c62f0c7e0902775c2111dd5023e048808f0c95608606c84a4888b171c22283b2b03f1aa49de57e181aa5f82c0ec287005950ae0dc942ab0371a241f3865f0c956066b9382a2a74304ec9d0539785020b6c9cb82fcb02f1cb483754d98ebe5362c0ac65f2086604e06692d0b0230f941fd580f8e025192c06d49904fa5442279c6d10db21d3226dc4f50e52136c279580b8b2a164c37186d709e660261e983b2b00f082c1b1823eb00b162c338879eacdb51bc7ba47cf8f9e59b2c01c28506524a623e7c7cf11be4ae2c00c5fd0ea15376a6e8426affb233443e85a2832b5ff40ca57ff8196518abfec7cd11b95fee23780a71fe95fe6328965a8127087404957f7842e2302afdc1252bf55fd6277811c90cb224c432851aafe7031472f578987625e241da55fd81e657f2bf8c07d016a026abf7c2290c955fb600681c8afd7101c05157e987aa01e26adcd5b1a895f9e0659798afcb011472f53c381fe4f0c28c57e390720162bf0c41101455f7e2b5815d06a2154abaac0d52ea95f7622580cf01595f6e3d7809b07e60e4abecc5752faf052429b424987c65f4a11fc23f0c6e0922beac29102015f4e0a4844cafa316b430a57cf8b760792be6c1712f9706acaf987d0adf35be40d555ef829657babe4c5cb03c95f1e0b597b0af8b0f741cb57c387ae0ed2be0c5cd03ad5efe06897bd8836028abddc14b0e8e0f8c2994e679cce06aabdcc0d101455ede1bb83d107255ed61ed852eaf6703041fc809aaf6301fc04d57af8e5a1534bc157ad877e0e82bd5c21300f15ea61fc9634af4f181432d86acaf4b1f440d557a38102) (ReplayFast.packedGroup 6 0x1a14cc085f70e5e4bdc9d459438e5e6562a55c2e12955556e00d955ab0c36184a6958e181da0482c56c6610d591d963b282fcaae71bc41c39572a51f566c42c928eacd3179cb3458638ce6618ac30c7ed2af560f61908624a67b029c21c511f8de26382198d11f0656447c19894f9267a34dabf1c58b03ba0d24c1e533da23e0cc4a7c853f2aee1b6c837828d0da6533c951821b0e624ce40ad808301224cf4317868f0d160914123826d04e257e4bf198ad00ea4d6c17b836aafc718bcbf1533da23e0cc4abb86db20de1b94a678813264a1bc465588cb10f64cf2bf1d61908520f64251555b80be042299ecc0b1a6662146974331866234e23bac2850582039499e43318662447cca1832d0e626694335957730c209ec3ba97e30a7a19ac3ba821b2ab634cc0e199910de223643fc8c0b164a0b8407d82a4afc7447c39899a52aee09ec69997e333210cc688f8331328554462c4951129a56596170827d064a5622ca1d11f0a7e2c94a678c0b05c2650a5d7d57b13122ebac92c14703615686ad088cab21709ccc4b511fb2164c4c88f55638a061bc4c924891a5365edc448511faac66594cd38c690e6234e46978b25271a179c307815d067e054488f58c9b19263bacb2cc693216659418e83370c4a302acb2d90b257a31a4140956306822624bf1d9851a5d558ecd38d32a9131c24a44462585c20d0414087110eb2653c31284b4a4f35394ab1897f03aa49e4012806f04226592bd6d7e32f59306e60d99a9183166ae59a8b33335366144c459a78e62642ccd2c65d2ada0ce4139836d06d2051c17b970d8416608cb8659a383ba20549db82d4aacb09ccab2594d894e345ac85d94d067e31a243cd90b10f166862419368a3d347a442d5567a50a1e5cab382fcb33f22649d881e0b2eb0c8ccba94bab33b0c8c95a59818cb66602ccdc3e1093966663399864b32f085c3cf590d8d121ac2b4dc28118d1599637885e7321955ce2f3969b2cc90cc619892f50c6e55caa35c6f128d54c6e98d825eb32b081c0f3599383ba640acc8c71126c94cbe339932eb31f09cc44359318de2129cc98598d8b26183c76d598ba0ce2d2c8895927894e649abdcc0832f71662613f82a6b24b1ea442688b53249661e33f9706a7371c549cd55dd868a1a0410b95dcae0f05441a3970726414e6e37884a70a061ea49cd42938bce193c38886f111b62364cc2887d10f6167c1498736b30b179c2c487110eae1bc446d88d910fa21ecc8688aaaacb195cab293ff03861764c1186acb30719743b959818bee1ab23cfc68307ca1e7acbfc78b0f1a1a3c2a8597d84e60db2cbdc63f048965e64658851097d5746ae88762b2ef0e3c1c05975918a18449549692b2e719fc3bc56ad8bba22e2a5cd57f29725ab2cb8c661048965be33c9342b2db0d14ad1596b814e3dc26acc5e71ab152ee1918766899b1c5428184a710b221ec26694bb260165a60538fe0b09b0c84c265967868661bacb2c0a3047d4a3e46c928eb2c74864910873323ed658638385b2b2bf1cb437442ab85561ba2caec03b00720b02cadc3af0e5e1a34b765959875e5bb2cabc6db0f2161263429848b2ab1cbcaac45c593121714c7758498bee612494d5953a10a499425c9242b2a30754c1146c58eb24a1436250d5a2d243540bf912ab29f205446c96928c4b18a4312594d8a7e48bac26d84d1161652e90c92130972419aca4c3db0a6d651e27b84f5095a0ecac0ad815110d65167fc818521a9650e07d92052e124212ca0d16f210a05c47af5727ae4e61aac8fc483323d1b1636288a8b27f197c2419152b27b1cac9d4515b9fc643140c2915ab277120cc9cc3e708490e6e1ec839a99571d8ca6986591955452604791489e1305dc7845937b16e5bb2c9ad8dd085164ce34585d0b2631c54ae69300b25f0f6c1cd4897912e604245ec50b0de263bc2f3945b10fa1afc45e8734b25b00f401d85b8a8b71bc41c3945b31dd64ae13081c3266d64a606592d0af270e7cbc94e758cee39d2c70c4a731c15a269ff83872d1155c62c59570b24f140cc92d3013227644c25d59238ece64863ff88d0b23f0f9c344865f08ba410c2d78425013e028405552b585021bdc95a58e58dee1d5425398e48d8b18a436282fca56b129c95a591d82a22cc2c8dc075093d64662cd838aabdb14acaf65917879a4eaa866c5db219964561c39810932303ec4c859138bb20e0c94d5911878e2192c87c18b1ff54ad639192b4b21b1cd42599664b217059425f5909809601342eb59078c92090ac80d9011291634633898d0ab971c5cae5590592fe31fa25ac71704fa12d2423c84708f1640e33885df0e261702c80c6670b6963fe07080fcb1fb00c401a84c2b1f7177c3898736b1f319d434c58e58b166392c7bc06d2e4963d6074810aa7b700a401593daa2cf12e48b358f38976214c45358f187e2192a980c6f1260162ee37898bab1df0e1cb3258ed81060582980c715260163ae03a80730c3163a632785e70d2d639e2368696acd35994b348696ace70754ab180252ce5639638f88aa9ceb193c2f38e753109546e981888f04b21a640ec951ab1c71a2c39585d2b1c3140c25f53cfa79e545a25ac6f10969637e1ed8392b1bb18d43248246b1b700ec01b823eb1b305445974163804a058a1fac3f50985558ea72897f07ba0e4a8a9c3e7084d)) (q (ReplayFast.packedGroup 6 0x664c10b81dd263567061c185d928d156fe38b82e1064256fc39c59bf8e720b8461b53d985024f62cdec76328ae194465c59138f5222dc4269913285d66ee613986117d522462ec85df1122352acdac6f10bce618465c59b1986a309cae6c5892b9a5272b45c5492d1566b610b82fcb1d319d423798e8b0f30f4cca35673b152304293cc73103aa25fca72967324f261e42ec97b70c7e1cdcb7682dd2cd566ae10c92feb123045467757f78d121182312c6730d2d06d60da862517566364bfb47dd8cb2195457441b5b1221f7419186ed036a0d0438b95d1160e142c39a85d912fe2c9c32a955eb1231f7419083231579574645b88b50f2e1844ae8569388d2157aaaac6892aa952261a099989a03010c02082da83931bb4ccc41b58682072431281b505f25a4c68086ed3372618a680c62519f507266808625036a0be4b498cf1039218940da83410e2e66c4cda863f0cde1a1499088db270a62443ee83230642522455c5891992e342c5cb8273092262440f041c987e618940da99b10cb633ec3ee832306422ae40ea81c89a0366ac31281b505f25a4ccd699b1337666d468059bb86821c5c33786852642236c9c299b70fba66e61918b06b36f342cc448b96b36b1894cda87dd064666cc57159b5992e66ce24898a6b35718940da82f92d2666aacd7c2730cc24f92cd5c625335a66bc680cd0133562c22cd8cd0f33562c3acd7c6570b1218941a08717335e1f741918b0f04e619849f28af50cfe0f9499088db112a2aaacd7c6570b12343c139866127ca331433f83e52642236c44a8b96b35b341458599ab86461f72cd4c63d085122563ac8681042e2252cd3c6f330d1669629e99828c4b06d495e8625334a62a41a0898911b221ec679988517e96696c548341050266a44c488d90ff206d495e8c0d32ca2c9a312d9a519ee62a46088625063e2caacd2c7770e620be41a999a4b29f06842398562a93b1bbca4e55d98cfe5962ab2c1151a414a3617593ba8fc319840e441df8b121dc4375865d265a4af43ac87e115ca09cc43b865703be2ab4ccb8af6839309cc11f982303911f86593956515c9072612095d9314d06d618e87dd06721f8418e834105021c5cca7887b276e1fe4aee99a705c21bccc3482a305420b5c16a81f3036a1f04afd928d30d506d60da81c88fc30cd460a47dd8e2e1bb4cb041df8cba4f920e4c7e10fba077ca3c81c8a51b4e2446f928cb3431a24cd059a7866a0ce418e86f1334e189460a59a78e2e6582cbac67f264165963788281334d658614083412ee16546c85814b0afd2d9e18f8b66b24f01bc03682f6b21715fcc1d8580b1e7088c118864ab19305bc79358918bb21acab55c35306d15a4e198969318e662441a68bd30e2e1bc4b558c6f04e619849f28c470cfe4c8446c88d710f61e5cc3494570bb262f461d589198e6624463787170de22dc4abd88d70f2e515c61d849129a631ac1399951314d62461a696aab07b4bdc1b856938e2e1bc4140834131225a4cc1e9975157962f624886b2ad273054170834105021bc45d59693165d624638b83310de26244c648281068265d4c5e82730cc24f9457b867f2642236c46b93850f2e515c57284910d66629c55685d90d0a078459458c986821ddc597815102ba0d4c890589186821bc4ccc8341050266a43788d410e1616441a087770e2e25fc0ea85d931220b74a62966b05721b84b22835306d532ae6908cab182962f6cba8b2ab0c316241c398f2afef1a04bfb5819869a4a3ab55c6f133310a0e2c782830f515a6e378873115960b84c5e5663b1de598cc42558784365aaaa27c72f09ed44363858d398de2649a5b0c2e12b0d2cce378858931912afe43d86f10b122cca198c331157e2d841a88d3896c3513c5b086632d352d865928c6916c20cd4886544fb0c2513a94fc337253d2d86140833106761bc45b08c0b05c25a4e07d831f303222c294fc7092ada4a7c93d544f8de20cc419d8b2518d22e8469b8d2f02a2513ab32c0f705715226139927698371bc4cb24be5842e1d925b0c33106761bc45b98b6105025a4a5d7c6550ec92cceb3288aa957f2f943358be532160cb495e8b3318360cc419d8baf157d306e5f2990b065a624c3b899832ada14f410d82732b5e575c12098272bee1aca5d7c27d18152afe60d8be532160cb455f80fb05c20cc438b833b0de22ebc46c87f9276e0a9416b81c304364cdc123835b06be58f48a681851fa52cceab68be4957f1c5c198833b0de22cd4cd58b33131209ec13e864f0bce522455f590b97ca6186335969baada5a6a5d7c717175d22463978890b08f070ccb0569b86620cec3788c6905022c94605969385c20c7c07d9727054532ae17098ba97cb2f9469b833106761bc4ccc8d3297cb5a4cc2386f119562f9469b4cab8e2e2314308957b17412f9665594570ece2b9c18e8325043609cc93b8be4ad2734dcc23871706620cec3789861118a18449548b2518d25a6cb495861a8ae1d9c57383231879611e69b9861308e1c5c3788ba1164a34bcabd88d70f2e1d9ca8c831d18160754c8558619a6e1c5cc308ba0b08f0cc48868357110e0c7438b8c692d362c94cc38cceaee3611cbb8510d98d234dc29f8b2502ba0c8c0a8910cb34f0b84cc2c0fb063e0a8abb8d4b70c4e1d92b49c3232d2551aec44977128d566063449814b2b3) (q (ReplayFast.packedGroup 6 0xb8c0b28e9f309233ac0968475078a340472f441783be096c3988417111b0cc4296850b1d89105e0ef858b02a6096c76782830a063b142b394c131522d1c0a881151c36562c6ff4283b15234820efc15304b61bc438b873105021d6445487a9116e21340ef83310a5a142ca17873909760b84599828319561bc445488b7285e17642858857115621c4cde8793082e1a1c32e96930d55105e218841685070e0c2ec871705021d64446946918020a0c2ee859b180629fc8cc4b3384b6077c198850b0e6214b494f853f24c9077e3ac82810e2e1bc445488572a6a077a55dc20906e1077e14086f10eb21c5c3d487f5115222dc12d8d21180e077c5ae8b191576198c95e82e130d20c742ec98470541077e12d875905021bc438b8c070f521fd45998c0503be2d76cb28bfe83bf0ce40ef4b338eb21c5c14086f1115222dc455881504b62cccc428be1265a0c749ec8b5c980b3014cb28b1c980f1c5c14087590e120cdca3292bd0ee2326c68e8b331a3129fe161993c93271a1cb62488d8e2e0a043ac8c0705c21ce445b8ec511511e4e39594bd326510c62ef85dd1841105e60f95cd18510a0e60295cd1801054e12d81b52e4e105c34986f1036a1c5c1408759196610c469695112b7e35cc46588c510a221ec455952325520a0cc7e84bf09761ce439a86290b1a0e0c1e482e30bb217c444681530cb64a6c3858acb132603e20a9cb4114fe03e619180f90606054c3c94d73a8ae52ec5794d2d886232cc20b86f1036a1c5c14087591a5a558c5aa8cbf1afa22fcc30858b186e35cc6bc85f712fd558e218841704b606d439895630b12162c7628ecf0a5a15cc6a1968d1a95558e20b865d2ada10c4659825b0de206d438b82810eb222a43d488b70fea5a6ccb29313337534b612d81b5164634b445f865d302135f620b81b50de21c5c3ac8503050232cc65f98611ae6196c4549563116e1c2ccdf4cb38de210c465995bf0e2e1d641409511082e06d4ce78acb24ee2d02659ccb3036a355a659c431082e197c12d86f1036a1c5c39882810eb255b4659852d1d8a22a445b99cd2d3532ce20b865f2ada096c37881b50e2e0a043ac932d0a720c7476788ab11521ea440a88b70fea4f64b4d996516d110c612d81b50a06348a20bc25b036a5c9c37881b50e2e0a043ac8417115610c446599b0882f105c198850b0e62096c2968ec48863105c198850b0de206d438b82810eb222a445b873905c232cc6be8c372b9a35cc21886651a731c2cc894cb3882e0cc428586f10e2e1d6414088ab10e2670cc9881b51a7266d465987070cc6644a659ccb32c9e35b269cc2810de21d6438b87a9109a22a445b99c3082e0cc433499c70e0e34e2ce3c50b0de21c5c0da82810eb2671cae68d42b38f06d46a859c384b606d469159138a161bc44549912b37b1c1c331956290f30c8c43c44319ae610c461b59b18ec652ec3288b4e89a3011402084d0860b0cfc182557385020cfc0bf8304882f096c37881b50e2e0a043ac9727082e1d84ab999bd0a86232c76788aaaae71bc438b81b504b65c9c3ac82812a22348c5988d430a0652ec45f86651196305c385885110f634e220bc1b5082e355c12d81b50e2e348c6a88ca91662140cab988bf1a8664b69b58c16b02355b46044417836a355c0da825b2e4e1bc438b82810eb214e43349493082e3b3c45487a9116e1fd4b4d99651812140ccd85727894e348a9e5d3cb29a55a5e331992ca4ef09cc19a94e503aa49dcc1188ad043a5f84c535279870e49e2a70c5f70b694f2e2ee99c6a63701c4a704417866e105a44bc3e5112d49e623598108fff193c2e9c5e7293a5a3c44844318cce1bc419a927884b71bc438b82f90ffe1cb421886872d160cc4285906f06764f1c0ae85d3117e598c12d853f31b244ba12dc2f902ba197494f8b5f17da085c34180a702a2096ca268f9a8ba72ab457b8217014e174c29f8ffd289a629a2e9caf7155a029c34183310a161c5c398865d253e096c55e944d05c23fe49e58fd288630be498d84310ba614fc0ae8151225d4dfe9bf93d88ba74c6c21883310a1622fc3ff872d0e2e4a7c9e38c1116be2fb419e8217291a11bc05385d3181d10c698d87ff0e5a1bc417c85490f1a4d7ca6093c7067618bc337815d2cc6670c38b87592ada5c9c0a8912f0a725a5c5af8c0f17da2f8c10b889903ba194c218572798225a5eb939964a6372cac3ff931b06620cfc3968717278e2bdc556846f014e085ca4685d316514c6e3968549278e1e349af94c1155a2bdc19d866f26362ca23ffc1b516621bc4b4b87feb39f06d43789697ad2e67360da865d2ada305c18f99650fea4aa49ec8bac8fff06d459886f10ffe5a5e6ab9663864652ec46292a929df0a0419f94ee8fff1ffc0da8b310662142c45f929f182d22fe378871705c26594b4b8738912319d423786968fff06d46a8866b036a1bc4ce58ca9166255b460b99652cc61ffc6a188bf0e0e2244c3459cb86724cb2ce4c33d16d14dae331956c8fc7142c46588cf10f61e6ca17936b0abd096e35586b10bb20984a17825b0fc622d22e9c6830a16157c2e988710bb221eca1758f18eba614c2eb802b004606fcc7845d38d16174cc9981d9073a097c21c88450fd5671ea42942eb38b534cb599888a91b1c5c2ef9993291a50bace1cd4f1a9233645d5931b814e) (ReplayFast.packedGroup 6 0x31b434293a92afe17440ec8c51073a61145bd54a98d5e4df446b8797036a096438494d318b91abea5486af2ea30964c4394d2ae1b1954b2656c5acfa49e28eac343060146ce8ea8fd904a246cab5fc15d2bce086c12256b98e161c1436886cf0d9a1b2c330827331b60dc415482e905d6577cc1193bb092e1ab4c848614ad67150c2bd55c786822de23bfc77f0efa189cae345f18cc209cc19a85f0912f0e1c32b889688fb067423e569b8c2a1acaaefc66130461ac2a5bc7570cfe0f94aef489788d6225a8f4d1e909a91b061918151296e1b04a57569386966662b31c8c52c9f18449a75523894e1404a3246afaa461c1463895630d5d565e2ed8f0caa47548c3828ba8aa471c14a5482590caa0d0c37594ad165952a638287091aa551963ac8281022a1c8ca5452c3822a4b0a69dc5db24751fbe06d849e8d5f1c146aa456594423b2489b441787565bb212cc7050e16096469f426b8e3a658212cc70b19e6548ca329597082e0cc434087112c9e4c8446b87972c9a194432686232aea1bac46e879b11b2214446d93030a16574439c942f1a7603e437595bf03fe176438582910d9634f435793a908d207642b2825904be04cc061826b007e1fbc3d2881d07920c9c0b984c4ac9f0d2cacb4417882e231430895970e221df41a69596a9731bac36894b8882f519469d870b2c9e519438586eb0cda1d8c32884171a79593ea4b8c9eac230f5c1068618abab1944b2655cd8fd21d9a982c68d2d71105e3428273082d300e3408217068a0c8c9828c02ab9701140218b18ab7f00c401a84c49a77565ca9186810e22572c19d932111b64e143858d3b03ba664c69e870b28ca565ca9186810e22572c19d932111ae1e5ca4b866111b64e14adf83291a76624c64f81e103d2086c13982450bb21acc20a91c8ab2f565c3858d42ab97533cadfc70b01f231aaacbc0f90e16537c635479186a2531c31f8790ab170ca418a556386a20ca4a7b55238e162e8aa6bc7ed2ae952f6270852ca9771c4c32885df2d7d51a632899032d661d8aa32c7090e163502686c7112baa6642684c6750cee2e3a681cd031a1a177468453ff81f22b529e7c5df0bb635ba9d3c07500e6184c3a8538b87ae51f22d8c7030d0e1c942d8535f85266642952c61126f94a36347845ca3331174886c3d5076942de13999708b63196c30297a7280a16c4355938b0e953d6e08a90da9d9f0f84bd54ec5a002061486f4ebd8c0a3ae613986b29d3f1c443bc4e8b870e41da731c70128ed38e61d3845e9bc3080ccd54d7d908610ea0f6c1ed2ea135e608f81190e5258fa3b7c7010edd35ce8f590510972478269cc14125b934b6146831a9a031efc0804ceb87ce120c2104cb3804201b40844cab8cea4ca2616d89d1d92534a610c65f082d301e137970c980b1644cc64c038dee52ea600c3c932312f860b890b696bb087cc57411780be045a599c71b32e92c7637d959696331c64cb74a7f8cbe64ea510c6fb27fd264e19992a4917f0f8cb08488d8cba55b20dec1bd2f1921e637994d6905f1be4c06425b85d2096a414c65f0d591f760968ad68f97195c93c47939eb645aa361c28133464f62331c54926bd18a6c548be28be30dc435882e92519163e36593628b0f0f7c24e44d18f1a1e3c365862f24fd12ee32f868709224cb4a3286b106ae61f225ac72b326511de2488427084658641f497c52d8911d60d0815111321f2c960441789221ac21c5c217279e4f62141c48308b9096e10682b882a7045486440f982a603e4253825b0de2598c58b41df82a244aa0a9c15301f2129c12d8b1701f2129c361825b0eb22ffc170831f096a2054a77415384b603e4253828281f3054c12d86f10e2e1cc414081df01f20e2c198852d0a1656fc76286f10eb222ac45488cb116e52ec3b1942f0c9a19442ec93a715890e2e07c81df02a61bc438b82810eb20e2c46588c510a2216443d88ab2a464aa43148ecf08ea140c98095bf1d8a17642ba87931c7221e4561438ba8ae52ec3b387630642194455b8ac5092206a634398a681f31bc438b87590502077ca88876102a6096c3988417066214b428585870c52162c30e858d0b1e3af43b185451196231446783f310a2216443d92a90f3663f425f84bb285e1ce41c183c90bb20b94171838b105e20a4415886b0be2554c07c84d10f261e8459c81a908ee159207ccb19144203e22c3c6f10eb2544445588a9119622dca5d8763285e193432885d91a724e9c59d441783be054c12d86f10e2e0a042ad84170c52162c30e876311962314428885910f64aa4c7e8ecf08ea140c26898bb26023b1425d82e505c615d42b983c91c723ae443c97f288eb1bc40ef815304b62c5c19195cb06764e3468d44178de21d64a8888ab11521ea446588b7109a52ec3b1864d0ca2105cc9885d9221a19443ee89931675105e58c92771639077e12d873103be223420b81df0b16054c12d8ecf08ea34842818ec50ace530461688bf168d11d60ef81531d9e162c2c4825b0e6211d42818ec50ace530469d858700e6052c09f81e71d1637fc1668e628b0f617429983e328d111d60ef81531d9e14e42ad84170b0e162c2c4875d04b61bc438b828105f234643838663257a0c7468d868b0e5653049c6968331ea15ac2b4833b06aa057464d98f11bc238e475c86c51d16386cbdb80311002))))) (q (q (q (ReplayFast.packedGroup 6 0xcc42e9970d119621ec2e88717293a4f2c52e81b70e16153464d928e8ba71abc26980f90ba5225e2c4889685070f9c14145d38d5e134c0db87090d96174c6438b8b197d321e66f8c8719be22440db86d30d965b2c3c883510652328cc508349014e3f8a66fca5d036e0d44bd74c87836e1c2436596cb19bd174e357871709a61c142e88331112206dc12c864f291a174ca6f8a5d036e1c246288c9b190d1c1652e889109a606dc35782590e161c1438486cb2d1615243c88789298218bc31f860f19de32fc2f380f918da07748e6833525ce079a677c2590d5e134c4488a5d036e1b2c2a48791298203e4ce28c6c9973086c19792ca94bb29743578cb909a533a67e990b9030a453265cc0f918c12e2eb6580f918e5224626981b70d5e1b2c448906f171603e41a88b6e971706dc365936309a61abc12c870919721c5cb4585d106621a1c9e3970d2796232c46787e310f61e6c32f942f0abe14ec2ec846924ca1acc26e9375096a494c7fe842f171522464488ba699c303e45b84cbf81f23222448c8911973134c0db86af0e1203e4ab18b7a9123096435784d30bce193c65c8cbf06622244b864cbf89a606dc35786cb1736152407c879116e132e60db8cb90d9651045c44cb98d5e09642f384d3197e0cc20f6c04303d932de343936897870c8c3b24891a64e22425cfc66d32692afe43e989c89a72e4452e8c53042e096426986550dd666e4c4c4a5daac606da12ec71527f506de12e81b719f927b633a8ce88e7b1a14b76466f87ae0eca2e1c6572d8a2882288c759332d06de12e87091aae0964a6986af0e2e096432a92bf0dd6233443e859d070a627435788cb10f6223c3aa825d05221cd439b84b313da54440db873d0b864ca439a851114ba1a5c06380332731170e39e85c3119621ec337473d8e7a52e2337c6af0dd64afc39a85d12602097433b8d09178633bc5cf45c3957e096432a92bf0dd6233443e859d0d5e232c43d9301270a1d5439e825d0e264f2ca3c8735066212cca888cb70cde19c433d8d2b19c20f9c2a384810b86117265bc6eb0eaa096435788cb10f64afc466887d0caa1c4c2ce873509665444a3c9385058a170255fc259257e233443e88cb10f64e1482587550e7a09743578cb9099a32dc389933528f20b1455f53cb8e264f2a39ed4490e7a4afc12e825929a6233443e8a211951170e1ce82c50b850c0e0a883028e7b4afc12e82590e121bac6ab86552b9209743848d572cca192431f865f257e1abc12c86eb0706592c39e8491294a1ac2ae4d5c929a55a2629f926aaccb512412e83350da6599418c8b3118ea0c8c0a89112accb0964a2486550dd61c24357825d257e0cd4b3284910cbe534c46688cb10fa21ecc4e859d03860e0c52d96a701ca0ae416e9688ad4f231cc41815b2676633ab44d2bf0d5e1bacc3356659aae1cf62e883310caa593446688cb10fa214443d989d285e1cf40e186bf05ba599425f564b81f20ca463a504ba09628829d4c4910a854afe35782590bce09746a882590d5e177412e8d4b0d5e0974b4492bf01f231d295fd64b0d9617649d4825d0da60ca4a158a5b0cc24afaa56c34329595a2612e8cfc858f0b1cc5d564b84b21abc2f3825d1aa21abc12c85dd0bb2097436786cb19fa352c07c8685275231d4194942b04e6582c99255bfa6064c5aa5cc25d1aa1529e8f0859b2309529636786cd0c960894212548581f2322aa24c25d0e12355a982d4852891133626686af192a03e461d4cbfae1a232c43d8717285d133638484cd0d96097465f868b2d4e32fa266c25d099a32a264dc6d10d96153498244cd86a2325434594b90d5e096438587050e121b2cb1394d31196133464d85490ba214ec91394a709ba5b2ca5254b986764e3412e8349170d49163889244a9532334465938510f65ab41649478a51f647c6a25245b0e65272825cec9292d31560da8c5499d3179cc734a378d1211724f6c5ed03ee62723bec1b518e51746285833084bb5d44674870904ba31cc2e887090d5e5d4412e871133221df41a78bc484bb5d44674870918e628dc357825d06620ca4385870531aa086c33096b904e606bcc2b9897048a074404180a309223084359863d0d0a1854be883e3248a15ac21045d1aea21c245d5832911b65d4435782590e121bac340888f10fa353c32785e71a1a1a642cf82dd04c2070c15c823f31aa086c4f6447b8d0a412c2e881d908f533be2a394b899d306d43574a37aea2134a4f6d64b2f35134e3848cfa84bb1abc12e97510e221c245cb834f146e053c26989ed0329134e36587090d5e1c4412e9751172e4d3c46c885911b64e1412c99b7198a134cc418a3689a71a34b769943073a134a51bd8d5295127b60d08b1289a733bcc48850709a512a691681891ff511ee1ce984484bb1abc388850b26fa236443d8259285e177446b87972e1a23743cd87090ac206845a386cb0e121abc375850b0e2209649be88d910f6527446b87972e1a50bc2ec88dd0f36157c2b081a1018a2144adf873905ca17b42f588db260621f41a6928f052211ec556825d03b24ea45a6425d814e19fc1a6984504ba0114674447bab7e27b43d0847b0f760e1cb4484c5095203f24f6ca372afe27b2a54c6af0e22096438486cb26fa0d340da88d911ae21ec3cb94a90a164a3cb86942f293a322463385d90bba) (ReplayFast.packedGroup 6 0x576c0f184f9302234a2cdbc6390c8257ec28c8df3098e0124aed84610aa15db6c848ea09cf763c40b88ea11da25c3c05e976d1cf664247514e7b80fe00bc2c885952c1a1ebccba809a9c8f63c405e802f1cfa3a84768970f0b221654b8b83990b5e01d41f995f12eda01fc0b3809b0f5e391cb068ea50aba3a8a723ce4703fe39eacdac4952d596186109936c9b63026cbf8807f1b62618470a4d8b9b165d0c6c74e4783fe07e474097431c8d66c670b81651bb5668e70b81691d21663602283c11cbd5dae09a81271be9395e02280431cad39f609a81331d0537f6062976a9bdb3b0c6fe8eaa985739446f68e7c95a706d45694c298b22165ca7d81d69847164c6118c2b30ce179c614597587e60e62975c21325d565be2b58ed69cef39dc76d5965afa2090a615c5931856308a6b0cd611a6965863559732acd3193cb3459438c62190c122569d83de0944b4e593d9b9a23a2c9dd7e9144d633e2b898ceb26b16442ca83991d660fcc20d97f11b2950de2c88593286d64ce2bc98f4b05b0f04c1654378d5250dac98cebf099637da261c4a70985647e2c8859519d96466b908d4d32273b6c73b8ebab21316442d757518c72164431885930c1e5d4435858f1b1e23b5a754ceb5085e3aa2c81c04901d61332c7ec0d931eb05240d858f19d4238ecb8b807100ea5dfc76858e781a206c2c67c141288d62c6072971700ea041ac57c6d70dc66266024804d09f155060239540b12310542a24c6598da31941cf8c4e9ac316442c98d60b10b1054a2c8540b0c3011cc304cef8b26165467744cd8b2e165401b84ccb0fb0cd4b8f58738cae59fab18c42d07410036b1885bd001a0e8ab5cc6e50d9e08b415e975c84df18e4318826f2d721ab2ad5c6d70d9e56ac3a558678bba176c6a64da5b0ce05fc0c08da49bdb0b446f65869841a0902b32c6d70b22164c36796650e95389e2c9859704060792711ce231c4d619e6f3818b1b51618601c85970b2a0224072802c9adb194432a8d6cae17324461b8bdd06462b2a648d70b064a0c7c648570b96aa0c8456f4e23ae16388ac24c6f50caa2f0ac23c2ed2e520902c22c7210cfa0cf4c515811b0223a8ac06d80d1c595706ae083cf079a3ac2ae0d5c11d855c3e2c885952e1d604675b85bd1cb5603671185bd1c6d5fa6bf48edaaffb195437a97fd29a55fce2c985972de9371672484b91b895fa673285bd1d595eae1579708af433b6c750859b1c99159637d85649cd739ac73857359bc65cd470e578d8c8618c4120570db3922f7249ec2130dae16442c986cf28f624f4b8653efa7de5dbe0b881671b815d461088c86ae37190c318827304815c3631c86310d61159632a8564a60b5c6c6f14de5a60a1cda6d3cde51b4e061470256d1840e07929f7d3ef1b8539060fb81fb1c81395636b86cf0e9938ae71f859b1ca938867158e2084df09bc0f156c7806607dc72f42a184fe0c841504e6b9b9212e473556c59c9a3a3414e8de2ad73081c0f156ad8b22164cb53c07100de184a73bc6951ced59c60039628accb1d341f19436ac9706845a755db81d65dbaae4c151169d56ae36b85910b261b3c30782070e9a56861f18612a3230a6c14e9190ab1b4c6cac5c3df094526464c88922aafb55f4688556b8a42563268acc3716aa03ec68a55638c6e18fc3565415836e6574a0a55358a921e32a8ec3df277614da58cd37b26662c62a88c3311a69543e8bc8cf2a98b45bc932855d24b952ee3a292eca973568489b54a58c16183403c549d8dda52ea92ad25f24aa10bc80053718d12013402383e726e14c2638993089d3f19fc74f54798d161cacc845419a83245d2a24c3d507be1172a06c3252a32648415353fb80765e829f5c02907614f2e024804d09f94e66a068750a6d31b6cc58534383c231b299ac66d2ce1412e1c3904a832b0d3c0ca5327814619840425311809a5fa2980c2852b154b2e07d9086a587104c32552bfa6ee4fac12f528f85024b0a8eac0f102b5201e40393428d771a0435d50fbaad65262839c3330ee5412e07d90729f5b0cfca874f4182e23d02695c0ab290e5472684c1811fc933be1e983b499bf09fc37c8764997f1c6c9904ca1822a4e5a64dc71f0fc5100610b91d487fb100431083fc990f164c2c886148d773eb464386bb2bb5321e99086b71f592e2e1a0985e94bb1944c3748c984260bda448c1b728564bfc10282ba903743040c28fde8fc719ec988470b8e325b1a384c6ff01f60a9a382c10b169656aa357c6871191174e32c949889a719b497044cf865e635414290fb31ae5312266c08300590b1e36386bf068a206c9eb42b5836e0a14cae96d084b306dc15d82b5058106de35784d3099a096437582c7036e133c37582590d5e134c2668503094e162438486cb28ca5b2c63944cf84b21abc26984cd0a06129c38a87091a9e527445a88372a690b1e25387150a061d54b8695111196216443d82c7099d1336357825909a61c1419885d32e1a232c43d85d10e2e527407c88cd10764f2c32a8a5d036e1b2c38584cd24f24f1c5c544cd899a3282385c6af04b2134c38283310ba65c34465887b0dd6174438b87350bb2527407c93cb14ba22440db86d30d961c2c5c587e318de35141a480a70f220d4419484b509ba62847f047e38e2e197c34387e297173354b658c468e171abc12c84d30e0a)) (q (ReplayFast.packedGroup 6 0x5e8c75980bb1b65360658d8c9d009e00041c186e50d9e360411782bf1b1615d41b28dcd260a2fd26c7c00107064c126c5cd81193a14fc31886cf06ca49fa6c0c04f0166382c6154b1b993a1b943678b1b2e625a8c0278c9d16363604059802128b218c432080010706028c21086d70c7216442c986cf045e14fc2ba856b18421d3430797211a9a39dc75a4d8182821b943678053021230ac117836505752c6e64e804f1636014c692c36718575d646d580bb1cdd2c6eba18c9d009e02cc321802106c60d9c94040978e221bdcae8873680a700dc2cb85952a81013e6d080bf009e36040298ced19de2c6c7368deb017e39c426583991c4a02cc51780bf016a36ac0598001070637247358b0502d6025c7039785085a518a58dc0531b0233b46778da1016a0e640598001070616442c981e31856389c1b38de71b5238c471b980d1c5a132c6928e21290e5d0c9f78b1a98570e647138e23185638041668e649857389c1af8c2a99db1b5c3718ced09f1349e00085911b8a12e42e88ddf1b7e166c693405380a636826c0c04f016663d464ec3991c75013e6d08399009e014c2bc85731c65014e0608eba809f368406086d70dc6013c27c84f70a8e1f4c75d404f9b420e646c08d8b00a632740278de70aee37da64ece310aee3afa029c0010706190431884290aee38ea027c55b017e0e640278053000216442c98d8d1c4a38b40f18e2706ea132cc0683a3193a3494419838710be145a6c6c5771da1362e6d080c1073238bc759856b1d6936066d080b50182164c2ca8cef077236bc22b8eb499db0f4cb914a2f828206c248dc1412efd0e661cc80bd016e3604ba6985b1b390e6605b83991b711f4e2c9859530110e6604080b30155078e1f0943682070dd41d040019d426154000409b8f5a1eecb38809a80ab030c0d5400982061eecbd240019d4216442ca97c503c600040048ec303e65fcc72e40098002078c3e9800880a3393c1178e4a8013000400481f30732078c7508ed12e1e63c402a8e5b0aba014202ad7f303c5014602a80512fe6371c6c68e4b2e520a44be640098732000402a805103c63a84768970f31e25d046ef80092e520a441568e9302e6246cbe58d9e9237078c00087d3801208bcbf98e4e873300040f1974300135fcc725400183c663c40008009028657c470a817f186237d2004c0012eda3a9400498f11d423b44b878eb1018a3b0c2c885952eca3764018960d0fa60e6420d8d931b2d00267508ed12e1e63c40cd971080033a84768970f31e228bcc78800103c63a84768970f2b825db46c2891b026a16442ca8ced00621e8402c87ad0f7620e41cc8ea11da25c3cbb698f10aba3a8c760855b026a00f436b86e307e6106c6ca81711cf6026cbf88007001236bcb1480472bb6140427c96310aa133b6c7880010aba078c7508ed12e1e5704bb68d85026a0b742c885952e7233b40a183991d02362c6ca83f30f421eb46c740019d4216442ca99751d423b44b8798f1145e3b44750970f2b82078c48d976d00023614c78813505ba36c46db8d8b1b421e8402c87ad1096363c6d18dd531ae38326d1d70f1b46050caf88e1c9b4710b46eb8dc108fe10bc34a8da326f237226dbd91f1d4136c67688ea12e1e57040f1976d1b0a63c409a85910b2a00c49d587d31b2633b46d04d93b1e205c40d540019b0a63c409a82dd1d425c3c01e85910b2a5c5c1cc806300ea106cba68d8b0f4201643d6884b08f23a8c6ca8d8f1d0238440b8809b2fe200046d784cb2bb637ca6c7c1672f61362e0188033005e362c6c14d85afe6395a517c0b31bfa5d3404097bc92373a842c885af31e23a84768970f1d6e0314ba081352b8216442ca8eab008a246c6cf802f1b621e8402c87ad10965c5c1cc807107e6026cbf8847900f636dc21680ac92373a84c8f8ed083c73a8476885910b2a246c0f18a2f19da367a517cea11da2246c0f186d70d9e1d3cc788e7d2e1e57042c88595073216bc1f9841b1b26365c6ca8d8f008a1ccc2ae80c5145e30c46c180311d0528be6c980451b2e1b5c37184f91b0a132c51788649237190c31885930b2e246c0fe81ff03f207cc7348e431ca208b4b9f491b83d6164c2cb8e8903e2079473041e383c663c473e8ea11da25c3cae0891b1b6263c405e802f1d4216442d797e51d5536c6c788ea102e2059c6ef98b11c31246ec788ea1123636c40b881671b9662c47044db19d423b44b87891b03c663c405e802f1cfa5704c8497e51cfd246e0f198f1017a00bc36b86cf0e9e39f47508ed12e1e57042c885951c8e246c6ec9717073216bc03a83f31d4a57c4b068e150f5e059c6d8491bb1e202f40178ea10b221ccc48d81670b5e5c3c2c885952e2e0e6403a83f31d023a0c0228df118623752741c5910b260164425847f1a8e176c69f4e819bae57c4708491b8e66246cc784e4783c663c405e802f0dae1b3c3a78e7d1d423b44b8795c102e2642472387331237246c72f4e479d023a920f1d8f11cfa3a84768970f2b821644ba08e472e72078c7418e810b5e3a92740c1ff31e205c405e8ea1008a16442ca83991a530fcc74341e3b1e23a84768970f2e82391cb9c81711d82156c05e802f0dae1b3c3a78e7d2b8200f437185930aba3a0439981ff1cf65db475180452c1a1e8402c87af0f7621a4cdb8501326a5c5c6d7806300ee) (q (ReplayFast.packedGroup 6 0x261c19c866b2ec2086c4d9805b063e246202dc2950d6e398c02983390cd65d8410d89b3068a3274539805b1a9a193c31f821531b6098435d89870d02238c458870f0e32205ca8d8a8680a71adc029832d0cd6393a029c6b70d7613ec0298261096d13ee388805b052a26bc4c288e3063e245a029c6b7193a1c4435d829509f60ce40298d2512fa238c18f890e80a701a402d806b0d6e327439886190e220a5434080390dde193c2f3965f0d325a441a2889f12c220c4029859e8d7762a435bc29509f600e401d86b7149e26d410b81b50d76200c54f46b789f6263427d86b7153e1bcc02d8a91052a00ec01e8e6b14f2199c73685b48d6f372c01c803b0d6e1dec81e46b789f6016c6c68a790dfa2a4432786b71b960a54340803700761c749a788e311b626d443e888f065638342d1869d1e520fe44e6477b8ef6372c14a803b053623e41ad834b23291dee35b8dcb0076461235bcdcb09f60a54340826131b60c74195891f136a0d1410b827f11c61dec35b87f51c8e0a9a6e5c4fb052a1a046e5826131b60c7419589b5042e4c326e5ce6f052a1a0427d80390076372c4c68a4f05da26d415c8217063a4c326e5ce6f09f6016c5488295002a01a46c68a790c9e396c10a8217136a0cacbb092ff0c5e4d3c46d9385111e61b46e58a8b0bb2630a72dc4fb00b62a447378d8d14f2193c01c803d1ce2396c44d8dcb0b3641dc14f829d24260d848fd4e7189f6016c5488e6f1b1a29e432782950d0200e401d803d20a2636ca53829f06561a644da889b068a1dea737c4fb1cde2a7a35dc6bb052939be27d805b15220a547378a790696597a737c05b09f62a4414a803b007a199ca7285b90b6a26343758e6d8bb261d2735c6f330ed396eb2782949c8f03ec5074e2d836e4a726ebc06700d224a649482f711f124a601c803b05320a6c81e48f9807200ec8c6829f20b5238e13f95dc8d771a0427d8a4f261a26d202dc037007622b427d83390cc21aec02d8a9e8d7713ec01b803b0d76228c4da46bb8e220c7414a84fb2bba09fc19a898c852b0a5427d98a912b10a5627d895912520a544a7865d0d7623e447146bb925200e46eb89350d76419a6ebc4fb0672256214ac295126923e618e831f2ec2086c49544b78672636a14ac92909f6256464e89490c9e19cc34986fd007200dc01d806900d60ce411f82611cc6254c30c82950e22179cb4880538532014a14ac4fb12b232744a4864f0d261bf42c48757007200ec01e806900d6254c30c87110bce599c2cf903b232e21dc25b82948d7703ec47144fb9c5a23e46eb84fb0d76522449546bb9c5a1aea6ebc6eb0dee1bd46eb89fa9c5b383447c4e158bb24ca2706c0370076086c19596e891f325041a588f9149e383437c999909f523e627d86bb125e24d44959497118a18445c546bb89f61aec4cc86f72d251aee27d8651068a193419188f90d7613ea706c4fb12da1aee37b99988c9b0d1435d44fb9cb638b401b803b09f60c7445644fb89f6391c70a86811c1a193432c984e9c8f1be44b64e159c1a193449486f90cc2196401b803b114609cc9ef892b048609fc10a87649c1b38341a289409c1b00dc01d834b114624aa326c4fb1c1a396c3268037007624d41a288a313311936330803b007a385432a893513f616d432685d9140254ac9a24e1592ee1be472394d51c29391e3b087111c8d396e27d8a049c9f086cbb04e478cc2016c5044e2d866a388a35dc2170d75388e01b803b11593886330805a9c33196c3264e15806e00f4ad19321125e19fc53f893090070c744014e11807600f432d85b50c9a17640f08a86949f00e401d81b706524a72326c03b007a538227dc0370076292427d8a4f036a228c4d044fb80d2005497f87612152016c32686f7128213ec5214e0d9b1606dc01c8037007638340da8335253a22b44d74e0d806e00ec6a683351159382613e8da29bfb4d946fbc7ed2cb937d629f8422930319cc1a698649227244c07d898091e323c407d89649be700e49e94deb8e06375a6f2d2a90c220d1c3bf4dd9836e52fa6ebc03b007a19942dc4dd5930a03ec48b4dcb8ce61a626e3c64f0d31363601d803d1b1937160b381651e0137064fd80f9135136fe3088e9e9b7325f42f389849b6f00dc01e8f63248e0fe49304db1a4fa4a5474f4daf8c2266426d5c5df14d136a6376829f053a37926d1c5892769367e8158f2102d643aa6cec18b2149365e2b387889b2b439c7d0909c9b2745848b3902c9b1b1c0ca714d8b807200ec9ea47538ea645b26c0cef3204a059c80a4d3b8266415a693c0f9136934964d48c9d136933be38985df285d339e2368d3a993b1c1cb4b4847afe210bc4234c018b365fb46004c2984a2099a58dd5b5036e0aca584d51116111d3e46c887b05c21ce2029c29d20c9013e64e80531b1a327405998f51a4a2c6c0298c9d009e1b5c37286cf19da33bc6c08ebf1d4e64c4614822f03c60aec3a78ecd2e62349c6734c29993a360458d80b30c62190c12086e50d9e28bc15e8c289b03014c6768cef1a4a000464e804f046639cc75f8ea7017264c46d997a307e6360425c8ddb02820cd40864d8180025e1421695e09a4b51640299891009d2c6e64e80531b1a02ccc924053993a013c58d8d8b1b02349437186430dca014c07a835d06c60c4c0ae4d8b80020e0c32086310842) (ReplayFast.packedGroup 6 0x349c5074013802601a4033889f002e0bdc1a8801100ca054c0568977049a265ca5589b2849b1dbc328801332ce25da009c06900ce227c00b82f712ee09f4009811906a20cec3b7801100ca054c056805b12b2254c5b2892b0ca20b8419094af1fa6062c85c401792ee09f444f8067002604641a8833b0ede00440328153015a085402d806b002e128c12689591262251449586f90ca211bc19090d3295e062c7fa424d92ee09f444f835106761dbc02d8a5312ee19444d086f90499005e44f8067002604641a8833b0ede054c14a84b7086a054c03580170766092c10a8069126224bc4a5893b1bd60e7c08a89490c26433221ac15300d6005c1d9897704fa092c02d843518da28044e28a8b144a1d64abc84a71bd61c8c40a8da314d110d6008806502a602b402d843513d628d4053839f022a3dfa21ac1dd0e4219dc4bb827d02a61d5437c8803132e26644ce84a72f2510a60328037007a01acaa5988b0c5e18f421584290ad2128a126c32117c9092e0a9824b042a279c126847313ba227c14a843502a6085444f82950f3f00ec01e806900d6363433386170b6910d60a9824b13c608544f3806500d60fcc24f80690c2627842ed8db6849b016c0a9824b13d619644bb86f9042a24c4032806b07e6127c44f8011015a0054034824d04c2636c18e832b132e09fc10b87650676094c127938d11e10936125815300b627ac4bb824d113a1e5c21a424d8496054c498821513ce19dc02d89eb0cb21a72125c2150496253c236867500b6256432c83e500ca01ac0a983f3093e227c4bb8015007601a43cf8435119a210c44784330d2e0e742ec824d096a07944a585bd22f51e7e01e923c886b1964b2a424d807600f42ec859b3201092e10a8a4900ca01ac10a815307e6127c00880ad007611b4125824d014e3eba126c03920f625dc14e91ff12ee0a7c90b805b006e0d8c48f8f5902e24592125c65312ee1d5437c876308da194c34183e500ca01ac10a815307e6127c44f8011015a005403488cd118a210c447869d0d2e176412684351b5a0e743cf84b5049623c60f28fbc849b11b4329801500d20934128879f25fe3962451c6490849227e0298a5a82a7014c0a98a5a90071944cb3476f842a29220a9c21514921aec4bb81531282194419d986f06a226820a9d7af1436019c009811d12820d240a946bb80b6294a27dc721314512de392944100d6005c14a83b300ce004c2a485212da50a5600a801700d61aea10ac4b71c460cac10a82951c460c7427d8953136629cc9ec93b11c2113ee13e82e10e2e13ec01d803d13f6266449a865b1c3216d419e8a010bb2549227dc0f91341085614a86fd0b32388c18e805b00a600dc01d806900d609f427d895d12b224ac32a866104e64f141218615042a4e3419d87648d6f014c4ae85d90bba638c4a544fb852a388c18e805b00a61adc55184fb153d1ade02d80530d6e2a9c4db86c38caa659a35bc71705c2016c00a868709f626d49ec833d0d86205c54588430e565bb4a6098a7073a11a422189eb0d064cf227dc6550b3200dc01d806900d6198413993c50486185410a938d0676337c4d04295806e00ec25b898711460a5225bce2100b70ce494984b70672016c01c803b09f60ae44c394f9052b0a544b044fbb152019c03482f6896f0ce4033803b00d20a4473184b709f6464c14e82f723ed13ee73182911bad12de73182910672019c01c80691252419a1fbc8031b550a5607c896c80b70a540298e631546016c5338067007201ac50a85370a16264483f429580a6398c551805b193a29f4032806900d62234b3a8619094a2a644e785e71b6d016e029805b14b509560ee8c9a80b7016c12a865d0ede1c0439293f930961a1c2b485670d620d6c3a6425584aa016cc078c9d00a6019400b806900d60fdc50a89bb140a1c94a20829513a6127c50083b30c2611b42ed956b24960e7c4f743f780a6296c02d8725288227640348c9d00d6016c39282950c260194c079441093e095401e89bf1492290c1c38ce6852b510400a801700d61a2c35b4255993a28f202dcc9d00b629cc029806900ce01940358c9d150253e46e0405b9282016c48c8039007a2824c54898701f6672c74589c880b727d402d829500a6248c64e8039006e00f4034806b0c322a642f3825509f641d47a9899102ee0cdc908425580a600e4b3a85391322420a02dd8a9193a016c1c38255113e241212ac3870cae0fcc0328039006e004400a803d00d201ac30c84b7278e1524056849f298207944018a2120ea3a747a98feb247646fc43b8dd512260fdc12a98049007179c2ee8a82896f01a40358619070e019c01c803d0a6612dc2f38dd5100628aa25bc3872791016e64e806700d201ac25b861900b614cc4788db912ca25cc29c926280b701a40358c9d0c32019401c80110e5a4f1c2a480ad0f1223e44e3805b1372179c0538f7291f318f43178037007a14e421448f180d201ac64e84b70c3200e44788a2b11fe26f42f380fb0a72420a478c06b00ce14cc0348c9d096e186428199cb0072271c02d85e720f912de25b89be913f27d40338039007a01acb4589770a66286c07d88038a0641c23bdc65d0d0e1ab235dc68b0e561adea60854907625bb227dc053139e0e1c50a44b78a724fca14ac273096d016e47889ba80a71adc73180530d76)))) (q (q (ReplayFast.packedGroup 6 0x2cce37c8b32859f216425382cf31c9276616e8750859f0b3c26a4983869627624b5c96b14311fc613087f092d714843949557280a1c0c3a682dd13064dec6fb86f70df225aa4c1c0330062260c37c827d054a1fd4308953a96cb07844ab4b1b953e2c6c52847e383ba1f8a261c0350062240ca4c84c31432555c4ba4b3384fa0a92200c32308012c6e01980352ff92a9e2488eb8954700cc018832133112a7e7318a4c8b4300cc01a85db0b412a6623983fc8b4700cc01a86fd0b452a4637c827f28190ffe017803507fd2a2e13980170c0a074c3598a0f14b60bd43a8493d8dea168a008c01112792a1e008951c95070044a524a8180224c422d8c0110b611ad600886b48be300442f84a7d8022555253cc011326d29ce008995494db0044c5b4a6980224b12533c0113135296e00893ba94a700449d04a4f80226072524c0111dd5290e00896d6839b00440e64a3d80224d2251ac0112ab128ae00892cc944b00449b34a1b80224fb250ac0111bf5283e00892a6941300449c74a0580224cea500c011266127ee00892d4805b00440164079802201e24fac75f02b927ae0db835906be0d744f59299130a0ae436d82892a621d2c0a4820d0c1619844fa979502b127d6008805d01a2058c0e649eb81ca27ac0ad49d983ba27624f7c1ef03f63ed24f6c02f0f4927ae1af83590106198407295e50489279e1a595c693c702441f849e18caa1bbca6994a9268d27763ae995e93b3326c9998b3293a7079ca7e82070ea1273e2c486fd04fa22a236fc6e30db21b7c36896f6939b188c313985093935dcc93f49c7a87606440c490a6938b0cfc94749c382e647624dfc3492ac113ee0a484fa813702f404d49bd83f230024ddc045305926e61429414936f0c8466f49b58dce4da20f6c03303d926ce32b9914935f193c4f649a9866231524d0c6f7295925663238958933b1b7c14a42a18df20a824ccc13b0361265e09d977e858f1a0416349918dda51a24a5c6ff129503f609280fc8d6f038435b4103877a040a0afc28502bd263606680aa930f1cb4a9a4985836e53b24bec1b729b10aee0db82ba858306dc16042bd836e0af2386c1b70e1925de02090de92e706dcafb496d828605143a8496584e60cacc4b482f8eaa20ba4b0c08f02b511de32f847692bb00acc5949598c6e523a4a9c721270d04e60db8138929f5c5c96f4775836e1dd2439c34f10e5252e13f998492931bfcac449458df261324a0c6ef2ccd24ee24b9604926b06dcb4c493180220f8c10893ac81fb037c07e492f81ca4dca495c1b72ef924a68b9923103124002491c797250a09fcb2d862305f9247eb31945692330c8ca77440182a2100248bd0db1ffa06148b74913a1b6062c7fe490f83023e12482c17f21b523fe1c3923891f306240c8909e91e307bca3a8c28913f1b2c36884f8908304d409987388f3f06240c38f868edf40049d990de8ecb668444384830cbe0f9c34485950b260004be1838308c229fcb708e0a8e6f0044cd088870422120c34483e720861174c0a80cd07ae4b5436786e30dae321c29393dd09ed1aee07596b1290d114e22d84530c951ade0b69752857f06dc15f469f89c2540a2ffc13d0232047c278963e8b6f4dd422d98128b3b17fc9f0450d80224aea280c0111d9d13ee9ad8534871b0dd41de838c898b00bc05a8794874300bc9d587950f5e20ccbf883a107e60dcc1c944bd808a143428097ac896f01c40378616886716fc4208432886b19d423785df19de5a3c34f44298dda1bdc67c43f78dda1be45fc4295828a2c6a126c25304a246ea125cfc71f7e093c7f14215a0ce05c47a4415f836e0cbc15d41538cda087404f824280d704c4062855d02e65be2034c1b705120b02033c47308da3122032c4c50d7212f202dc66b00a708fc122803b8376075a01cc01100f2057c108874a806f004406d8eeb02be1d2a00bc65b0c0a60ca009c01100923aba008c011002609ec0db833532b9004e02d86bb00721bd432a80530026257419e82170eca0c8c49140138026019418e8011036e657436d80370076005c1ad878b002b18bc31f82468027016c01c86bb22f223149548013119621ec03282dd00d2005497f86f527b21c5c35b87368027004c9ec895280b7016c35d94d30071016e02d801313661c5c4958053136e019416e8069002a4bfc35d80390dea19542c48755119a232c43e938510f622acc448c6d31c617642ce873b09662662032c011007637ca01ec33d178500e602d8011007a00e4a7289a880730044029806700ca00e401b8015007600f4034806b02a653945408335002e4bfc15c88ad04c20cf416e82ed311a29b4c71867709f629a20a9c011007a53944a4405b949e004200bc011066a636a009cd8b0023092c44f897700b600e401d876f00264e3410a824d002e00444ac892f129619440a989530e2642246d4919e849b00ec01e85b730fe16d2008c215002a01a444f8013271a07941268010842b227c009938d042a01a4035879f0c25093691982572399005e44f8013271a1dbc125821507ee005c0a98a870bb629ca0a9c013113e054c10a8428802f27142ed89c28023004c008806502a602b47f3801500d2227c009938d03ca00440328153015a25dc01c803b1f823ec47b9824f053e0a747e48fdd06c23f42009c89f00b60d4400b8013153e) (q (ReplayFast.packedGroup 6 0x2796b12925e93bf11cc2358afc93af05bc7b049d1966a2b9c2368af88df71bec2cf49cb85da59ac15c82952a6126e61a58aac934f3d1c831817122a926962b5921e80cf019c6208c7880cf019c61e846f1871267e87f912713371a5489a4995932a31f419e8bb0932b0d041a58b72931f0d345be498b8e3a0b5243bc72527f20d543a646fd8dfa09fc32b8a21070e21dcb3f92a90c560bf24c1c3bd0f4925eebca979902c125e603b80730a5d234e51088d310ed25d613e8bd28ecb09f45ee47378e6e1d94cc049718df20c84135496d863e238a4b5d18f23e60a7482e4967a10a56d493249639e8241724afc1af035a257c54185290af21ad24afc1af035a290c54184972db1255e24c84970a1a1d44354836e928f02c4057802300de4bfa3f4c1fb1cbd0c0610b8345060116fe2b187e90ed1132638a931910f655c42df84c90e69214e19699a4887b62a4a7c8c17065a4af421e47fda04e05d477a47fb85c21c5c39c443d9cc653e46a194f91aaa1c5c170829129f22cc43fd81c30ffa56bc5a58cfd01f610f23fed4f9065a660c4a3443d843653e421e86570c9e32a46a8853904e6663c9508cdb2bc21554cb58bac8ff753e44b293371aa2098473a8bac887b0b8413e86fd043653e419682a50ff61ff443e8853163a167c88f8ca90bba179c69185391a963544397843c928f25046a8493f80ea53c249ec20d04260afa49dc885190919e633c86732a910dee1ee837b072d24e6b86834112670d2c5ab4923841e082c11f490d85760a1c97f490b81be5d4a477c411072508a606a822911d70214bf5482d819620b2473c3192c721b941468a7c90930c844914841818a1ce439a884110911ed6bd983f90f6923862c887030dd121fe2d7842a909b0ca44dc483d806204b4061879490630da410482ba8fc71c9c2fc85a38e061d2a21ec65d24fe06dc2c985a30d0a4af413998a72c161ab495083e1080a0b0cb80843d0bad1e26196932c8e7718bc3c445a38eb61a1432e864a88b30f8425243ff8dde5a8439d438187d20e021fec02f006600d401890391dde106c81b43a986a24fe200bc2cf0656398c18e80330062005c19a8a5107fa23ac4af86f90752526446587f904fa0a9a1d4ca41005e195432889a7075226b21fece63066a294418e83fd11ce1be4c9183fe87fb398c19a8a51006600c414089750df250321d4d98f1d7a2214302840d07f9005e19a8e6311c20ea42a0801687ff1be455143a994ca25e44d288ef1215005e5208e6311c2005c18e83a9109a11642d187e3151d0ea65208035000200bc01887030cce20c41ff929b0b664b1c11c8f311b363bf47ae85bd12da3d54bc8931d074e0ea4bc743ff80660ffa418ca41005e00cc1fe83ff87fe08e48cd43ff805e00cc01a8f2b0b5a3d421fec6670e064a6c2d992fb258e08e47aa8f310b7a3d7200bc31d148200bc139866107fa213444280170c0a5e9c96382390d123cc47ae92fb0b7a3d521fec02f006a195c2d1887f106220f446583fd07fe45e4234990d13d121364868933134d168e42686570b46262a499ca7712f623be37c85d332422a8a470c0330062272c47789631522265222cc4592cfa00bc01a8a98909f1ca42909404909b00cc01a865512791f8e76491788f531c943a645a18c0a25fa260ca3b12ea133c4cf44598c9e1682167ca41153e2c6c52682cf14ee1c0c22c8aa52d021c944f48957098254f43a4874d1316176416e83490cb5130627f8521141a28cc38f839f260e216c9c287e288b329345208a9f16360b3c53b845914661ea426047f78cf259da3d4ca0d094e13fc33c8719098704549a592b88983290454f82cf149a2c6c53b8459146619e438c84c309821d42261c5d90cf24ae446d938516c9130616e82ed131609f41a6811527724ae222cc6790e06148439495570e9a262c16e954d04fa00cc01887f9054a1bfc50642cf949a2c6c16784591482130c4278a7b0e0613049d28a3889831ea4390858b1426129c26047a984fa25fc4c744c18dee1d5401a80310f521fd442687f728ba1302427ca41006a0004018875d2d021c9442787030e921d2c27f85290a420bb4a7e83b71276238449c834903ba25c41a8904091c300c447089d112660e7c0ee904491c31c7c3aa858b006a00c437b84a7098221343d488e104fa259a470c031073e41e2427d6810eaa23844ef894713f2287c37b84a70e3e0e7c427953d0ea225ec16e827d2fc5130e22c84c3147523864a39557130e25ec1a88803134d130e2618a588fef00cc01882dd05da263c37c82a48987181c3818a410ce200d400096810986275c39287030bb2260ca9e874d05ba24fc47088d511061fdc4b548e1869223824c1c5d909fe28641cf92b3094e27ca4b8c9711006266a49dc0e9317123864b8865b84fa549a261c7252d021d7432d445988b2130c51d8605148d196e2908549328e4f746bc44c394761c94b408a410e061d243a5852b0a521484a8182f329fa0edc26188850cb61a1c49d86aa898727944a690af1451116653d88e115162a5a167c2cf13ae293458d8a3b13e611645238a410e324d9446c88d710a21e5c32886f7098525ae019803105ba0bb4599897488b3181422c42cf96360b3c51d484f806a00c427f8521143e129c983884f09810b3e5208a4d12d60e7c38c942911b22c644c182cf1265) (ReplayFast.packedGroup 6 0x414434a908894b339ec87f4905920a44ba4b4cf772289243e7848a59121e25a261ccc3922dd3866842916f02ca44ba301c99f1ee6059483d424d8c0601e2125c24d049638648ed4f77a0a2059487f4f73a5a64512782cf4b1e0a3d527b2cfd902d23e5a7aed2d1015618d401291989e0b3d2c0c38f049eab428c0c88fa69ea7448c0bf90d0929f108cb1583e707b6253c1bb845c914718dc4514f51b0aa3d121f5c423004a0faca6e4f4d82e644426c3cd8718513d1e0ae88b29e1f05940b88f0e9e8b18c432084209def3bdc8ab4e1984ae468a500c6e50dc62802527ca4f057936de5e6847317a929f670c8e5f1b6e29f21dac68f28920ed26e5c0411b953d06038806d0a653c4e1f1861700e614ca784ca5921293bf6ac584249d4b3a948b14c399e26406c0b38efc9853052c17b48b3916630a461c8f09201d361e03b9622902310746ac865110221da26c1d3ef1b125dbc6c181651b0d3c16782817120113cde5a88adb06422b1a798cd911c650936126824a9e575c545514f2982664bf2790c02303ad3c7e11282370c953c76b2980a29e37417c0b2910a9e3345b490d817321053bde89f869522a12f8631a9504967b18bccbd49df967a277c8164b3d9e8a05d40b98efc93bf2f8479143d58d260f524e8c69313a2277c2378ae087ab5cac59e43b787aa0eda779c1a11ab13bbe0b58f1e9ddb0a740f64eeb8cda109a772c08d016135a62c4858b1ad13b8685a91f305a246a276ec23b2fdd307e31a990688631a4c21885e7183d10769e7841d1acd3b3e0228043007e3eea764c031006a00bc77b4e87af8257e47434e599cb23b226e5c0451b953b366db8ffe876b0ed49464e5981863962764ce59018e02fc78f4ec1806200cc0178eee9d7b44c40bf90dc9d43117c1ea8ea09d73052c10582f69d6b0f54a224d6589ba175a53ec3bf1fdd17a62f485ef0bc2359228eca7d0a39280607a8a009d5f16549ed4eab831a4392752d1430d2a45b2741c0411d053a86347846308be0fb41da4e19818a0f3472f47b7806a03143db4d958186386228ecd950a3a3e2c0c8908a9be737cc70c4e9d82fe061c88e4df3818e37ca745c08f00593a1e2cb86e89bf707dc0ff91828f6f0f1472f44c5853637ea054c4c50f6e02a2741c043007e3dea740c6772b7d39fe7e590ff031642ca73ed1451f9606148594e7ba28a05fc8594e77938e3fa48af8185219120360ff880c9a772a9469d4d599ab234d273ac78d0f1618bc2db4e718f7e1ec4be34a41808e2902737c18b1ec929f628e8a7d0312061c7bb4e6d8f16154a72dce5b24c20f0c9264e5b879a0efc92b4e599cb202f40628f369cb33c6406091409c2338447cf80b51e31393e7278e59018202ec76e4e599e3e02d47d14e4f817a031405b8ee4801b0f0c0064e47a1e23eac0c590a69c473fd40c290d29c43011c06480789c335714ae18fc49ab3177c6ac4009825a0022708c0bd016e3b82706c1292019382e893916502fe434a533c75d0d16023c5334dab825a36aa6fdc12f2c6e0b9a6f9c0b91f4537ae1df924e87a301341e880789baf0be41934dd5830a42426e5c03f1efd370605c80bf1db936e68708185200536de0c290dc9b5b06148054dab826204948504da9824e04d4803480d879e20326d1c24f04a63d9a6cec4ef024133ae32f8cea9b37199c381929a9b1b00d4a4a4d8b8996289a6c0c1492f6920c617488309afb1d742a947b5878a0dd43da4d278c6219042124d259a4a349c0fe81ef2359349e69291a103e64742692c1f103fe07ec8d24cefa35e07bc8e94ce783724bda66fc29b053e461a65fc29b064d0e36b0b838c993b04ccb634c9b827e2a02642c1ff322d31f62b48413127d3156411832689871c6c2614c4995222b124dac28d136922ce61481751165310639784f8987b0b840ee898a987305b40b78eec98533c6c6c04a7da11e439c0c28f8e8a3b14740c78183031a3de228ecd95030205fc7be400b801629f40bf8f86801743bc53e8fa8800f147425c800700161ed2600d25d1ebe0fe49214bf99f9610bc8f14be583ee07ec8c24afb836a2d3a554cafb03c22aa2315c1dd073e18aa5e1c1dd13212ec63cb965c96fb183c1eb92fb2dd52d961ec84a4941f152cbcf495792ae125c24c8a0f0a1a09dc1b74b358a424f321fdc653111e20ec1fd99c10d2d2cce37f9592963b28149924b1b828e03642804b198b22199c32542ab836e0aaa57cd52b269d2016072920c8c57029c3419377257e20143158d7c95cf04a406f829b02012a960988135026e408a31dc63b0c8a1182551c6410c7211823efc0312e9500363ef883300192a7e20d95e68b5b036c35483e1093d0de60dc942d00960f742d698f3140a0de254cc4cb01be4f0a54bc1490a5d081ea15820712192a461708d4c94fb06046ce4a7b81f6259a53bd86b250e32fa532c4a70e4654ba454c39f1152215c9834a59821e25a40bf81851f2d29360b29086947328e48994a438aba41ea520c0cd00f128ee2a985510d1e622a51ccc6902a22c92519d14d240215748ff4a29819603341b74a21a50e617a50fc04b040e01e250cd08702ca45ca181c1a102a25cb41814a13a4260e6c90b4a0d8e02569493d49b388da26ca4fcc0cd06d927ce0bb8175205d27a6146815a92c73d3483547fd8ffa3c748a78177204d1ff64b181730ff9))) (q (ReplayFast.packedGroup 6 0x524ba381b1142a608c2ba820d1ef112266e585290ab63e8c3a58e5b2016497c3818489072e07ac7bb48f5a2960a7481845e187be15e4b0f4489a4aa6304211c0bb018e3f2a08ed503091204741f594c10a5a3d0421180af01561a3c7de94608847108c08e852d0aea0fac82f45818d961e32211c3eb09120474296842313a253042c08481076e372cc85812332a2156c3498f13328223d47668ce922e617840ff90431cbd108e0a4979d084527462c08481289923d6018802f1e011226a8184888bc317bc2f08b4489130faca60811d11ea27443498a7d1b8a3e9c2448ae1290e2412570c11d07d623d4a6089d1208a5e7a53ec3eb2982047447a93810dae1a3c3ae8ea11e823d724e8c68f2f3a3a8406580ab004a0fbc8cc48f5823a406c570852d0ab61a4c7f783eb26ea53041db8f131c9e497c92a8dcb1cee3b348b9835b06ae27447e78fc703fe23d453e505f9cee4116a12800a95c3406c0a480d715c240de2ba81b095c30fac80d835f29820d94a7a81490d263fbc9ba83b7023a14cc1ed815d15c1406e1f594c1023a1a4c2968f411e2602bc80d90371b8a411281bd90b3236160280dc3eb023a14b434994c11e265e7477c4ecd9d9a45c27f7c3df0fdd3af675e91709f4f0f7c7d34f87817e03048f34e119c221e3210ac21522b13bf6904869523fd37161ef85731f4d30069f38dc51fde407a570cc0124aa3c3c5704eeda40a466c84291c9025e3bb2708c78f0db656126f9c3e303aa184a6c0c1f703e245fa24fd037238104761f593af1c22552c9ba83510d26517c24f8df3023a36040ae800a9c230faca2f8b3d07d61a4c9d7945f093e37cc08e8d812a960d541a8945f0c7e18bc9d787250486168c01281631f0d168ec6295ff0b4537ce31e862f1be610942b98efc9b8337047084efda55a562a08ec7250eba04fc08e802901de03b480d4d818c7a18bc82f92ad1b023bf282fc5750af258627e3d21f1f1705d40b98f009efb15cc24d4f7b9cc6150a24fc3eb2a96509424f49d1825a049c806449f87d64ebc349849f0e023df47c589d10a521fbcb6a4f53825a04cc82d49d19efa0fac24f8701275e1a4c24d853b18723dec4e895031ea53e2e7be849f07d61d0438093af1f16540c2a185811f3f51344874f8b8d26126c7c54f7d87d6127c3a0954b06be0fac9d783951f8e3be62ba8f78893f398c24f400b801644ca24fc5431df214a41f5945f0c7e18bc9d786931f3e3df42c0849f01b609127bec3eb28be3be42958639275e1c943ae959f1ef93e7e1f5945f1df214ac2948639275e1c943ae86931f3e160424f80cf2c82243a7cfc3eb06b2552a7bed64112253c3e897908502d63d7a77cc3eb28be18bc9d792ad1df249fc2a28f9e9df33dfc7be4eef9dde405c78790e89ddf3bbc78781671df13bbe77790289efb0fac9d7954b2a063df27cfd5032b623e7a7bec69309360d647be925a9faf133cb37815e9d473f5c0c290bc9037206c8ac49618cda25826dccdb922e90fae751815d07d523e64e888f89d473a8c2b783510a960facbc3905da8de39da7f9d0b3030e477247cd22311f23fca751cea30a5941167b98db91cfa1a54711501b91c2631213dc27b0c553a8e1f59787203615bc2a58ea328de1e1c73b4ea3a08a0faa3dbc0011cbe1edc1de8ea2a0af052c2975045adca0572821c0b7017a3ba281dc6cf2a5a1d2a81bc2cd219d40b63338f209fd73fac1b5502582e23cea811c28b0059406e1f58725284a65fa315c3490c55388e71191649f93453485382cd22793dde00f8a148847617421149798c720a521f5d50312f215bc1f5854b2bc2391a1f5d50312f23ddc2b6856708460f6c2a5856f07d63e1e0588e4692f325e41ef8693255a562c225852d152e5d8c731853f121d25e62968e630e4a25e4bdd8da706b665fa73dc16502e6444a4bcd5b11eee53fc73d852d0eba1a4c4bc96650cda08cc1128fc906d525e6ad88e7b12f23ddc3ae8f8706de0dc43c3855107ce19b4115864aa017049409790b89cf714b47318f770aa214fc1f38eea9b4f14fc7bc46039ee6267c30181651cf536966d28da69b83030c6e0500782d605b47a44fff8cda09127f7c1711e2d3fae119836e9fcf049c09990b89fbb4384859869521a53f6634a92329be718bccd44d959b2a37ca7c9c2d1059a47e27c0d0c921620b2485c4f0985da0aea6eacf091f0206046ea4f819f2605fc7c04fd1853647e27e3ca971cc60f8c7c5c53b1ef13dde7c585670a963f1c7bb8f412a063e7e057890e9eef3e2c2b3856d24ba3f1c7c5854b0ace3ddc9ba8f9e9eef1d747bb89049f1714b47bf8f8a9f931e1c3254f8b9f163f1e2b795b09f8b3fd4893818b21a53f06ba38a249227244c8974fbfa2de48740b4912e8073034c01c4fbd804a4432705cf73133e05fc7058a590d2a43827dac16902ca41927d8cfaf21e2429c0c6915e9ec73cec7b186951eb13ebe7d79121030e42627d7c183294114d6031805f0a693e8e7d190509f4f24fc29a4fa3a1121a5483d4fa183023fa27bcd25d23da1a549364f77a3da1a54768964924d9391e7238f771ef13e7ea81890e9f17540c4824f878d26164c2c895a132253dfe73185449efb274461c95e1121d3dee8b190ed205a3c8c0b589d09ef33e6c0c290989eef06040bf8f88920b24148b74f09a13e3e8c0c590e89cf7) (q (ReplayFast.packedGroup 6 0x2d021c2c9250e520e1435984951566143403c86090d862d021c2c60516821954cb38ab2854f0cd473184ff1a2a0a9a0a9c32b02a629ac19a83a309fe0e1458788c318b10e1618e8e6311ea0e120a9c153066a0e8c7318d0f169a151427f8a7b1865054e1958152888f09f44a44153866a29ac1d1831d2b6a054c3fa8bf7088e31623face630dee09ac3fa48f58dee09aa3facbd715b203ec29f9084888f1be4135438598b22f5c56c80fb054f14fc4b341539cc656d41d18d631866054c1ac8d0f169a03ec29f844720d1054e7318b4d1a1e30cc07d8c8904fe2a54ada87290a4a0c7427f8153054e0dbc16e850d1292111c05087f5204e3bd4954816705fd0a9e07d86ff04fe398c5478a93063a0d5453a874b102a1c0c42887f91ad601941538385038a166c47a9749209d054e7318d0f169a03ec37f827f0e520c743a0874706de29d440a87f9054e070c0a98b4d206206840a8900e94eb0cecc354a6b874635423e4c27f02f21f143e492a911a243ea408c605304a2a0a2f4d5cd0abd17861a08c6e888f32241a28bc4884f5fa453543a3888e109c11685910b261a4c18e836106ca599460285e90746178476843a3800200d42c885930d26131c7268e8d1c76301475d81f902660e646ac84730746369c76b45e18d26164cb3285e109fe11a41ef96212eb651642c8859320be29d4408494fa072416a47ccffb22e5109e19c842689530b2c82d4427888e0d5c1b284270a8a45bc917935309c2061c86d442791f212a41f384270a7e58f4775442791f20f9c22384a90a7e253c26e842708c1253e119894e91f3111c1b288f92d124de481d48f9888e37d4119835706ca12a449484df09c215542a2875d052a3c1447c503b89c240ea6fac44706c20d941ab8df514525a242709463207714fc4824a4d949a4f9a7fdd08702e23d826fac4a91ff60f6c22382331be9109e31e862f046614fc2134ffb888e0d5c1b28e77088e04fc0248a249da745ac86b81851ff512a62548ed3065a0572769d03b088e1a4c1ab83650a7e49ac7698e76a077111c09f804907be2892254c4a9088e0d5c1b286931b8a3b4c28e44a9a07612a282fc5910b261a4c1ea8c04a0b34a5c12782531f8541168368f4f02d64482322c645208a06340c78f88a08b3e6c0c890988c8b3fa4864818b224118ce319864508492b3e5818aff036a2b3a223c44720770ce429f4a4d949a44ca155c2ab2f2d40e60b88f3ea04b4094828503193ea62d280dce1f02fe380a408c81122e920e60b5899e874701143d08059105620e41d14d2583f207fc69282c323010e8e1ba961307453f1e731853e888f3b442234da789ba3ab2223c4471b4e3f1c1f197d69fdf0cac0ae4fc7a4d6369c223984302960dbca7584e112093be661899409da7112c77c4da79ef2111c1ef85370292052c1b7813f0d265634a758dc50896243a6bcc0eb2419111e6d384470e82149c7698d789e5748bc86d81911ff9369e3948f2b088e1d1c1b785270362032c48987411eba135c9354447888e398c6d34f2b86b2398c22385270e52369c3a08ed32dfa53ac4824847877e211a789c6d7207534ee0968d3a8ecb0a043b240178e62005a04dc171013529f60688a7c88c73cac2314dfb83f637ea6d4c14131cd29e60968da891df0f6447743e987d265da141c6890505267636c899c874302d41d048f1808623c201bc3df006d11ee397847a8d830d1c36044338cf610ca423c0c1108d1d1637c94b889fb1cbc53c44479da2111c254c4e124d5111e78987290a4e511c254844b088e13f42578fc68953149ca238729121e12a40ae87451fb30c241b744a9921e05747ae830909ae12a27e3d37313a13ef663685db19053e9e89e90b1030a3f0a510c34714413cbe1a78347131d3c4e3498f131df21ca47d38fbd1e5e1e327dec4e1122d3cbe1a88f2e895312a48b54fb59fb248927d3c55524d53dde0b38d989ebb0c2c0ae4f2f82ba3cba510ca2105fd3d3606180c523c9182638186090e953cbe897916f03023ff2789c3df1e0303642514ef9819e562a231c6410c72118a185c75f0615253e8a996190c66253a738c2511e5d382e86d922f031a44ba647c0c11ce1279e4f38e0b067a323a705c9e71791372e0da8ad487df44b4840816522d50fae8309059053240e2167c023037e4a0208ec3eb298204740a282cf275e1a3c7a0983b0a663a84a2483ef01553716a1f917295c3033ca4349d1a87e45ba1dbd16f1ebe059c89742cf87d60474b7983b7059e5dd44e842cf876e0b3c9ba811d30ae14b42ba96f3122529f6b929632876f0b3c08e814530761a4c1f594c11e260edcbba96f31c150ede167811d028a1a4c1f594c11e2660ec1db473ba4f61dcc365873a82c3020c072816092f30bb41b842cf87d6517c3ae811d0e4a25e208ed503023a0fac167963d20bd27469ba800a8bc30f8c9de4489a2ea3ed47a6901e88431c0493f42cf859e0fac1af954b023a13ec1b2835f29ea15d40ae963d12250b3e34982cf07d65304789979d076f3be427d42cf93a20faca2f863d0c5e1a4c08e93af0bc2552c1ac80d1029206c42ba8421059e608caff820d003e0922167c9d10292047406881b107d61a4c9d785e128be18f42ba954b0e4a0d74317842129821cc416783f3076e58f424449d1823a0faca2f954b06b21a4c9d785e101a2) (ReplayFast.packedGroup 6 0x1be44c04ab18ea21d34381967a9557154c9354a9ba4ca436c2659252952b43bc0c690a4807709cc33088ad048a248c01d4a9395de2b8c55b935f15d12a3e03a82f694f7487453ad16f02ea3d7a535d16f02e6421247ac8f51a99295e1a48aac942f0c7c6284a1199222f741918c36940f54045628b4d06422b624ffc0d52bcd27562f0951e93470f0c924498f867e263a406c13710192656a9886db2531260e10299aa910b2b744428b5092cf0d1c4b3496f8dda560a4b3c34f16f525265588b6716f50bc62858db082a70bc40a9448f892a123c03c4943843200b249dc483303664fc31f822531492046305881091ff3ea40c890a491eb5214688474f8e9e2d4a46fc6350c7a1ac21c9c68909060e4c44348b991723532319c6330856452245ccafb15b122be8998f6102d6421a442c1b516a91cf6397873c849f2214127489783fa07d40f7917c849f225c12782531dbd225e7388ee2910b1df40b587f58fea093c1298f8c8feb3e3c12890f48efb368c82082511ed51dae7ba825120911d9634287648e9f1d3c58a47658b0e5a6a3a7c0f915bd1c6631c86312ea21aaa385c68731491bf686b990f22591a8686790e10b7a42c232bc18f03224252326d47102c603ac74546098c12061c0c28fe28c1343140c48f848bd33e2412890b08b87170c8a180bf1e45170e06180bd1e71166e6a9877d1aad161e1f183df0d6511ae1a1894487df1c44379874f26f90a3e32f828e803b398c00e83a38a7e3b421c9d81308c10e16463851c85df149c2928a2480cb494cb2891c8803b0cac177872900ca41bc1ab801c80cb0194177c2ef04e60072177ce63003a149c29283a305de0c741d185250a4e00746a783852aea23146f28c6e870b2a6c51242ef940e2892153c4050d610a3e21586b082a70bbc03c403d8bf2366a00ec7291cc600f49e3801d02a61a1c9b1906f09c20d64a75853b1f3e629a135c3492699007601e875d0a4e1ca4292826b0d0e4d8cb65865f1052135c358860d282612545419799003a0cd4147426b807a054e1958065874634cc9e38c6f16562e9c23a8cd4807b0cac19a8065007a1ca40a9854f052a0c7413583850a4a1ca4153866127c6398c2a283ef12760e4a1f7ce630a8a17643a39085240a11ac2c38b5b07de2e4a2c3c3450c9a251432c8bde88d72f4462b83ef853a30b21c2c5250e520a9c33093e31cc615142938c9718ba2c4c5088d0527fa24ec541865727ee2e5c6628345042e52da135c0650a4a1ca40a982a7325e398c33093e30a8a153c14a83a304d61accab186ad0d12161cb80839500de02cc06782430586075c764802b07663b3c8f69243210a49b47fe916f239207f41e4812d2e250a9e2a78703110a530c75798de84d7054c731866127c601942a2803d0e52153c14a852707460c74302992f054e1bdc3a3866127c60c74aba91ed2486421490288cd002e04bc0fd938504d617644d18c6d1506572c45780b313050a9e302992f1cc61514394854f052a0a9c59b8cad183a412c6ae42a79cc62f04302992f0bb21514394854f052a31cc15398a70d120e142cd83ef170a2ee423588fe8b37324c5f8904b19b90fbe10b83450eae0fbc9a288d7250a22c45f4889718490fbe65a88971acd0e165788b3f0b862c02153c5d90c0a31cc23482a70a4e1a843a086610a9e0e149fb8a5715050e162a28729052a1494b808395229230e2153caf115922cfc55883450df901960a9803d00ca0cd429387290a4a0c7427f82a7070a1acc234849519e20fbc2cd874b0a1a0d044b78945126d166e37585e887df13fc5e886f90bd10e4e55c8ad1161a1dac55543858cbe4f8c4438605129227544ff8a030cfe195437a870a854f197c9f18e6317f63174685827f0e3257745cb4065866a0a9c0a9865f27c600f4394854f052a398c2938525063a0e143598495072601941b182f30a1a5e6400e828f297614fc0ae83ee80cb0e4c39484ff0e961c0c03245118caa2682032c4690a2226540328ba10dee085c2cd8c1905022eba2cdd86f0caa34ba032cc6d17aa31dc5b980fb04fa07748bc88cd11964e1442887f9117201942cd87088a23510caba439391ea2b521c2c2a70dee054c32f93e3110e00f4293831d0c0a25244d183851806250a1c2c8f71222245433f86550e150a9e01e8e63063a2eac6398281068a66b49c488df0e3a65b201ec32b066a0a9c731872902a6153c14a85270a4a0c7433093e3070a00f42a283930c0a35a43048c5f142e2ff464c8a830cb2174c9fb88c5198e14445cc460989fe18243b243938cc21accab186ad288e1a242c39701072518262ec86050fea259c3048beb0aca309a304c0fb0c11259e5c38565177524ee33085250d66558c35686890b0e5c041ca839380de30e4121816307262214a3881d68feb32bc2b28d5e8ecb310c5ee85d301f6232c428806507060e1c49d403d863a14942938153054e00f41c2460984fe085c181403d8e5200f462f8a1717fa252435984951732143403c86090d86341a01ec72918ea297c4a486b3092a143403c86090eca1bdc3fa8c2716d2195410b803c8feb2eb4cb386551a850e1633085270a4a2c5456f8acb0fea0e1457949498cc2181454184950142629c215863f2ef2090a3fad3e31692162c37b87550cb244dc46287f50d5a1a24559999716051fd62ec86050aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x382c11e96950a7a105438580a10816106c19c92bd0cd65164b1e903b0eba0dc41b494fb26b65f644cc81b10f0e1864091864b07fa34245dc99ab1d060f240ae8fc52056108c73f97030f4a1dac0b6899a847b3e9411e836320760574612423d9f4a08f40688359133258f46d5423d9f4a40ec705875d02ba0dbc3c3823d0a82386211ec22b047a08e40ae8e19082a107c3589004a0870344c924fa5a0763e92820c15110aa31ca81dd63d02ba36a4816d2af1c8d382e81680d1324a382c19c96aa9c1740b4068899902ba40ec1ac853f1c1540ee8168da91f4b05747d2502da05a057419c8c25205a0ce4957963d0a7e245a81cc021021540b61a9836ca01f05748074e07aed208fc055902d25a137266e48e2502ca381a44bc8970f4936ae0ae8daaa06b0b3c97f4dab8a7e195a5fdcdab17f540c61d78c40a0571acc8ec92172442652c34a8cf6a053601c17b50278e225a1439c5021a8b219acc1180849b47368c63a4f4b87964e4c7a5500ba57a016a547c213151e1862706d00b1c194066018803520ed405e3948701084200743a6501185a246ba78bcf17319243c278bc16902ea3c5a4a7d011129e08cc8fb50139a7235724a7c94f229940468a6817320b53b86c138f8a9a7734ec77090bb059a46c2807c53f1f7d401660296c5184539ee73d816d21e13e2e7c582149ff714fc6ae4f8b9f163c9c0bb90329fcb14fc5354fe1a0862f047934fdb846630027dac169203d3e9629f8efba10a44bc0b6921c9b3f3bec6cf4f8d8a7e0eda7bbd05923ba469c12b8fca9edb09cc1b74f558e5213cc27c4f3d9f2646f2788cc2109220a3e3428f0b051d3bc677892fe9e1718dc9e8428f8d661984cb2828e9de316740f44dd387820f1c91a4dd18eb65164692c0d31a4936ae6d5816f02ee404a6d5cef102da3c2a69dcee105960b248564d259e4663325e5cd25179523ae06a88ea94f313dc27186e7146913f63948f548443088427e4a1fafa2228a4f3c61132e524e64f382e11271270e0fa81fb03de45da319cf6d138605a480843fd9ba20ff46e98edc86172ebc1858632942f29e450f48ab9156285c79e44e38d961b4427b44d989c613625efcef51825287e6d58bdf025640121e4cd3b1f6a49641e49236896f287c2e584b69df73c4477d816720313c460b881651e213db67c690e29e373ddc78d4d3b87963f6a552cd3b154a451c097813320553b9e7738f6d1f493f6e1e283cd247d3ed61e383cf247511e61e5847927223d2a7cfc5270a4a01e2126c60104993db60b88f6c9e373c6c8a84f979b2238a27c7c06100be0bda66fccdf206a0a6482a4f8d82da40827c2c1bd06310b3e0dc82ce9e4b51647924f779eee05a40b990169eef43a40b690289ed707748204f5f96ee03e45ca4bb38bbe179c5d94f55821a042cada81169e970f2c28d4f3d91562fc279cc3c711e302e44784f25843619ac59e8be10c953c8e112841e9e0b0504a3640538cda014a77fc07101453bd65fa80f917a53bae2ad96888ff71bcc3fd4ee3836a31ba76fc87b108134966928b7a96af14f4b4a494992920c941918b569d930cac4b2989303ad3abe381860729153a7629f921c9d1b2eb40ee8d4a9d1730e41848f4a9ce31c8c7044dfb8dda5972453c8cf0df2526430e88a69bef0caccbe4df59a7a1f8c6a24db199ca03e468f4dad8b12349a6d3c0f919ad368e07c8d549b3706d467c4d75a626350a6b5d8a917e935a607c8ca49acf45647a481672225054e0db81529abf30c46004d5d9ebe48740bb9084883b10746ba415382a61d326adc335144a25e26acc6f70dda316a693c75904fe1bfc9584d25836a2f1a3f6ce9f0fda567268ac7112b4533fe13f8cfe9a230754c5f4d0f836e551ca5189790a562892557c8d70f2e2aba685c3e5086d33fe07d939a91570c941918bce90ab0c941918bd28b1b2154c68428394fe4c7414144c9866233fa162d8fb058a1322255c58d095622aa684c66d1dba1092683ce631611341636d874c99bb1c8c4174cc78dda37dccc84cc58bb22be2657c8d70f2e32b619196609933129cb004c978e4e1c0cb3c4c938dda5af4ace47658eca1ac2648c723050222aa62fd9b11c65310e7198f771c2d30deba78e28984f419c8ac81652225309629f8e1894334e24468966093e7286489949a793e6269a535ca6b243927ce4f98f2502e63bfa054c03f0151306646780952995300e0db82bd17fb1b6c3a54bfb9e7a414c0b5910097ef0f7c54b4bb99bf62ee48c581f523a12fae69a8d591ab52b467da91dc90733e8c41c8f62849f093c79a4a95952a2b448ae4be980fa5a725efca791b5640aa5e8c03129ce1ada5e2c1f103f6469a5e0d043016a3eaa0ddc1bb12e52eee13998ac943f0f5cbc08a1e977307f46924baf80020e0c6934b9980ea01b425146578cae3f8c862818b2235195e32b8f97031a3e125cbc98502c6293a5c3cb87172e430c0c58fe0972f06340c78f8293cb27948b94b879f2a44640c89092952b2b4454a4b859fca44740c590c696cf2cf4bd3803a96a702fc05c8ee295f7475c7ed825123692bbe57781831a112bbe88e81891f312b465688e9d212d116606d86a908b12ba68788fab031e457a568c18302fe431a565d231030e437a564cdad1ee12b1610d90b6956f3f94863818522b925d614089748c1318247aa915a9567) (ReplayFast.packedGroup 6 0x1b9418c86cf0dae1d341aa831a94fb1b3c36b874d0efa190c3728a7d06260d6c11d8d8914fa020cbaa86d70d9e1d243728c2b25325c7a53ec32b0efb1b3c76886d70ace1d3453e877c985718e432186310d625ab4940477d8d9e3b4436b85670e9a057411d8a2b06c2057411d877d145730dcba78e0502da370a3bec6cf1da21b5c2b3874d0b221d242c986390ad218c4358947b292236141dd823b02ba372451597f330fa0d54b1e8c2b1b2238ec00080352eca1df4b814d9183ea07bc71f4d898dae18e42c885930d9e1d242c2874d07c2078c4ff8c2128f528ae11d815d1886159c5518d830dae1b3c3a4874d04260abc1b08a2a954736447cb8d8902de381253ed5312e11298e5fd842f8dae1b3cbba8409b1ae1d3211dc00107061b5c367856b0ade15c4a04874d1e8a084c0a3823b01a229f4bd189fb15463acc75f8ddb1d4e36cc25c842f198108ee2b786cf0dae1d34204856b02ba08ec17697308813190c372836306ba0c4a11dce171b3205ac6ed406984e601a4385900480d340143ae868714c6259c034900b1f7d01a61c089670d0e01a420481a880d31a1c3ae816131da01a411798a5047608a2802d00512ce0e040db87710a7d404e00d805f020d403e0698f23264d402e06a8415264d40164b38fbf14c60574402875f2c7a0e0414281b7200a609c2a985550a7a13a420597f6a00b259c5354c2782ba579497a4a6384e6259c2118967184e0db2530cd3514c217745314c27984e259c53d4c27984e05726b0c23317f5321e0318061190d301671d8c05034235827fdd6f318013faeb1d961708c93ed6890915f02ce3d3a6d5c6870cbe3e94a688daa9f4b1a2422598130d613e4e27884eb12f93e3621584609e3748942ae922a9e073c0c850816721253bce225849a9ddb04a409990a6854f197c153864a9bef17fc1b74cef80420482659c0e53281259e19a83818702259ca2c83a30b22164c74a8c0518460c9420e43a38c725c6c139971f31590e0607a83812b5e14fc1d14bc5978a33ba574cfd30d5f09448d7418395d206240c18f9a87470e044b383a31df636a47df44098ebe27fc10d840687030e8c04180f50ebe0e04a7d80d12f72086c336832b08125154839920d083e620c14686af2629102629f84088d5f075c1af9280881303d41d1832b010610241a891d529b5102607a875f07460e049ad97b904361abc659832b0cda639c0a4904329f634e4b1e8df709ca102490e925d1ffa48148429265079602ec018829b101a49b430b95f50b923bb2659c773080d1abe07a83a307020cac10d97b90ebe1abc6594df7a6de15525f5c80514d50e061d180f52c7a37dc78d9455065a53e421e94c92d2a19ac36586d1241a328cc4185550aa60e04075935532b64cfc46e860f08aa1e6c6dc84f917d63bcc9554f1b874658f478d8f439fd6520473b4f1b874603d418488051fc93b9680681851ee937de07a8df701ea0e8c1848c2712ca09cc77292cf06e13b9607a830914d53426013810a87470e8c07a92a3074603d46848eaba9f60d641af8e0a9c53400c4cf818b1fb9382eb1c8dd1967a37426f5d3410aa5374611f8be11026075a6d5c64b08a63b926cac3512d8134261d189670845264e344864b087e1ac2334d73d1b1238a40bb8dc2812302440ad43a3932619a4372864301ea0c4c19683a297f75c1471949938cd203d418497688cd303d433489930a7e2fea334cd9526b62fec99c80f50ebe0d441878555184e14fca2a83970a7a19a41f384250ee64b0a613cd09184d36564b38b4b1f15359ea2a83969a131d7c1a8830f1967606c2aa4c2790a61502612c0d925ad2fee4b3901314f6259e19580f4927324e44b38eab21352ee63308687319a035413a4a8fa37a3e4c8644a7f984e39ec7da90329423629c35986852f15266e03a807705ed260e8af906d02ca44823fac6d30b9a06f23bec7f502ca1df24b3c1870306423249cd14f217605fc883434594220d144a44933882a126a44bc0b1196602ba43fd31b31e91dce2248f008c673f5485d818b220d0d161a28967064a24ca28ac6b10d661a1430a428f851e629a264c3cd079637aa09ecf4302ce442a07ac15d01ea13241b38361084603d4264820f06b60d9c28a813d05ed14560ae963d0a39132631980f501ae266449c85150992225cc7a83650ee63fec95e94770cd61b2c36883810f1665fc27c92d710fd24e60ae877301ea18cc1b2889717f6145449c9044912f18cc07a80d713321454b1e815d0c891dce07a863301ae28ba319c0f50a2a0dac11ec233067208f228ac0f506ae0d7c0ae842301ea0d5c1af83530f0e403c11b8dd10ee5132613980f489130d7c1ab88b2834f29fc1f3931d072503d624481a701ea0574a798c0089135c240d344239e2e359a1fec6870d1215521c0c53d0ee5069e07a81a70672402ca7d8370834f069c07a815d0a7e3c3a0d3c1a700da04320d3c0f5034e0ce4517823d82ba3e320d3d73106e103d681d8e0b0eba057411e963d067251dca2c96950cd64af436886d30a7a106c20a840b0142027c3858423324a0db478d8d950f0e3e3c547864b07fa342430184890432260c6a683cd099203d4b5a813d297a13bc17b94111d9e07ac31987a5034e1454819816d21d503d678d8489079a180c6ca80f51d0600b41c09737142e504444b86328847)) (q (ReplayFast.packedGroup 6 0x1c31c85910c62164c358860f323100de00386390b2218c42c982330d62183cc898d4d2f565c82008c54304660fcc23188770ab6001c00083830c72164431885930d62183cc898d4d2e420ab4bf980510022010c5378e2b1cc1004600385930b2218e431886b10c1e644c1cc8001006a0164425847f1d75001e1378007006e006cb1980110dca16442109299135664f201bc52f000e10bc0a4842101b20f7c03c826f0c621b5c32186cf006e61a43a5452f9da210bc00386d70d9e14bc2ca89310e95165621780070aea14bc0a486d70c7218c4367874b0d625ab40d8452f800e0d9c3a386390c621aac008800107061644c898b3b05da5ca4bd0442f8d9e1b5c3a68421800e0d9c13786430c62611a137c6d70d9e1084137874a884310841f18ed1003a001c0a485750a5d07b60f681ff03e639420f6ce8903e23982003c1ed0b2a001c372842f057608bc32190b72cc910be2ca80072cca07b4bae971a884f00041c185910b265e842134007800e10bc76885950b2e07b437288f3058208bc2c996f50c621b3c003820f0e8e052c008800107061b5c32087d72dc2109401b8a8113791f5e0f686cf0c6249fc3eb8544937b164cbf4891491e7001c3a3863103da1654bae86cf24fe004400083830dca16441ad95771d2a5e8456047b787be15cc934459583da0dc417681ed2e525e322abd9130aad07b60f68ed08aaf00042c88b0f16760e1c57641ed800e007436b86cf03da0514bd587d70aad0076290801c8aaf14bc1f1874a83db001c0f68e630ae614fa0f6c8f30dae1b3c3a5800711e60f8c2ab8001070619043188233084a07b47318001070619043188233084a15020f6d665000e004400085910a5607b45044557800e23cc2ab86390b2218c42c996b9041a1ac4ad0455787c618e431886b1137a0e64a96855711e656ac00380110b2616542ad85210ace443472b8001006a38d47428ddd025e1eda479c7d70b261654003801d221a1d1c156801100020e0c2c897f32fd25e8459c47d7800e10ce2b38ed6855b00041c186d70dc61b742c886cf04160ab474340079da2398c003853e87330e6471780c71c49001e0038e5483c7000401a8e4b0f4221943eb8e491cba60d47614007800e0bd423480110dae164431885930d9e1d249d185d903c6084ca3d93e50922296c48a98af120223dc479871f073e0f9421941ed922223f41c388f2800f1b3c36b874d0616001a0e2ce4d03da39920a1ce4503da394a003c55b000e502431c85910c62164c4f89903038a08bc358814328f50716210855b0dca0b040e249f18e62156c71d80012e6a3b1a4dec9bd1c8207d4721412baed604aa43bc001078a0f1c7584463aeca5d9a003c0011d8e0f1c008873100023b1c75d8de3000e36820e2c0110e62000401a83830b223b1c9828e3b1c9a378c1e38131157223ec5858399038a4e52210c6d70d9e1d34137c01106aa295c74c4143a9220eec008873100020e0c76393051d5a378c54c8e00802300441378149028655bc0a1801104de1084ca1845d8292639a210c01104de050c00e8bf70c7209bc31883650d6209bc00881430dae16442c986cf29f60d8cad0874a84df0044137887708c621dc13784210022050cc42977508b921de1378011028a10841ef81430aaf0074297426f884209bc3348a2b304e3a4471981731bb509be008814308420f7c00e89f120ae2fec11c8d611ce600042c98595221a3a9c1de852f027e37c40278123000200d4789869304de155c3d24463aeea2a8a217c2ed2b69108621086d70d9e10bc3a582ed14f9108676b8011028618c4231801d08423f92231c1430dae18e4231866914c6360a217ced710ee00443a3814300020e0c32086311856109461b9017003a15142178f30986f004443b814507c6050c2974c2b802205141f1874702861b5c31c86e50b2218c42c986cf14fa404c2978039003a1ac415d820d2b4129f6ada801090ef00440a186d70c7221dc3348d83003a298ea758e6c90ef0044b8a874702861b8c318846309c2405c45088770a7e3d42231c01102861544b1e846290ef00441f186d70c7218c436797472f4600e435896ad2bce028c010977b1b491f4e10682ba8aaf36444de40118022395222ed9a31c650046008830b85da5c22008c6d70d9e1d34185845d00e2017406c8011281111760a186d70d9e64943a6430b8aae3b2c73185910dae1b3c3a485930e9a0c2c9d1947b0426078c2ab81430a8a221ccda87d286170c2c0a180010706190431884251efd0c2e43b855702861b5c37185930b2a6214c8184f706165f0ca04430b8dc61b5cc8184f72e7618e4320845d1bf257841858cca90ef050c7e38c5e8aaf298c4f88bfb18be640c67689ff274629ac00083830b221b5c36787490b261d34a3d8ceb10ee050c2ab4a6393e22fec62f80010706020c3208f1d0dae18e4367874904ea5ab24f8ce63028614fa4dece411cd11f4ec0587d3002637e436786d70e9a14346c789f08efb1f5c41589bc86173aa46da414382863b5a095ce310256379a11dc043008237a20a1c23b0efa050c2b38a631885050e36b86cf0e9a0c2c0a18c2b2a624b72185c6d70d9e1df411d800107061b8c318866917f6360c2b4830b1ef51df63be8a7d186e56d4bba98d4986f29f42178c2a94fb29f42b38ed094fb29f4615c6430efa) (q (ReplayFast.packedGroup 6 0x336c195821b175a1c14c5080a71ed1111e16e8446861709cc1958ec905e60dc20efc5430616077a30dc61b1a9a33dcc0c8d1c8c3710a430d45e1aaa6350a0efc5830bc2077c67d8d211aa6129c2818bab0c4f1a0426141df8ab210a430d81df331e34720efd98f1a9a328c67b815d18de140c0ef461bacba23143089991265e347a2f0cd570b06156425e8cfd1a461784cc78d508bc33554266d65d11962164acd44bd8dda1bdc689430b8002150c2c185590616197c2a788870d125b3c79181a68617150c266830b097a355c6908d4f182a31cc3398010897b551c17687510bb2355c6a7867309790c2e2c1855928060c2c6518d5719f6348460a8673094e1c6c37f827d2572553c46c8d4910b239c4a5a8d4086170c2c3eb44cd8b06133444b88e706171ab4aa3953106520bb418589792cd60f741089532899b13343a28d51182234746378011068e189c30d89b6899b551ca9882ed0e1e1d442ec89310d32178426646998ca219cc9b288db11ae223c3cb86990fe25982498ccfd1a4631d4479c33f3339239e3a28ca2912f150c2c18ca30b0615643eb87458ca21d1443bc6732656212eb2e96570dee2fd23a2ccfd182e348cb93832501f6526413e8cdd11961d14c72858905ba352c64b8d428faf0f9c3569547065225e418598d5267260ac40297c31f191df61ad87508dcb06d4596464980021a2431b86490dc91dce000875d17711d0e6a68c710e3332bc5c5451d80021472372cfa508c111f60cf847c8dc70d2c18d46dd866a265236bc32913091b3e69f84cf18251ab619489948d5719f41cf862b022a190e0ee86428cd3636463946438d8e013a320cd2119b235245d58c730c730a04315451d9bee1472318cc3112721474bd58a29015d0146330821b00a1180e9ab8e768b2f2594139832b04363e141b845959dc635422c9d2a912310b16376965d119621ec3aa86710bbe0b144c845918bbe07845d54557995211b466d4533986214ca29acc31112e391a299ce77125e3ec2297cc6f330e3352266cd4518de4d149438918897b3524aa28baa88ff07746074463959240ba1d1d66107465972219d3751ba90c2e1858750885f1ddc7974427a6ea391a210c60307ef3f6c53f43a3864635621d0c3f713010e66b2e86f70dda2c421c1c38315de43bc0c78fa887072bbc8ae437f867e2b7a1a5c6d31a090c16bd1800b023e63dc09042ad80021d0c2ff41838676060a137d2f71de1016613e80588477257c4ab4139b1c204e2116c5710ee507b616e8e0c83c702545e041c585020c120b4c32b1589050e01f83a082570efc25e4059869630f2028c75f11cd013e38f91e8806b05cc65f4011868e29da000c0011da1001e24385588003000402f801100ba40dc0034011a8b200040088035009d001e00098af000e321c026804b0092164c7638e012fd2362c756404f800e321c02680490dae1b8c2c88593279614d46fc8a311446289c2ee8ed4806b013c0008019006a5d54028404f8002001c2c88593124224744888915009e1bb4a6987130bba13fcb5e4051802200040038967118e2a8a027d8af000e321c02680490b22164c480891d122224542ee8dec806b00440038001190e018c156896700a25d6c027803480a3001c643804d009216442c998af2e2228745308dec8023001c0008c87009a012c02486d70dc6164c00893cb00a215cc6fc993a80a3000400886e30dae4f2c02f8063000e14cc2c14011800e0004643804d0096018c2b385690e320144c898059084e3b6c74a822f00222d0a02cc569000e0004643856700c61c640289913009a012c116842680a362bc0038c87009a01242c88593145a29c454298671bd9013e00386e5070219a411782c0800351640004035800e18e431886ad180a00d201bd78b06e100d600386390c621ab4b9940018a7e00042b48ed6800310cca2c996f0001004671d81751b41000602c8037186200dc00888770ab6001c00080350dae18e437286dd0b2218c42c986cf009e04ac028822f01a6050c15d8e27047605a4355972103da1e84086810b00ea008405181e307e6131c1bf8ded083a2d0c611877d064a39120b4c0072ea201d40864143802200dcb7d80070c7218c40a186ab2e6638ec74a81691c39050e008803700a25c2414885910b2e08bc095804f0c8621dc00385930c1e4a240e240518c8618c4ba28050806f004401b86e5320628ac0a1822f058209bc156c0070c7218c4cb0426f8b22001c2c983a30c1d050e00380010c72164431885930d62183c5a199131d86377c25c8b0e806f004401b84cd01ba013c2318877000e18e432186e50c62164c2cb82ad045e0b0413786ab07063734b9f97211846050c5638e3702e6377a1c1c6e506b655dc0ae426f8dca0b04027846310ee001c32185910b26165c307826f251237340e242ad800e00041c186390b2218c42c986b100a2183cc8982ad2e520a441cc9305000e16442c98d028733001c2c985910c7218c4358860f1d263b0c71b8eb700d6377a156c083000e190c37282c1324e4a0201bc0110c861b9451583191402001c31c86e50c6200dc11782c1055a6584137c0072ea201d413742ad8dca0b040038dcd156a2ae407c8ac684df084400382f6806f027c01b4011802201665d78542806f001c31c85910c62164c358860f0aad004601b801080a3) (ReplayFast.packedGroup 6 0x166e00093268b2b00048a4459180024cfa047c001011d14ce000981a8a5f00044be408580020212220c001088113a600095fc85670004159445180021142154c0010551133600096dc89830004b1f44bf800224d225ec0012c8910ee0009536883f0004b0e44078002107a1cfc00128250ade00082b68727000420342d580024b42074c00101d104160008104854b0004976428f80024b8a12cc0010c95095600086e8844344cc8b988f928c630c476241538e52054a10fcc310dae0ba4009411780021d7c28687290ea244e426d81df0b8e09343258117043e08820efd4672869067e3a895471fad067617482eb14b5013e2a1804f165e2c1c0ce8b2f0b06152458b819f15aa03e419f92b5165a0c84a9e8abc833f160c2a48b170a962bdc1a8938d16522ab4532930f04a906760ce858315aa2cc43728b3115aa0d1c58386f7033e1564aa18abd064209fcab3986311ae2cac9a2865f2d9e2ca20cfcb31160e1bdc4c0998f165506762c18b31160e1bdc0ce8af70ab219fc0cf8b2d1d3e1fb429788db11ae0c74981879731262ab43b194d3014e0d3c3118b2704be65640ee8b28833f550c55e8b070dee260495c834d04fa328c46d88d90cbe5b3c9c293b7155a10ec594419d8b061d7c5988b070dee06744c08b2a833b151c04bc0010cbe156404b83e730361a2444383932d1a3c8c2d788a2812f000432f8559034e1a24791888680b3162c36489be809f013c02c85430b06067433485491a42152c66c8c73012e2eaa0cec58303be067c2a482a5000215242a5875d022a23cc1478c71188e1a1c6108dab0a06096480780a703390a966d88c60851f1bdc4798c71099a31ba12ccb9b11e62dc20cfc1df0b0615242a594072a7a06a412c8d1d1736067c630425992ea129c39188f318de2f4c6238b710ca2229c3158cdd10ba31b42c494b518d5077e2c18c5302a2152c660854919ca314c5c88097814e085c4e2404f80b2025c2c185491a42574c2c185491a42152c66c8351271a3524ab2867b073e013c0ee8baa812f016404b8542833b3e0c6188ee6812f00041a8938d16ba160c2a4854b0eba09640ef81e9051e025c3438cb7184236ac2ec900f033a0a9468d8d47174a140c1a49968854b09ec5cd8d1f17fe0a8e1a482e10cb509ee532930f11a9025e04b827b19450a3e6648cd71712334c281834903ba46e20efc351271a54f41d489d3194619440ef827b8ca209ec68d8c0f174a129c08a872301f60d244178def1862373a13dc651051e52645ff8b5f04f655da147c8cb10b229945cd83492a15077e6648cd317da129c0ef425986a24e346728cc119ea045433d839f1722190c31541df8b1633720cfc6511341067619494c72602287c3ba4097a6024d5c82e4059833a025c2cd828f0a86025c0ef819d279a33642c18d530e2265cc46c887b276e1fe446d9385033e629c5d5868500b235220cfcca31aa61c4467d86f1069a16446a48259182a4d7c07d99a704fa0b846a085d9054a0b5415186650386076418e85b52a52106c00a405980b262246a084cf182906760ef8731012e0a3c263855b2aae2cd467d8a5114aa305466c80fb0dfe12f43348c73068e0c7c13f986b2e5e661c40a819d033e1afc42887f9166612fc4a5870903ee644225eccd9182a33ec07d832b04362eac38280a72cda29fa21dc1e103ba17644ec898a874710ec1d1847d8b2a353204bc4bd051e077c2a180970b0510eeb2e953e812f151c318809702ba10bc1a985331305025e2a384290ab613a423e84c10d020d3c68a89cd12de236c46b86210caa4c0c42187970ece0c74c4985e3014e545c21d8261073a1acc1b8873d0bb20b7404b8cf48bc7334cb468cd089832e941a6968d12de19545d1447d85f2197c349937b11b6235c9c287972b96534ca8c87670ec6130418e8623312609bc34c8af903ba178c2f29273227a11f48e14699974649dc5af4631885214bc31886510ce60e8c36088c51b5e31c2318cd4d19aa31bc19187ec8c3b26042ca87428a5f260465144e999ae19fc5d492b911b6629c13993850d0a1accaa88d46897b0a3c0ef8543098e555c59a84bd02ba1cc41f9855b09d21a4c32f96cf06a610bc4e9852f02a241045e98c5316e231b431880fb1ed514be8739119222e06740cf8f4a89d321544ba84e90dee260438e852e89d333dc5598bf4897b160caab88771946213c185444783ba3e9a12cc0010e5e1d7c0db8329050a25f4c498a731122096427484af2dda48342ea95f508550a3e1478d5687ff197cb67428f888e12f40ef85830a8e33f46aa828f1aa2597446688cb270a1fe443d83ff1836305a1ffcd5519fa12f46d18001036e336c3af8f93050a0ca45d684e93126628444880a70e2e664c7d38f891a960b3439792750ba90a3e2c1854303be151c2238d5519fa0ffc60b828f0967232c3fc8c1a851f33f460b80fb064a336c5d680a71aaa52648bc861d1a86629c139968d0c7e0a3c6a5841b2bc21c4c34c815d18ea64741a18d271f2a12cc7c8469986561c147b443ff8a8e336c5d680a71aaa33f4c538273066a49dc34286b3051e577c1b88d431a96176420d95e103864b1c16e82b10caa1c4c74683ff1f7212e47b3444783be2cd4aab84470ca219546a8884f1a85111e67e8c1701f60c94a4c88cb118a1fe4954844706961a6448c8c748d33)))) (q (q (ReplayFast.packedGroup 6 0x600c10495f11482002a2d1c0110a4215a427f85ad0b4633922d6c71d0dee37f22d1c67313021ae42614569896600442b384932d5e14846a88cf71a3a13fc2538627174d155e6ad8bf48a0731bc68e8cd51a8a18e45d3437f93720dfa27ec349131d124e008852b0a52289424980110a4215cc2b3950302ba13f4b40800b28be18fc317954b0e4a57840588fff0856090c01283550b4513f6008856702ba1484a8183531529136e25886be8967004429585290ae6282435a874706e20cac00885670ae614a42958a090d6a1d1c1b7984b06a5124e3b08542891b196432a8c9e87eb33845d443b3a8420f4cc049433328d0e8638b8b60870f17fc3a640598e460162182ce6316590c066cd8c5282fb023412c4117b1522f62008c11700220c04c3d803b807604f656a8b071cc603e4596403b8a7200ec61d8c951cc635a201dc53900760c140a8815d315225d409e83f51de904f673181511a9a304c1d080fb29de0cfcb9788190f8e05f404a947706721b2c1d99441027a11b46d343059cc60cfc67c871731523bd4c358815276e2d84087811519ca152439693c709ea160ca609878807731bc6298e6318e21bc41828c4707ca11b4a3b870718d60e1c01d430582ba152c9e3830518c23fec08a85031e050fd607d831f0672662a01dc5e730e5004608b80110a7262a432e8e6328ee09cc19c870706e21f8401d8c071392008cbaa8eff14210c0608b853903bd0a4e13f80fb2e5d077e19998930cd6086cad798cb139201bc10496be8023045c29c801103be0a4c0ae8300876733e495e839b1a7e0e1c88443a1863e0882180c339084629fcbaa98a92071077e00884691cc614e4c54843d28aa077c18083a115262bb21d0c43d1cc62cb45958b07164e19cc1c3966886030cb4163cee114fd077e5a595ae802314e42c1801103be0a4e5988ae51cc62cb45958ad5160e0d1c2e29313164d077e73198a9087a51546518b2d160e2af49af8b268023160c29c81df02ba160c0088293058e2e043888c3b12da18a2163c71107420b1c637896d2ce50b1ecc888d7250a236442888db10fa194c38883b30de263bc2438151058e0c0470d9127063a39ec1fa8894890f4c4c63543b398a625b46b543a1974e664446d88d710fa4a145c88b7131de0d1cc358ba326d62d7a149cca9002235443298bad0cee33f463a8759323a085c1d085470aae0a4c66d43a18eb2348cb93850328b6384c6a18cff3259004673195cf1a9a35546528e631752194c3398e6318e2054410b80111a3e151c66b846d0527029c1f28e0f0c5900460088221b152304a0efd4550a72077c2a3843d3152398c11082930742328c64f8e6b17c50e8621e8ca30d02664446d887d1086223c1d098ef19a211b40538d0a874333044d78cf28527328ccc888db111e0a4c5bf8b5926be2e0a149cb89135e2e8a110c34d1a9a329438e8673264234fc46d883b19ae26cc67c41dfa8aa0cb421e98a91cc61c740ef822107420d3c340932119462ffc67282931a310e860ef82210d021c741a6932111b24edc42c81152b362d845fa42218d021c741a6932111b2347c3ab8d3f182633e42538e7083bf1c745d48ca30442077c5cd422186764a8ca89836d3056271a0efd32311b24edcc0c811516c22d6a08bc04f02ce045c2b48487289a2ab441f8af6822f0e840b38117009e15a46e281df0ad2530459683b31559077e2b494c10eba1c94b4082210a86124c246850d03be136a1d9cb2916562f0c59741df8766077c014947e87430e840ae4415a672278a1d0c04f0742045a209c3511c211016c938854874716b43be43a18ad21e62110c6df2d6a047cc70875111c249c208bc117165e059e02785430ad21204249841522e63d840b3822084f7521c3b7421f84e6508a0cfcc012f56108a0a9cb23162a2c0c13d8b48822f013c9d4804f0ad2067c2a18481080a104c20a811702a62cac5988af7165a0e6438889e71189054e0278569033e150c2028413082a045c2068153043e10a41d188cb0ff20e8467b8d4d1836304210fcd51182e355467e84b31095054e2468493090210a423481530852187410f944d0edd054e6a88cdb1aaa194433a965d119a223c34b85d90bce178208bc48d092611a40a9811716562cc4328884b119a223c31285d90a1a1d4208bc493091a054c27e84811802045c0ae4745a902215230dc0eb286251fca33419f809e15a42a18481092612340cf8b2b162e2c1c5988af70ca21bdcb54419f882a1d1430d850d0ea217643b48cf71a3a067c66a476988d219443398697113a1e5c3b488771e2d067e3a885d90cfe129c3aa88f3257209ec63788d91a8a067c64b8c111ce234f23a2ccfd1a461d14a288d548e8b14346a88931033e1d1243bd35715c21dba42acfd906e1026e04d88608fe30ca41b6400180023e923ebc00120151d8e00088ea854f000415341a78002069a3a1c0011b551cf6000992880d3000403447138002264a26cc00109b11c260008d248dff000478246e9800251b2364c00112751b060008f1e8c9b000432646bf80023d72155c00105551ab600098cc8d3300044b0467b800239d232dc0011db9192e0008a668c87000458e437980020de2318c001139508a600082288bff00042ff45b7800216da229c00108a5179600098f28bc700044ee45b58002267214ac0010529) (q (ReplayFast.packedGroup 6 0x115c01086670242183c7e486a1022a05fc5b781dd21f1073e63682250d3e047c9ab812100ea00a49de9789039e4712112cfa703ba2de45bb82c516dd019e636875d278e4dd403382251f4d019e9ba8c6d04c21a7c27780670c1e199c326941f044b07745b84067a38a073c326866d0cce019c3ff92610e6647fa0e7d41f283216f40ee91fd0e662de2054c27118da1d74c0f985b039e30c434f8aa504324b5c05493c7173250c453f8ad481531a7c8e2811f26ae24fc5cc941f283253fc21681f30b7a07741e786c11fe202a47ab42198a9216b49ab8fbf15a9073e63681cf0a92152c2b69839043231b45bc8c65189e07740538fba843333a46dc87332389073e96b8ce91f4e36e42de849e810b0d7c1a8835706b65304345872b0b82021425a98e3307a009c6ce81ce810b08441af83510e561a2ca6085c104e2021433398eb13f6614c0138119039f51c4723408584e208441af835106ae0d6c16d8069050e1cac34594c10b821d7421a8447096e0f5c4fd983f039e089410c86c1010a113c1be83f0843353041238219043a0adc6188d9d01d622cc56a42b7a9820adc203854b0b5a0ec40b1890e880f206c6748fa71c460b3485582990bb90adea6093c70a9213745368067029a0394219422587ae1d742f285ab25ca113c2ca854909de019c6ea41cf842209c44fd83d70e561a2ca6085c105b60d6c1a8835f0eba089420385e5039e4ba450284ef09ba0adc0a6440786ae084413889fb0e561a2ca6082db06b60d441af875d31ba091c21285a906ee165431280e909821c240a68ad909ba0472112c75d0d82089420392e902ba13bc48744478e561a2cc2985d728560d5c10c82470eba09c41a886ad004e1a64085870915a910d6345875d07c2610420e9853039e08643b18246883b09c434594c10eba110c96b87ef0a9216b497494b10d8217945cf42878e561a2ca6085c10eba06dc10198e30bae0f5cc1f8435057212fc15d8c31050e199c2dc8377083910d610198e30e561a2c2eb83d703aa60fa20ec64b1c8d080e1018658827f1634cc9406984e60d44034872b18da00143c2835b06ae0d7c19d813f083a4af4307843530ce176c63f44359d7a168c766441d84c232345bd8c89088e177c0528f0c827f01a43c1872d0d960d5c1a8835f0eba30c49ab929111f101a616d835706a20d7c130833b0b7601a44759381298231b409f92bd191a2dec6448c51014e35ea09fc35111d65304636938106760d7c1ab82db0b7601a46188261083a1cec09f9431023e243427f84890ffe10d4425448986ae4cb428f813d1f8212223ffcb791902353462780a72b2d10d639087ff086a2daca468c4c886b10d463747ff98ae31643ff8c44921b00441d9890c827f04fc0088b99121b2794425441d98da2dec628841d2a7123ae2dd890d11d5176e2ef85db190124363c38c3106a21d7409e815d0e130d5c1af870891d716ec3c3833b06be0d441ab82db00d230c43ae88eb11f32b74384cfbf091208de11b870891d732245bd875d04c24d5c9e38c510c9a23e4053866718da3ef47864069a6c61a7c47580692d1600449ab8fbf15b901a60348adc91f34d5ca3884ef30a523ae9b1868733061f5c034813c8bbb36dc5eb45bb86be0d442dd8c6d29821a2c2e0815d1c8d17069ba80cd0156115c01196ec8b770d5c1a8835f0b7617045bd8b79257a2dd42ee827316ee183c6dc982b26ea4f1ca208b6f023a2dcc46ac50721a917060ee85bb000a0d7c130833b088e0294c1593751e1a4e042ec8457227a1a840bf90f885b70d441af8049008e012ca3c82db18da111c49642db86b60d5c1af833b11d651e413085c111aa0b6c4aa80f9126d235654480f914050b6e10b82810e42077433e88d50fce1f949db928505b64f5c025804711f1170614094790096011c73185c1151a256c39081dd0cfa085c46a87e70fca4edc94282db27ae23e6ab9818b1f3917061918aad06460c8439287310502011c10b88f90e4261140ee867d11aa1f9c3f293b726324a1416d85c127ae04a42ec81ff05ce1d2c40481b70f76556cc7f817f1cdd23e6a3c891491d701241af8357008e206a199c333265a077a0b3c56b0ace059a473c32b312923561b5837106764fa244bc04928012256394855290ef13040904851823a54f2425cd35066233c2424c0110af920be1908de51092231446b928a8faf365c008417da9a205f405847998e225644add942e8b3b1a142ce46bf8d7e2b523bec58b0e3e326446a476991161af43ce818b04bd00ee2b3856b00751676a3b8707111a19743ad83392d2a09ccc52859d0fae016a36fc2170e3e0774650413da9f204f235fcb2d01f22c1a35ccb4501f22c3234bd12b03023fe22cdc273115a608c2cd4659a856243210fc2ed043d194e82c91dc8c730d9c73b46298c52619c5de85e7177d18b655793548c532edc5d98bb48c4f06dc39482ed2a621d2c2938a828c4b08744a1440fa05e3dc40c0901c8807103c20182588c3b057489985e1b23a31d22e2c567002116b62b480110ace3d04a81827a8b4760ac1b843b58d665eec42a4025815e02ac012808d076909ee13d8dc48ad3004429095030ad2124c29585290ace168c08e8cfd0ca2047427f85ad2b6a2cc4b9386f70b8a302407d9979293117163918115182e03ec6de882e8b5b1d7c19489790c62) (ReplayFast.packedGroup 6 0x56a4068854f2c7a182c3068605089a5e5411295311e160b164d5928111ce0d6427e8b84850f153c3648491007215ec1238558844b1a8c3604039803e2a9c306860b0a5638843a0854f056e14841238491044a5f4c01c88870ab2002c1da815c844b091c00f8aa70c1a182c2958e210a4212449b8855913b6013492a42198092391a00fd80f0e6208641238225003e257a141c349171d007e55386050922007cbe2842b314d0896248804f0b06404c4848491008e393c0248a1726e20fcc349855b0ab2231c2638224848f1c94343906f00b2308210ccaa70c0a11dc24883ff0a9e13fc290873f0e8215d414a856726c60a0c10c89a709b6293210cd80f28062a9c30285d909220ffc25982191202245447b89250d8e1fda112cd9f1e963bba10cc9211202245448888fd11ee1bd43be404f809e161209fc75106ce1612066c56b26b64ce429f8d6702b902a62a481ce80cf3f0c1668f8880b30cec1af835106b60b6c03380a900b2398c14080cd17562e445d086f7092604fc5cd8723094e086408e852b0a5228245d34219ad022e247318bab04c254f43a8858516be1764139846906422e9c362861f0cea089209fc5210431033619d835f06a20d6c16d80670152016473180cd027e15a4139827104da34cc328986f18160a1ca9e413f8e4a34dcb4080111b2e14843458640819b019c10b833b06be0d6c16d80a900b2398c1408261027e34dcb4080cd19b104fe19d835f06b60b6c03380a900b20b1409f84ff023a091c177852b0a522892177c551309634ca123d68119e2345c69986f7329a51942d885891a5d04fe19d835f05b6019c054835b00b20b14392953d0e9a1c0c09f968119e2345c6058d2f329a1c8c1908dac827f02a41ad875104221c943a687032a7a019c16d835706be1d74130833b027e15fc2c282730f0e0e8c1f08613083a175ca158de1048d0b1613093c705de54f409f82198a9215fa09fcccf18160c841c5405984e604fc02c8e630e4a1d646a78cfb0432348408e87232ba65424a9e874d10ae305438189cf1a81086633b82171cc609849e38cd9014e545c23787eb0f3a211445284370c421a6c2ec82ef0ea10166139813f0e4a098402c8cf70cee200c10c811d0a4a149c2ab40598e4a098437b82c500b219dc08e821880b30a043ac8d1d094e548c02c85891be90b163928261278e0b1466a827104da0e2c7cf83212a7a3042162c2610cee0bbc10c413f9cc61c941308bab17222e9caea88cb10b209c4136950917364f1c7cf8b890cea0862054c025015204fc39682db06a20d7c3ae8549039e148c0ae829509110336a8b87e5250a63649eb4025804a02a605480671aa603e467d402586be0d5c16d80cd004a04fe1a8806702ba04f494f8151070244ca012c54b265a0214b4181cf0e763d043db8024819b0334a81835106be057421340cd85b60d7c09f855100225a541a8815d06be02a4033835704c20cecc6c82c517560a0410b80cd27ad0b1609c8426827f0d7c1a8813f26ea0d7c3b7935705b6073c1a88a38827f4dd42ad855102ba002c08f950300ea279413989fc819b205c40a9303276e545c6668ce317e204541d040a980ce0334191827316560cec1af835106ae0d6c16d8067019a0c841918273058a1a3c9e38aad04c21944054811d06fa304c5ff8c0b027e04542839417181e499c8b493570e56170434b437d82722cb40ae8b2511aa2c5a162c32106462ab410b826126ea2cac1628203165a194457b84e501f219dc10b80a72a2e3f4c7d58fc30fca1e7417182cd250a22947c4889931f21a7461881550bde11c43ee8f74858b304c5f686ed2a2e2ec43f240cd86ae0d441af80cd278e4dd48ac8fdf03020b12066c35706be45641be982b222605fc86080cd19de02aa1bed159313e444c9ab881a858b057488942b789824efa123c66d0726091a143cf9f023900960128ea0810b1a1c04240a9a78e152c05442198e9a1d443758e14815304740e740858ee2660c36587d680cf021413980671cc61c9416d835b06ae0d441af833b04e209b40548a1500221d343a88a1b0e0629241f09271043231ca112c89d0d3508660e78219083a05346849852815309b41388e630e4a02a47cf93c70e9a1d4450586eb0e0617641128c8918f22f5c63f8a3328220a6461642258bb209849e3822516f632ac5b542258cee4ca463940a99cc61c9413080a9023a1d343a886eb0e06176411285d904c231741438b6c844b08945b78c67050f19dc99442258e460454253822518f62f5463b87550ca209f42c48e09139e1eac465880110fa0b5cc3886fa844b542442d8857111e1e5caea8b7b190619dc6e340a99cc62ddc6448c7918c62f5ca838755044a1c8c3a587030151089608a87231cc632243aa85d90d7a31b43f180a998b231fca8484a7139e215a042c27300ce398c39282db06b60d5c1a8835f036e54f43a583e30bb208441388d5b1f3e28540a2811d0572322463c8c6318b2070c0ea950918fe2afc42d4069a9821a2c6b2406784e601a41a88261010a001463680670151073e008857e8153472c0ee8b7916ee1bb42ef86712651019e3c38351010a00141af835706b60b6c03480a900ce15242a585ad0b0a0474281406786be0d441ab835b05b601a419d8085000a1e1c3c280a904e231b43ae8067039e60ac9ba80ab0b6e))) (q (ReplayFast.packedGroup 6 0x404c7ba404b82523f4c0258fc300923e241ae825480c301340948fd306c601847d5404d82523f4c0268fdf06c6078c7d5404d80be04a47e9804d1fe2012c7e180491f12006c031810911d23dd414f82971f6626ac7c794b305a224542de95271559018e09381291fa6012c7e180491f12006c14882d11fd20d748098f7501fa1f0472388231bae63b2030c1291fa601247c4801b010e3dd402f806300c201740c381651fd23e6c184897a824f07e47d58ee902523f4c0258fc300923e2402f801b024e04247ba817111d2078c7ef829f1f6626ac95e8921064223b4ac3835b04ab0b447f441e382523f4c0248f8906aa061c7f4412783f204a47e98049024e0d5473b412782523f4c176829100923e240fc8fab024e3ba40f1804b1f863f7c0ba891d05a20b4c7f4835b005607bc11f81c303aa0ac44888f75128257cc9e041f99dd204a47e9801b03f23dd4a3982b1055e0d9c11f41f982523f4c025836306ce0d747ef802b02ee416447241298096012403340b3879604dc3d1409dac7a108a015c02b228a02cc859809d03f239fc87f818d23ba0d748e9812923de032c0208359145e63d4b1e985b23b241448f58f3b23ce3e1c14d8031101a0f2c8f88bd1178a2f940dc949e83f347bc8f681f900564514059809d02ba14fc29e832d29f2398ca25855310fe227a0fcc02b228a02cc859882d1f96064404e94fb31064b248e992ff059a469a0f2c01d2a0506260dc97c88167027405991e701b22662059c09d133202cc1ac91dd025a43fc065818f1f9502ce09690ff1862414409d819b013a47640f2888123a604bc35b87b910660464ad48027098e47bc27784e123c647ac02283c129f606c49ad80b3019606245e883a52f9e2f120f2d1d9025a43fc09d811901da0c548ee82fb186241440b68ad4831310b45fc91ef2fea13bc9f5412d81d653a204ec09d00564512071c07703d60ec41b98d8c813b47bc2b591ec80e31044bdc406b836e0aca015c19b00e2296473e802b2c7a24bc812402ba3da066c0388e7d03ca01c4859819b14b239f48f782553062479c071808905de0104096802b23e2062472f855b1a5214f2015c0712166066c52c8e7d23de24bc82880df1fe653ac8ec809d3062479c0fc82ab23d635cc0358291053e4614aff802b305d0aae0a585670e8e610a0fcc09d033601c473e8a59216647bcc1891e701120bbc09680df2bf61eec3e881ab0ab615748f5814b0e8e3ad4ca491e32f5247820c4c1f903e64614a1591a6813b01c40cd8e7d04aa06248e9819b00e2296473e8255216647bcc1891e701c60224177804700823fcc096855d2c7a47ac79d977529d641445cb91d912161efc3d89609112646145e281ff037247c4c17809d23c1095601781e5ac7a3cea0c4c071216647bc0cd8e7d14b20224177812d23a660c48f380e3008232748c28e5f28562f12071c3cb077e0f148f591e323c202b622b84dd296101c68f7819b00e202b46188969241a4092056c30b23d601c40cd80e321fe02b42ae91e730623f2c0c491dd28fe53ac1b840ad861647ac05684c709de478c6189051006209541e08045009204b40cd81e50f4e219416d85d084ab031405e80b723ce3cecb8c8fca83cb0c2c05684eb09e2038c87f80711cf207ac0f291d3178a07fc5f281b923e224ac08c82550e9a4be4a1c830d3356165415586350b4e63ac32d997085b700448f641e580e251fa071c30b015a13bc8f184f100e251fc0f282db03023f2c8f580e30aba0cc2071d1eb025a038c198d85b23cd07968e981eb178a07fc5f281b903ca47c42e496ec81c70314018998c815b0484038c30b23d604b40cd802101c603ac4b490ff03023f2c17780710896479c2ae80ad023e03be03680aa815b47ac1e5842d01c6414406e80291cf2131c27885472eee13041988d731a6a11e4381997480e303ac87f81811f96066c071896920a203bc07680dd004200a418591eb009239e4056807100da033c8f3855d0796047c26384f12eee47b46b98011072e2384425430b8d3e47ba177c0b3018a02b422591e6825b049c09690b305b730c4828429d81be582414e8d00858b056c0ae80f129b50a1e521907e84eb066c711855d3289091e2c78770847706bc0d68078827f126413a4097921e0c2485f40398a421ca401c93a50da262643a880970d66125c24c850c812f025c29080390ea2083c39493a50da2626417a801114b604fa04bc52100721d441b3852100721acc2b882868073398c04b884f0072257caab830a812f148401c968b12be013c1a9823a8073007c4e0968b109e176452f85fd00720cec51f8a4511a627da01cc0390092011c1c240398a42225c024804d1eaa15ac023804906ba231c32b401f848e007c55384910a9e00e4394873f044a025c2ac8582812f025c4af422587ce1a243608886812f007c553824700721ca439f963d0c0a124432f9371314e09cc31f95a90ab2404c36e88c701a200641624039803e153cb1e80970072091c55386050922603c16d8583009e1614024804d118e102c44f82250b2e0d4c28e42db812e007c553849107fe034416d856b0a8e0bbcc6399b285df181497d881106f604ec45042db812e00e4143c89712bd025e01c82470922153c14380970b060b6c463895e85b700e42488287048e153c04b8583003e102c553865f035a) (q (ReplayFast.packedGroup 6 0xa54086810b09f201d4a3e437b894e162c38f88a8867b057480a4303842e0c7c13f8302866f0cdc24b837a866f1a3420b43018862304a13bc4e30886227a0d4cbbb07c2629a0cfd65911b23b7c1c640f5889a1acc2c2827904ee069a042c085004a0b5419a8398810b12fc01dcb07004a00ec19b8bf48077009416a8c5302ba054401d82e1220900ee1aa83632242060cb1e819e804b0b5401d8cfb18a666e4012921c80775a54012c2d50076398c012830119f9009601d8b9105aa314c6b5827f31524af46798e6319f20094170833d12a633d4a6080f5160d00ee29f802585aa009401d8cfd060200ec67e8cfb05aa314c247844d160e1c6467b403b99f60b5401d8cf9091e1c942ba9531073100ee01d8cf72d16124c2bb81a880771bb416a8c532cba23149548b0708022e42012ce6319f24af4679842919fa009467b85e7160e0b54629815100760b5462994c11722667c67a40259cc61a1cb458247311e1974042802525dd10a67318b0705aa314c1578429111a2fd418f815d02a2443a214ccf90e222c1c16a8c5319ee19cc6b5831f04fe5c1a16ac2d5160d0d3e78584892ac50b5616a834f083b0bb419582852532133cc6a98572eea57c4aa3821f274d0b561a798a9083a33f467d842905a91076a6f834f869e107421e8cfa883b2fd41928761069e33f41959893083a33e41a88bf517220b841a491f3324e34ac7ea80a71982283c29f920a883b0d441958b912dca1a3c3459599198251bc67a81e9014e07747db434f97ea0d3c7318cfb0df20b5667d8b9105aa247c64a434f97220d3c3408bf519f21c4499088d70f2e136c67d85d30839136e5c88cf917ea515467984db1cd633da26dc33305aa214a25fce6319f1107616a8c948733314c1cc841d19f90e6667d8bf506420cfc5c89579102e4e249c288d12ff233dc3438bbb0bb2078467a85f72a1d0b5625f84db19f60e645fa8b070a7e0c9426e82d519f91376195835124160d245c84399a9be0e6467e44db8656086c33694551cc610f46798cf909b6533c446833b2b0233da26dce6319f25154679843d0656086c3368bf504fa0b841a68b912b02254c67b859d19e912fe3c484bf19fa537c25f8cfd17ea09f41988351141e3394660938d172218ac67a44bf99f6086c3af84bf17ea1be45838325069a618c67b8533003e33043f68cf8897f2e44c6a832f0eea074467d84cf19e61bd4a67833b0d0212fc07286d730060b741ae82eb19f2101c81384ff009d12fec6a94cf099e33cc37a833b02b6020c0b4999919ed107667d99b905a90e6616a831d0eee33ecc6a94cf099e0cec6798775284e33d4b44942b06f90b56c438cfb22f233cc58395192b3a59845fa8cf90b4233da159c2d505662cc4198c54926a10ace15985730ada49aa159c3310732148c28f871105661bc427f841d0bb21cd445a8611269e2ab21ccc521097e0cc438882b30de20b543af84ff16560e6439c873505ba177c594872f052a1b5c3fd8abc87332cbc59588b70f2e0e62260d83f2c0e0dc225fc33305ab0b54198c52116590b569ff82b38a4213fc58882b3162a1524b458b0f027a2c4ca60949d16190ace2908b1105662c4c376834d0e22148c28f84ff04320b54587866127ca2bd433f932111b2235c43d87970e6a1764359849128ae2b8a16ac6ed0ce649141989027161617644bf82e115710ace1a685211622148c28f84ff28ee0ce410c96950e0e15cc2ba8b0b06e249145088b0e844b0f2c1e7924a819f18fc31b80cf05a905662998483044a0acc451401980320562168c01905a10abe00c82ae896b00642e241cf8032073a027c019009d08ee00c823a8967006442644a1803221220b3c01902cd021600c808481530064054449f8032189a24bc0190c49067600c819c892700642d6401180320042247c0190ad1014600c80508913006458d424d8032093223cc01914f111de00c8d0e88e30064247446f80321932229c019149d113e00c8642889b00644af444780322a2a21dc01930c110de00c97d2886b0064280443380324baa213c019150d109600c8a82856b006415a441d80321ad2207c0190b61102e00c85f0880f006453443ff8032296a1f8c0190899092600c8248876b006452441cd803207321d1c01926d90dee00c8a3c858f006451a4219803228920d3c019142900b600c802c80f3006403c405f8032143202ec4e9184d012e11281a6809311bc2df40478aaa13d200dc2c714d50066463805f00ba00640d8821880330dec025856b00360064023804902b6244a025c0190036056c02543a18ae215dc93543978ade15d4935438d89421de21c5c7112ee10e16128802a86fb37ac2aa404b808e012402590df031644ca1bdc8c70433011c10c415981e2408c0ac43318e225a944c4430ba6fe1d9a169c67d05a50bbe1f3866d04b10b6e336843a85a306dc10e82d10c490b4e39081dd100d0b460748a4e856f10b40588872856716bc32442af8ad61712155c81711b61dfa14bc13301861fa2144d11d06b243ba12acf1b22bd07e68af8fa12241078e045845282eb032c5174171801630c42074129a1de443c0b98175203a3c54618963d0015049ea7495a90e5a130207ec2b709ce540a043c0fb207d018e19482851e11018609d8c3102320a2415e404d871a03fa025c04d00c23f7c0258fab02e6) (ReplayFast.packedGroup 6 0xed622b959e842b02b402290c100d6419c092921332960fe424941f583ea01141da821510350ed690e921f0ad612d20dfc0ad243201ac1e583c7079e0f0490b92132442485400d848923ee01148608e97059a06fc8db41f5a43a07d44d28b2483eb02b4275418983fa0d9c8ec40c5a36e48840c49192815b0ed40629159052e156c02290c100d6419c09280310082206c0bf8215222660ac01581f51cbe03148ac8045218205fc889844b242e487c40d83bf078a4854056921283eb07bc0fa91b72856464a062c0c5076911661668458842b01acb1e821489b700c456b889307021efcbea43b5808a430426d915902fe444c40d83b52c7a487429f841b257a14f450693390eda4c6cc62993928c5136e43f8e631d3912d620d853f036e1c041c043b5876a63f48ac43b5896a0ed488944b5b1fa112a24dcf49304e4872225d21f30620de6022881a80d701ac889844b06f2032c7ef80450316430224bd22108b34b648db444ba43a0de448d921e80d748741bc80e51a7201ac90f97df184d0dd62bb944680d7487c1bc845906ea4854276837902823a5c035810c86eb01141ba839d113e112a22cc56b243910661f9853c86f30de490f80450832116425a85853062206a22cc419169606dc225d21d0837569429f4419a22645641dac04502fe43021bcd159008a4304bba837782fe444a1bad21f1d2e137c14a4297817a126c7a440db8b7a46da022c045243d03162ba921c808b1a7c06280451e9202d406080bf1fbe485c8ec844b26e903160628f49008b011414b921c818b036c8fb9219026e0de41ba9113008a04ec062921509de0ddcbfa96f30052037483395e9242e0ed424983f92426125c04d8ad6876b00bc8fb9219026e652c24b92b701365edc7ef87a107e660a2062c379222600bc06d91f724320dd406289bb0f5e5d7a062c379222601fc1ba80db23ee011409d81fb03fe30c404d91d9244203141da921686f304b40224375808a30c483391131df6401c14bc0d1132d038610296b728fd036e06d8fdf008a0d74907818f025a444a06dc0450196265c90e40c5a426652c3da4045808a4d5c8ac80c50d3e5044889818130b63f7a062c69f09ce13aa04dd1f703ee0dd2022d159018a139c26384e109de13c490c9215026a01141e08c3120ce00c428091f701c23d2406d829723b2487404d837910c61e9a1bcc50332950dd61bc91928137419c90c83c11d2e0fcc04d994b081a106490b88470b6e3f7a04dc1350136145a06dd219078201148ac81350ab6504490e841b30b6036c7ef83f3081a5fc4909994b0f5e209c1ba441ba822616c26d40dba3ee419c018921908b2036c910996303fe1e8cac7886b32960e6c5b285990d2617d2070c50118621384277921522b213c427380e128225c6490e8fdf304e060488940e1a0ce48641e084c7243a0384ca5841b0a072ac4008884a81c35ddc06e80e1241a444a280c4e122b21404a08948122260604a3f8fdf00425f72280c4e709c213ae90e80111649031606280bd016e485c7a497191fbd139e6188a7f1af23e2a26ec73105220e021bbc3cb06ee57a490b44db9fbe45648fb81811036487c88980eb2ef648648ac802b00fa00bc0fd80c31b3a48544dd969e897f4af42a2449b818a02dc90e92172eae3f7a1bcd1f71d2e07c40fd81ff236e47649108379005257fa24bc04509ca4adc90a437787820f1c90a83772425124e64795ea85770ba455d82ba86eb0dd41de838887bf0f7c2bc8a96888b580c47740558faa01520dfc377088a1694be485cb037e502c12c420f841e0f6406d8012874708441d1446d8aea63d21fdc53f24590f96a7d935b02765f9ca74426b909609ac3968ba11cc65b2c2078b2519e231a469b85111a5d09ae7318d371a6619445d08b2519e214fc4d08c6906a24e345ae8d3103d209aa178c2f107e6150c57b846d24ba2ab4a26943c85e304f47318b2d08da0fcc34982f12d2a125c157925e85e32bdc1f2867508da0bc41fd88db1d3e2cc2178c76109262bdc24d8b0b05e22d0224dc8bd31d22c546df889a892f126c7be81de88db11b457b44939a0e2cda247c237089224ca23dcf071dd2061479344298e961d34106852b047608641b8438d841a08ea196cb17165a2c9438a8687177617642838c9285a3191c16842d585aa398c58f815915a50b56590865126aa235c3cb964d1609077e2bb8010809f56d4b98804e833f398c3a7415985aa398c0ac83332a2105662ad98a9033e1744a2a8159087a10a41f78c0c833f398cc548c130ab60cb410d8b2d0e0a0e0496541599cc6077c3c4884b02b2077c1f9843d1cc60e346a6847b085a0b5428586f10e22292c5238ba70d02067c3bc447b83420b54aec8cd4871b1e241968e630eb6223495e83810e6e0e04c49838d2e622d2c29a438da43e421c0b9917329f6075c4b2415983be2cac1c68789065a1dc43698aad257a53e43ad81590e6e628441f8af482b305642aa438d887a0cb473181df07e61e245848b2b0ee22ab434086eb257a22343ab8abd165a2c9c48389030e22596428585890ef20e3446c887b10f250bc9848841094e1764594847b162d10c6ada9731002110a621e834d1312236c43e864f0dde179cb2f992b0b3d045e1488116882f25245564401a41a1ff2115c22b07250e660b69154839b027c0e6410b9862))))) (q (q (q (ReplayFast.packedGroup 6 0x4dd40268a070286295c45592550772058c322414382860c0491941ef835a0294086836506ce0d7c27e814303d6304a080c575035a043408184fd028649bc60940e38462082411d82110aee06b4052810d06ca035c1af80e3130e07bca74802700422724055822f1c720404556874f056e2b3a0f7c209047608440fa8575014a06b406b84f509c60f441d397c126ea51c411b40e3a856082410881ad014a04341b280d706ce0d7cad481ef2c7a567c0558a0f0046272408080e3155907be10881ef28e256a411bc35f0c8907be1048211035a0294086836506be2724139822f03de1b2c375878d020222e43a78981110907be052822f04e608240eb823b042207d42bb81ad021a0d9406b835f2f82522c1e8845f03de011210ac083058908461af92a306be0d940fa96ef04220a3436981ad014a0c440ac854302b6020c10c948b2bad08461af957683eb15d40d6836501ae0d7c10889fb03ea1b9c36c9421042a12c418a41f5842208ec06b81ad13f60e8c052836506be07d42fd82152dde4a8cabb92ff03ae1b6c14685d7002a2574041802c842b07d41af938d025507d606b8211035a27ec2ba836506be07d410a95a9025a4bc418a812a842b09cc0fa800501ae08440d689fb0aee0d941af860f042a1d7cb778d2b254655dc10d845f051a1a442278415163108561b3835f09fa2a3a06fc0df219107d600280d7035a0e8c2bb80a5021a0d941b3835f141e261ca7a84d126b21e343c795a90c1e1b2ca71822f085634ec0f7ca0703de25241a4896283df0bc479b808501f22b320f5d1f924561ccc91941bf8286304a0c4c315051a53a20b5c15d1df5050e66f896a820713441579880820301141a28f4f02ee41b2052c1ad06ca0d9c080810306be4c04052812b89fa48c2081c35f06ce0d940308102820f0abc06040a586be04ac1b2836700c206b406b80a5020e00840558644814b04ac0528365055e3bea095c0a506ca0abc1b381ad2be20ae41178d5c814b0d9c1b28061035a0294080d5f1130a0572052c365036e15bc1b3835f260204ac052874d0daa0404b3540a594ae2ab40cd874f0e3a55ec32288dd014a567c3e68547032e045458b412b86be040e50793750c89040632282310b6d03fe0a88c7081c73e041a48f3c81bf0b348de40db86ca0112067c723272d033608c811f095e03b42f140c1ac7a03041db40c5819e1102060cf0f019601c4b1940bb82a231ba05ac729003a1d32056c01d2a85026e065814126020424038c021015501ae0b598fe808b0114026829722b101360228e97009a3f7c05d80b50172485c7a491d9243e15c490e82370d4a123a026d63d008a3d24060921730b6487a022c06b015a01c4ca581f5009a487c90e941101363f7c02290c1031603348894071815a48640fa921f0ab60114860806b20ce037c0928071098e132c90a80c501fe0404148838101b647dc22c875081b707d4056804d2822156c02290c100d6419c06f8125018a03fc0808291243e0e0403884c706ba28ea062c0ad243201148608071099648540269217079601ac8338125006201043df889301b647dc14e81f103fe031206dc045218201040359067006204940569219009a485c1e587bf112601c42659215098e07d4a088367005607f40f7849680e302b490c81f5009a485c90f83cb2822026c7ef855b008a4304035906701be049402081eb00e21f0c434851903220b8cad34071808a4304020806b20ce049406f80ad243207d42ad804d242e0f2c90f81eb2822026c7ef810103220b7cad3404da43e026c022881b03ea156c0388103009a48541e980ad24320114860806b20ce037c09280411d2e0364612849d0cbe0fcc06d84c70a0a52c41d8983925ca484c1b9868501c636341c4825900f220940a387c323ee04040fd93f50446476206dc04d242a0f4c03881f50ab6036424e83f30206026c7ef8045218201ac83380df024a036c07f818b0f7e444c3d897f10935036e0fa855b009a485461280d9020602b490c8045218201ac83380df024a01040df81eb324a47dc0fd81ff23b21aa4910404d80e2026c0fa855b015a486402290c100d6419c06f812500820f04265921f020607ac1bc80d901b6484c026812b07e611947f5882b052221841c087310a3104ae06c935b093901360569219008a430426583c100d6419c06f8125278658d402683f30bda666c910410388d202b490c806b20ce652c25c921d081a12fc509407181363f7c0fa855b015a486402290c100d6419c092842d031204ac90a84cb1036062c90f80d92226040cca583d901b601c490e8f49096a050a081c09b008a02b490c90c102564854265842d00d6419c0c4881b01b2487c0fa855b01be049402081eb01b6484c081883510661eec42f80ff0202137428c41eb8062563c39884da831302b490c83c1242a04ae221921e8137026c90f40db87b207aa04dc0ad2432026c1e5985b242d026e0fa80ad06ee4854c2d921728225b7c06580ad2432011486084cb00d6419c09280310082444cacf842d2c7a3d2410a812b00ee0f7491080ab0046026c3ca883325fe036c1d2409b8312026a095c21503ea02b490c806b20ce011486081eb01be0494018804102d601fc56b83b506e604aa0f5c1eb0136051c03c43b5806260dcbed437783ea02b402290c1076a4564a08983106ed) (ReplayFast.packedGroup 6 0x114015876b0536481a180c1a701a211b4a15812d06010bee0d380d104360bec189831906ba04b4bcd846d28560c0686b91c7059a480a17dc1a701a2086c17d874700be0d741ed95b30fea5e6a17dc28d0db61b4c0d380d104360bec18085292bda10a4b1e979b0df90c0622e81a685ff092c55642fb9cc615d429f42f180de37420d3c21b1ffe069c2a1926a85c72fa47e942cb8596482216fc32500890b2e022829b21110b2659e835132ae536a073d2db28e6039c18a42c581b264ca15bd82b12510596094817102ca0e6214ed515064d0a5e4c2825785362af2122c56f24d508de935815908620574843913302da0ce4022422b8ab6142c43f926681eb113401c82f505e603d41ff97bb044903d617a83ff01e9007e731801f0a850896008858483df031c05f8f5883c31cb4b6541bb856615fa0bdd46f2001012e32f804a829b19849f2870b0ab100f6b16803d2da1042e2b8838081ab374c92083bd24a1033e1768273066a0dc407689eb089a005c1a986d7050a050418c94471e150256357802a80a709cc1948978802f014c1f98017012a11349fc835906ba09cc330870b0fc21dcc12280d9037663d43d4405380a60256343827310520252029c3a91cc6014c6398b71002e4fe41ac840f0bb217f406a8c6d11062224445867d03ba21d43cb88450f3a033c61f989d03861f82067c10b0752398c0298c7316e2005c22693f90e4a0cec343840f04e6221c32f86b108d20364c7a9531029a312c0679178829b029c985410b80a60ea456a40cf864a22accc78bcc80a7005c22693f903361c9419d86870752103c1398e6300a6033c443865f10521ac49f185d901b263d4a9880df0216054444c88190f9a4b044558cc305262fba06fc281042e037a085cb39168e1b0c56140cf8502014c10b93f90676103c73180950bb217f40678aeb01bf19f40ee81e10ed2667a067c281042e0544ccf8cb5309232c204ac017089a4fe41ae82730d661d442c38395278e2a5a029cb810502005c22693f906b2066c392833b0d0e0ea420782731cc6197c41486b10c1a0364c7a8aad2a6205444a482ff10321f1c0bd809500a5005e00b86870752103c1398e63019e31cc06f8c3b18d60214085856481ab17642fe9342819f09cc06a80ce81bf09cc06ac31d06e20bd4343827301a9033e00b872526c6103c73180cf01be329c5d58d211a824f642a68549102e336469b808510761f2a06fc085002e103c24680cf0e4a4d8c37b9137119a231441d92a927b22e6c5d1854d0a922e245d092791701033e9fc833b019e4ad404240cf9cc62eac08a93f90676398c10b81ef019e07648548d4881ab1c2cc5680df01aa10d2085c5d93159005e13986870cbe1ac424a88290c16017c1b8831d0e4a1834238812308d24f8ccca85d9003e153c9b18743110e4fe419d83a91cc61a4ca75853f0aa2149c24f801709e6042c1158c39029a37045568ad509de085c7678225102e22c455e4225955a4c0c421938515521a0c0539517087227bc7fb83c10f4908463698bfc84071d6464841f586b618e20f7c3490dbd07ae00f8f1083bf3a2c4ef40df85da037a0dfc0c11ec9035e02c80d680d31cb403441278eba049a0d3c75f1e490626157853e82870abc2a0412f87820892095c6871775040e2b981de81db0da4002836a81c71d5445340df84e62d9a06dc31f0f91035e3ae867a814b0cd423b406780ce3f4a026c9d7226500160028141009a55ba002c36506ce0d7c07680052dde029497b8a8e814b04b40c4400581da0294026836501ae0d9c1af8005257a398c0d898f5027651dc0db827331d607ac0718c131fa234ea002c0ed06ce0d7c8fc8365008a036c07680a506ca0d9c1af810302860a6c5ed829b01be2f749c680052a1631b206fc29b03361c749be88d711ba1e5c3e6812b237a037c16681dd2b52065c6369341014e2f3a095c26103b250ac97b8781232a009c0d9862329d25934b2190c92bc62b9a081c0a50536036c07680d706be0a0408181a7025e0764a1592f7232a009c0d994e9219204ac3df87db2c8504be14d812f237a037c0f881dd025a56a4a74912100421adc05587c11fd2203c17381b5185e4d040538bf2834f4e34002847f237904ae14d82610d6e242c9eb8323102e09cc7408c32820703b41b2836706be050a06dc0ed06ca0d9c1af8b71020604ac06d84170287080c03080de82570d940228e63014a0a6ca3b81b7182603e45ad410381da0d9c1af91f881db0d9406b836706be040c0958045028604b4a74802101da02ac18a91af220a3f4c17d825716e1050e1af836706ca040c0959011217104ae97b80052dde4e3427e4103814a040c14d80da82070b24165836506ce0d7c08086d72dde0d3497b834916d2566409690b082030cfc1a48b70814b029402680d7133102961af80a520d9038e95e8e63058606fa052d00d06ce12a2026c35f01ae0d9402680a51a560abc951812d1e55029602682af014a0d941af80db0202295c0718345141e261c9ba95a902ba195a080c04d055e0d7c91740e3820613f2026c0d706ce0d7c026954b04da069c1a5957702550136935835f0aea07d410880e3009a4d640f7404d81c608440fa857506be0134b17858103dd0136071821103ea15d42bb81ad014a04341b2836706be040438681ef0eba283c4c3938d024e)) (q (ReplayFast.packedGroup 6 0x1e20acc0d11ab904f661880eb241a077a080c39313fd03fe29f80378076056407d80371352068404285d10ac200dc952886c807703ec01b81591b9500de01b803b087a067a01bc0370d26040407f96950022040c21e8e63067262a495e843102ba10841f184c0806f040407f9695002200ec0818e6306724af46a882730d66161c2ce803682035a5407f856b315208da07fc0ff08325a5201dc10101fe5a541f9843d01f614f401d82af01f253045b8946b18d9040607d8117087a121a07fc43d01fe091cc5482930442040429c949318d50406110813d1cc60e04a608c6d17a62dc407d82e104fa0404a9385d9053a177c637429d84e61dea149c13d05264c4c61f4293b1520ce495e8be7063e0112123cd7501ff10f41108c751876166407d8e632cea03fc09e99cb07025304a298c6c8477029c626422181f6045e07c808481ff04f44468e6309760e0419c824681f7398c07f96751826056419c932d1a6a0c14149808501f60c0c1fa40ff9cc6088407f815915b503fe0ac8b570442398c08b8e6318b65a5407f815d055e304c218823a8527398c0ac8c708443398c182969504420a4c69a422185f2398c0428221067262a418f80fb086203fc19e42938ab62d5a11dc0fb2039081691782531ff90806731956d05ed07860a88292824b0cd402240538a42073a023c12500a6011c11281e1298a212a0f0c047024a09cc7858053044a5b243af884b13ca0a9c29d414780ee01bc49e807908661f4a098d009030a3dba092c273050a011c78583190d66237c0db875f2eea0af4bdd82a509b228dca40946f0edd039e2da840881ab0bac1748078808f035402380e7036e106c55540d5808e039c00380d5022708040e74007800e154a073c047050a0d44b6d80ed10625b8c175819d00f212142a8404783c2011c24c848b092a5b242aa9352808f0a1410d8319008e0ba415d98571309011e073828504360c64a1880d507fe01e41e98485008d039e17586d702824e7a06ac28501aa4a6414280d5057a052c160820b084d03560a280d5084e0a14b2382ba81ab591c029409fac7a391a035ca5706c601141ae81af000a01ac06a8abd01ce41b414f919504160b3c04f40d5adde0a145568d2b11223dda035c147000a0d8c0d7835d040a0ba411d83bb05da0a44022802b0ab60b3c06a8f4f047e22e405f82b120da0494af98861026248ac08990c928624484baf959500d5044e08a81130a2e146c07c829c8263147c1f183df15a1049609881252456432428f9502859f58f455690351eed081674d82cf2c7a2ab47bb820520690b3e11f8b3d12462ab4a158e071eed08567bb8aac813b027472341f9884a1aca0c1c18303f107b66188e18807b051c1ae8363007a08540f642a787fa0a9a100c005009505de7d18f6302ee01120f6c1ed007a0d8c1ae8005013e05720e8c571288d027eb778dd0807b0744b1e81d103da0fc41b1835d000a00f404f98230621027e002835d059e08049518301013d0b3e0e880d105b607b41f88363000a0b3c17b86012de900f60e880d105b610ec1ae82fb058606e401e864485f708041b1835d2546001417d804506030d14329894885f70d740e880d105b610ec24481ed07e2410c17d954b3116181c157863d03ae008c78e42fb83da0bda16dc20103a20b6c0f683632086001417d836306ba4a8c180420183da0d8c95e820086030114b8483008623622c4cd4301940e05b67d1816d133d0bee0688375080e028c01081091df50b6e0e8904306c6001416d86b3317a0ffc10587e085b70744821844d119108060e8904301a20d8c99682db1e42028a0e8c1ed05ee0d8c0e8835d000a5c2404f8b3d2b66622c1a2904483db07b4037820b29f6080416dc363000a1d6c0e8932d2042028a0f6c363008a0814a7d820b00de0d8c1ae8923000a5ee4bcd963d265a086c0f6420185e608141b1835d000a40a4951963d008a07b67bb894883a30d8c731892305ed03561b18b3d315a1224c53409f86c60112040d19123120a7c8fa405fa09a411c1288f6e8097069c10d80810096027c068979b2f720354b7794cf01da5bfc757805e81ab069c10d80810096027c068979b06ba1d44106830d100a4a64a15963d2672624caff897303ae181c1f8823b0246106c188409f862e0c641ae834a8097069c025821b01aa0c6414694e902b258f42a189128097020410d80d506321b6c14694e908f263543af86d30dfe1b9c18b835d2c72069c336809f089e239c016942b03a2075c1c783e90b9a0f5c2e386170096586a0e8c073041a58f448983752f7e0c5206ac1a701a2086cbcd82fb060201dc039820d04020744c738d39034e58f4bdc8083025a0204068821b267200641898351034e020c0ad80f3267262f4336821b2f361d7c015835f09025f84033901904521a44a2782db01aa07b21afc57b153e0c561e483148603069c068821b2f360becbdc866d2c7a04b4a1588050dae0c0401389c903ae3bac425823b07760e4418ac02b2032019c0f6d207239607b44784311805640648e4924324ca3ce47fe4301a41a069a17dc14706ba082ca6782f68103069c068821b05f602041ae95b3299e3ae4bcd4081834e034410d830125025e6c040831930b211b448943018292069c068821b0ebe0c04c6a83192c7a50ac23686d30db61ba477d8abd155a) (q (ReplayFast.packedGroup 6 0xcac0d3804b2c7a0dc4c6a94810edd06fe3288d35034206fc1958045064a304c2678d710dea534c46688cf10fa1e6c2b184cf1ae2098434a84730b3e32f40e18cb8837f0d24ccc86f90dea1b3a0ccc25f05920d24092821b0ebe0b34c2f871d11b623749c2879b059e6354267814f067a61b416981991a6a06840ca994f0666134c19c4199824a0b3cc6a814f05220b241a4825f059a617c46e87cd11b221649db871d06560d7c1b2826504c619dc13082df075a0a4c0df8d1f0d8e04543e784d5098606641e082511e520b621d6d8d50656069cb1e83a584421dba167c2c90692097c166985f11ba1f3446c93b7024a0cac1308c1304fa0b3c16f81bf063f069cb1e81651af21dba09ec165027a3b4a0dfc3490526059c68f811526ee09440cc8197029e06fa16fc32b009606b41498167023e3d6c68f42cf9a6a0e04025935c84bf0b241a4812504c20cac1d494df06a234d41c0804b03424572092c2c9024a31c40a882170cee07144609389059a2344656419385be304a092c2c9032631c41918803024a304a0c9c2c90cee0c7c10b834302a2071440c87cd04be34d40d084750666064c167425f842e071440a93b705020d0c12f8251014e4ddc167833284bf085c0e2881726060d0c12f81dd05a65a1c4e28d1e859f4f1c68f42c9859e09841d6832b074a0ea4a6f83511a6a0e0460992a305920684a8c8325029e30621d6c2cf16e20c8c50c94ee87530d4408e43a786b600aa1d2cbc90c5a0b3a1d1c1b701f90e761cd802a8093353432880488737016408ec987141e0474837839b023651bcacf8fb0823b04749c68987141e03a21cac36f0ea21d341f0940e853f533c01e411d930e04741ce8a0f053e0e549ab8f2a8737261c1cd439d941e0a7c4c382af0f1a0e6e1ca8d9502b90a7e14f959f00210a9ea408d2d28fd04be26482a7025e4962074cd1d174e33543558d44815303a405443998c06060a1cac183072756a4322439186da5b7c7bb42a186a255da101c281162a129c16d86f70ff20e4410198e50b122d245a085f9317e1c0c0e1874b05ba0a846ec8abc87230b6c3938b4905026392122c97f198a2dc20f9d63d1abd052e0a581af2559062e89990df031640020ecc2ed01d9052e236824531e904d64b3926a81c303a44c34057807a01aa004c05705361314289800881870eb4620407987c6052c03c40659862243a006c75101c202143948749036e4abc93284c70ea21cc402181d901865314935850900ca13bc93690850056494c0f9883d001a616c1288ffc8187010c04287290e9206dc957870324ca04d4263873124da654c84283cf03e616bc018851b24a62194433885f016e030c43583908187030c7a685c323be10441cd40e181c24722032c4c7298a49ac10784ef210a494c03285cf24850e460f981d9106649941e787510e521d242638731073a16f444f85d50be60e941ad8693085a0d8430d9375037e295c7f14037806e5a221c4c0370cd1013e01b804e86f300dc4424167806e059a1bbc0372e150dce01b8bca86d700dc5034189806e06221b4c0371e6d050e01b814286cf00dc5604365806e2a721afc03715410d1601b8b50867b00dc6b74339806e32ea199c03719c50c7e01b8c8c862f00dc6b14315806e2cba188c03716410c1601b8b12860700dc5a34301806e2c0217dc03715e10bde01b8b4c85d700dc6a942e9806e307216dc03716a90b4e01b8d76859f00dc5e342cd806e35fa165c0371a9d0b0601b8b3e857700dc2a040bf817e4e72158c28d00590a9e1e683cf134505ae1c189f9006e0e0cb1e8a95186222cc52b80ab00424efc0e783fa821f05046d4956f32e103a601b816b0cc618bc2a494c1278e5a2c396875d000a0d440d6835906ba50841d980e92d660a9c08784e32b7a651c5be82bd29162f7c0228a0705760f54165410f806e15249e394c102d60d7439681ad28420a9c97d866307665acc215839d035e0d641a880050c7e5a2c19d810f29d2033403080210e1a2f7c94085ab0562011415dc03702ba281c1928669133d0ac65ef854929822b5455686b904fe0b4a153d1390ea24e2ca74416b86b215d42bc872d0eba0d4415980e902d5020604083ea812f025c30440478652011a14fd44d2b3e161214ed28530d50a4e01b854702ce05b414e82931af230c46ae4293853a0a4cbff988302ba436c795830f053e5ee41ae866d240a0b348e492e725fd0a7ec2b8d5c853b0a4c09694eb2ffe3caa149c279008a53ac1498ef9328224bc73b4293abc23d0a13cc31d17d629d2074c037009e58cc0db80e882db00dc0b6816704030304489416d806e059c0f6912f01823ff4618818f1df60d64917403b81060c240d34037807600da062c0c5289903ee3ae99a10a66120c44387370c9209e402c83d701aa03b203bc35301d9016e73b946f1f6100ee73199cb05264c4cb4a829d315210c4199815d067200ec03b8f47000a016c11f820d008a20e414f40778076057403b800507ed01de01d833928ee03ec0ae866b31521d6c10080a30d5a008cc11897313925bfc03b83712fb2658c0b6829f98220c7c637420180de01b4068820106e10a763358293262651dcc53833904e61f8459e86b312e608340118eff0a290a4e081969482270cac0894247a1ee251c7cc4237959645ca110c12d2c1e073a0cfc3e101b2) (ReplayFast.packedGroup 6 0xa64193881f10421f643d895b901323cca0bec7ad103a026419382991e59035e14c81f7038d033602c8352816b0d5c00280b514fe108cb1e8c311c8d02d605a8357008a0014066816704f10336c158005074a02d6c158357000a02d47c58a6b096a35e4002876e816b00141ab982b100a011453a8c31096a1dba058c35b000a02c44a78c31016902c61ad80b11e7e00148a6963d1fa60604882835b000a02d40588d791e7d02c61ad8e8f000a453402c80b10ab602d4903869f14664814c2d8fd3030244142aa843f089203341879431099a31f412c40cd800a0d6c519920700b2156c8a692051d1e616c7e98181220a155422480b508de1a9c63e9430816b42e48a68ce902fe60ac88240b186b600148a680bd016a02c40d540b59ea630c47f340b18fa21eb4baf8099220a01f4c158fd280b73b94819404181da00941b7402782fa3eaa006c00d0e4a0474cbf400d8e4a1e2c3478027001a02c4020836300b502c600687250f161a3c9c680ed29fa02c41b680d71ced02c6076959f007a0812020c11d004a4fe49c6801d06dd009e05681d8801b552c3ae84e118621c943c5868f0c7e18bc9fc938d023a09ac07f89d300820074a62944d2c2a2e6408c80cd004e00840db870303ae00941ca824304960ab4bf0800d1b261d4c5c94041aa961384392938d13a601040ae875d023a03fc135878b0d1e03b4a98947f0bfe0bcc156802700421c0c0eb80b1016a001401e82fe816b03b4a6280451f7e0db40068367041e1d4a020d54b00821384392878b0c7e4fe49c6861b054e1b8a020c32b0e4a1e2c347863f271a0474a7b9599062651bc99c86e7016a03fc07680410c1102d63a4866f09f1007600e836326b653ec9cc80b4846703fc787404f98623712026c04d02ea15dc19a804e809b0114497963d009907ce6ca978282d705ac0f2d82b06d9060e065807129d1046e36680b51af9009619580370236259c012823515be09cc19a8b4f05b60dfc5568a5d1579046e002835706c23db401282350236060c5a782db014a194455e99671559060e002823c82372b7c0ae8fb103e6060a012c357000a00941958ad5046610bc0ae8fb4804b00dc012873112ce1c4417c811a804b00dc012825f068e0d841ab800522be00947b6826903420bdc140831d068e0aac4478261171619cc51088d7029e4a147d882fd0c461a7423481e504a909a6002835706c23db40128347062e617c19a88d7164a0a741744025868e20bc01283351825009618e834725060544012411b866a046c556423586ae08d439682690f1508d63ae803706ae00141cc82350b6d09a601b875d06ae001431785b71fde060a12fc9670689085e0a58397003a21fa0c6c18d21bd017e8d9805f05363f348d58251239d085614d8fa31521084e40482e6840b001410a41fd8cf24ae2088d2312002064486f4041808206bc1ae811d00ae035428f814a808363f4020814a818f2e745de8b8d06f62e52020c20505da06dc1b181492ade084c1ae821706920524ab7802b1d3648949198ad101fa031c1e681fd21920104ab7802b0222639c4f68f4e84b758f43224217805606dc359821704b63a6c912923315a203f406383cd03fa25344a890c9022209a212dc1b709fa1d7ca9092f5050a0a9426c96df08ce49541a68282842f06dc0a4875d271a5aec9e3872d0f16033426b959f0c5e0aa42d98629246643840c89002840b00f40a4956f06ba63d40658aad005603fc102421387c605243a38536840731543d941eb9cb260c46e041db85da00f203cc21303d6124405080790b090736076805706d9071697b963906a506fe11f8b3d2b0e5bc20d4c9132b3e24120ccc3090089065e4c28abc82fb3fe42ae8ff482af003c58b40a5801e2c5c0528729019e0bb43ae953d003a376410382950c6201a412d8df281f7194432782c0814b0bb419a8076801f03ec007874f014a003c07d84c70aa61872052c4c7014a56a408a800f01f617840ae9098814b0b3400780fb169e03ec007817d0ce2055c0528b4882fb003c1bf80fb15aa080c3f38157066a02944bc8b4904c22ab40ee931682af03ec0078b1506fe0b6c56a8377256903ee18a80fb15aa0d04012c971157a0cd40678b2b33321bdc01241558cda53340e6802c827f03b4035836c82372b5455e88e3037e0da207dc6e515a901560cc8344801f2b54556800f062a194419f84c704be2cb4428986f1579003e18a8aad01f62cac592839b0d0e30841668ad50686085c3ae811b02ae05544818907165a1bb41ce800f270655e418e8abd035204ac09f859b071a102a007c1150e460a041a18759102a20649db84ab0f9a3eb416b81db04a20b940078055032d046e10b81c5138a20549db83851f5903ee56a855b098e046c0ae8b2b059a0cb418e832104de2af407d82bb02fa49ac482845709f62a6a137c31d064204e455e417d8576244a08dc11b15aa156c3ae84c715fa0b34343832d063a0c8408a8abd04e6198409c94cd005605f413785e88237029c216855b098e05742a890010236567c6e240a9823a148405442cd862a005c56a8aad06fe033c164c9451579097e9ff8084837f06fc1908ad4837f2b5407c830483330c0c2ef8af91559064e9ba95e1047d0496596812503320cac0c9812504be0b241958199037e0984166829302ce347c09c8f5a859b)))) (q (q (ReplayFast.packedGroup 6 0x3c04240538756175a007c05300d201d4ae4807500a6003cb25807500a62d3c03e807500d20be402982cb0dee0c8c04380f711ea53bc1769389066a234415c913703aa35b2043c06905960c8c0bc85930f8901f603a806900a60b2c0078c35169e55f40d0815101b501d603482cb00fa55a4165806901f2353446182f9014901a6007855b00a60b2c37b80691a9a174403a808719162754adb83ef0f3219545eb85d93209021e007855b1a9a1744045950d010e49ac26b84df0a5e30a41c08c492409021e0438ca3001e014c6a6822b26ba2d3a045d2671946499203ac00f0ab601a46a685d10a5a499c9328ca300e901a603480531aa2021e16586f7069a56dc03e86551a7a133c0478c1080fb535c9be406980a60b2c37b8c8b13aa4df438e88d72abe1e5c32a957518fe0dac1228d111a89014e0298d4d001a0d4419d82cb001e1bdc0348ba718de25141858d1d18220c74a918115027237fa034c0531a9a01a4006835118dd01a61658069174e11ac6084069801a0cec39282ed1bb254f405685d9040e01a45d380df1a89014e07c805318dd01d6165800f0ab6174437b871701f226c44d68c632a12045442b8859106e14c43cb8871116a06840d181a52b3a157cc5d825d0ff6321440f832680a7003c2ad85d10e62014c03a852d0aa236541a882cb0dee1d54b13879124520d24063827d16c501d69a883511b2a12cc007855b0e620e045954053801e156c2e8873106a25ebc29681f319465574913400f80a6022c00780751aa1014e04582cb010e014c608807d0149014e699805318220bb4142980300c60ca40198397035e06b4c2b95470ea24fec18c80e9028e067c4ac40878116003c6a8871b094e0b2c37b827d2a9e351459580e310ba52d40438d3c811f0c94595408b80a63472043c5890caa337203ad8191a99003e0298d1d00ea003c165807d91e631ba03ac3a91a6500ce019837080a734cc03a82cb1aa22cac1a6829300fa11f463780532aae0c8c0cd81e1182101f669980751aa20b2c03e832b0436624c5d3995b03d235140ee80872aae133c6a689e11a79021e59582cb18221c14192808680fb34cc595829300ea354438e82cb19aa0cac10d8ba700fa053cc6a8c110e0a526a03ec0a7052606540cd817b025101d669980a91a9a03e40548d4d0a9203840e794c1278e0cc41598f5f047631b40ae80bb03ba091a02cc0030095010e1a8800c806b5b0cc0b81568067000c07640158dae0d4a004cfcf0536118a001c033002a01641ab8003305626349ba802101160d4c090875f063208c40f184511369000e00a803306ae016400280090086000c1a980fd2c1e088cad64003800a0d5c02280b1016a00cc02c835b000630c41a982972065000e1ab80450162000c07b829b016a01641ab835b032e0d4a001c033006a000c618907e806b02c4019801519ce07c46189048800700240c080b7016204cc0028357016a00cc272804300b20d6c01a901f210e03ac066898528624d5c6ce84c720f20f0403a81ab1cbe399c3ea800305c2029c493407580da01d4187855b050e421445d8555099a112463e828e808738f40c089f51c3d002605880051f5604cc2728033002a082405a8357008a09c41178fe11dd250ac7e181f100863fc464d8ff918623dd414d87df001257cc2878212808702c400a942b1f8607c41178ee9000a3f841398fab026602d41ab8045006a3dd414d95f3101213943ef82e707860ef439890032bea3fb201acc31006700541ad800504e208c4019827b006a06140218dbb3056406a021c5b72856019a01ac005002a0d6c0214033800a429c00a822f1e0e02f40178e03044608c4139827101623bb405a8357008a016413d85b709ca3e2403e80990f5e1ecc3d688230fa206ac2ad8033037242c40f893ab077608641a982f9006a40340a2827513fa112406b403386ae011405880b5000a00541188e0304e209ec2db8e47045e3c1c85380bd1f1201f404c87af0f7a04bc0198eed0f5a1f440d5855b00b2023c01685e507da1552097c0dd01ca5d4c806408f800a02c477690a7016a00541178f07017a08c4701827104f616dc7c4807d01321eb43e881ab0ab61ecc41187af09ca00bc1398357008a016409793ab077608641a982f9006a40340a28275089227f2019c00501623bb485380b5002a08bc78380bd0462380c138827b0b6e3e2403e80990f5a1f440d5855b0f5e391c272802f04e601641ad8023011e04bc9d583bb0432155422a84491cb6154ca16837d006504be0ff81f121c250b485840d78776380c96b84a5219e100c1de90ca8087339c7e44033a8ce4ef200ac0b501620d5c022835b000a09b413980cd05f2057c00a84e5008604bc09980b70066035c12b903c81af30c40c290aa80670114019829903ee0c9c40f880b0fb24eac17380d7039656e41dd87310bd606cc2cc8619307a4732097c0451f660a64193881f0fb2035cadc81b3307a3f0a021c04522760a64193881f0fb2035cadc81b3307a44f200ac0cd04360d6c0af875f05f209cc13880b501620d5c0228059000a60ac055963d0632071400a802100f60234b748813008604bc14c8abc825f44ec05e8f2c808736040be81c7227643cc796917f005e010c09987d10db61b4c0d5817f0ab642ac8ce87a11de663849df8119070e13bcc75812e838f) (q (ReplayFast.packedGroup 6 0x3bf2054d7b91f8a11cc17d81c915e501e6014803301da000ca7d8075005604949ad821b008e2af411f8fff2b0e50ac0bf808b05c250741718f6280eb011cb1e96df1c15009e0148047324e009cb1e94871a56248cb1c80031ba1009e0239927324a266c014821b14ae004c02a8003074e049401380ad0b223ffc224807524d501561538e76804f0b745928abd0de6009c16d80551a1a0fbc2ec85072afe0c42013cabd0de60b7433b8b2504fa62ac01384ff1b0e57bc813957f1691009e38b82dd04aa009c1d3825127e237ea009cb25008e0174556801300f2649c4cd80a9015e5fec1808b03198e2bfa03cc05d155a00a459280ed0066000c03c935b033e00acbfd81250602331c5814013955a00a40238abd0436053c0ca942b2c7a004c04cc1c5005201140158033021e1dac14d8ae8802700a410d81952c7a053c02e8047324e266c1059043002615543b740919cee58f4659937280f72af402f8aac808f0a1419798931122635499c821b25ea000c02e84cf05220be4023898502be00cc01f80e5100a633cb6f809102b605540b48b3d00f6050c022802b03de02640fc8461028a3de204ccaad064e20843d880991e6609447744047b1aa4ce410d832f25ea000c14882f906ba5204022804702b6055403d803b0112020c0f5814308f629ec1018098808f086c19792f506ba011c1d3812531aa520416e805d0676133c0db875f01ca13a4716870f0386250405c8b4101f625bc16040b9808a09e47c5963d03121dba05bc14f00663ae40894095812a3f4a014c335005102963cf88fe810f0294000402986560002006c001038a0cd405a935b29f602e40149043001a0ae415e81d50dc207a405b8228805302e400081c5066a02d4a6694fb25fe4d6c0ca80c7167a191c10e81d50e7a02ec06c8a53058a03540068453057a00a40b186db01c6030c0958615066e021c2a840e386a613f4319824f06e60c8c5b840bb80020cd40e28b3d030102e600081c5066a05040879447034502ce05a81c5066a04bc0198121033a0694112403f865600fa03bc001000601dc022830906b227ca03bc001063a00fe025803280633c640188ea5006b05cc0984031a3b23bdc34a8ea2803b2cf411f8b192e39005e05a80c501d602eca37400182ba000400e8017006a58f400592af13e5007600b963d006a00740b38001205a386200ec01700020074957809e803b00d400080ff1c31005e01a800118024abc0008e47000200d4600903901de0432000c01d002e000401a803d033606f403b9103221e3e6401f8005042e0a2487e91290322094c0fd80b9212e099c957813b0fe640741ba80310166449203bc1bd008a00740008359009b48c40c79000803b58f400b8001006a01344574017a4d6000601a8001052607f41ac8393006a041c000c00103f9003600b8076800300d41c094fb000a00f41ac8217001a046c00e80b501c613f40f381ff017604cc0668001035603ac35681b1145e266411384431e6a093c5a98123170e3a0c76089c316e25c0c0a883c1222907fe01a838106b200340fc401d806a0e041ac800d03f200d401e821707020d2c279811b26b653ec00281ff0e520074470868d26820ebc81880ff058604ec52980c107e2307c23041ff86b228ea0fec1bd008902de05b807683f315541498558837b06f401a81f901fe44ba0dec1bd006a44cc0fcc15107120c945e941bd806a0c740b38efb255e080201acad5157a09fc0de81f3006a07f437c8321165a07e459841fd806a06f40fe4035862a06f456a8aad006a0cec16441fd83e60de20fcc347071506f656a8abd062a200c55641938356155203cc0032bc2567cc5081932b0e06f401940438d26010a034c69300d10076349801c801f01e400741f78d2607f20fac6930429007e00f800e806b00d400740498d260122067c0cf001d07ce166800e83e35b340074047808e003a087c10f001d07a628a800e83c70d3c00740f581ea003a0f0c1f9001d001e003800e83b366bc0074017802e003a0a6c14d001d04ae095800e83972a9c00740398072003a0e3c21f001d06760ce800e838b09cc007405180a2003a0e0c6931fad06e6349822c8003000400741b38d2663aa0d5c713001d06963b2800e83473c2c007419f8d263c020cbc693096d05a60b4800e832b42dc007418588e2003a0c0d8a5001d05fe349982082fb1a4cb53417b889a003a0bcc447001d053e4b2800e828f27ac00741458d265842099d98f001d04be93b800e82535a2c0074121980e003a07cc6932dd503aec53800e81d314cc00740e3b002003a070c6932be901d6349807481bf1a4c20f40db8d2622fa06bc69328cd0336437800e818f22b400740c3a6c6003a05ec6930c2d02ee344800e816f1a1c00740b58cc2003a058c6930d2102b634984a481531a4c251408f8922003a045c6930c310176b61804380860d441d4808b155a01749808381082501760458aad00860d441d48d950f1a1d7c4b38381036e0172038c28b056101b608f812100da01c2045c043011e022c1a882a106564e3495181c101da4d5ca3781f50721022e6ca808f06a2022a047c00f1b2a0d4425983a90f1a0e049c68abd011e0c0c1a285df0545023e5948bc31659022ea20997e810f12b4061407d8566052a03ac1032c4101a647d8aad161e09941318ad6801f) (ReplayFast.packedGroup 6 0x4edc1a6855b0036071405a8009043605a40a780cf03e258f4a158aad157a026437c827d05ba0bcc17a94571316077457580a1030a0782023c03f00360be40da81f3165900fe00d803f03e61afa01fc05d1661006e024803f00360b540ab8043008d012600d8157008600fc59180478aa600449ab9360807f006c0ab804316620c5400d803f02ae011c55680030056012424085910d1a0cacc11942b16522be40ee941a80932ab433b871d0ef2235c3cb8ae5292e0212023c01b02ae002400d81570086011c0028029027d011e00d81570ebe295c1cc915f246201b47d7937330b660ac07880f3044a0e7c568403f8036055c004801b02ae010c01f80472a06156402440478036055c0218559039d00fe556801b02ae010c0d6804f00fa06bcad4959f0ea21764126815313a607dc46d93851552029c033401b8036021c01f8043166100fe01f831500360c740188ab3157900c639481b7050a14bc16380e73005006e0048ad500361b94598401b808e2b5200cc571055e015400d80313282020c11c830902c6000400c8355057d00c6c1882af186215c448b401b803615c402a805102ba000c4bc801c803715c400d8571006101562b88029003615c4c188c311ced0146a75801a807b5dd42c24031855e29ec0048160800f0004003830d0612620c3af8009007a00c4001800100120abc184833b047e3744039820b041a4b740ef83970ea100c6157829313fe5ee440295e72c7a35e406984b100620e7c2c2403d80020024003804303f20abc187830931061d7c1778481266a116cb0c88051af2000cc11982f00620e5c01e8750800f000c0178293000e0532027c1db00d5002e0ae800a809b07b404f83b6808f045c02340498ede51bc6e24047808e0bac021815d002215342a48d3518e22cb466b81a106460122023c2eb008631c40ab8323007f00a4022403b82ba0042017c05d025204743ae815d0002055c00881b7055e1e1443b8200804f0c6c1ac83188023002c002802706ba00fc01380110016008c000402780160044899818300990046899818d2462002c1ac80450316002c1ae9207001600140158011026e002c4bb913303f6009c017807f02de02fc1e583c12b3e520c92f4027ac7a3d82008c00b006e0e5c933400b9db200dc0e7801100160e8c0008011070605c407b800b006e009ca8183a3056600ec18c835500ed00ee1838a7e8023013cb1e80370076040c61c8011006e040c0dd403b802258f401b84a118020aca008d63d0022000401d8a950052000c0d3403b807600dca8184a0807701b401b810313a1004601b8011007615f4b1e8c3902ae0a14062863731a500ee00881b701fa2742008cdc5006e0e8c00840278da603f2011c35d06b20182010c0cb3249004e020800310a9003e0528ab68013002402380130702003c10d8029000609c469580268027003c0148003000a05ac494400f808e0024014800f0702012c18f400f80520024007804b034e58f40b280830026004499c813d00e20cecabb401382ca583c3b7400f80ba0024149800f03b21562007c009001e017401480470436004c00ed2db1a722152009c29302ce29ac6ae810b01a25ee4bcd866d002603847bc4013a6de1562007c00f0526059c014804704361d7c18c86d30db6638472386ff1df5003e0b380470052086c3af963d30b605a45f0800f2c7200747bc400f8052022400740098052014400180210012003ec4980228013003c0108051000600a4023821b0ebe00240b48be1047e561cc49815b03ae007407296ff00e650ac001803a8013003c0108051000600a4009804704360024037807301464a0496e942b041608340e5803b90aa000c5568029008e2af402581d1008a07d404a400980a2003c010800300ba004c023821b0ebe056c6bc880501ba03cc01d800900ae30a450b8225022600442408101011e11142ac80b1074e31042e3805b32a604946dc85ef00d10026014989325fe003c4028d7900a2000c5568047157a0154025800915f50156014804700a2000c009800f100a0abc02f403b81465ee4202400f80420144001805d0052004c023821b063258e403880230076015400780a3324e0192007c28d0dce1b4c0148047043619b422780a1048257e41f4838f0b9a171c9fd83d701f206b405b8033055e003a02aca57005201bc05192810cda074c1068b3103962c9cac08b2c807700a410d8319051a58e402381a71ba208fc1578073124650ac084807a8047011cb1e82f10155008602880030052004c023821b0ebe008c010803b06321b6c02a963d011a05a40d38dd12b0e00740df82af00de01cc1ea80af0232151c58b811521b10156014803b0042000c02e804700aa019402b947f1c8d0196014821b0632011c3af8065055e00fa032c6db0da6017c082806480bf2af403d942b010101565f08092807700840118003155a00a40238abd0076022404182af1ba208fc03989232856042402f40518052004c023821b254655dc4f48089004f01740e680ed000a0152009c05d155a004c0238abd04361d7c0148027016a03a40e2814f032a014415d88052d7e5e8ca15992700bd009e014821b14ae004c592875f008a009c07680330006012c9ad94fb0056049403a80791b5203444cc80a90372037a054c02b008e2af410d875f015219b497080bd03ea))) (q (ReplayFast.packedGroup 5 0x4b8201fc0330073008402180010062008c0ae80ff035100de021803a806300840218001036e00cc093815d006100d607f8efa8043001c01980030042259c01d40218066000c01d80330042000c00081b729f64d6c0308a532b520f9427785ff0c7607e2010c033000605741a980ed00421912019c0ff24d6001c004800712ce00cc026816114d500ce003813514f5001e0148037006600dc01a82ed255e4b6c0034037806a00dc001835302824bcc3ae8725097900de0ed80ec806b00d400194fb03b600040ae82bd0696300c1248232806b011401b80ff13be35e4b1e803522dd00de7e38fbe806303fc0124027839e0e8c11b40258182195a00ac2bb0401001e04e801a80070024007835d000e000c10880148007001c008801d001e0d6402e85530062003c00e8007000605240d880d11d55000e02e801d0aa61ca42aa8007001e0d641ae800306961d340138637004a068c066899904ed00963af85530e520d2c27988e12c72527c1be80d702fa06c200ec00f000e0d741cb834b002b086c0134007802a0074007841d000e006a00ec00f06b2016200ac00f00060d741ac801d002a018c69c80370e5204b4187803909e613dc0c48024807353ec9ad84371ba100de00783590006012c02e8552802b4d6ca7d801d001e0d641ae800300ba00dc00a81d70e06012c6e88437112a1d3201bc00f26b60d641ae8d39028e00c40a5954703821d42012c01b02b2006cbcd8d5c803b003c1ac9892801f0024007801b03b600e2007c02506da00949518745063a003c95180250fe20074b1e801b006e4c7a007c00f0312025a012d4cf007e00949518037003655dc146804125b6100201fc03f006e48ba01fc2af246200de014833b25460cec01f81e5007e00dc19d804729020102023c9c7007f00fc00d833b053d00fe19d8039805203b201bc037007200440968039067600dc00896df022100e601b81cf067600dc0088047007e012406d803880930cec4948ae12c1e60ac7b981871fb9011e19d8029038a0174076836d039a078ca63403f808e00fc01b833b009234ac0d789f8809324a402e8057056a04e40884047807e00dc19d8363002224a41b186bb046d00fe01b8011067600e4b6f8111006e004419d812d00730adc1b74037806e0cec00d82af05260e6402686bb012100de00d82930ad606b419d811f006e5b7c7954037835a006c149833b023e096c2b5801b0c8a026c787401b862a006c01f87770072154c01b401b8072055c00d80090052053c0bc80cf02f6624cb7f8032807300fc00d8047164a00e45968dcb0036011c59280390011011e0238ad5007e4df446b879711b2) (q (ReplayFast.packedGroup 4 0x27d40008013038a005c0ca948105ea002c0c98ed28017001c002982703c2028415d400180020abc0058005003e0022000c001000e00140e2885501ea0022000c0050002071c00280b30001001e002800d002a001c0598011002a6354002800d005e0a4c0b395a906a60092003c005001a05ec0034015801a0044157804d001a000400e8008801b001c002801531aa0032003c007005229fa00ac0030001001e003801502ce004200ac0ff000f30c41004005800a00641578023000e001400a802300420064157803c80470084001815c804300140b680198042006401d80112672620c072802d0112000c3b740219862006601d800500060044007822106121dbc13d80c91f15005600283a1000a040c00a81cf0032013200ac005020615b4008822100420054b7340218f2658f47694015800a15b401d875f0022040c01382790331001e0148a6a800b001c0198021000a259c1ac979f007100160108043006605740029447028200d2002c021008600c4019815d000a00ac0008023006e3f1434a8014806f008401880070066010c00080370f0e0d74002875d019605d4b1e873d03620ae40bb85a7036500560198021008600040188023000e057400a803f07ce00dc3c28787000a53ec9ad835d0eba1184714808b017a065c332805305a2) (ReplayFast.packedGroup 1 0x1b000a000c02e80008007000c002c15d000d00060048005016a001c0078309061e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36476 : (runProg 6 (evenMask 217) (s36476,get4 s36476 0) p36476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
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
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h45 h46 h47 h64 h78 h79 h86 h87 h91 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36476 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R Z4570 u106 106),(R (R Z7726 u64 64) u128 128),(R u68 Z999 68)⟩,⟨(R Z1950 u46 46),Z5384,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2700,(R (R Z6230 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z202 65),Z3784,(R (R Z7167 u46 46) u47 47),(R u65 Z202 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z4692,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2058,Z5574,Z2058,Z2058⟩,⟨(R u53 Z2821 53),Z6510,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z464,(R Z4016 u78 78),Z7343,Z464⟩,⟨Z1471,(R Z4857 u78 78),Z1471,Z1471⟩,⟨Z2243,(R Z5772 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2973 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4294,Z7501,(R u15 Z707 15)⟩,⟨Z1706,(R (R (R Z5250 u45 45) u87 87) u109 109),Z1706,Z1706⟩,⟨(R Z2504 u128 128),Z5954,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R Z3237 u47 47),Z6911,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3602,Z7070,(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z4599,(R (R Z7768 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨Z1971,Z5404,Z1971,Z1971⟩,⟨(R u53 Z2724 53),Z6294,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u86 Z270 86),Z3829,Z7197,(R u86 Z270 86)⟩,⟨Z1310,Z4723,Z1310,Z1310⟩,⟨Z2080,(R (R Z5682 u45 45) u109 109),Z2080,Z2080⟩,⟨Z2891,(R (R Z6626 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4044 u78 78),(R (R Z7369 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1507,(R Z4874 u78 78),Z1507,Z1507⟩,⟨Z2274,(R (R Z5794 u45 45) u109 109),Z2274,Z2274⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6788,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4390 u45 45) u109 109),Z7567,(R u15 Z762 15)⟩,⟨Z1787,(R (R (R Z5285 u45 45) u87 87) u109 109),Z1787,Z1787⟩,⟨Z2583,(R (R Z6026 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3351,Z6937,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,Z7098,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1124 86),(R (R Z4629 u45 45) u109 109),(R (R Z7811 u64 64) u128 128),(R u86 Z1124 86)⟩,⟨Z2007,Z5528,Z2007,Z2007⟩,⟨(R u117 Z2747 117),Z6354,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3866,(R (R Z7256 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1339,(R Z4793 u78 78),Z1339,Z1339⟩,⟨Z2160,(R (R (R Z5709 u45 45) u106 106) u109 109),Z2160,Z2160⟩,⟨(R u57 Z2922 57),(R Z6678 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4222 u45 45) u87 87) u109 109),Z7428,(R u68 Z583 68)⟩,⟨(R u27 Z1566 27),(R Z4893 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5826 u45 45) u109 109),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3092,Z6839,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4484 u45 45) u109 109),(R (R Z7617 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),(R Z5305 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,Z6106,Z2635,Z2635⟩,⟨Z3418,Z6969,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3726,(R Z7133 u46 46),(R u68 Z162 68)⟩,⟨Z1182,Z4652,(R (R Z7842 u64 64) u128 128),Z1182⟩,⟨Z2026,(R (R Z5551 u45 45) u109 109),Z2026,Z2026⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6442,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3970,(R (R Z7292 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u27 Z1398 27),(R Z4838 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2222,Z5749,Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z6719,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4258,(R Z7464 u46 46),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1643 96),(R Z5201 u87 87),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5843,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3158,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4530,(R (R Z7666 u64 64) u128 128),(R (R Z964 u87 87) u91 91)⟩,⟨(R u68 Z1863 68),Z5354,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2672,(R (R Z6165 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3505,Z7004,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3582,(R Z7049 u46 46),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R Z4578 u106 106),(R (R Z7732 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1957,Z5389,Z1957,Z1957⟩,⟨Z2707,Z6250,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z212 65),Z3791,(R (R Z7172 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),Z4700,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2065,Z5582,Z2065,Z2065⟩,⟨(R u117 Z2835 117),Z6526,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4020 u45 45) u78 78) u109 109),Z7354,(R Z490 u106 106)⟩,⟨Z1476,(R (R Z4861 u78 78) u106 106),Z1476,Z1476⟩,⟨Z2253,(R Z5779 u106 106),Z2253,Z2253⟩,⟨(R u121 Z2979 121),Z6764,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4303,(R Z7518 u46 46),(R u15 Z713 15)⟩,⟨Z1734,(R (R (R Z5260 u45 45) u87 87) u109 109),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5970,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3258 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7076,(R u65 Z32 65)⟩,⟨(R u86 Z1108 86),Z4605,(R Z7788 u47 47),(R u86 Z1108 86)⟩,⟨Z1975,Z5408,Z1975,Z1975⟩,⟨(R u53 Z2732 53),Z6310,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z304,Z3835,Z7202,Z304⟩,⟨Z1316,(R (R Z4773 u78 78) u87 87),Z1316,Z1316⟩,⟨(R u57 Z2093 57),(R (R Z5686 u45 45) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2904,(R Z6642 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),(R Z4190 u87 87),(R Z7389 u47 47),(R u4 Z554 4)⟩,⟨(R u96 Z1527 96),(R (R (R Z4878 u45 45) u78 78) u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2285,Z5808,Z2285,Z2285⟩,⟨(R u121 Z3028 121),Z6796,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z773,Z4398,Z7578,Z773⟩,⟨Z1802,(R (R (R Z5289 u45 45) u87 87) u109 109),Z1802,Z1802⟩,⟨Z2600,Z6042,Z2600,Z2600⟩,⟨Z3357,(R Z6943 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3691,(R (R Z7106 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1128 86),(R (R Z4634 u45 45) u109 109),Z7818,(R u86 Z1128 86)⟩,⟨Z2011,Z5535,Z2011,Z2011⟩,⟨(R u117 Z2751 117),Z6382,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R (R Z7264 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u27 Z1346 27),(R Z4797 u78 78),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2191,(R (R Z5717 u45 45) u109 109),Z2191,Z2191⟩,⟨(R u57 Z2929 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4230 u87 87),(R Z7441 u47 47),(R u68 Z590 68)⟩,⟨(R u27 (R u15 Z1570 15) 27),(R Z4897 u78 78),(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨Z2433,(R (R Z5830 u45 45) u109 109),Z2433,Z2433⟩,⟨(R Z3099 u128 128),(R (R Z6847 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z887 u22 22),Z4502,(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z887 u22 22)⟩,⟨(R u4 Z1834 4),(R Z5311 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,Z6122,Z2646,Z2646⟩,⟨Z3458,Z6980,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3732,(R Z7141 u46 46),(R u68 Z166 68)⟩,⟨(R Z1207 u32 32),Z4674,(R (R Z7848 u64 64) u128 128),(R Z1207 u32 32)⟩,⟨Z2030,(R (R Z5559 u45 45) u109 109),Z2030,Z2030⟩,⟨(R u117 Z2787 117),Z6450,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3988 u78 78),Z7301,(R u65 Z422 65)⟩,⟨(R u96 Z1431 96),(R Z4843 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2226,(R Z5756 u106 106),Z2226,Z2226⟩,⟨(R u121 Z2945 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z655,Z4270,(R (R Z7482 u64 64) u128 128),Z655⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5207 u87 87),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2482,Z5856,Z2482,Z2482⟩,⟨(R (R Z3182 u46 46) u64 64),Z6891,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z4545,(R Z7678 u46 46),(R (R Z969 u87 87) u91 91)⟩,⟨(R u117 Z1903 117),Z5361,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,Z6182,Z2678,Z2678⟩,⟨Z3540,(R (R Z7008 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7056,(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),(R Z4584 u106 106),Z7746,(R u68 Z1015 68)⟩,⟨Z1963,(R (R Z5393 u45 45) u109 109),Z1963,Z1963⟩,⟨Z2714,Z6270,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z219 65),Z3801,Z7182,(R u65 Z219 65)⟩,⟨Z1288,Z4714,Z1288,Z1288⟩,⟨Z2070,Z5586,Z2070,Z2070⟩,⟨(R Z2857 u87 87),(R Z6554 u46 46),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u27 (R u15 Z499 15) 27),(R Z4028 u78 78),Z7360,(R u27 (R u15 Z499 15) 27)⟩,⟨Z1490,(R (R Z4865 u78 78) u106 106),Z1490,Z1490⟩,⟨Z2258,(R Z5785 u106 106),Z2258,Z2258⟩,⟨(R u57 Z3000 57),Z6774,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4310,(R Z7527 u46 46),(R u15 Z722 15)⟩,⟨Z1750,(R (R (R (R Z5269 u45 45) u87 87) u106 106) u109 109),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5990,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3263,Z6924,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,Z7080,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1115 86),Z4612,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u86 Z1115 86)⟩,⟨Z1990,Z5412,Z1990,Z1990⟩,⟨(R u117 Z2738 117),Z6330,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3841,(R (R Z7226 u64 64) u128 128),(R (R Z333 u79 79) u87 87)⟩,⟨Z1328,(R (R Z4782 u78 78) u87 87),Z1328,Z1328⟩,⟨(R (R Z2131 u106 106) u109 109),Z5693,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R Z2909 u128 128),Z6654,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4210 u87 87),(R Z7395 u47 47),(R u4 Z561 4)⟩,⟨Z1533,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1533,Z1533⟩,⟨(R Z2291 u106 106),(R (R Z5818 u45 45) u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,(R Z6814 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4407,Z7588,(R (R Z806 u78 78) u79 79)⟩,⟨Z1813,(R Z5297 u87 87),Z1813,Z1813⟩,⟨Z2607,Z6082,Z2607,Z2607⟩,⟨Z3376,Z6957,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3710,(R (R Z7117 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1135,(R (R Z4641 u45 45) u109 109),(R (R Z7826 u64 64) u128 128),Z1135⟩,⟨Z2016,Z5540,Z2016,Z2016⟩,⟨(R u53 Z2755 53),Z6406,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3879,(R Z7279 u46 46),(R u68 Z371 68)⟩,⟨(R u27 Z1358 27),(R (R Z4816 u78 78) u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2213,(R (R Z5726 u45 45) u109 109),Z2213,Z2213⟩,⟨(R u121 Z2933 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4239 u87 87),Z7447,(R u15 Z602 15)⟩,⟨(R u96 Z1583 96),(R Z4901 u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5834 u45 45) u109 109),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3103 u128 128),(R Z6859 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u86 Z901 86),(R Z4513 u106 106),Z7641,(R u86 Z901 86)⟩,⟨(R u68 Z1848 68),(R Z5330 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,Z6138,Z2660,Z2660⟩,⟨Z3470,Z6990,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3760,Z7147,(R u68 Z170 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z4680,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2040,(R (R Z5563 u45 45) u109 109),Z2040,Z2040⟩,⟨(R u53 Z2807 53),Z6474,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4002 u78 78),(R (R Z7306 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1436,(R Z4847 u78 78),Z1436,Z1436⟩,⟨Z2234,(R (R (R Z5761 u45 45) u106 106) u109 109),Z2234,Z2234⟩,⟨(R u57 Z2949 57),Z6737,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z663,Z4277,(R Z7486 u47 47),Z663⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z5227 u45 45) u87 87) u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2489,Z5861,Z2489,Z2489⟩,⟨(R Z3206 u128 128),(R Z6898 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4556 u106 106),(R (R Z7687 u64 64) u128 128),(R u4 Z978 4)⟩,⟨(R Z1919 u109 109),Z5371,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2689,Z6206,Z2689,Z2689⟩,⟨Z3547,(R (R Z7021 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z7063,(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4589 u45 45) u109 109),(R (R Z7762 u64 64) u128 128),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1967,Z5397,Z1967,Z1967⟩,⟨Z2718,Z6286,Z2718,Z2718⟩⟩,⟨⟨(R Z249 u22 22),Z3823,(R (R Z7187 u64 64) u128 128),(R Z249 u22 22)⟩,⟨Z1299,Z4718,Z1299,Z1299⟩,⟨Z2076,(R Z5671 u106 106),Z2076,Z2076⟩,⟨(R Z2881 u64 64),(R (R Z6598 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4038 u78 78),Z7365,(R (R Z540 u79 79) u91 91)⟩,⟨Z1498,(R Z4870 u78 78),Z1498,Z1498⟩,⟨Z2266,(R (R Z5790 u45 45) u109 109),Z2266,Z2266⟩,⟨(R u57 Z3010 57),Z6781,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4382 u106 106),(R (R Z7560 u64 64) u128 128),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1763 u106 106),(R (R Z5276 u87 87) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,(R Z6014 u46 46),Z2560,Z2560⟩,⟨Z3335,(R Z6929 u47 47),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,(R Z7091 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1119 86),Z4617,(R Z7804 u46 46),(R u86 Z1119 86)⟩,⟨(R Z2002 u47 47),Z5521,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2742 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3860,(R (R Z7247 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1335,(R (R Z4789 u78 78) u106 106),Z1335,Z1335⟩,⟨Z2151,Z5704,Z2151,Z2151⟩,⟨(R u57 Z2917 57),(R (R Z6669 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4217 u87 87),(R Z7407 u46 46),(R u68 Z574 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z4889 u78 78),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2388,(R (R Z5822 u45 45) u109 109),Z2388,Z2388⟩,⟨(R Z3075 u64 64),(R Z6825 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4470,Z7600,(R u65 Z840 65)⟩,⟨Z1817,(R Z5301 u87 87),Z1817,Z1817⟩,⟨Z2611,(R (R Z6098 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3412,Z6963,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3719,(R Z7124 u46 46),(R u4 Z158 4)⟩,⟨Z1151,(R (R Z4645 u45 45) u109 109),Z7835,Z1151⟩,⟨Z2022,(R Z5547 u106 106),Z2022,Z2022⟩,⟨(R u53 Z2761 53),Z6425,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3883,(R Z7288 u46 46),(R u68 Z378 68)⟩,⟨(R u27 Z1366 27),(R Z4822 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2217,(R (R Z5730 u45 45) u109 109),Z2217,Z2217⟩,⟨(R u121 Z2937 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4246 u87 87),(R (R Z7452 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1635 96),(R Z5196 u87 87),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2453 u79 79) u109 109),Z5838,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6873 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z917,(R (R Z4522 u45 45) u109 109),(R (R Z7651 u64 64) u128 128),Z917⟩,⟨(R u68 Z1857 68),Z5337,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,Z6150,Z2666,Z2666⟩,⟨Z3491,(R Z6997 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3776,(R (R Z7157 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),Z4686,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2052,Z5568,Z2052,Z2052⟩,⟨(R u53 Z2817 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z447,(R (R Z4010 u78 78) u106 106),(R (R Z7331 u64 64) u128 128),Z447⟩,⟨Z1447,(R Z4852 u78 78),Z1447,Z1447⟩,⟨Z2239,(R (R (R Z5765 u45 45) u106 106) u109 109),Z2239,Z2239⟩,⟨(R u57 Z2953 57),Z6742,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4285,Z7491,(R Z675 u46 46)⟩,⟨(R u65 Z1692 65),(R Z5232 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z5868,Z2498,Z2498⟩,⟨(R (R Z3232 u47 47) u64 64),Z6902,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4565 u106 106),(R (R Z7704 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1937,(R Z5379 u106 106),Z1937,Z1937⟩,⟨Z2694,(R Z6222 u47 47),Z2694,Z2694⟩,⟨Z3566,(R (R Z7030 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R (R Z7036 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R Z4572 u106 106),(R (R Z7727 u46 46) u47 47),(R u68 Z1002 68)⟩,⟨Z1951,Z5385,Z1951,Z1951⟩,⟨Z2701,(R (R Z6232 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z206 65),Z3786,(R Z7168 u46 46),(R u65 Z206 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z4694,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2059,Z5575,Z2059,Z2059⟩,⟨(R u53 Z2822 53),Z6514,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z466,(R (R (R Z4017 u45 45) u78 78) u109 109),(R Z7350 u47 47),Z466⟩,⟨Z1472,(R Z4858 u78 78),Z1472,Z1472⟩,⟨Z2245,(R Z5775 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2974 121),Z6759,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4297,Z7510,(R u15 Z708 15)⟩,⟨Z1712,(R Z5252 u87 87),Z1712,Z1712⟩,⟨(R Z2505 u128 128),Z5958,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3255,Z6912,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3603,Z7071,(R u65 Z29 65)⟩,⟨(R u86 Z1103 86),Z4600,(R Z7783 u46 46),(R u86 Z1103 86)⟩,⟨Z1972,Z5405,Z1972,Z1972⟩,⟨(R u53 Z2725 53),Z6298,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3830,(R Z7198 u46 46),(R Z276 u78 78)⟩,⟨Z1311,Z4726,Z1311,Z1311⟩,⟨Z2081,(R (R Z5683 u45 45) u109 109),Z2081,Z2081⟩,⟨Z2892,Z6630,Z2892,Z2892⟩⟩,⟨⟨Z546,(R Z4046 u78 78),(R Z7384 u46 46),Z546⟩,⟨Z1510,(R Z4875 u78 78),Z1510,Z1510⟩,⟨Z2275,(R (R Z5795 u45 45) u109 109),Z2275,Z2275⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6789 u46 46),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4392 u45 45) u109 109),(R Z7574 u46 46),(R u15 Z765 15)⟩,⟨Z1789,(R (R (R Z5286 u45 45) u87 87) u109 109),Z1789,Z1789⟩,⟨Z2585,Z6030,Z2585,Z2585⟩,⟨Z3352,Z6940,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,Z7099,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1125 86),(R (R Z4630 u45 45) u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u86 Z1125 86)⟩,⟨Z2008,Z5531,Z2008,Z2008⟩,⟨(R u117 Z2748 117),Z6358,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3868,Z7260,(R u4 Z351 4)⟩,⟨Z1340,(R Z4794 u78 78),Z1340,Z1340⟩,⟨(R Z2161 u46 46),(R Z5712 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2926 57),Z6682,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4224 u45 45) u87 87) u109 109),(R Z7430 u46 46),(R u68 Z586 68)⟩,⟨(R u15 Z1567 15),(R Z4894 u78 78),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z5827 u45 45) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3093,Z6842,Z3093,Z3093⟩⟩,⟨⟨Z864,Z4490,(R (R Z7622 u64 64) u128 128),Z864⟩,⟨(R u4 Z1828 4),(R Z5306 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2637,Z6110,Z2637,Z2637⟩,⟨Z3420,(R (R Z6970 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3727,(R Z7134 u47 47),(R u68 Z163 68)⟩,⟨Z1189,Z4656,(R Z7844 u46 46),Z1189⟩,⟨Z2027,Z5555,Z2027,Z2027⟩,⟨(R u117 Z2784 117),(R (R Z6445 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3982 u78 78) u87 87),Z7295,(R u65 Z415 65)⟩,⟨(R u27 Z1403 27),(R (R Z4839 u78 78) u106 106),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2223,Z5750,Z2223,Z2223⟩,⟨(R u121 Z2942 121),Z6722,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4265,(R Z7475 u46 46),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1644 96),(R Z5204 u87 87),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5848,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6883 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z966 u87 87),Z4534,(R (R Z7672 u64 64) u128 128),(R Z966 u87 87)⟩,⟨(R u68 Z1864 68),(R (R Z5355 u45 45) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2674,(R (R Z6166 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3536,(R Z7005 u46 46),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3583,(R Z7050 u47 47),(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),(R Z4579 u106 106),(R Z7737 u46 46),(R u68 Z1010 68)⟩,⟨Z1959,(R (R Z5390 u45 45) u109 109),Z1959,Z1959⟩,⟨Z2709,Z6254,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z213 65),Z3792,Z7173,(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),Z4702,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2066,Z5583,Z2066,Z2066⟩,⟨(R u117 Z2843 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4021 u78 78),Z7356,(R (R Z491 u78 78) u106 106)⟩,⟨Z1479,(R (R Z4862 u78 78) u106 106),Z1479,Z1479⟩,⟨Z2254,(R Z5781 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2981 121),Z6768,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4305,Z7520,(R u15 Z716 15)⟩,⟨Z1735,(R Z5263 u87 87),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5974,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3259 u128 128),Z6917,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,Z7077,(R u65 Z33 65)⟩,⟨(R u86 Z1110 86),Z4606,(R (R Z7790 u64 64) u128 128),(R u86 Z1110 86)⟩,⟨Z1976,Z5409,Z1976,Z1976⟩,⟨(R u53 Z2735 53),Z6318,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3837,(R (R Z7214 u64 64) u128 128),(R (R Z328 u79 79) u87 87)⟩,⟨Z1319,(R (R (R Z4774 u78 78) u87 87) u106 106),Z1319,Z1319⟩,⟨(R u57 Z2097 57),Z5687,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2906 u128 128),Z6646,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4198 u87 87),(R (R Z7391 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R (R Z4879 u45 45) u78 78) u109 109),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2287,Z5813,Z2287,Z2287⟩,⟨(R u121 Z3036 121),(R Z6802 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4402,(R Z7584 u46 46),(R Z784 u32 32)⟩,⟨Z1803,(R (R (R Z5290 u45 45) u87 87) u109 109),Z1803,Z1803⟩,⟨Z2601,Z6054,Z2601,Z2601⟩,⟨Z3359,(R (R Z6945 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,Z7109,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1130,(R (R Z4635 u45 45) u109 109),Z7821,Z1130⟩,⟨Z2012,Z5536,Z2012,Z2012⟩,⟨(R u117 Z2752 117),Z6394,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,(R (R Z7271 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u27 Z1347 27),(R Z4798 u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2198,Z5718,Z2198,Z2198⟩,⟨(R u121 Z2930 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4234 u87 87),Z7442,(R u68 Z592 68)⟩,⟨(R u27 Z1571 27),(R Z4898 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,(R (R Z5831 u45 45) u109 109),Z2435,Z2435⟩,⟨(R Z3100 u128 128),(R Z6852 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z890 u22 22),Z4505,(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z890 u22 22)⟩,⟨(R u4 Z1836 4),(R Z5312 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z6126,Z2649,Z2649⟩,⟨Z3462,(R (R Z6981 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R Z7142 u47 47),(R u68 Z167 68)⟩,⟨(R (R Z1208 u22 22) u32 32),Z4676,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2032,(R (R Z5560 u45 45) u109 109),Z2032,Z2032⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6462,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3993 u78 78),Z7302,(R u65 Z424 65)⟩,⟨(R u96 Z1432 96),(R Z4844 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2228,(R Z5757 u106 106),Z2228,Z2228⟩,⟨Z2946,Z6732,Z2946,Z2946⟩⟩,⟨⟨Z657,(R Z4273 u106 106),(R (R Z7483 u46 46) u47 47),Z657⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5224 u87 87),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2484,Z5858,Z2484,Z2484⟩,⟨(R Z3183 u46 46),Z6892,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z970,Z4546,(R (R Z7681 u64 64) u128 128),Z970⟩,⟨(R u117 Z1907 117),Z5362,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2680,Z6186,Z2680,Z2680⟩,⟨Z3542,Z7014,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7057,(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R Z4585 u106 106),(R (R Z7747 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1964,(R (R Z5394 u45 45) u109 109),Z1964,Z1964⟩,⟨Z2715,Z6273,Z2715,Z2715⟩⟩,⟨⟨Z225,Z3803,Z7183,Z225⟩,⟨Z1290,Z4715,Z1290,Z1290⟩,⟨Z2071,Z5661,Z2071,Z2071⟩,⟨Z2859,Z6562,Z2859,Z2859⟩⟩,⟨⟨(R u27 (R u15 Z505 15) 27),(R Z4030 u78 78),(R (R Z7361 u64 64) u128 128),(R u27 (R u15 Z505 15) 27)⟩,⟨Z1495,(R (R Z4866 u78 78) u106 106),Z1495,Z1495⟩,⟨Z2259,(R Z5787 u106 106),Z2259,Z2259⟩,⟨(R u57 Z3001 57),(R Z6775 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4311,(R (R Z7530 u64 64) u128 128),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z1760 u106 106),(R (R Z5271 u87 87) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6002,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3317,Z6926,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,(R (R Z7081 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1116 86),Z4613,(R (R Z7796 u64 64) u128 128),(R u86 Z1116 86)⟩,⟨(R Z1998 u47 47),Z5413,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2739 117),(R Z6334 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,Z3854,(R (R Z7237 u64 64) u128 128),Z334⟩,⟨Z1329,(R (R Z4783 u78 78) u87 87),Z1329,Z1329⟩,⟨Z2138,Z5697,Z2138,Z2138⟩,⟨(R Z2910 u128 128),(R Z6658 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4213 u87 87) u106 106),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u86 Z1535 86),(R Z4883 u78 78),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2292 u106 106),(R (R Z5819 u45 45) u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3072,(R (R Z6817 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z811,Z4410,(R Z7593 u46 46),Z811⟩,⟨Z1814,(R Z5298 u87 87),Z1814,Z1814⟩,⟨Z2608,(R Z6086 u46 46),Z2608,Z2608⟩,⟨Z3378,(R (R Z6958 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3713,Z7118,(R u4 Z154 4)⟩,⟨Z1137,(R (R Z4642 u45 45) u109 109),(R (R (R Z7829 u46 46) u64 64) u128 128),Z1137⟩,⟨Z2018,(R (R (R Z5543 u45 45) u106 106) u109 109),Z2018,Z2018⟩,⟨(R u53 Z2756 53),Z6410,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3880,(R (R Z7282 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u27 Z1361 27),(R Z4817 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R Z2214 u47 47),(R (R Z5727 u45 45) u109 109),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2934 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z607,(R Z4242 u87 87),(R Z7449 u46 46),Z607⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z4902 u78 78),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z5835 u45 45) u109 109),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R Z3104 u128 128),Z6861,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4514 u106 106),(R (R Z7642 u64 64) u128 128),(R u86 Z903 86)⟩,⟨(R u68 Z1851 68),(R (R Z5332 u45 45) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,Z6140,Z2661,Z2661⟩,⟨Z3471,(R (R Z6991 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3762,(R Z7148 u46 46),(R u68 Z171 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z4682,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2044,(R (R Z5564 u45 45) u109 109),Z2044,Z2044⟩,⟨(R u53 Z2808 53),(R Z6478 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4004 u78 78),(R (R Z7319 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u96 Z1438 96),(R Z4848 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2236,(R (R (R Z5762 u45 45) u106 106) u109 109),Z2236,Z2236⟩,⟨(R u57 Z2950 57),Z6738,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z664,Z4278,(R (R (R Z7487 u47 47) u64 64) u128 128),Z664⟩,⟨Z1659,(R Z5228 u87 87),Z1659,Z1659⟩,⟨Z2491,Z5862,Z2491,Z2491⟩,⟨(R Z3208 u128 128),Z6899,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4557 u45 45) u106 106) u109 109),Z7688,(R u4 Z980 4)⟩,⟨Z1924,Z5372,Z1924,Z1924⟩,⟨Z2691,Z6210,Z2691,Z2691⟩,⟨Z3550,(R Z7023 u46 46),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7064 u46 46),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4590 u45 45) u109 109),(R Z7764 u46 46),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1968,Z5399,Z1968,Z1968⟩,⟨(R u53 Z2721 53),(R (R Z6289 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z250,Z3826,Z7192,Z250⟩,⟨Z1300,Z4720,Z1300,Z1300⟩,⟨Z2077,(R (R Z5672 u45 45) u109 109),Z2077,Z2077⟩,⟨Z2882,(R (R Z6600 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z541 u79 79),(R Z4039 u78 78),(R Z7366 u46 46),(R Z541 u79 79)⟩,⟨Z1499,(R Z4871 u78 78),Z1499,Z1499⟩,⟨Z2267,(R (R Z5791 u45 45) u109 109),Z2267,Z2267⟩,⟨(R u57 Z3011 57),Z6783,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z758,Z4385,(R (R (R Z7563 u46 46) u64 64) u128 128),Z758⟩,⟨(R Z1764 u106 106),(R (R (R Z5277 u45 45) u87 87) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,(R Z6016 u46 46),Z2576,Z2576⟩,⟨Z3337,(R (R Z6931 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,Z7093,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1121 86),(R (R Z4625 u45 45) u109 109),Z7806,(R u86 Z1121 86)⟩,⟨(R Z2003 u47 47),(R (R Z5524 u45 45) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2743 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,Z7248,(R u4 Z341 4)⟩,⟨Z1336,(R Z4790 u78 78),Z1336,Z1336⟩,⟨(R Z2157 u46 46),Z5705,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2918 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4218 u87 87),(R (R Z7410 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1553,(R Z4890 u78 78),Z1553,Z1553⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z5823 u45 45) u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3076,(R (R Z6828 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z843 65),(R Z4474 u106 106),(R Z7601 u46 46),(R u65 Z843 65)⟩,⟨Z1818,(R Z5302 u87 87),Z1818,Z1818⟩,⟨Z2613,(R (R Z6100 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3413,Z6964,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3721,(R (R Z7127 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1153,(R (R Z4646 u45 45) u109 109),(R (R Z7837 u46 46) u47 47),Z1153⟩,⟨Z2023,(R Z5548 u106 106),Z2023,Z2023⟩,⟨(R u117 Z2780 117),Z6426,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3884,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u27 Z1367 27),(R Z4823 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2219,(R (R Z5731 u45 45) u109 109),Z2219,Z2219⟩,⟨(R u121 Z2938 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4248 u87 87),(R Z7457 u46 46),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1637 96),(R (R Z5198 u87 87) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,Z5839,Z2454,Z2454⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6878 u46 46) u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u27 Z928 27),(R (R Z4524 u45 45) u109 109),(R Z7656 u46 46),(R u27 Z928 27)⟩,⟨(R u68 Z1859 68),Z5338,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,(R Z6154 u46 46),Z2667,Z2667⟩,⟨Z3493,(R Z6998 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z175,Z3778,(R (R Z7162 u64 64) u128 128),Z175⟩,⟨Z1235,Z4689,Z1235,Z1235⟩,⟨Z2053,Z5570,Z2053,Z2053⟩,⟨(R u53 Z2818 53),Z6494,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z459,(R (R Z4011 u78 78) u106 106),Z7334,Z459⟩,⟨Z1450,(R Z4854 u78 78),Z1450,Z1450⟩,⟨Z2240,(R (R (R Z5766 u45 45) u106 106) u109 109),Z2240,Z2240⟩,⟨(R u57 Z2954 57),Z6743,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4289,Z7495,(R Z676 u46 46)⟩,⟨(R u65 Z1694 65),(R Z5233 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u128 128),Z5869,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R Z3233 u64 64),Z6904,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4566 u106 106),(R (R Z7711 u64 64) u128 128),(R u4 Z987 4)⟩,⟨(R Z1945 u46 46),(R Z5380 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2695,(R Z6224 u47 47),Z2695,Z2695⟩,⟨Z3568,(R (R Z7031 u46 46) u47 47),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3577,Z7038,(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R Z4574 u106 106),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1952,Z5386,Z1952,Z1952⟩,⟨Z2703,Z6234,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),Z4696,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2062,Z5576,Z2062,Z2062⟩,⟨(R u117 Z2833 117),(R Z6522 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4018 u45 45) u78 78) u109 109),(R (R Z7352 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1473,(R (R Z4859 u78 78) u106 106),Z1473,Z1473⟩,⟨Z2247,(R Z5777 u106 106),Z2247,Z2247⟩,⟨(R u121 Z2976 121),(R Z6760 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4298,(R (R Z7511 u64 64) u128 128),(R u15 Z710 15)⟩,⟨Z1726,(R Z5256 u87 87),Z1726,Z1726⟩,⟨(R Z2506 u128 128),Z5962,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3256,(R Z6913 u46 46),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7072,(R u65 Z30 65)⟩,⟨(R u86 Z1105 86),Z4602,(R (R Z7786 u64 64) u128 128),(R u86 Z1105 86)⟩,⟨Z1973,Z5406,Z1973,Z1973⟩,⟨(R u53 Z2726 53),Z6302,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z281,Z3832,(R Z7199 u47 47),Z281⟩,⟨Z1312,Z4729,Z1312,Z1312⟩,⟨Z2082,(R (R Z5684 u45 45) u109 109),Z2082,Z2082⟩,⟨Z2895,Z6634,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z548 4),(R Z4048 u78 78),(R Z7385 u47 47),(R u4 Z548 4)⟩,⟨Z1519,(R (R (R Z4876 u45 45) u78 78) u109 109),Z1519,Z1519⟩,⟨Z2276,Z5802,Z2276,Z2276⟩,⟨(R u121 Z3026 121),(R Z6790 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z767 15),Z4393,Z7576,(R u15 Z767 15)⟩,⟨Z1790,(R (R (R Z5287 u45 45) u87 87) u109 109),Z1790,Z1790⟩,⟨Z2598,Z6034,Z2598,Z2598⟩,⟨Z3353,Z6941,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3686,Z7100,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1126 86),(R (R Z4632 u45 45) u109 109),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u86 Z1126 86)⟩,⟨Z2009,(R Z5532 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2749 117),Z6362,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3873,(R Z7261 u46 46),(R u4 Z352 4)⟩,⟨(R u27 Z1343 27),(R Z4795 u78 78),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R Z2162 u46 46),(R Z5715 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2927 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4226 u87 87),(R (R Z7433 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1568,(R Z4895 u78 78),Z1568,Z1568⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5828 u45 45) u109 109),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3094,(R Z6844 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z879,Z4494,(R (R Z7626 u64 64) u128 128),Z879⟩,⟨(R u4 Z1831 4),(R Z5308 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,Z6114,Z2639,Z2639⟩,⟨Z3451,Z6976,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3729,Z7135,(R u68 Z164 68)⟩,⟨Z1192,Z4665,(R (R (R Z7845 u46 46) u64 64) u128 128),Z1192⟩,⟨Z2028,Z5556,Z2028,Z2028⟩,⟨(R u117 Z2785 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3984 u78 78) u87 87),Z7297,(R u65 Z418 65)⟩,⟨(R u27 Z1404 27),(R (R (R Z4841 u45 45) u78 78) u109 109),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2224,(R (R (R Z5753 u45 45) u106 106) u109 109),Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z6725,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z653,Z4266,(R (R Z7478 u64 64) u128 128),Z653⟩,⟨(R u96 Z1646 96),(R Z5205 u87 87),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5854,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3180 u64 64),Z6886,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z967 u91 91),Z4537,(R Z7674 u46 46),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),Z5356,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2675,Z6170,Z2675,Z2675⟩,⟨Z3538,(R Z7006 u47 47),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,(R (R Z7052 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u68 Z1012 68),(R Z4581 u106 106),(R Z7738 u47 47),(R u68 Z1012 68)⟩,⟨Z1961,(R (R Z5391 u45 45) u109 109),Z1961,Z1961⟩,⟨Z2710,Z6266,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z214 65),Z3793,Z7178,(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),Z4704,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z5584,Z2067,Z2067⟩,⟨(R u117 Z2844 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4025 u78 78),(R Z7358 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨Z1485,(R (R Z4863 u78 78) u106 106),Z1485,Z1485⟩,⟨Z2255,(R Z5783 u106 106),Z2255,Z2255⟩,⟨(R Z2998 u106 106),Z6769,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 Z717 15),Z4306,(R (R Z7521 u64 64) u128 128),(R u15 Z717 15)⟩,⟨Z1736,(R Z5264 u87 87),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5978,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3260 u128 128),Z6919,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7078 u46 46),(R u65 Z34 65)⟩,⟨(R u86 Z1113 86),Z4608,(R (R Z7791 u46 46) u47 47),(R u86 Z1113 86)⟩,⟨Z1977,Z5410,Z1977,Z1977⟩,⟨(R u53 Z2736 53),Z6322,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3839,Z7217,(R Z329 u79 79)⟩,⟨Z1325,(R (R (R (R Z4776 u45 45) u78 78) u87 87) u109 109),Z1325,Z1325⟩,⟨(R u121 Z2123 121),Z5691,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2907 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4200 u87 87),(R (R Z7392 u46 46) u47 47),(R u4 Z557 4)⟩,⟨(R u96 Z1530 96),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2289 u106 106),Z5816,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3037 121),(R (R Z6805 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4405,Z7586,(R u96 Z803 96)⟩,⟨Z1805,(R (R (R Z5291 u45 45) u87 87) u109 109),Z1805,Z1805⟩,⟨Z2602,Z6077,Z2602,Z2602⟩,⟨Z3373,Z6946,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3707,(R Z7114 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,(R (R Z4637 u45 45) u109 109),(R (R Z7822 u64 64) u128 128),Z1132⟩,⟨Z2013,Z5538,Z2013,Z2013⟩,⟨Z2753,(R (R Z6398 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),Z3877,Z7276,(R u68 Z366 68)⟩,⟨(R u27 Z1349 27),(R Z4814 u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2210 u47 47),Z5723,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2931 121),(R Z6694 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z595,(R Z4237 u87 87),(R (R Z7443 u64 64) u128 128),Z595⟩,⟨(R u27 (R u15 Z1572 15) 27),(R Z4899 u78 78),(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨Z2444,(R (R Z5832 u45 45) u109 109),Z2444,Z2444⟩,⟨(R Z3101 u128 128),(R Z6853 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u86 Z895 86),Z4506,(R (R Z7632 u64 64) u128 128),(R u86 Z895 86)⟩,⟨(R u4 Z1837 4),Z5328,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z6130,Z2658,Z2658⟩,⟨Z3465,(R Z6988 u46 46),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3758,(R (R Z7144 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z4678,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2033,(R (R Z5561 u45 45) u109 109),Z2033,Z2033⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6466,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3996 u78 78),(R Z7303 u46 46),(R u65 Z427 65)⟩,⟨(R u96 Z1433 96),(R Z4845 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2232,(R Z5758 u106 106),Z2232,Z2232⟩,⟨(R u57 Z2947 57),Z6733,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z658,(R Z4274 u106 106),(R Z7484 u46 46),Z658⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5225 u87 87) u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2485,Z5859,Z2485,Z2485⟩,⟨Z3201,Z6896,Z3201,Z3201⟩⟩,⟨⟨(R u4 Z973 4),Z4547,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),(R (R Z5365 u45 45) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2681,Z6190,Z2681,Z2681⟩,⟨Z3543,(R (R Z7015 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,Z7058,(R u65 Z22 65)⟩,⟨Z1023,(R Z4586 u106 106),(R (R Z7753 u64 64) u128 128),Z1023⟩,⟨Z1965,(R (R Z5395 u45 45) u109 109),Z1965,Z1965⟩,⟨Z2716,Z6274,Z2716,Z2716⟩⟩,⟨⟨Z228,Z3806,(R Z7184 u46 46),Z228⟩,⟨Z1291,Z4716,Z1291,Z1291⟩,⟨Z2072,(R (R (R Z5664 u45 45) u106 106) u109 109),Z2072,Z2072⟩,⟨Z2878,(R (R Z6566 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R Z4032 u78 78),Z7363,(R u27 (R u15 Z512 15) 27)⟩,⟨Z1496,(R (R Z4867 u78 78) u106 106),Z1496,Z1496⟩,⟨Z2261,(R Z5788 u106 106),Z2261,Z2261⟩,⟨(R u57 Z3002 57),(R Z6776 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4373,(R (R Z7538 u64 64) u128 128),(R (R u15 Z729 15) u47 47)⟩,⟨Z1761,(R (R Z5273 u87 87) u106 106),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6006,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3323,Z6927,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,Z7086,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1117 86),Z4614,(R (R Z7802 u64 64) u128 128),(R u86 Z1117 86)⟩,⟨Z2000,Z5414,Z2000,Z2000⟩,⟨(R u117 Z2740 117),(R Z6338 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3858,Z7238,(R u4 Z335 4)⟩,⟨Z1330,(R Z4785 u78 78),Z1330,Z1330⟩,⟨Z2140,Z5700,Z2140,Z2140⟩,⟨(R Z2911 u128 128),(R Z6662 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4214 u87 87) u106 106),(R (R Z7397 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z4885 u78 78),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2293,(R (R Z5820 u45 45) u109 109),Z2293,Z2293⟩,⟨(R Z3073 u64 64),Z6820,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4414,(R Z7594 u47 47),(R u1 Z814 1)⟩,⟨Z1815,(R Z5299 u87 87),Z1815,Z1815⟩,⟨Z2609,(R Z6090 u47 47),Z2609,Z2609⟩,⟨Z3380,Z6960,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3716,Z7119,(R u4 Z155 4)⟩,⟨Z1141,(R (R Z4643 u45 45) u109 109),(R (R (R Z7831 u47 47) u64 64) u128 128),Z1141⟩,⟨Z2020,(R Z5544 u106 106),Z2020,Z2020⟩,⟨(R u53 Z2758 53),Z6418,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3881,(R (R Z7286 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u27 Z1363 27),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2215 u47 47),(R (R Z5728 u45 45) u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2935 121),(R Z6702 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4244 u87 87),(R Z7450 u47 47),(R u15 Z611 15)⟩,⟨(R u96 Z1633 96),(R Z4903 u78 78),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z5836 u45 45) u109 109),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6865 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u86 Z908 86),(R Z4516 u106 106),(R Z7648 u46 46),(R u86 Z908 86)⟩,⟨(R u68 Z1853 68),Z5333,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,Z6142,Z2663,Z2663⟩,⟨Z3472,Z6992,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,Z7150,(R u68 Z172 68)⟩,⟨(R u86 Z1224 86),Z4683,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2046,(R (R Z5565 u45 45) u109 109),Z2046,Z2046⟩,⟨(R u53 Z2809 53),Z6486,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z436,(R Z4005 u78 78),Z7323,Z436⟩,⟨(R u96 Z1439 96),(R (R Z4849 u78 78) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2237,(R (R (R Z5763 u45 45) u106 106) u109 109),Z2237,Z2237⟩,⟨(R u57 Z2951 57),Z6739,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z666,(R (R Z4281 u45 45) u109 109),(R (R Z7488 u64 64) u128 128),Z666⟩,⟨(R u1 Z1663 1),(R Z5229 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,Z5864,Z2493,Z2493⟩,⟨Z3209,(R (R Z6900 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4558 u45 45) u106 106) u109 109),(R Z7693 u46 46),(R u4 Z982 4)⟩,⟨Z1925,(R (R (R Z5374 u45 45) u106 106) u109 109),Z1925,Z1925⟩,⟨Z2692,Z6214,Z2692,Z2692⟩,⟨Z3563,(R (R Z7026 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3599,(R Z7065 u47 47),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4596,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1969,Z5401,Z1969,Z1969⟩,⟨(R u53 Z2722 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z254 u22 22),Z3827,Z7193,(R Z254 u22 22)⟩,⟨Z1302,Z4721,Z1302,Z1302⟩,⟨Z2078,Z5675,Z2078,Z2078⟩,⟨(R Z2883 u64 64),Z6623,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4040 u78 78),(R Z7367 u47 47),(R Z543 u91 91)⟩,⟨Z1500,(R Z4872 u78 78),Z1500,Z1500⟩,⟨Z2268,(R (R Z5792 u45 45) u109 109),Z2268,Z2268⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6784,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u15 Z759 15),Z4386,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u15 Z759 15)⟩,⟨Z1765,(R Z5281 u87 87),Z1765,Z1765⟩,⟨Z2581,(R Z6018 u47 47),Z2581,Z2581⟩,⟨Z3339,Z6933,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R (R Z7094 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1122 86),(R (R Z4626 u45 45) u109 109),(R (R Z7807 u64 64) u128 128),(R u86 Z1122 86)⟩,⟨Z2004,Z5525,Z2004,Z2004⟩,⟨(R u117 Z2744 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3862,Z7251,(R u4 Z345 4)⟩,⟨Z1337,(R (R (R Z4791 u45 45) u78 78) u109 109),Z1337,Z1337⟩,⟨(R Z2158 u46 46),Z5706,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2920 57),(R Z6673 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4220 u87 87),(R (R Z7422 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u27 Z1564 27),(R Z4891 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z5824 u45 45) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3078 u64 64),Z6829,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4478,(R (R Z7604 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),(R Z5303 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,Z6101,Z2623,Z2623⟩,⟨Z3415,Z6965,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3722,Z7128,(R u68 Z160 68)⟩,⟨Z1154,(R (R Z4647 u45 45) u109 109),(R (R (R Z7839 u46 46) u64 64) u128 128),Z1154⟩,⟨Z2024,(R Z5549 u106 106),Z2024,Z2024⟩,⟨(R u117 Z2781 117),Z6430,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z387,Z3885,(R Z7290 u47 47),Z387⟩,⟨Z1394,(R Z4824 u78 78),Z1394,Z1394⟩,⟨Z2220,Z5741,Z2220,Z2220⟩,⟨(R u121 Z2939 121),Z6716,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4250 u87 87),(R Z7458 u47 47),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1638 96),(R Z5199 u87 87),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2472,Z5841,Z2472,Z2472⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6879 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u27 Z935 27),Z4526,(R (R Z7659 u64 64) u128 128),(R u27 Z935 27)⟩,⟨(R u68 Z1860 68),Z5339,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2668,(R Z6158 u47 47),Z2668,Z2668⟩,⟨Z3495,Z6999,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3780,Z7165,(R u1 Z176 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z4690,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2055,Z5571,Z2055,Z2055⟩,⟨(R u53 Z2819 53),Z6498,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z461,(R (R Z4012 u78 78) u106 106),(R Z7340 u47 47),Z461⟩,⟨Z1469,(R Z4855 u78 78),Z1469,Z1469⟩,⟨Z2241,(R (R (R Z5767 u45 45) u106 106) u109 109),Z2241,Z2241⟩,⟨(R u57 Z2955 57),(R Z6744 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4290,Z7499,(R Z677 u46 46)⟩,⟨(R u65 Z1698 65),(R Z5234 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2502,Z5871,Z2502,Z2502⟩,⟨(R (R Z3234 u47 47) u64 64),Z6908,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z989 4),(R Z4567 u106 106),(R (R Z7717 u64 64) u128 128),(R u4 Z989 4)⟩,⟨(R Z1946 u46 46),(R Z5381 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2697,Z6226,Z2697,Z2697⟩,⟨Z3569,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3579,Z7048,(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R Z4576 u106 106),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z1954,Z5388,Z1954,Z1954⟩,⟨Z2706,Z6246,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),Z4698,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2064,Z5579,Z2064,Z2064⟩,⟨(R u117 Z2834 117),(R Z6524 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4019 u45 45) u78 78) u109 109),Z7353,(R (R Z488 u78 78) u106 106)⟩,⟨Z1475,(R (R (R (R Z4860 u45 45) u78 78) u106 106) u109 109),Z1475,Z1475⟩,⟨Z2248,(R Z5778 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2977 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4302,Z7513,(R u15 Z711 15)⟩,⟨Z1729,(R Z5257 u87 87),Z1729,Z1729⟩,⟨Z2507,Z5966,Z2507,Z2507⟩,⟨Z3257,(R Z6914 u47 47),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7073,(R u65 Z31 65)⟩,⟨(R u86 Z1107 86),Z4604,(R Z7787 u46 46),(R u86 Z1107 86)⟩,⟨Z1974,Z5407,Z1974,Z1974⟩,⟨(R u53 Z2729 53),Z6306,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3833,(R (R Z7201 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1313,Z4730,Z1313,Z1313⟩,⟨(R u57 Z2086 57),(R (R Z5685 u45 45) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2901,(R Z6638 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z551 4),(R Z4189 u87 87),(R (R Z7387 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R (R Z4877 u45 45) u78 78) u109 109),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2278,Z5804,Z2278,Z2278⟩,⟨(R u121 Z3027 121),(R (R Z6792 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z771,Z4397,(R (R Z7577 u64 64) u128 128),Z771⟩,⟨Z1796,(R (R (R Z5288 u45 45) u87 87) u109 109),Z1796,Z1796⟩,⟨Z2599,Z6038,Z2599,Z2599⟩,⟨Z3355,(R Z6942 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3690,(R Z7103 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1127 86),(R (R Z4633 u45 45) u109 109),(R (R Z7817 u64 64) u128 128),(R u86 Z1127 86)⟩,⟨Z2010,(R (R Z5534 u45 45) u109 109),Z2010,Z2010⟩,⟨(R u117 Z2750 117),Z6378,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3874,(R Z7262 u47 47),(R u4 Z353 4)⟩,⟨(R u27 Z1344 27),(R Z4796 u78 78),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2189,(R Z5716 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2928 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4229 u87 87),Z7439,(R u68 Z589 68)⟩,⟨(R u15 Z1569 15),(R Z4896 u78 78),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2432,(R (R Z5829 u45 45) u109 109),Z2432,Z2432⟩,⟨Z3098,(R Z6845 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R Z885 u22 22),Z4498,(R (R Z7627 u46 46) u47 47),(R Z885 u22 22)⟩,⟨(R u4 Z1833 4),(R Z5310 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,Z6118,Z2645,Z2645⟩,⟨Z3456,(R Z6978 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3730,(R (R Z7136 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R (R Z1203 u22 22) u32 32),Z4670,(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2029,Z5557,Z2029,Z2029⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6448 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3985 u78 78),Z7298,(R u65 Z421 65)⟩,⟨(R Z1420 u32 32),(R Z4842 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2225,(R Z5755 u106 106),Z2225,Z2225⟩,⟨(R u121 Z2944 121),Z6726,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z654,Z4269,(R Z7479 u46 46),Z654⟩,⟨(R u96 Z1649 96),(R Z5206 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2481,Z5855,Z2481,Z2481⟩,⟨(R (R Z3181 u46 46) u64 64),Z6888,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z4538,(R (R Z7677 u64 64) u128 128),(R (R Z968 u87 87) u91 91)⟩,⟨(R u117 Z1900 117),Z5357,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2677,Z6174,Z2677,Z2677⟩,⟨Z3539,Z7007,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,Z7053,(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z4582 u106 106),(R (R Z7740 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1962,(R (R Z5392 u45 45) u109 109),Z1962,Z1962⟩,⟨Z2713,Z6269,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z218 65),Z3799,Z7179,(R u65 Z218 65)⟩,⟨(R Z1282 u91 91),Z4713,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2068,Z5585,Z2068,Z2068⟩,⟨(R u117 Z2846 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z493,(R Z4026 u78 78),(R Z7359 u47 47),Z493⟩,⟨Z1487,(R (R Z4864 u78 78) u106 106),Z1487,Z1487⟩,⟨Z2256,(R Z5784 u106 106),Z2256,Z2256⟩,⟨Z2999,Z6773,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z719 15),Z4309,Z7522,(R u15 Z719 15)⟩,⟨Z1744,(R Z5267 u87 87),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5986,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3261 u128 128),Z6923,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3639,(R Z7079 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1114 86),Z4609,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u86 Z1114 86)⟩,⟨Z1984,Z5411,Z1984,Z1984⟩,⟨(R u117 Z2737 117),Z6326,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3840,Z7220,(R (R Z332 u79 79) u87 87)⟩,⟨Z1326,(R (R Z4781 u78 78) u87 87),Z1326,Z1326⟩,⟨(R u121 Z2125 121),Z5692,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,(R (R Z6652 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z560 4),(R Z4206 u87 87),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u86 Z1531 86),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2290 u106 106),(R (R Z5817 u45 45) u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3039 121),Z6809,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4406,(R (R Z7587 u64 64) u128 128),(R u96 Z804 96)⟩,⟨Z1808,(R Z5294 u87 87),Z1808,Z1808⟩,⟨Z2606,Z6078,Z2606,Z2606⟩,⟨Z3375,Z6953,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3708,Z7116,(R u4 Z152 4)⟩,⟨Z1134,(R (R Z4638 u45 45) u109 109),Z7825,Z1134⟩,⟨Z2014,Z5539,Z2014,Z2014⟩,⟨(R u53 Z2754 53),Z6402,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3878,(R (R Z7277 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u27 Z1355 27),(R Z4815 u78 78),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2212 u47 47),(R (R Z5725 u45 45) u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2932 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,(R Z4238 u87 87),Z7444,Z599⟩,⟨(R u15 Z1573 15),(R Z4900 u78 78),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2448 u109 109),(R (R Z5833 u45 45) u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3102,(R (R Z6855 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u86 Z897 86),Z4510,(R Z7639 u46 46),(R u86 Z897 86)⟩,⟨(R u4 Z1838 4),Z5329,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,Z6133,Z2659,Z2659⟩,⟨Z3467,(R Z6989 u47 47),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3759,Z7145,(R u68 Z169 68)⟩,⟨(R u86 Z1221 86),Z4679,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u86 Z1221 86)⟩,⟨Z2038,(R (R Z5562 u45 45) u109 109),Z2038,Z2038⟩,⟨Z2806,Z6470,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),(R Z4001 u78 78),(R Z7304 u47 47),(R u65 Z428 65)⟩,⟨Z1435,(R Z4846 u78 78),Z1435,Z1435⟩,⟨Z2233,(R Z5759 u106 106),Z2233,Z2233⟩,⟨(R u57 Z2948 57),Z6734,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z660,(R Z4276 u106 106),(R (R (R Z7485 u46 46) u64 64) u128 128),Z660⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5226 u87 87),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2487,Z5860,Z2487,Z2487⟩,⟨(R Z3205 u128 128),(R Z6897 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4554 u106 106),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),Z5368,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2683,Z6197,Z2683,Z2683⟩,⟨Z3546,Z7020,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,Z7062,(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R Z4588 u106 106),(R (R Z7758 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z1966,(R (R Z5396 u45 45) u109 109),Z1966,Z1966⟩,⟨Z2717,(R Z6278 u46 46),Z2717,Z2717⟩⟩,⟨⟨Z243,Z3808,(R Z7185 u47 47),Z243⟩,⟨Z1294,Z4717,Z1294,Z1294⟩,⟨Z2073,(R Z5670 u106 106),Z2073,Z2073⟩,⟨(R Z2880 u64 64),(R (R Z6568 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z523,(R Z4034 u78 78),Z7364,Z523⟩,⟨Z1497,(R (R (R Z4868 u45 45) u78 78) u109 109),Z1497,Z1497⟩,⟨Z2264,(R (R Z5789 u45 45) u109 109),Z2264,Z2264⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6778 u64 64) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4378,Z7544,(R (R u15 Z730 15) u47 47)⟩,⟨(R Z1762 u106 106),(R (R Z5275 u87 87) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6010,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3331,(R Z6928 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3647,Z7087,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1118 86),Z4615,Z7803,(R u86 Z1118 86)⟩,⟨(R Z2001 u47 47),Z5417,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2741 117),Z6342,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3859,(R Z7245 u47 47),(R u4 Z339 4)⟩,⟨Z1334,(R Z4787 u78 78),Z1334,Z1334⟩,⟨Z2145,Z5701,Z2145,Z2145⟩,⟨(R u57 Z2914 57),Z6666,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4216 u87 87) u106 106),Z7398,(R u4 Z566 4)⟩,⟨(R u96 Z1539 96),(R Z4887 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2294 u106 106),(R (R Z5821 u45 45) u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3074 u64 64),Z6823,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4418,(R (R Z7596 u64 64) u128 128),(R u1 Z819 1)⟩,⟨Z1816,(R Z5300 u87 87),Z1816,Z1816⟩,⟨Z2610,Z6094,Z2610,Z2610⟩,⟨Z3382,Z6961,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3718,Z7123,(R u4 Z157 4)⟩,⟨Z1146,(R (R Z4644 u45 45) u109 109),(R (R Z7832 u64 64) u128 128),Z1146⟩,⟨Z2021,(R Z5545 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2759 53),Z6422,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3882,(R (R Z7287 u46 46) u47 47),(R u68 Z377 68)⟩,⟨(R u27 Z1364 27),(R Z4820 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2216,(R (R Z5729 u45 45) u109 109),Z2216,Z2216⟩,⟨(R u121 Z2936 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4245 u87 87),Z7451,(R u15 Z613 15)⟩,⟨(R u96 Z1634 96),(R Z5194 u87 87),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2452 u79 79),(R (R Z5837 u45 45) u109 109),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6868 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z914,(R (R Z4521 u45 45) u109 109),(R Z7649 u47 47),Z914⟩,⟨(R u68 Z1854 68),Z5336,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,Z6146,Z2665,Z2665⟩,⟨Z3489,Z6995,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3775,(R (R Z7151 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),Z4685,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2050,Z5566,Z2050,Z2050⟩,⟨(R u53 Z2810 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z440,(R Z4008 u78 78),(R Z7329 u47 47),Z440⟩,⟨(R Z1444 u91 91),(R (R (R Z4851 u45 45) u78 78) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2238,(R (R (R Z5764 u45 45) u106 106) u109 109),Z2238,Z2238⟩,⟨(R u57 Z2952 57),Z6740,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z669,(R (R Z4282 u45 45) u109 109),Z7490,Z669⟩,⟨(R u65 Z1689 65),(R Z5231 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,Z5866,Z2495,Z2495⟩,⟨Z3211,Z6901,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4560 u45 45) u106 106) u109 109),(R (R Z7696 u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z1928,(R Z5378 u106 106),Z1928,Z1928⟩,⟨Z2693,(R Z6218 u46 46),Z2693,Z2693⟩,⟨Z3564,(R Z7027 u46 46),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3601,(R (R Z7067 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),Z4597,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u117 Z1067 117)⟩,⟨Z1970,Z5403,Z1970,Z1970⟩,⟨(R u53 Z2723 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u86 Z264 86),Z3828,Z7196,(R u86 Z264 86)⟩,⟨Z1305,Z4722,Z1305,Z1305⟩,⟨Z2079,(R (R Z5681 u45 45) u109 109),Z2079,Z2079⟩,⟨(R Z2884 u64 64),(R (R Z6625 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4042 u78 78),Z7368,(R (R Z544 u79 79) u91 91)⟩,⟨Z1506,(R Z4873 u78 78),Z1506,Z1506⟩,⟨Z2273,(R (R Z5793 u45 45) u109 109),Z2273,Z2273⟩,⟨(R u57 Z3013 57),Z6787,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4389 u45 45) u109 109),(R (R Z7566 u64 64) u128 128),(R u15 Z760 15)⟩,⟨Z1782,(R Z5284 u87 87),Z1782,Z1782⟩,⟨Z2582,Z6022,Z2582,Z2582⟩,⟨Z3341,Z6934,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,Z7097,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1123 86),(R (R Z4628 u45 45) u109 109),Z7810,(R u86 Z1123 86)⟩,⟨Z2005,Z5526,Z2005,Z2005⟩,⟨(R u117 Z2745 117),Z6350,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3864,(R Z7253 u46 46),(R u4 Z346 4)⟩,⟨Z1338,(R Z4792 u78 78),Z1338,Z1338⟩,⟨(R Z2159 u46 46),Z5707,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2921 57),(R Z6674 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4221 u45 45) u87 87) u109 109),Z7424,(R u68 Z581 68)⟩,⟨(R u27 (R u15 Z1565 15) 27),(R Z4892 u78 78),(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z5825 u45 45) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3086,(R (R Z6838 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4482 u45 45) u109 109),Z7610,(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),(R Z5304 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,Z6102,Z2634,Z2634⟩,⟨Z3417,(R Z6967 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3725,Z7131,(R u68 Z161 68)⟩,⟨Z1155,(R (R Z4648 u45 45) u109 109),(R (R (R Z7841 u47 47) u64 64) u128 128),Z1155⟩,⟨Z2025,(R Z5550 u106 106),Z2025,Z2025⟩,⟨(R u117 Z2782 117),(R Z6440 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u27 Z1396 27),(R Z4825 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2221,Z5748,Z2221,Z2221⟩,⟨(R u121 Z2940 121),Z6718,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4257,(R (R Z7460 u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1640 96),(R (R (R Z5200 u45 45) u87 87) u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5842,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z940,Z4529,(R Z7663 u46 46),Z940⟩,⟨(R u68 Z1862 68),(R Z5353 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,Z6162,Z2671,Z2671⟩,⟨Z3498,(R (R Z7000 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3782,(R (R Z7166 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u57 Z1242 57),Z4691,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2056,Z5573,Z2056,Z2056⟩,⟨(R u53 Z2820 53),Z6506,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z462,(R Z4014 u78 78),(R (R Z7342 u64 64) u128 128),Z462⟩,⟨Z1470,(R Z4856 u78 78),Z1470,Z1470⟩,⟨Z2242,(R Z5770 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2956 57),(R Z6745 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4291,(R (R Z7500 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u65 Z1700 65),(R (R Z5248 u87 87) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u128 128),Z5872,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6910,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z990 4),(R Z4568 u106 106),(R (R Z7722 u64 64) u128 128),(R u4 Z990 4)⟩,⟨(R Z1949 u46 46),(R (R Z5382 u45 45) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2699,(R (R Z6229 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3570,(R Z7034 u47 47),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36476 ok36476)
